import CastleNim.Formula

namespace CastleNim.Strip

def HitsOffset (k d : Int) (first second : Int → Int) (m : Int) : Prop :=
  (∃ j : Int, 2 ≤ j ∧ j ≤ d ∧ first j = m) ∨
  (∃ j : Int, d ≤ j ∧ j ≤ k ∧ second j = m)

-- Mex of strip offsets, not full game values.
def OffsetMex (n : Int) (hits : Int → Prop) : Prop :=
  ¬ hits n ∧ (∀ m : Int, 0 ≤ m → m < n → hits m)

-- Mex only depends on the successor memberships at or below the source value.
theorem OffsetMex.transport {n : Int} {hits hits' : Int → Prop}
    (h : ∀ m, m ≤ n → (hits' m ↔ hits m)) (hm : OffsetMex n hits) :
    OffsetMex n hits' :=
  ⟨fun he => hm.1 ((h n (by omega)).1 he),
    fun m hlo hhi => (h m (by omega)).2 (hm.2 m hlo hhi)⟩

-- Chord reversal exchanges the rays by the involution j ↦ k + 2 - j.
theorem hitsOffset_reverse (k d m : Int) (first second : Int → Int) :
    HitsOffset k (k + 2 - d) (fun j => second (k + 2 - j)) (fun j => first (k + 2 - j)) m ↔
      HitsOffset k d first second m := by
  have hj (j : Int) : k + 2 - (k + 2 - j) = j := by omega
  constructor <;> rintro (⟨j, hlo, hhi, hv⟩ | ⟨j, hlo, hhi, hv⟩)
  · exact Or.inr ⟨k + 2 - j, by omega, by omega, hv⟩
  · exact Or.inl ⟨k + 2 - j, by omega, by omega, hv⟩
  · exact Or.inr ⟨k + 2 - j, by omega, by omega, by simpa only [hj] using hv⟩
  · exact Or.inl ⟨k + 2 - j, by omega, by omega, by simpa only [hj] using hv⟩

/-- The two lower-layer remainder intervals and the wrapped same-layer interval. -/
def StripHits (k q r₁ r₂ m : Int) : Prop :=
  (∃ r', r₂ ≤ r' ∧ r' < r₁ ∧ stripOffset k (q - 1) r₁ r' = m) ∨
  (∃ r', r₁ ≤ r' ∧ r' < k ∧ stripOffset k (q - 1) r' r₂ = m) ∨
  (∃ r', 0 ≤ r' ∧ r' < r₂ ∧ stripOffset k q r₂ r' = m)

def StripMexAt (k q r₁ r₂ : Int) : Prop :=
  OffsetMex (stripOffset k q r₁ r₂) (StripHits k q r₁ r₂)

-- Both transient and stationary transitions use the same successor geometry.
def ChordMexAt (f g : Int → Int → Int) (k t d : Int) : Prop :=
  OffsetMex (f t (t - d))
    (HitsOffset k d (fun j => g (t - d - 1) (t - d - 1 + j)) (fun j => g (t - 1) (t - 1 - j)))

theorem stripMexAt_of_chord_successors (k q r₁ r₂ : Int) (hr₂ : 0 ≤ r₂) (hr₁k : r₁ < k)
    (hcmp : ∀ r', 0 ≤ r' → r' < r₂ →
      let prev := layerOffset k (q - 1) (q - r' - 3) (q - r₂ - 4)
      let curr := layerOffset k q (q - r' - 3) (q - r₂ - 4)
      let src := layerOffset k q (q - r₂ - 3) (q - r₁ - 4)
      curr = prev ∨ (src < curr ∧ src < prev))
    (hm : ChordMexAt (layerOffset k q) (layerOffset k (q - 1))
      k (q - r₂ - 3) (r₁ - r₂ + 1)) :
    StripMexAt k q r₁ r₂ := by
  have ha (j : Int) : stripOffset k (q - 1) r₁ (r₁ + 1 - j) =
      layerOffset k (q - 1) (q - r₁ - 5) (q - r₁ - 5 + j) := by
    unfold stripOffset
    rw [show q - 1 - (r₁ + 1 - j) - 3 = q - r₁ - 5 + j by omega,
      show q - 1 - r₁ - 4 = q - r₁ - 5 by omega]
    exact Stationary.onRepresentatives_comm k _ _ _
  -- Unwrap the right ray into the interval [r₁, k + r₂).
  have hb (x m : Int) (hx : r₁ ≤ x ∧ x < k + r₂) (hle : m ≤ stripOffset k q r₁ r₂) :
      (if x < k then stripOffset k (q - 1) x r₂ = m
        else stripOffset k q r₂ (x - k) = m) ↔
      layerOffset k (q - 1) (q - r₂ - 4) (q - x - 5) = m := by
    split
    · unfold stripOffset
      rw [show q - 1 - r₂ - 3 = q - r₂ - 4 by omega,
        show q - 1 - x - 4 = q - x - 5 by omega]
    · have h := hcmp (x - k) (by omega) (by omega)
      dsimp only at h
      unfold stripOffset at hle ⊢
      rw [show q - (x - k) - 3 = (q - x - 5) + (k + 2) by omega] at h ⊢
      simp only [layerOffset, Stationary.onRepresentatives, ← Int.emod_eq_add_self_emod,
        Int.min_comm, Int.max_comm] at h hle ⊢
      rcases h with h | h <;> omega
  unfold ChordMexAt at hm
  rw [show q - r₂ - 3 - (r₁ - r₂ + 1) = q - r₁ - 4 by omega,
    show q - r₂ - 3 - 1 = q - r₂ - 4 by omega, show q - r₁ - 4 - 1 = q - r₁ - 5 by omega] at hm
  unfold StripMexAt
  apply OffsetMex.transport _ hm
  intro m hle
  unfold StripHits HitsOffset
  constructor
  · rintro (⟨r', hlo, hhi, he⟩ | ⟨r', hlo, hhi, he⟩ | ⟨r', hlo, hhi, he⟩)
    · exact Or.inl ⟨r₁ + 1 - r', by omega, by omega,
        by simpa only [← ha, show r₁ + 1 - (r₁ + 1 - r') = r' by omega] using he⟩
    · refine Or.inr ⟨r' - r₂ + 1, by omega, by omega, ?_⟩
      rw [show q - r₂ - 4 - (r' - r₂ + 1) = q - r' - 5 by omega, ← hb r' m (by omega) hle]
      simpa only [ite_eq_left hhi] using he
    · refine Or.inr ⟨k + r' - r₂ + 1, by omega, by omega, ?_⟩
      rw [show q - r₂ - 4 - (k + r' - r₂ + 1) = q - (k + r') - 5 by omega,
        ← hb (k + r') m (by omega) hle]
      simpa only [ite_eq_right (by omega : ¬ k + r' < k), show k + r' - k = r' by omega] using he
  · rintro (⟨j, hlo, hhi, he⟩ | ⟨j, hlo, hhi, he⟩)
    · exact Or.inl ⟨r₁ + 1 - j, by omega, by omega, (ha j).trans he⟩
    · let x := r₂ + j - 1
      rw [show q - r₂ - 4 - j = q - x - 5 by dsimp [x]; omega, ← hb x m (by dsimp [x]; omega) hle] at he
      dsimp only [x] at he
      split at he
      · exact Or.inr (Or.inl ⟨r₂ + j - 1, by omega, by omega, he⟩)
      · exact Or.inr (Or.inr ⟨r₂ + j - 1 - k, by omega, by omega, he⟩)

namespace Stationary

-- Circular normalization follows directly from the representative chart.
theorem chordMexAt_emod_iff (f g : Int → Int → Int) (k t d : Int) :
    ChordMexAt (onRepresentatives k f) (onRepresentatives k g) k t d ↔
      ChordMexAt (onRepresentatives k f) (onRepresentatives k g) k (t % (k + 2)) d := by
  simp only [ChordMexAt, OffsetMex, HitsOffset, onRepresentatives, Int.sub_eq_add_neg,
    Int.add_assoc, Int.emod_add_emod, Int.emod_emod]

end Stationary

end CastleNim.Strip
