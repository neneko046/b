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
  · exact Or.inr ⟨k + 2 - j, by omega, by omega, by rwa [hj]⟩
  · exact Or.inl ⟨k + 2 - j, by omega, by omega, by rwa [hj]⟩

def firstSuccessorOffset (k q r₁ j : Int) : Int :=
  stripOffset k (q - 1) r₁ (r₁ + 1 - j)

def secondSuccessorOffset (k q r₂ j : Int) : Int :=
  if j ≤ k - r₂ then stripOffset k (q - 1) (r₂ + j - 1) r₂
  else stripOffset k q r₂ (r₂ + j - 1 - k)

def StripMexAt (k q r₁ r₂ : Int) : Prop :=
  OffsetMex (stripOffset k q r₁ r₂)
    (HitsOffset k (r₁ - r₂ + 1) (firstSuccessorOffset k q r₁) (secondSuccessorOffset k q r₂))

def StripHits (k q r₁ r₂ m : Int) : Prop :=
  HitsOffset k (r₁ - r₂ + 1) (firstSuccessorOffset k q r₁) (secondSuccessorOffset k q r₂) m

/-- The strip successor image consists of the two lower-layer rays and the wrapped ray. -/
theorem stripHits_iff_rays (k q r₁ r₂ m : Int) (hr₂ : 0 ≤ r₂) (hr₁ : r₁ < k) :
    StripHits k q r₁ r₂ m ↔
      (∃ r', r₂ ≤ r' ∧ r' < r₁ ∧ stripOffset k (q - 1) r₁ r' = m) ∨
      (∃ r', r₁ ≤ r' ∧ r' < k ∧ stripOffset k (q - 1) r' r₂ = m) ∨
      (∃ r', 0 ≤ r' ∧ r' < r₂ ∧ stripOffset k q r₂ r' = m) := by
  unfold StripHits HitsOffset firstSuccessorOffset secondSuccessorOffset
  constructor
  · rintro (⟨j, hlo, hhi, he⟩ | ⟨j, hlo, hhi, he⟩)
    · exact Or.inl ⟨r₁ + 1 - j, by omega, by omega, he⟩
    · split at he
      · exact Or.inr (Or.inl ⟨r₂ + j - 1, by omega, by omega, he⟩)
      · exact Or.inr (Or.inr ⟨r₂ + j - 1 - k, by omega, by omega, he⟩)
  · rintro (⟨r', hlo, hhi, he⟩ | ⟨r', hlo, hhi, he⟩ | ⟨r', hlo, hhi, he⟩)
    · exact Or.inl ⟨r₁ + 1 - r', by omega, by omega,
        by rwa [show r₁ + 1 - (r₁ + 1 - r') = r' by omega]⟩
    · refine Or.inr ⟨r' - r₂ + 1, by omega, by omega, ?_⟩
      rwa [ite_eq_left (by omega), show r₂ + (r' - r₂ + 1) - 1 = r' by omega]
    · refine Or.inr ⟨k - r₂ + 1 + r', by omega, by omega, ?_⟩
      rwa [ite_eq_right (by omega), show r₂ + (k - r₂ + 1 + r') - 1 - k = r' by omega]

-- Both transient and stationary transitions use the same successor geometry.
def ChordMexAt (f g : Int → Int → Int) (k t d : Int) : Prop :=
  OffsetMex (f t (t - d))
    (HitsOffset k d (fun j => g (t - d - 1) (t - d - 1 + j)) (fun j => g (t - 1) (t - 1 - j)))

theorem stripMexAt_of_chord_successors (k q r₁ r₂ : Int)
    (hcmp : ∀ r', 0 ≤ r' → r' < r₂ →
      let prev := layerOffset k (q - 1) (q - r' - 3) (q - r₂ - 4)
      let curr := layerOffset k q (q - r' - 3) (q - r₂ - 4)
      let src := layerOffset k q (q - r₂ - 3) (q - r₁ - 4)
      curr = prev ∨ (src < curr ∧ src < prev))
    (hm : ChordMexAt (layerOffset k q) (layerOffset k (q - 1))
      k (q - r₂ - 3) (r₁ - r₂ + 1)) :
    StripMexAt k q r₁ r₂ := by
  have ha : ∀ j, 2 ≤ j → j ≤ r₁ - r₂ + 1 → ∀ m, m ≤ stripOffset k q r₁ r₂ →
      (firstSuccessorOffset k q r₁ j = m ↔
        layerOffset k (q - 1) (q - r₁ - 5) (q - r₁ - 5 + j) = m) := by
    intro j _ _ m _
    unfold firstSuccessorOffset stripOffset
    rw [show q - 1 - (r₁ + 1 - j) - 3 = q - r₁ - 5 + j by omega,
      show q - 1 - r₁ - 4 = q - r₁ - 5 by omega]
    simp only [layerOffset, Stationary.onRepresentatives, Int.min_comm, Int.max_comm]
  have hb : ∀ j, r₁ - r₂ + 1 ≤ j → j ≤ k → ∀ m, m ≤ stripOffset k q r₁ r₂ →
      (secondSuccessorOffset k q r₂ j = m ↔
        layerOffset k (q - 1) (q - r₂ - 4) (q - r₂ - 4 - j) = m) := by
    intro j hjlo hjhi m hmle
    unfold secondSuccessorOffset
    by_cases h : j ≤ k - r₂
    · rw [ite_eq_left h]
      unfold stripOffset
      rw [show q - 1 - r₂ - 3 = q - r₂ - 4 by omega,
        show q - 1 - (r₂ + j - 1) - 4 = q - r₂ - 4 - j by omega]
    · rw [ite_eq_right h]
      have hcomparison := hcmp (r₂ + j - 1 - k) (by omega) (by omega)
      dsimp only at hcomparison
      unfold stripOffset at hmle ⊢
      rw [show q - (r₂ + j - 1 - k) - 3 = (q - r₂ - 4 - j) + (k + 2) by omega] at hcomparison ⊢
      simp only [layerOffset, Stationary.onRepresentatives, ← Int.emod_eq_add_self_emod,
        Int.min_comm, Int.max_comm] at hcomparison hmle ⊢
      rcases hcomparison with he | he <;> omega
  unfold ChordMexAt at hm
  rw [show q - r₂ - 3 - (r₁ - r₂ + 1) = q - r₁ - 4 by omega,
    show q - r₂ - 3 - 1 = q - r₂ - 4 by omega, show q - r₁ - 4 - 1 = q - r₁ - 5 by omega] at hm
  apply OffsetMex.transport _ hm
  intro m hle
  unfold HitsOffset
  constructor <;> rintro (⟨j, hlo, hhi, hv⟩ | ⟨j, hlo, hhi, hv⟩)
  · exact Or.inl ⟨j, hlo, hhi, (ha j hlo hhi m hle).1 hv⟩
  · exact Or.inr ⟨j, hlo, hhi, (hb j hlo hhi m hle).1 hv⟩
  · exact Or.inl ⟨j, hlo, hhi, (ha j hlo hhi m hle).2 hv⟩
  · exact Or.inr ⟨j, hlo, hhi, (hb j hlo hhi m hle).2 hv⟩

namespace Stationary

-- Circular normalization follows directly from the representative chart.
theorem chordMexAt_emod_iff (f g : Int → Int → Int) (k t d : Int) :
    ChordMexAt (onRepresentatives k f) (onRepresentatives k g) k t d ↔
      ChordMexAt (onRepresentatives k f) (onRepresentatives k g) k (t % (k + 2)) d := by
  simp only [ChordMexAt, OffsetMex, HitsOffset, onRepresentatives, Int.sub_eq_add_neg,
    Int.add_assoc, Int.emod_add_emod, Int.emod_emod]

end Stationary

end CastleNim.Strip
