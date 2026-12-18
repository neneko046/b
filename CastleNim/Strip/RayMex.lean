module

public import CastleNim.Formula
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq

/-!
# Ray Mex

Ray successor predicates and transport of mex certificates.
-/

public section

namespace CastleNim.Strip

/-- The finite set of offset labels reached along the two rays. -/
def rayOffsets (k d : ℤ) (first second : ℤ → ℤ) : Finset ℤ :=
  (Finset.Icc 2 d).image first ∪ (Finset.Icc d k).image second

def HitsOffset (k d : ℤ) (first second : ℤ → ℤ) (m : ℤ) : Prop :=
  m ∈ rayOffsets k d first second

/-- The ray image is the union of the two closed-interval images. -/
theorem rayOffsets_eq (k d : ℤ) (first second : ℤ → ℤ) :
    rayOffsets k d first second = (Finset.Icc 2 d).image first ∪ (Finset.Icc d k).image second := by
  unfold rayOffsets
  rfl

theorem hitsOffset_iff_mem_rayOffsets (k d : ℤ) (first second : ℤ → ℤ) (m : ℤ) :
    HitsOffset k d first second m ↔ m ∈ rayOffsets k d first second :=
  Iff.rfl

theorem hitsOffset_iff (k d : ℤ) (first second : ℤ → ℤ) (m : ℤ) :
    HitsOffset k d first second m ↔
      (∃ j : ℤ, 2 ≤ j ∧ j ≤ d ∧ first j = m) ∨
      (∃ j : ℤ, d ≤ j ∧ j ≤ k ∧ second j = m) := by
  simp only [HitsOffset, rayOffsets, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
    and_assoc]

-- Mex of strip offsets, not full game values.
def OffsetMex (n : ℤ) (hits : ℤ → Prop) : Prop :=
  ¬ hits n ∧ (∀ m : ℤ, 0 ≤ m → m < n → hits m)

theorem offsetMex_iff {n : ℤ} {hits : ℤ → Prop} :
    OffsetMex n hits ↔ ¬ hits n ∧ (∀ m : ℤ, 0 ≤ m → m < n → hits m) :=
  Iff.rfl

-- Mex only depends on the successor memberships at or below the source value.
theorem OffsetMex.congr {n : ℤ} {hits hits' : ℤ → Prop}
    (h : ∀ m, m ≤ n → (hits' m ↔ hits m)) (hm : OffsetMex n hits) :
    OffsetMex n hits' :=
  ⟨fun he => hm.1 ((h n (by omega)).1 he),
    fun m hlo hhi => (h m (by omega)).2 (hm.2 m hlo hhi)⟩

-- Reflection reverses an integer interval, including the empty-interval case.
private theorem image_Icc_reflect (c a b : ℤ) (f : ℤ → ℤ) :
    (Finset.Icc a b).image (fun j => f (c - j)) =
      (Finset.Icc (c - b) (c - a)).image f := by
  ext m
  simp only [Finset.mem_image, Finset.mem_Icc, and_assoc]
  constructor <;> rintro ⟨j, hlo, hhi, he⟩ <;>
    exact ⟨c - j, by omega, by omega,
      by simpa only [show c - (c - j) = j by omega] using he⟩

-- Endpoint reversal exchanges the rays by the involution j ↦ k + 2 - j.
theorem rayOffsets_reverse (k d : ℤ) (first second : ℤ → ℤ) :
    rayOffsets k (k + 2 - d) (fun j => second (k + 2 - j)) (fun j => first (k + 2 - j)) =
      rayOffsets k d first second := by
  unfold rayOffsets
  rw [image_Icc_reflect (k + 2) 2 (k + 2 - d) second,
    image_Icc_reflect (k + 2) (k + 2 - d) k first,
    show k + 2 - (k + 2 - d) = d by omega, show k + 2 - 2 = k by omega,
    show k + 2 - k = 2 by omega, Finset.union_comm]

theorem hitsOffset_reverse_iff (k d m : ℤ) (first second : ℤ → ℤ) :
    HitsOffset k (k + 2 - d) (fun j => second (k + 2 - j)) (fun j => first (k + 2 - j)) m ↔
      HitsOffset k d first second m := by
  simp only [hitsOffset_iff_mem_rayOffsets, rayOffsets_reverse]

/-- The label image of the two lower-layer intervals and the wrapped same-layer interval. -/
def stripOffsets (k q r₁ r₂ : ℤ) : Finset ℤ :=
  (Finset.Ico r₂ r₁).image (stripOffset k (q - 1) r₁) ∪
    ((Finset.Ico r₁ k).image (fun r => stripOffset k (q - 1) r r₂) ∪
      (Finset.Ico 0 r₂).image (stripOffset k q r₂))

def StripHits (k q r₁ r₂ m : ℤ) : Prop := m ∈ stripOffsets k q r₁ r₂

theorem stripHits_iff_mem_stripOffsets (k q r₁ r₂ m : ℤ) :
    StripHits k q r₁ r₂ m ↔ m ∈ stripOffsets k q r₁ r₂ :=
  Iff.rfl

theorem stripHits_iff (k q r₁ r₂ m : ℤ) :
    StripHits k q r₁ r₂ m ↔
      (∃ r', r₂ ≤ r' ∧ r' < r₁ ∧ stripOffset k (q - 1) r₁ r' = m) ∨
      (∃ r', r₁ ≤ r' ∧ r' < k ∧ stripOffset k (q - 1) r' r₂ = m) ∨
      (∃ r', 0 ≤ r' ∧ r' < r₂ ∧ stripOffset k q r₂ r' = m) := by
  simp only [StripHits, stripOffsets, Finset.mem_union, Finset.mem_image, Finset.mem_Ico,
    and_assoc]

def StripMexAt (k q r₁ r₂ : ℤ) : Prop :=
  OffsetMex (stripOffset k q r₁ r₂) (StripHits k q r₁ r₂)

theorem stripMexAt_iff (k q r₁ r₂ : ℤ) :
    StripMexAt k q r₁ r₂ ↔ OffsetMex (stripOffset k q r₁ r₂) (StripHits k q r₁ r₂) :=
  Iff.rfl

-- Both transient and stationary transitions use the same successor geometry.
def CyclicMexAt (f g : ℤ → ℤ → ℤ) (k t d : ℤ) : Prop :=
  OffsetMex (f t (t - d))
    (HitsOffset k d (fun j => g (t - d - 1) (t - d - 1 + j)) (fun j => g (t - 1) (t - 1 - j)))

theorem cyclicMexAt_iff (f g : ℤ → ℤ → ℤ) (k t d : ℤ) :
    CyclicMexAt f g k t d ↔
      OffsetMex (f t (t - d))
        (HitsOffset k d (fun j => g (t - d - 1) (t - d - 1 + j))
          (fun j => g (t - 1) (t - 1 - j))) :=
  Iff.rfl

theorem stripMexAt_of_cyclic_successors (k q r₁ r₂ : ℤ) (hr₂ : 0 ≤ r₂) (hr₁k : r₁ < k)
    (hcmp : ∀ r', 0 ≤ r' → r' < r₂ →
      let prev := layerOffset k (q - 1) (q - r' - 3) (q - r₂ - 4)
      let curr := layerOffset k q (q - r' - 3) (q - r₂ - 4)
      let src := layerOffset k q (q - r₂ - 3) (q - r₁ - 4)
      curr = prev ∨ (src < curr ∧ src < prev))
    (hm : CyclicMexAt (layerOffset k q) (layerOffset k (q - 1))
      k (q - r₂ - 3) (r₁ - r₂ + 1)) :
    StripMexAt k q r₁ r₂ := by
  have ha (j : ℤ) : stripOffset k (q - 1) r₁ (r₁ + 1 - j) =
      layerOffset k (q - 1) (q - r₁ - 5) (q - r₁ - 5 + j) := by
    unfold stripOffset
    rw [show q - 1 - (r₁ + 1 - j) - 3 = q - r₁ - 5 + j by omega,
      show q - 1 - r₁ - 4 = q - r₁ - 5 by omega]
    exact Stationary.onRepresentatives_comm k _ _ _
  -- The second ray traverses the single unwrapped interval [r₁, k + r₂).
  have hb (j m : ℤ) (hj : r₁ - r₂ + 1 ≤ j ∧ j ≤ k) (hle : m ≤ stripOffset k q r₁ r₂) :
      (if j ≤ k - r₂ then stripOffset k (q - 1) (r₂ + j - 1) r₂ = m
        else stripOffset k q r₂ (r₂ + j - 1 - k) = m) ↔
      layerOffset k (q - 1) (q - r₂ - 4) (q - r₂ - 4 - j) = m := by
    split
    · unfold stripOffset
      rw [show q - 1 - r₂ - 3 = q - r₂ - 4 by omega,
        show q - 1 - (r₂ + j - 1) - 4 = q - r₂ - 4 - j by omega]
    · have h := hcmp (r₂ + j - 1 - k) (by omega) (by omega)
      dsimp only at h
      unfold stripOffset at hle ⊢
      rw [show q - (r₂ + j - 1 - k) - 3 = (q - r₂ - 4 - j) + (k + 2) by omega] at h ⊢
      simp only [layerOffset, Stationary.onRepresentatives, ← Int.emod_eq_add_self_emod,
        Int.min_comm, Int.max_comm] at h hle ⊢
      omega
  unfold CyclicMexAt at hm
  rw [show q - r₂ - 3 - (r₁ - r₂ + 1) = q - r₁ - 4 by omega,
    show q - r₂ - 3 - 1 = q - r₂ - 4 by omega, show q - r₁ - 4 - 1 = q - r₁ - 5 by omega] at hm
  unfold StripMexAt
  apply OffsetMex.congr _ hm
  intro m hle
  simp only [StripHits, stripOffsets, HitsOffset, rayOffsets, ← ha]
  have hI : Finset.Icc r₂ (r₁ - 1) = Finset.Ico r₂ r₁ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [image_Icc_reflect (r₁ + 1) 2 (r₁ - r₂ + 1) (stripOffset k (q - 1) r₁),
    show r₁ + 1 - (r₁ - r₂ + 1) = r₂ by omega, show r₁ + 1 - 2 = r₁ - 1 by omega, hI]
  simp only [Finset.mem_union]
  apply or_congr Iff.rfl
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico, and_assoc]
  constructor
  · rintro (⟨r', hlo, hhi, he⟩ | ⟨r', hlo, hhi, he⟩)
    · refine ⟨r' - r₂ + 1, by omega, by omega, (hb _ m (by omega) hle).1 ?_⟩
      simpa only [ite_eq_left (by omega : r' - r₂ + 1 ≤ k - r₂),
        show r₂ + (r' - r₂ + 1) - 1 = r' by omega] using he
    · refine ⟨k + r' - r₂ + 1, by omega, by omega, (hb _ m (by omega) hle).1 ?_⟩
      simpa only [ite_eq_right (by omega : ¬ k + r' - r₂ + 1 ≤ k - r₂),
        show r₂ + (k + r' - r₂ + 1) - 1 - k = r' by omega] using he
  · rintro ⟨j, hlo, hhi, he⟩
    have h := (hb j m ⟨hlo, hhi⟩ hle).2 he
    split at h
    · exact Or.inl ⟨r₂ + j - 1, by omega, by omega, h⟩
    · exact Or.inr ⟨r₂ + j - 1 - k, by omega, by omega, h⟩

namespace Stationary

/-- The representative chart depends only on the two residue classes. -/
theorem onRepresentatives_congr (k : ℤ) (f : ℤ → ℤ → ℤ)
    {x x' y y' : ℤ} (hx : x ≡ x' [ZMOD k + 2]) (hy : y ≡ y' [ZMOD k + 2]) :
    onRepresentatives k f x y = onRepresentatives k f x' y' := by
  unfold onRepresentatives
  rw [hx.eq, hy.eq]

/-- Changing the starting representative by a multiple of the period preserves the mex. -/
theorem cyclicMexAt_modEq_iff (f g : ℤ → ℤ → ℤ) (k d : ℤ) {t t' : ℤ}
    (h : t ≡ t' [ZMOD k + 2]) :
    CyclicMexAt (onRepresentatives k f) (onRepresentatives k g) k t d ↔
      CyclicMexAt (onRepresentatives k f) (onRepresentatives k g) k t' d := by
  have hsrc := onRepresentatives_congr k f h (h.sub_right d)
  have hfirst : (fun j : ℤ => onRepresentatives k g (t - d - 1) (t - d - 1 + j)) =
      (fun j : ℤ => onRepresentatives k g (t' - d - 1) (t' - d - 1 + j)) := by
    funext j
    exact onRepresentatives_congr k g ((h.sub_right d).sub_right 1)
      (((h.sub_right d).sub_right 1).add_right j)
  have hsecond : (fun j : ℤ => onRepresentatives k g (t - 1) (t - 1 - j)) =
      (fun j : ℤ => onRepresentatives k g (t' - 1) (t' - 1 - j)) := by
    funext j
    exact onRepresentatives_congr k g (h.sub_right 1) ((h.sub_right 1).sub_right j)
  unfold CyclicMexAt
  rw [hsrc, hfirst, hsecond]

theorem cyclicMexAt_emod_iff (f g : ℤ → ℤ → ℤ) (k t d : ℤ) :
    CyclicMexAt (onRepresentatives k f) (onRepresentatives k g) k t d ↔
      CyclicMexAt (onRepresentatives k f) (onRepresentatives k g) k (t % (k + 2)) d :=
  cyclicMexAt_modEq_iff f g k d (Int.mod_modEq t (k + 2)).symm

end Stationary

end CastleNim.Strip
