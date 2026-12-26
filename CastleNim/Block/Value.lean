module

public import CastleNim.Formula
public import CastleNim.Block.Coordinates
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq

/-!
# Value

Evaluation of the formula in block coordinates and the quotient-one row image.
-/

public section

namespace CastleNim.Block

@[expose] def blockValue (k q₁ q₂ r₁ r₂ : ℤ) : ℤ :=
  if q₁ ≤ q₂ then orderedBlockValue k q₁ q₂ r₁ r₂ else orderedBlockValue k q₂ q₁ r₂ r₁

theorem blockValue_comm (k q₁ q₂ r₁ r₂ : ℤ) :
    blockValue k q₁ q₂ r₁ r₂ = blockValue k q₂ q₁ r₂ r₁ := by
  rcases Int.lt_trichotomy q₁ q₂ with h | rfl | h
  · simp [blockValue, show q₁ ≤ q₂ by omega, show ¬ q₂ ≤ q₁ by omega]
  · by_cases h : q₁ = 1 <;>
      simp [blockValue, orderedBlockValue, quotientOneValue, h, Int.max_comm,
        show q₁ ≠ q₁ + 1 by omega]
  · simp [blockValue, show q₂ ≤ q₁ by omega, show ¬ q₁ ≤ q₂ by omega]

theorem blockValue_one_left (k q₂ r₁ r₂ : ℤ) (hq₂ : 1 ≤ q₂) :
    blockValue k 1 q₂ r₁ r₂ = quotientOneValue k q₂ r₁ r₂ := by
  simp [blockValue, orderedBlockValue, hq₂]

/-- The descending quotient-one row has an interval and two conditional singleton labels. -/
def quotientOneRowValues (k r₁ r₂ : ℤ) : Finset ℤ :=
  Finset.Icc (max 3 (r₂ + 1)) r₁ ∪
    (({k + 2} : Finset ℤ).filter (fun _ => r₂ ≤ 1 ∧ 2 ≤ r₁) ∪
      ({k + 3} : Finset ℤ).filter (fun _ => r₂ = 0 ∧ 1 ≤ r₁))

def QuotientOneRowImage (k r₁ r₂ m : ℤ) : Prop :=
  m ∈ quotientOneRowValues k r₁ r₂

theorem quotientOneRowImage_iff_mem_quotientOneRowValues (k r₁ r₂ m : ℤ) :
    QuotientOneRowImage k r₁ r₂ m ↔ m ∈ quotientOneRowValues k r₁ r₂ :=
  Iff.rfl

theorem quotientOneRowImage_iff (k r₁ r₂ m : ℤ) :
    QuotientOneRowImage k r₁ r₂ m ↔
      (max 3 (r₂ + 1) ≤ m ∧ m ≤ r₁) ∨
      (r₂ ≤ 1 ∧ 2 ≤ r₁ ∧ m = k + 2) ∨
      (r₂ = 0 ∧ 1 ≤ r₁ ∧ m = k + 3) := by
  simp only [QuotientOneRowImage, quotientOneRowValues, Finset.mem_union,
    Finset.mem_Icc, Finset.mem_filter, Finset.mem_singleton, and_assoc, and_left_comm, and_comm]

theorem image_quotientOneValue_two
    (k r₁ r₂ : ℤ) (hr₂ : 0 ≤ r₂) (hr₁ : r₂ ≤ r₁ ∧ r₁ < k) :
    (Finset.Ico r₂ r₁).image (quotientOneValue k 2 r₁) =
      quotientOneRowValues k r₁ r₂ := by
  ext m
  change m ∈ (Finset.Ico r₂ r₁).image (quotientOneValue k 2 r₁) ↔
    QuotientOneRowImage k r₁ r₂ m
  simp only [Finset.mem_image, Finset.mem_Ico, and_assoc, quotientOneRowImage_iff,
    quotientOneValue, Int.reduceEq, ite_false, ite_true]
  constructor
  · rintro ⟨r₂', hrlo, hrhi, he⟩
    omega
  · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi, rfl⟩ | ⟨rfl, hhi, rfl⟩)
    · exact ⟨m - 1, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega⟩
    · exact ⟨0, by omega, by omega, by omega⟩

theorem quotientOneValue_two_image_iff
    (k r₁ r₂ m : ℤ) (hr₂ : 0 ≤ r₂) (hr₁ : r₂ ≤ r₁ ∧ r₁ < k) :
    (∃ r₂' : ℤ, r₂ ≤ r₂' ∧ r₂' < r₁ ∧ quotientOneValue k 2 r₁ r₂' = m) ↔
      QuotientOneRowImage k r₁ r₂ m := by
  rw [quotientOneRowImage_iff_mem_quotientOneRowValues]
  rw [← image_quotientOneValue_two k r₁ r₂ hr₂ hr₁]
  simp only [Finset.mem_image, Finset.mem_Ico, and_assoc]

/-- Closing the descending quotient-one row adds just its diagonal label. -/
theorem quotientOneValue_two_closed_image_iff
    (k r₁ r₂ m : ℤ) (hr₂ : 0 ≤ r₂) (hr₁ : r₂ ≤ r₁ ∧ r₁ < k) :
    (∃ r₂' : ℤ, r₂ ≤ r₂' ∧ r₂' ≤ r₁ ∧ quotientOneValue k 2 r₁ r₂' = m) ↔
      QuotientOneRowImage k r₁ r₂ m ∨ quotientOneValue k 2 r₁ r₁ = m := by
  rw [← quotientOneValue_two_image_iff k r₁ r₂ m hr₂ hr₁]
  simp only [show ∀ x : ℤ, x ≤ r₁ ↔ x < r₁ ∨ x = r₁ from fun _ => le_iff_lt_or_eq,
    or_and_right, and_or_left, exists_or]
  simp [hr₁.1]


theorem blockValue_zero_left (k q₂ r₁ r₂ : ℤ) (hq₂ : 0 ≤ q₂) :
    blockValue k 0 q₂ r₁ r₂ = if q₂ = 1 ∧ r₂ < r₁ then r₂ + 2 else q₂ % 2 := by
  simp [blockValue, orderedBlockValue, hq₂, adjacentStripValue, quotientParity]

theorem blockValue_eq_quotientParity
    (k q₁ q₂ r₁ r₂ : ℤ)
    (hq₁ : 2 ≤ q₁) (hqle : q₁ ≤ q₂)
    (hd : ¬ (q₂ = q₁ + 1 ∧ r₂ < r₁)) :
    blockValue k q₁ q₂ r₁ r₂ = quotientParity q₁ q₂ := by
  simp [blockValue, orderedBlockValue, hqle, show q₁ ≠ 1 by omega, hd]

/-- The two quotient parities are exactly the information encoded by the ordinary label. -/
theorem quotientParity_eq_iff_modEq (q₁ q₂ q₁' q₂' : ℤ) :
    quotientParity q₁ q₂ = quotientParity q₁' q₂' ↔
      q₁ ≡ q₁' [ZMOD 2] ∧ q₂ ≡ q₂' [ZMOD 2] := by
  simp only [quotientParity, Int.ModEq]
  omega

/-- The value on an adjacent strip above the bottom quotients. -/
theorem blockValue_adjacent_strip
    (k q₁ q₂ r₁ r₂ : ℤ)
    (hq₁ : 2 ≤ q₁) (hq₂ : q₂ = q₁ + 1) (hrlt : r₂ < r₁) :
    blockValue k q₁ q₂ r₁ r₂ = 4 + stripOffset k q₁ r₁ r₂ := by
  subst q₂
  simp [blockValue, orderedBlockValue, adjacentStripValue, show q₁ ≤ q₁ + 1 by omega,
    show q₁ ≠ 1 by omega, show q₁ ≠ 0 by omega, hrlt]

/-- Away from the bottom quotients, precisely the adjacent strips have labels at least four. -/
theorem blockValue_ge_four_iff_adjacent
    (k q₁ q₂ r₁ r₂ : ℤ)
    (hk : 0 < k) (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) :
    4 ≤ blockValue k q₁ q₂ r₁ r₂ ↔
      (q₂ = q₁ + 1 ∧ r₂ < r₁) ∨
      (q₁ = q₂ + 1 ∧ r₁ < r₂) := by
  have h₁ := Formula.stripOffset_nonneg k q₁ r₁ r₂ hk
  have h₂ := Formula.stripOffset_nonneg k q₂ r₂ r₁ hk
  simp (disch := omega) only [blockValue, orderedBlockValue, adjacentStripValue, ite_eq_right]
  unfold quotientParity
  omega

/-- The formula in quotient-remainder coordinates, without assuming an orientation. -/
theorem infiniteGrundyFormulaInt_eq_blockValue_ediv (k a b : ℤ) (hk : 0 < k) :
    infiniteGrundyFormulaInt k a b = blockValue k (a / k) (b / k) (a % k) (b % k) := by
  rcases le_total a b with hab | hba
  · simp only [infiniteGrundyFormulaInt, Int.min_eq_left hab, Int.max_eq_right hab,
      blockValue, ite_eq_left (Int.ediv_le_ediv hk hab)]
  · rw [infiniteGrundyFormulaInt_comm k a b, blockValue_comm k (a / k) (b / k) (a % k) (b % k)]
    simp only [infiniteGrundyFormulaInt, Int.min_eq_left hba, Int.max_eq_right hba,
      blockValue, ite_eq_left (Int.ediv_le_ediv hk hba)]

theorem infiniteGrundyFormulaInt_eq_blockValue (k q₁ q₂ r₁ r₂ : ℤ) (hk : 0 < k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k) :
    infiniteGrundyFormulaInt k (q₁ * k + r₁) (q₂ * k + r₂) = blockValue k q₁ q₂ r₁ r₂ := by
  obtain ⟨hq₁, hrem₁⟩ := div_mul_add_mod k q₁ r₁ hk hr₁.1 hr₁.2
  obtain ⟨hq₂, hrem₂⟩ := div_mul_add_mod k q₂ r₂ hk hr₂.1 hr₂.2
  rw [infiniteGrundyFormulaInt_eq_blockValue_ediv _ _ _ hk, hq₁, hq₂, hrem₁, hrem₂]

/-- Every block label with valid remainder coordinates is nonnegative. -/
theorem blockValue_nonneg (k q₁ q₂ r₁ r₂ : ℤ) (hk : 0 < k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k) :
    0 ≤ blockValue k q₁ q₂ r₁ r₂ := by
  rw [← infiniteGrundyFormulaInt_eq_blockValue k q₁ q₂ r₁ r₂ hk hr₁ hr₂]
  exact Formula.infiniteGrundyFormulaInt_nonneg k _ _ hk

end CastleNim.Block
