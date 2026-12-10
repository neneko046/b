import CastleNim.Formula
import CastleNim.Block.Coordinates

namespace CastleNim.Block

def blockValue (k q₁ q₂ r₁ r₂ : Int) : Int :=
  if q₁ ≤ q₂ then orderedBlockValue k q₁ q₂ r₁ r₂ else orderedBlockValue k q₂ q₁ r₂ r₁

theorem blockValue_comm (k q₁ q₂ r₁ r₂ : Int) :
    blockValue k q₁ q₂ r₁ r₂ = blockValue k q₂ q₁ r₂ r₁ := by
  rcases Int.lt_trichotomy q₁ q₂ with h | rfl | h
  · simp [blockValue, show q₁ ≤ q₂ by omega, show ¬ q₂ ≤ q₁ by omega]
  · by_cases h : q₁ = 1 <;>
      simp [blockValue, orderedBlockValue, quotientOneValue, h, Int.max_comm,
        show q₁ ≠ q₁ + 1 by omega]
  · simp [blockValue, show q₂ ≤ q₁ by omega, show ¬ q₁ ≤ q₂ by omega]

theorem blockValue_quotientOne (k q₂ r₁ r₂ : Int) (hq₂ : 1 ≤ q₂) :
    blockValue k 1 q₂ r₁ r₂ = quotientOneValue k q₂ r₁ r₂ := by
  simp [blockValue, orderedBlockValue, hq₂]

/-- The descending quotient-one row has an interval and two exceptional labels. -/
theorem quotientOneValue_two_image (k r₁ r₂ m : Int) (hr₂ : 0 ≤ r₂) (hr₁ : r₂ ≤ r₁ ∧ r₁ < k) :
    (∃ r₂' : Int, r₂ ≤ r₂' ∧ r₂' < r₁ ∧ quotientOneValue k 2 r₁ r₂' = m) ↔
    (max 3 (r₂ + 1) ≤ m ∧ m ≤ r₁) ∨ (r₂ ≤ 1 ∧ 2 ≤ r₁ ∧ m = k + 2) ∨
      (r₂ = 0 ∧ 1 ≤ r₁ ∧ m = k + 3) := by
  simp only [quotientOneValue, Int.reduceEq, ite_false, ite_true]
  constructor
  · rintro ⟨r₂', hrlo, hrhi, he⟩
    repeat' first | omega | split at he
  · intro hm
    let r₂' := if m = k + 3 then 0 else if m = k + 2 then 1 else m - 1
    refine ⟨r₂', ?_, ?_, ?_⟩ <;> dsimp [r₂'] <;> (repeat' first | omega | split)

theorem blockValue_quotientZero (k q₂ r₁ r₂ : Int) (hq₂ : 0 ≤ q₂) :
    blockValue k 0 q₂ r₁ r₂ = if q₂ = 1 ∧ r₂ < r₁ then r₂ + 2 else q₂ % 2 := by
  simp [blockValue, orderedBlockValue, hq₂, adjacentStripValue, quotientParity]

theorem blockValue_eq_quotientParity (k q₁ q₂ r₁ r₂ : Int) (hq₁ : 2 ≤ q₁) (hqle : q₁ ≤ q₂)
    (hd : ¬ (q₂ = q₁ + 1 ∧ r₂ < r₁)) : blockValue k q₁ q₂ r₁ r₂ = quotientParity q₁ q₂ := by
  simp [blockValue, orderedBlockValue, hqle, show q₁ ≠ 1 by omega, hd]

theorem infiniteGrundyFormulaInt_eq_blockValue (k q₁ q₂ r₁ r₂ : Int) (hk : 0 < k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k) :
    infiniteGrundyFormulaInt k (q₁ * k + r₁) (q₂ * k + r₂) = blockValue k q₁ q₂ r₁ r₂ := by
  obtain ⟨hq₁, hrem₁⟩ := div_mul_add_mod k q₁ r₁ hk hr₁.1 hr₁.2
  obtain ⟨hq₂, hrem₂⟩ := div_mul_add_mod k q₂ r₂ hk hr₂.1 hr₂.2
  by_cases hab : q₁ * k + r₁ ≤ q₂ * k + r₂
  · have hq := Int.ediv_le_ediv hk hab
    rw [hq₁, hq₂] at hq
    simp only [infiniteGrundyFormulaInt, Int.min_eq_left hab, Int.max_eq_right hab,
      hq₁, hq₂, hrem₁, hrem₂, blockValue, ite_eq_left hq]
  · have hba : q₂ * k + r₂ ≤ q₁ * k + r₁ := by omega
    have hq := Int.ediv_le_ediv hk hba
    rw [hq₂, hq₁] at hq
    rw [blockValue_comm k q₁ q₂ r₁ r₂]
    simp only [infiniteGrundyFormulaInt, Int.min_eq_right hba, Int.max_eq_left hba,
      hq₁, hq₂, hrem₁, hrem₂, blockValue, ite_eq_left hq]

end CastleNim.Block
