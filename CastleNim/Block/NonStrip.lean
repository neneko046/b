module

public import CastleNim.Block.Mex

/-!
# Non Strip

Mex certificates for positions outside the adjacent strip.
-/

public section

namespace CastleNim.Block.NonStrip

/-- At or below a low source label, the successor image is its nonnegative
    predecessors, with or without the source-height cap. -/
theorem lowQuotient_hits_iff_of_le
    (k q₁ q₂ r₁ r₂ m : ℤ) (hk : 0 < k)
    (hq₁ : 0 ≤ q₁ ∧ q₁ ≤ 1) (hqle : q₁ ≤ q₂)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (ho : q₁ < q₂ ∨ r₁ ≤ r₂) (hle : m ≤ blockValue k q₁ q₂ r₁ r₂)
    (bounded : Prop) :
    HitsValue k q₁ q₂ r₁ r₂ q₂ r₂ (blockValue k) bounded m ↔
      0 ≤ m ∧ m < blockValue k q₁ q₂ r₁ r₂ := by
  rw [hitsValue_iff_exists]
  generalize hsrc : blockValue k q₁ q₂ r₁ r₂ = s at hle ⊢
  simp only [blockValue, ite_eq_left hqle, orderedBlockValue, quotientOneValue,
    adjacentStripValue, quotientParity] at hsrc
  constructor
  · rintro ⟨u, v, x, y, hmove, _, he⟩
    obtain ⟨hu, hv, hx, hy, hmove⟩ := isBlockMove_iff.mp hmove
    have hn := Formula.stripOffset_nonneg k 2 x y hk
    simp only [isBlockShift_iff_cases] at hmove
    rcases hmove with ⟨hstep, hkeep, hshift⟩ | ⟨hstep, hkeep, hshift⟩
    · have h : q₁ = 1 := by omega
      subst q₁ u x
      rw [show (1 : ℤ) - 1 = 0 by omega, blockValue_zero_left k v r₁ y hv] at he
      omega
    · subst v y
      rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
      all_goals
        simp only [blockValue, orderedBlockValue, quotientOneValue, quotientParity,
          adjacentStripValue, Int.reduceEq, ite_true, ite_false] at he
        omega
  · rintro ⟨hm0, hm⟩
    clear hle
    by_cases hm01 : m ≤ 1 ∧ (q₂ ≠ 1 ∨ m = 0)
    · let δ := (q₂ - m) % 2
      let y := if q₁ = 1 ∧ δ = 1 then k - 1 else r₂
      refine ⟨0, q₂ - δ, r₁, y, ?_, ?_, ?value⟩
      case value =>
        rw [blockValue_zero_left k (q₂ - δ) r₁ y (by dsimp [δ]; omega)]
        dsimp [y, δ]
        omega
      all_goals (simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff, y, δ]; omega)
    by_cases hb : q₂ = 1
    · subst q₂
      let x := if m = 1 then r₂ else m - 2
      refine ⟨1, 0, x, r₂, ?_, ?_, ?value⟩
      case value =>
        rw [blockValue_comm k 1 0 x r₂, blockValue_zero_left k 1 r₂ x (by omega)]
        dsimp [x]
        omega
      all_goals (simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff, x]; omega)
    have hq : q₁ = 1 := by omega
    subst q₁
    simp only [Int.reduceEq, ite_true, ite_false] at hsrc
    have hm₂ : 2 ≤ m := by omega
    have hq₂ : 2 ≤ q₂ := by omega
    clear hm01 hb hqle hq₁ ho hm0
    by_cases hrev : q₂ = 2 ∧ ¬ (r₂ + 2 ≤ m ∧ m ≤ k + 1)
    · obtain ⟨rfl, hi⟩ := hrev
      have hlt : r₂ < r₁ := by omega
      obtain ⟨x, hx0, hxle, he⟩ :=
        (quotientOneValue_two_closed_image_iff k r₂ 0 m (by omega) hr₂).2 (by
          rw [mem_quotientOneRowValues_iff]
          simp only [quotientOneValue, Int.reduceEq, ite_false, ite_true]
          omega)
      refine ⟨2, 1, x, r₂, ?_, ?_, ?value⟩
      case value =>
        rwa [blockValue_comm k 2 1 x r₂, blockValue_one_left k 2 r₂ x (by omega)]
      all_goals (simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff]; omega)
    · let x := if q₂ ≤ 2 then m - 2 else 3 * (m - 2)
      refine ⟨1, q₂ - 1, x, r₂, ?_, ?_, ?value⟩
      case value =>
        rw [blockValue_one_left k (q₂ - 1) x r₂ (by omega)]
        simp only [quotientOneValue]
        dsimp [x]
        omega
      all_goals (simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff, x]; omega)

theorem mexAtSourceHeight (k q₁ q₂ r₁ r₂ : ℤ) (hk : 0 < k)
    (hq₁ : 0 ≤ q₁) (hqle : q₁ ≤ q₂) (ho : q₁ < q₂ ∨ r₁ ≤ r₂)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (hc : ¬ (2 ≤ q₁ ∧ q₂ = q₁ + 1 ∧ r₂ < r₁)) :
    Block.MexWithHeightBound k q₁ q₂ r₁ r₂ q₂ r₂ (blockValue k) False := by
  apply Block.MexWithHeightBound.of_image
  intro bounded _ m hle
  by_cases hlow : q₁ ≤ 1
  · exact lowQuotient_hits_iff_of_le k q₁ q₂ r₁ r₂ m hk ⟨hq₁, hlow⟩ hqle hr₁ hr₂ ho hle bounded
  · rw [blockValue_eq_quotientParity k q₁ q₂ r₁ r₂ (by omega) hqle (by omega)] at hle ⊢
    rw [parity_hits_iff_candidates k q₁ q₂ r₁ r₂ m (by omega) hqle ho hr₁ hr₂
      (by unfold quotientParity at hle; omega) (Or.inr hle) bounded]
    unfold quotientParity at hle ⊢
    omega

end CastleNim.Block.NonStrip
