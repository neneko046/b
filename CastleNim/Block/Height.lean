module

public import CastleNim.Block.NonStrip
import CastleNim.Strip.Initial

/-!
# Source-height images

Which successor labels are lost when moves are capped at the source height?
-/

public section

namespace CastleNim.Block.Height

/-- At the bottom two quotients, a move exceeding the source height can only
    hit a label strictly below the source label. -/
theorem lowQuotient_move_label_lt_of_not_le
    (k q₁ q₂ r₁ r₂ u v x y : ℤ) (hk : 0 < k)
    (hq₁ : 0 ≤ q₁ ∧ q₁ ≤ 1) (hqle : q₁ ≤ q₂)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (ho : q₁ < q₂ ∨ r₁ ≤ r₂) (hm : IsBlockMove k q₁ q₂ r₁ r₂ u v x y)
    (hc : ¬ (LexLE u x q₂ r₂ ∧ LexLE v y q₂ r₂)) :
    blockValue k u v x y < blockValue k q₁ q₂ r₁ r₂ := by
  obtain ⟨hu, hv, hx, hy, hm⟩ := isBlockMove_iff.mp hm
  simp only [isBlockShift_iff_cases] at hm
  simp only [lexLE_iff] at hc
  rcases hm with ⟨hstep, hkeep, hshift⟩ | ⟨hstep, hkeep, hshift⟩
  · have h : q₁ = 1 := by omega
    subst q₁ u x
    rw [show (1 : ℤ) - 1 = 0 by omega, blockValue_zero_left k v r₁ y hv,
      blockValue_one_left k q₂ r₁ r₂ (by omega)]
    have hlo := Formula.quotientOneValue_ge_two k q₂ r₁ r₂ hk hr₁.1 hr₂.1
    omega
  · subst v y
    rcases (show (q₂ = 1 ∧ (u = 1 ∨ u = 2)) ∨ (q₂ = 2 ∧ u = 2) by omega) with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      simp only [blockValue, ite_eq_left hqle, orderedBlockValue, quotientOneValue, quotientParity,
        adjacentStripValue, Int.reduceEq, ite_true, ite_false]; omega

/-- The source-height cap preserves the complete successor image at the bottom
    two quotients, including labels above the mex. -/
private theorem lowQuotient_hits_iff_cap
    (k q₁ q₂ r₁ r₂ m : ℤ) (hk : 0 < k)
    (hq₁ : 0 ≤ q₁ ∧ q₁ ≤ 1) (hqle : q₁ ≤ q₂)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (ho : q₁ < q₂ ∨ r₁ ≤ r₂) (bounded : Prop) :
    HitsValue k q₁ q₂ r₁ r₂ q₂ r₂ (blockValue k) bounded m ↔
      HitsValue k q₁ q₂ r₁ r₂ q₂ r₂ (blockValue k) True m := by
  simp only [hitsValue_iff_exists]
  constructor
  · rintro ⟨u, v, x, y, hm, _, rfl⟩
    by_cases hc : LexLE u x q₂ r₂ ∧ LexLE v y q₂ r₂
    · exact ⟨u, v, x, y, hm, fun _ => hc, rfl⟩
    · have hlt := lowQuotient_move_label_lt_of_not_le k q₁ q₂ r₁ r₂ u v x y
        hk hq₁ hqle hr₁ hr₂ ho hm hc
      obtain ⟨_, _, hx, hy, _⟩ := isBlockMove_iff.mp hm
      exact hitsValue_iff_exists.mp ((NonStrip.lowQuotient_hits_iff_of_le k q₁ q₂ r₁ r₂ _
        hk hq₁ hqle hr₁ hr₂ ho hlt.le True).2 ⟨blockValue_nonneg k u v x y hk hx hy, hlt⟩)
  · rintro ⟨u, v, x, y, hm, hc, hv⟩
    exact ⟨u, v, x, y, hm, fun _ => hc trivial, hv⟩

/-- Above the first strip, an over-height move has an ordinary parity label.
    Reflect its moving quotient at the height quotient and choose a capped remainder. -/
private theorem highQuotient_hits_iff_cap
    (k q₁ q₂ r₁ r₂ m : ℤ) (hq₁ : 3 ≤ q₁) (hqle : q₁ ≤ q₂)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (ho : q₁ < q₂ ∨ r₁ ≤ r₂) (bounded : Prop) :
    HitsValue k q₁ q₂ r₁ r₂ q₂ r₂ (blockValue k) bounded m ↔
      HitsValue k q₁ q₂ r₁ r₂ q₂ r₂ (blockValue k) True m := by
  simp only [hitsValue_iff_exists]
  constructor
  · rintro ⟨u, v, x, y, hm, _, rfl⟩
    by_cases hc : LexLE u x q₂ r₂ ∧ LexLE v y q₂ r₂
    · exact ⟨u, v, x, y, hm, fun _ => hc, rfl⟩
    simp only [isBlockMove_iff, isBlockShift_iff_cases] at hm
    simp only [lexLE_iff] at hc
    obtain ⟨_, _, _, _, hm⟩ := hm
    rcases hm with ⟨hstep, hkeep, hshift⟩ | ⟨hstep, hkeep, hshift⟩
    · subst u x
      rw [blockValue_eq_quotientParity k (q₁ - 1) v r₁ y (by omega) (by omega) (by omega)]
      by_cases hs : q₂ = q₁ + 1 ∧ r₂ < r₁
      · have hb := Formula.quotientParity_bounded (q₁ - 1) v
        exact hitsValue_iff_exists.mp (parity_witness k q₁ q₂ r₁ r₂ _ (by omega) hqle ho
          hr₁ hr₂ ⟨hb.1, by omega⟩ (Or.inr ⟨hq₁, hs⟩) True)
      · let v' := q₂ - (v - q₂)
        refine ⟨q₁ - 1, v', r₁, r₂, ?_, ?_, ?_⟩
        case' refine_3 =>
          rw [blockValue_eq_quotientParity k (q₁ - 1) v' r₁ r₂ (by omega)
            (by dsimp [v']; omega) (by dsimp [v']; omega)]
          unfold quotientParity
          dsimp [v']
          omega
        all_goals simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff, v']; omega
    · subst v y
      rw [blockValue_comm k u (q₂ - 1) x r₂,
        blockValue_eq_quotientParity k (q₂ - 1) u r₂ x (by omega) (by omega) (by omega)]
      let u' := q₂ - (u - q₂)
      let x' := if u = q₂ then r₂ else r₁
      refine ⟨u', q₂ - 1, x', r₂, ?_, ?_, ?_⟩
      case' refine_3 =>
        rw [blockValue_comm k u' (q₂ - 1) x' r₂,
          blockValue_eq_quotientParity k (q₂ - 1) u' r₂ x' (by omega)
            (by dsimp [u']; omega) (by dsimp [u', x']; omega)]
        unfold quotientParity
        dsimp [u']
        omega
      all_goals simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff, u', x']; omega
  · rintro ⟨u, v, x, y, hm, hc, hv⟩
    exact ⟨u, v, x, y, hm, fun _ => hc trivial, hv⟩

/-- The two exceptional rows of source-height label loss. -/
private def quotientTwoLoss (k q a t m : ℤ) : Prop :=
  (q = 2 ∧ 3 ≤ m ∧ m ≤ 4 ∧ t = m - 1) ∨
  (q = 3 ∧ (m = 3 ∧ 2 ≤ k ∨ m = 4 ∧ 4 ≤ k) ∧ t < m - 2 ∧ a < m)

/-- All labels of over-height moves from quotient two, classified by the
    source's larger quotient. -/
private theorem quotientTwo_overHeight_cases
    (k q a t u v x y m : ℤ) (hq : 2 ≤ q) (ha : 0 ≤ a ∧ a < k)
    (ht : 0 ≤ t ∧ t < k) (ho : 2 < q ∨ a ≤ t)
    (hm : IsBlockMove k 2 q a t u v x y)
    (hc : ¬ (LexLE u x q t ∧ LexLE v y q t))
    (hv : blockValue k u v x y = m) :
    (q = 2 ∧ (m = 2 ∨ m = 3 ∧ 2 ≤ t ∨ m = 4 ∧ 3 ≤ t)) ∨
    (q = 3 ∧ (m = 1 ∧ t < a ∨ m = 2 ∨ m = 3 ∧ 2 ≤ k ∨ m = 4 ∧ 4 ≤ k)) ∨
    (4 ≤ q ∧ 2 ≤ m ∧ m ≤ 3) := by
  simp only [isBlockMove_iff, isBlockShift_iff_cases] at hm
  simp only [lexLE_iff] at hc
  obtain ⟨hu, hv', hx, hy, hm⟩ := hm
  rcases hm with ⟨hstep, hkeep, hshift⟩ | ⟨hstep, hkeep, hshift⟩
  · subst u x
    rw [show (2 : ℤ) - 1 = 1 by omega, blockValue_one_left k v a y (by omega)] at hv
    unfold quotientOneValue at hv
    omega
  · subst v y
    rcases (show (q = 2 ∧ (u = 2 ∨ u = 3)) ∨ (q = 3 ∧ u = 3) by omega) with
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · rw [show (2 : ℤ) - 1 = 1 by omega, blockValue_comm,
        blockValue_one_left k 2 t x (by omega)] at hv
      unfold quotientOneValue at hv
      omega
    · rw [show (2 : ℤ) - 1 = 1 by omega, blockValue_comm,
        blockValue_one_left k 3 t x (by omega)] at hv
      unfold quotientOneValue at hv
      omega
    · rw [show (3 : ℤ) - 1 = 2 by omega, blockValue_comm, blockValue_eq_quotientParity k 2 3 t x
        (by omega) (by omega) (by omega)] at hv
      unfold quotientParity at hv
      omega

/-- Every candidate from an over-height move has a capped witness except on
    the explicit exceptional labels. -/
private theorem quotientTwo_cases_hit_or_loss
    (k q a t m : ℤ) (hq : 2 ≤ q) (ha : 0 ≤ a ∧ a < k)
    (ht : 0 ≤ t ∧ t < k) (ho : 2 < q ∨ a ≤ t)
    (h : (q = 2 ∧ (m = 2 ∨ m = 3 ∧ 2 ≤ t ∨ m = 4 ∧ 3 ≤ t)) ∨
      (q = 3 ∧ (m = 1 ∧ t < a ∨ m = 2 ∨ m = 3 ∧ 2 ≤ k ∨ m = 4 ∧ 4 ≤ k)) ∨
      (4 ≤ q ∧ 2 ≤ m ∧ m ≤ 3)) :
    HitsValue k 2 q a t q t (blockValue k) True m ∨ quotientTwoLoss k q a t m := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hq4, hm⟩
  · by_cases hl : quotientTwoLoss k 2 a t m
    · exact Or.inr hl
    · left
      unfold quotientTwoLoss at hl
      rw [hitsValue_iff_exists]
      let u := if m = 2 ∧ t = 0 then 1 else 2
      let x := if m = 2 then t else m - 1
      refine ⟨u, 1, x, t, ?_, ?_, ?_⟩
      case' refine_3 =>
        rw [blockValue_comm, blockValue_one_left k u t x (by dsimp [u]; split <;> omega)]
        by_cases hm2 : m = 2 <;> by_cases ht0 : t = 0 <;>
          simp [u, x, hm2, ht0, quotientOneValue] <;> omega
      all_goals (simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff, u, x]; omega)
  · by_cases hl : quotientTwoLoss k 3 a t m
    · exact Or.inr hl
    · left
      unfold quotientTwoLoss at hl
      rw [hitsValue_iff_exists]
      by_cases hm : m = 1
      · subst m
        refine ⟨3, 2, t, t, ?_, ?_, ?_⟩
        case' refine_3 => simp [blockValue, orderedBlockValue, quotientParity]
        all_goals (simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff] <;> omega)
      · let v := if m - 2 ≤ t then 3 else 2
        let y := if v = 3 then m - 2 else m - 1
        refine ⟨1, v, a, y, ?_, ?_, ?_⟩
        case' refine_3 =>
          rw [blockValue_one_left k v a y (by dsimp [v]; split <;> omega)]
          by_cases hmt : m - 2 ≤ t <;> simp [v, y, hmt, quotientOneValue] <;> omega
        all_goals (simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff, v, y]; omega)
  · left
    rw [hitsValue_iff_exists]
    let v := if m = 2 + (q + (if t = 0 then 1 else 0)) % 2 then q else q - 1
    let y := if v = 3 ∧ t = 2 ∧ 4 ≤ k then 3 else t
    refine ⟨1, v, a, y, ?_, ?_, ?_⟩
    case' refine_3 =>
      rw [blockValue_one_left k v a y (by dsimp [v]; split <;> omega)]
      unfold quotientOneValue
      dsimp [v, y]
      omega
    all_goals (simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff, v, y]; omega)

/-- The exceptional labels really are reached by a move on the uncapped
    quotient-three row, and cannot be reached at the source height. -/
private theorem quotientTwo_loss_iff
    (k q a t m : ℤ) (hq : 2 ≤ q) (ha : 0 ≤ a ∧ a < k)
    (ht : 0 ≤ t ∧ t < k) (ho : 2 < q ∨ a ≤ t) :
    HitsValue k 2 q a t q t (blockValue k) False m ∧
      ¬ HitsValue k 2 q a t q t (blockValue k) True m ↔ quotientTwoLoss k q a t m := by
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨u, v, x, y, hm, _, hv⟩ := hitsValue_iff_exists.mp h
    have hc : ¬ (LexLE u x q t ∧ LexLE v y q t) :=
      fun hc => hn (hitsValue_iff_exists.mpr ⟨u, v, x, y, hm, fun _ => hc, hv⟩)
    exact (quotientTwo_cases_hit_or_loss k q a t m hq ha ht ho
      (quotientTwo_overHeight_cases k q a t u v x y m hq ha ht ho hm hc hv)).resolve_left hn
  · intro hl
    refine ⟨?_, ?_⟩
    · -- Both exceptional rows lose a label from the quotient-three ray.
      rw [hitsValue_iff_exists]
      refine ⟨1, 3, a, m - 2, ?_, by simp, ?_⟩
      · unfold quotientTwoLoss at hl
        rcases hl with ⟨rfl, hmlo, hmhi, ht'⟩ | ⟨rfl, hm', ht', ha'⟩ <;>
          simp [isBlockMove_iff, isBlockShift_iff_cases] <;> omega
      · rw [blockValue_one_left k 3 a (m - 2) (by omega)]
        unfold quotientTwoLoss at hl
        unfold quotientOneValue
        omega
    · intro hh
      obtain ⟨u, v, x, y, hm, hc, hv⟩ := hitsValue_iff_exists.mp hh
      have hc := hc trivial
      simp only [isBlockMove_iff, isBlockShift_iff_cases] at hm
      simp only [lexLE_iff] at hc
      unfold quotientTwoLoss at hl
      rcases hl with ⟨rfl, hmlo, hmhi, ht'⟩ | ⟨rfl, hm', ht', ha'⟩
      · rcases (show u = 1 ∨ v = 1 by omega) with rfl | rfl
        · rw [blockValue_one_left k v x y (by omega)] at hv
          unfold quotientOneValue at hv
          omega
        · rw [blockValue_comm, blockValue_one_left k u y x (by omega)] at hv
          unfold quotientOneValue at hv
          omega
      · rcases (show u = 1 ∨ (u = 2 ∧ v = 2) ∨ (u = 3 ∧ v = 2) by omega) with
          rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [blockValue_one_left k v x y (by omega)] at hv
          unfold quotientOneValue at hv
          omega
        · change (0 : ℤ) = m at hv; omega
        · rw [blockValue_comm, Strip.Initial.blockValue_two_three k y x
            (by omega) (by omega) (by omega)] at hv
          unfold Strip.Initial.value at hv
          omega

/-- Exactly four types of exceptional source/label pairs lose a successor label
    when infinite-board moves are capped at the source height. -/
theorem sourceHeight_loss_iff
    (k q₁ q₂ a t m : ℤ) (hk : 0 < k)
    (hq₁ : 0 ≤ q₁) (hqle : q₁ ≤ q₂)
    (ha : 0 ≤ a ∧ a < k) (ht : 0 ≤ t ∧ t < k) (ho : q₁ < q₂ ∨ a ≤ t) :
    HitsValue k q₁ q₂ a t q₂ t (blockValue k) False m ∧
      ¬ HitsValue k q₁ q₂ a t q₂ t (blockValue k) True m ↔
      q₁ = 2 ∧ ((q₂ = 2 ∧ 3 ≤ m ∧ m ≤ 4 ∧ t = m - 1) ∨
        (q₂ = 3 ∧ (m = 3 ∧ 2 ≤ k ∨ m = 4 ∧ 4 ≤ k) ∧ t < m - 2 ∧ a < m)) := by
  by_cases hq : q₁ = 2
  · subst q₁
    simp only [true_and]
    exact quotientTwo_loss_iff k q₂ a t m hqle ha ht ho
  · have he : HitsValue k q₁ q₂ a t q₂ t (blockValue k) False m ↔
        HitsValue k q₁ q₂ a t q₂ t (blockValue k) True m := by
      by_cases hlo : q₁ ≤ 1
      · exact lowQuotient_hits_iff_cap k q₁ q₂ a t m hk ⟨hq₁, hlo⟩ hqle ha ht ho False
      · exact highQuotient_hits_iff_cap k q₁ q₂ a t m (by omega) hqle ha ht ho False
    simp only [he, and_not_self, hq, false_and]

/-- The same complete image discrepancy in ordinary board coordinates. The
    labels of capped moves are still evaluated by the infinite formula. -/
theorem intPosition_sourceHeight_loss_iff
    (k a b m : ℤ) (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∃ x y, IntPosition.IsMove k a b x y ∧ infiniteGrundyFormulaInt k x y = m) ∧
      ¬ (∃ x y, IntPosition.IsMove k a b x y ∧ max x y ≤ b ∧
        infiniteGrundyFormulaInt k x y = m) ↔
      a / k = 2 ∧ ((b / k = 2 ∧ 3 ≤ m ∧ m ≤ 4 ∧ b % k = m - 1) ∨
        (b / k = 3 ∧ (m = 3 ∧ 2 ≤ k ∨ m = 4 ∧ 4 ≤ k) ∧
          b % k < m - 2 ∧ a % k < m)) := by
  have hr₁ := remainder_bounds k a hk
  have hr₂ := remainder_bounds k b hk
  have hq₁ := (blockCoord_nonneg_iff k (a / k) (a % k) hk hr₁).mp
    (by simpa only [Int.ediv_mul_add_emod] using ha)
  have hlex := (blockCoord_le_iff_lexLE k (a / k) (b / k) (a % k) (b % k) hk hr₁ hr₂).mp
    (by simpa only [Int.ediv_mul_add_emod] using hab)
  rw [lexLE_iff] at hlex
  have hh := hitsValue_iff k (a / k) (b / k) (a % k) (b % k) (b / k) (b % k)
    hk hr₁ hr₂ hr₂ (infiniteGrundyFormulaInt k) (blockValue k)
    (fun u v x y hx hy => infiniteGrundyFormulaInt_eq_blockValue k u v x y hk hx hy)
  simp only [Int.ediv_mul_add_emod] at hh
  simpa only [← hh False m, ← hh True m, false_implies, true_and, true_implies] using
    sourceHeight_loss_iff k (a / k) (b / k) (a % k) (b % k) m hk hq₁
      (by omega) hr₁ hr₂ (by omega)

end CastleNim.Block.Height
