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
    (∃ u v x y, IsBlockMove k q₁ q₂ r₁ r₂ u v x y ∧
      (bounded → LexLE u x q₂ r₂ ∧ LexLE v y q₂ r₂) ∧ blockValue k u v x y = m) ↔
      0 ≤ m ∧ m < blockValue k q₁ q₂ r₁ r₂ := by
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
        rcases (show q₁ = 0 ∨ q₁ = 1 by omega) with rfl | rfl <;> omega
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
          rw [quotientOneRowImage_iff]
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

/-- Ordinary moves flip at least one parity bit. Exceptional targets
    are excluded by their lower bounds, before looking at their exact value.
    The primed pairs describe the successor ordered by quotient, so their indices need not
    match the original coordinate identities. -/
private theorem parity_successor_ne
    (k q₁ q₂ q₁' q₂' r₁' r₂' : ℤ) (hk : 0 < k)
    (hq₁ : 2 ≤ q₁) (hqle' : q₁' ≤ q₂') (hmin : q₁ - 1 ≤ q₁')
    (hr₁' : 0 ≤ r₁' ∧ r₁' < k) (hr₂' : 0 ≤ r₂' ∧ r₂' < k)
    (hstep :
      ¬ (q₁' ≡ q₁ [ZMOD 2]) ∨
      ¬ (q₂' ≡ q₂ [ZMOD 2]) ∨
      (q₂' = q₁' + 1 ∧ r₂' < r₁')) :
    blockValue k q₁' q₂' r₁' r₂' ≠ quotientParity q₁ q₂ := by
  by_cases hq₁one' : q₁' = 1
  · subst q₁'
    rw [blockValue_one_left k q₂' r₁' r₂' hqle']
    have hlow := Formula.quotientOneValue_ge_two k q₂' r₁' r₂' hk hr₁'.1 hr₂'.1
    unfold quotientParity
    omega
  by_cases hstrip : q₂' = q₁' + 1 ∧ r₂' < r₁'
  · rw [blockValue_adjacent_strip k q₁' q₂' r₁' r₂' (by omega) hstrip.1 hstrip.2]
    have hnon := Formula.stripOffset_nonneg k q₁' r₁' r₂' hk
    have hc := Formula.quotientParity_bounded q₁ q₂
    omega
  rw [blockValue_eq_quotientParity k q₁' q₂' r₁' r₂' (by omega) hqle' hstrip,
    ne_eq, quotientParity_eq_iff_modEq, not_and_or]
  simpa only [hstrip, or_false] using hstep

private theorem mexAtSourceHeight_of_parity (k q₁ q₂ r₁ r₂ : ℤ) (hk : 0 < k)
    (hq₁ : 2 ≤ q₁) (hqle : q₁ ≤ q₂) (horder : q₁ < q₂ ∨ r₁ ≤ r₂)
    (hd : ¬ (q₂ = q₁ + 1 ∧ r₂ < r₁))
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k) :
    Block.MexAtSourceHeight k q₁ q₂ r₁ r₂ := by
  have hsrc := blockValue_eq_quotientParity k q₁ q₂ r₁ r₂ hq₁ hqle hd
  rw [Block.mexAtSourceHeight_iff, Block.mexWithHeightBound_iff]
  constructor
  · intro q₁' q₂' r₁' r₂' hmove
    rw [hsrc]
    obtain ⟨_, _, hr₁', hr₂', hm⟩ := isBlockMove_iff.mp hmove
    simp only [isBlockShift_iff_cases] at hm
    by_cases hqle' : q₁' ≤ q₂'
    · exact parity_successor_ne k q₁ q₂ q₁' q₂' r₁' r₂' hk hq₁ hqle' (by omega) hr₁' hr₂'
        (by simp only [Int.ModEq]; omega)
    · rw [blockValue_comm k q₁' q₂' r₁' r₂']
      exact parity_successor_ne k q₁ q₂ q₂' q₁' r₂' r₁' hk hq₁
        (by omega) (by omega) hr₂' hr₁' (by simp only [Int.ModEq]; omega)
  · intro m hm0 hm
    rw [hsrc] at hm
    exact parity_witness k q₁ q₂ r₁ r₂ m hq₁ hqle horder hr₁ hr₂
      ⟨hm0, by unfold quotientParity at hm; omega⟩ (Or.inl hm)

theorem mexAtSourceHeight (k q₁ q₂ r₁ r₂ : ℤ) (hk : 0 < k)
    (hq₁ : 0 ≤ q₁) (hqle : q₁ ≤ q₂) (ho : q₁ < q₂ ∨ r₁ ≤ r₂)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (hc : ¬ (2 ≤ q₁ ∧ q₂ = q₁ + 1 ∧ r₂ < r₁)) :
    Block.MexAtSourceHeight k q₁ q₂ r₁ r₂ := by
  by_cases hlow : q₁ ≤ 1
  · rw [Block.mexAtSourceHeight_iff, Block.mexWithHeightBound_iff]
    have hhits (m : ℤ) (hle : m ≤ blockValue k q₁ q₂ r₁ r₂) :=
      lowQuotient_hits_iff_of_le k q₁ q₂ r₁ r₂ m hk ⟨hq₁, hlow⟩ hqle hr₁ hr₂ ho hle
    constructor
    · intro u v x y hmove he
      have h := (hhits _ le_rfl False).1 ⟨u, v, x, y, hmove, False.elim, he⟩
      omega
    · intro m hm0 hm
      simpa only [true_implies, and_assoc] using (hhits m (by omega) True).2 ⟨hm0, hm⟩
  · exact mexAtSourceHeight_of_parity k q₁ q₂ r₁ r₂ hk (by omega) hqle ho (by omega) hr₁ hr₂

end CastleNim.Block.NonStrip
