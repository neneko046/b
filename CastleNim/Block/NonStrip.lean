module

public import CastleNim.Block.Mex

/-!
# Non Strip

Mex certificates for positions outside the adjacent strip.
-/

public section

namespace CastleNim.Block.NonStrip

/-- Low source quotients exclude equal labels by arithmetic and strip-offset nonnegativity. -/
private theorem low_no_hit
    (k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' : ℤ) (hk : 0 < k)
    (hq₁ : 0 ≤ q₁ ∧ q₁ ≤ 1) (hq₂ : q₁ ≤ q₂)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (hm : IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂') :
    blockValue k q₁' q₂' r₁' r₂' ≠ blockValue k q₁ q₂ r₁ r₂ := by
  obtain ⟨hq₁', hr₁'⟩ := hm.fst_bounds
  obtain ⟨hq₂', hr₂'⟩ := hm.snd_bounds
  have hn := Formula.stripOffset_nonneg k 2 r₁' r₂' hk
  have hdir := hm.directions
  simp only [isBlockShift_iff_cases] at hdir
  rcases hdir with ⟨hqstep, hrkeep, hshift⟩ | ⟨hqstep, hrkeep, hshift⟩
  · have h : q₁ = 1 := by omega
    subst q₁ q₁' r₁'
    rw [show (1 : ℤ) - 1 = 0 by omega, blockValue_zero_left k q₂' r₁ r₂' hq₂',
      blockValue_one_left k q₂ r₁ r₂ hq₂]
    unfold quotientOneValue
    omega
  · subst q₂' r₂'
    rcases (show q₁ = 0 ∨ q₁ = 1 by omega) with rfl | rfl <;>
      rcases (show q₁' = 0 ∨ q₁' = 1 ∨ q₁' = 2 by omega) with rfl | rfl | rfl <;> try omega
    all_goals
      simp only [blockValue, ite_eq_left hq₂, orderedBlockValue, quotientOneValue,
        quotientParity, adjacentStripValue, Int.reduceEq, ite_true, ite_false]
      omega

/-- The preceding quotient-one row and its reverse share an inverse witness:
    the reverse is needed only outside the ordinary row's image at quotient two. -/
private theorem quotientOne_prev_witness (k q₂ r₁ r₂ m : ℤ)
    (hq₂ : 2 ≤ q₂) (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (hm : 2 ≤ m ∧ m < quotientOneValue k q₂ r₁ r₂) :
    ∃ q₁' r₁', (q₁' = 1 ∨ (q₂ = 2 ∧ q₁' = 2 ∧ r₁' ≤ r₂ ∧ r₁' < r₁)) ∧
      0 ≤ r₁' ∧ r₁' < k ∧ blockValue k q₁' (q₂ - 1) r₁' r₂ = m := by
  by_cases hrev : q₂ = 2 ∧ ¬ (r₂ + 2 ≤ m ∧ m ≤ k + 1)
  · obtain ⟨rfl, hi⟩ := hrev
    let r₁' := if m = 2 then r₂ else if m = k + 2 then 0 else m - 1
    refine ⟨2, r₁', ?_⟩
    rw [show (2 : ℤ) - 1 = 1 by omega, blockValue_comm k 2 1 r₁' r₂,
      blockValue_one_left k 2 r₂ r₁' (by omega)]
    dsimp [r₁']
    simp only [quotientOneValue, Int.reduceEq, ite_false, ite_true, false_or, true_and] at hm ⊢
    omega
  · let r₁' := if q₂ ≤ 2 then m - 2 else 3 * (m - 2)
    refine ⟨1, r₁', Or.inl rfl, ?_⟩
    rw [blockValue_one_left k (q₂ - 1) r₁' r₂ (by omega)]
    dsimp [r₁']
    rcases (show q₂ = 2 ∨ q₂ = 3 ∨ q₂ = 4 ∨ 5 ≤ q₂ by omega) with rfl | rfl | rfl | hq
    all_goals
      simp (disch := omega) only [quotientOneValue, ite_eq_left, ite_eq_right,
        Int.max_eq_left] at hm ⊢
      omega

/-- Low quotients use a parity witness for the lowest labels and a single
    decremented second quotient for all remaining labels. -/
private theorem low_quotient_witness
    (k q₁ q₂ r₁ r₂ m : ℤ) (hq₁ : 0 ≤ q₁ ∧ q₁ ≤ 1)
    (hqle : q₁ ≤ q₂)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (ho : q₁ < q₂ ∨ r₁ ≤ r₂) (hm0 : 0 ≤ m) (hm : m < blockValue k q₁ q₂ r₁ r₂) :
    ∃ q₁' q₂' r₁' r₂', IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ∧
      LexLE q₁' r₁' q₂ r₂ ∧ LexLE q₂' r₂' q₂ r₂ ∧
      blockValue k q₁' q₂' r₁' r₂' = m := by
  have hzero : q₁ = 0 → q₂ ≠ 1 → m = 0 ∧ 3 ≤ q₂ ∧ q₂ % 2 = 1 := by
    intro h hq₂
    subst q₁
    rw [blockValue_zero_left k q₂ r₁ r₂ hqle, ite_eq_right (by omega)] at hm
    omega
  have hq₂ : 1 ≤ q₂ := by omega
  by_cases hm01 : m ≤ 1 ∧ (q₂ ≠ 1 ∨ m = 0)
  · let δ := (q₂ - m) % 2
    let r₂' := if q₁ = 1 ∧ δ = 1 then k - 1 else r₂
    have hr₂' : 0 ≤ r₂' ∧ r₂' < k ∧ (δ = 0 → r₂' ≤ r₂) ∧ (δ = 1 → r₂ ≤ r₂') ∧
        (q₁ = 0 → δ = 1 ∧ r₂' = r₂) ∧ (q₂ - δ = 1 → r₁ ≤ r₂') := by
      dsimp [r₂', δ]
      omega
    refine ⟨0, q₂ - δ, r₁, r₂', ?_, ?_, ?_, ?_⟩
    · by_cases hq : q₁ = 0
      · apply IsBlockMove.of_snd (IsBlockShift.of_eq (by omega)) <;> dsimp [δ] at * <;> omega
      · apply IsBlockMove.of_fst
        · rw [isBlockShift_iff_cases]; dsimp [δ] at *; omega
        all_goals dsimp [δ] at *; omega
    · apply (lexLE_iff _ _ _ _).2; dsimp [δ] at *; omega
    · apply (lexLE_iff _ _ _ _).2; dsimp [δ] at *; omega
    · rw [blockValue_zero_left k (q₂ - δ) r₁ r₂' (by dsimp [δ]; omega), ite_eq_right (by omega)]
      dsimp [δ]
      omega
  -- The bottom row is the only remaining quotient-zero target.
  by_cases hb : q₂ = 1
  · subst q₂
    have hv : m < r₂ + 2 ∧ (q₁ = 0 → r₂ < r₁) := by
      rcases (show q₁ = 0 ∨ q₁ = 1 by omega) with rfl | rfl
      · rw [blockValue_zero_left k 1 r₁ r₂ (by omega)] at hm
        split at hm <;> omega
      · rw [blockValue_one_left k 1 r₁ r₂ (by omega)] at hm
        simp [quotientOneValue, Int.max_eq_right (show r₁ ≤ r₂ by omega)] at hm
        omega
    let r₁' := if m = 1 then r₂ else m - 2
    have hr : 0 ≤ r₁' ∧ r₁' ≤ r₂ ∧ (q₁ = 0 → r₁' < r₁) := by
      dsimp [r₁']
      split <;> omega
    refine ⟨1, 0, r₁', r₂,
      by
        apply IsBlockMove.of_snd
        · rw [isBlockShift_iff_cases]; omega
        all_goals omega,
      by apply (lexLE_iff _ _ _ _).2; omega, by apply (lexLE_iff _ _ _ _).2; omega, ?_⟩
    rw [blockValue_comm k 1 0 r₁' r₂, blockValue_zero_left k 1 r₂ r₁' (by omega)]
    dsimp [r₁']
    repeat' first | omega | split
  have hq₁one : q₁ = 1 := by omega
  subst q₁
  rw [blockValue_one_left k q₂ r₁ r₂ (by omega)] at hm
  obtain ⟨q₁', r₁', hrow, hrlo, hrhi, he⟩ :=
    quotientOne_prev_witness k q₂ r₁ r₂ m (by omega) hr₁ hr₂ ⟨by omega, hm⟩
  exact ⟨q₁', q₂ - 1, r₁', r₂,
    by
      apply IsBlockMove.of_snd
      · rw [isBlockShift_iff_cases]; omega
      all_goals omega,
    by apply (lexLE_iff _ _ _ _).2; omega, by apply (lexLE_iff _ _ _ _).2; omega, he⟩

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
  rw [blockValue, ite_eq_left hqle']
  unfold orderedBlockValue
  by_cases hq₁one' : q₁' = 1
  · rw [ite_eq_left hq₁one']
    have hlow := Formula.quotientOneValue_ge_two k q₂' r₁' r₂' hk hr₁'.1 hr₂'.1
    unfold quotientParity
    omega
  · rw [ite_eq_right hq₁one']
    split
    · have hnon := Formula.stripOffset_nonneg k q₁' r₁' r₂' hk
      simp [adjacentStripValue, show q₁' ≠ 0 by omega]
      have hc := Formula.quotientParity_bounded q₁ q₂
      omega
    · intro he
      have hparity := (quotientParity_eq_iff_modEq q₁' q₂' q₁ q₂).mp he
      rcases hstep with h | h | h
      · exact h hparity.1
      · exact h hparity.2
      · omega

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
    obtain ⟨hq₁', hr₁'⟩ := hmove.fst_bounds
    obtain ⟨hq₂', hr₂'⟩ := hmove.snd_bounds
    have hm := hmove.directions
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
    refine ⟨fun q₁' q₂' r₁' r₂' hm =>
      low_no_hit k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' hk ⟨hq₁, hlow⟩ hqle hr₁ hr₂ hm, ?_⟩
    exact fun m hm0 hm => low_quotient_witness k q₁ q₂ r₁ r₂ m ⟨hq₁, hlow⟩ hqle hr₁ hr₂ ho hm0 hm
  · exact mexAtSourceHeight_of_parity k q₁ q₂ r₁ r₂ hk (by omega) hqle ho (by omega) hr₁ hr₂

end CastleNim.Block.NonStrip
