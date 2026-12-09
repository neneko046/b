import CastleNim.Block.Mex

namespace CastleNim.Block.NonStrip

/-- For low source quotients, the target has at most two as its smaller quotient.
    Abstract the strip offset before comparing the labels. -/
private theorem low_no_hit (k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' : Int) (hk : 0 < k)
    (hq₁ : 0 ≤ q₁ ∧ q₁ ≤ 1) (hq₂ : q₁ ≤ q₂)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (hm : IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂') :
    blockValue k q₁' q₂' r₁' r₂' ≠ blockValue k q₁ q₂ r₁ r₂ := by
  obtain ⟨hq₁', hq₂', hr₁', hr₂', hm⟩ := hm
  unfold CastleNim.Block.IsBlockShift at hm
  rcases hm with ⟨hq₁step, hr₁keep, hshift⟩ | ⟨hq₂step, hr₂keep, hshift⟩
  · have hq₁one : q₁ = 1 := by omega
    subst q₁
    subst q₁'
    subst r₁'
    change blockValue k 0 q₂' r₁ r₂' ≠ blockValue k 1 q₂ r₁ r₂
    rw [blockValue_quotientZero k q₂' r₁ r₂' hq₂', blockValue_quotientOne k q₂ r₁ r₂ hq₂]
    unfold quotientOneValue
    repeat' first | omega | split
  · subst q₂'
    subst r₂'
    have hq₁cases : q₁ = 0 ∨ q₁ = 1 := by omega
    have hq₁cases' : q₁' = 0 ∨ q₁' = 1 ∨ q₁' = 2 := by omega
    have hn := Formula.stripOffset_nonneg k 2 r₁' r₂ hk
    rcases hq₁cases with rfl | rfl <;> rcases hq₁cases' with rfl | rfl | rfl
    all_goals
      first | omega | (
        simp only [blockValue, ite_eq_left hq₂, orderedBlockValue, quotientOneValue,
          quotientParity, adjacentStripValue, Int.reduceEq, ite_true, ite_false]
        repeat' first | omega | split)

/-- The two bottom blocks share the same witness parametrization at q₂=1.
    A positive missing label is read off from the reversed (0,1) column. -/
private theorem bottom_witness (k q₁ r₁ r₂ m : Int) (hq₁ : q₁ = 0 ∨ q₁ = 1)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (ho : q₁ = 1 → r₁ ≤ r₂) (hm0 : 0 ≤ m) (hm : m < blockValue k q₁ 1 r₁ r₂) :
    ∃ q₁' q₂' r₁' r₂', IsBlockMove k q₁ 1 r₁ r₂ q₁' q₂' r₁' r₂' ∧
      LexLE q₁' r₁' 1 r₂ ∧ LexLE q₂' r₂' 1 r₂ ∧ blockValue k q₁' q₂' r₁' r₂' = m := by
  by_cases hz : m = 0
  · refine ⟨0, 0, r₁, r₂, ?_, ?_, ?_, ?_⟩
    · unfold IsBlockMove CastleNim.Block.IsBlockShift
      omega
    · unfold LexLE
      omega
    · unfold LexLE
      omega
    · rw [blockValue_quotientZero k 0 r₁ r₂ (by omega)]
      simp [hz]
  have hbound : m < r₂ + 2 ∧ (q₁ = 0 → r₂ < r₁) := by
    rcases hq₁ with rfl | rfl
    · rw [blockValue_quotientZero k 1 r₁ r₂ (by omega)] at hm
      split at hm <;> omega
    · rw [blockValue_quotientOne k 1 r₁ r₂ (by omega)] at hm
      simp [quotientOneValue, Int.max_eq_right (ho rfl)] at hm
      omega
  let r₁' := if m = 1 then r₂ else m - 2
  have hr₁' : 0 ≤ r₁' ∧ r₁' ≤ r₂ ∧ (q₁ = 0 → r₁' < r₁) := by
    dsimp [r₁']
    split <;> omega
  refine ⟨1, 0, r₁', r₂, ?_, ?_, ?_, ?_⟩
  · unfold IsBlockMove CastleNim.Block.IsBlockShift
    omega
  · unfold LexLE
    omega
  · unfold LexLE
    omega
  · change blockValue k 0 1 r₂ r₁' = m
    rw [blockValue_quotientZero k 1 r₂ r₁' (by omega)]
    dsimp [r₁']
    repeat' first | omega | split

/-- The two low quotients use one parity rule for labels zero and one. -/
private theorem low_quotient_witness (k q₁ q₂ r₁ r₂ m : Int) (hq₁ : 0 ≤ q₁ ∧ q₁ ≤ 1)
    (hqle : q₁ ≤ q₂)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (ho : q₁ < q₂ ∨ r₁ ≤ r₂) (hm0 : 0 ≤ m) (hm : m < blockValue k q₁ q₂ r₁ r₂) :
    ∃ q₁' q₂' r₁' r₂', IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ∧
      LexLE q₁' r₁' q₂ r₂ ∧ LexLE q₂' r₂' q₂ r₂ ∧ blockValue k q₁' q₂' r₁' r₂' = m := by
  by_cases hq₂one : q₂ = 1
  · subst q₂
    exact bottom_witness k q₁ r₁ r₂ m (by omega) hr₁ hr₂ (by omega) hm0 hm
  have hzero : q₁ = 0 → m = 0 ∧ 3 ≤ q₂ ∧ q₂ % 2 = 1 := by
    intro h
    subst q₁
    rw [blockValue_quotientZero k q₂ r₁ r₂ hqle, ite_eq_right (by omega)] at hm
    omega
  have hq₂ge : 2 ≤ q₂ := by omega
  by_cases hm01 : m ≤ 1
  · let δ := (q₂ - m) % 2
    let r₂' := if q₁ = 1 ∧ δ = 1 then k - 1 else r₂
    have hr₂' : 0 ≤ r₂' ∧ r₂' < k ∧ (δ = 0 → r₂' ≤ r₂) ∧ (δ = 1 → r₂ ≤ r₂') ∧
        (q₁ = 0 → δ = 1 ∧ r₂' = r₂) ∧ (q₂ - δ = 1 → r₁ ≤ r₂') := by
      dsimp [r₂', δ]
      repeat' first | omega | split
    refine ⟨0, q₂ - δ, r₁, r₂', ?_, ?_, ?_, ?_⟩ <;>
      first
      | (unfold IsBlockMove IsBlockShift; dsimp [δ] at *; omega)
      | (unfold LexLE; dsimp [δ] at *; omega)
      | skip
    rw [blockValue_quotientZero k (q₂ - δ) r₁ r₂' (by dsimp [δ]; omega), ite_eq_right (by omega)]
    dsimp [δ]
    omega
  have hq₁one : q₁ = 1 := by omega
  subst q₁
  rw [blockValue_quotientOne k q₂ r₁ r₂ (by omega)] at hm
  by_cases hq₂two : q₂ = 2
  · subst q₂
    simp only [quotientOneValue, Int.reduceEq, ite_false, ite_true] at hm
    by_cases hi : r₂ + 2 ≤ m ∧ m ≤ k + 1
    · refine ⟨1, 1, m - 2, r₂, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
        | (unfold LexLE; omega)
        | skip
      rw [blockValue_quotientOne k 1 (m - 2) r₂ (by omega)]
      simp [quotientOneValue, Int.max_eq_left (show r₂ ≤ m - 2 by omega)]
    · let r₁' := if m = 2 then r₂ else if m = k + 2 then 0 else m - 1
      have hr₁' : 0 ≤ r₁' ∧ r₁' ≤ r₂ ∧ r₁' < r₁ := by
        dsimp [r₁']
        repeat' first | omega | split | split at hm
      refine ⟨2, 1, r₁', r₂, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
        | (unfold LexLE; omega)
        | skip
      change blockValue k 1 2 r₂ r₁' = m
      rw [blockValue_quotientOne k 2 r₂ r₁' (by omega)]
      dsimp [r₁']
      simp only [quotientOneValue, Int.reduceEq, ite_false, ite_true]
      repeat' first | omega | split | split at hm

  let r₁' := if q₂ = 3 then (if m = 2 then 0 else 3) else r₁
  have hr₁' : 0 ≤ r₁' ∧ r₁' < k := by
    dsimp [r₁']
    unfold quotientOneValue at hm
    repeat' first | omega | split | split at hm
  refine ⟨1, q₂ - 1, r₁', r₂, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
    | (unfold LexLE; omega)
    | skip
  rw [blockValue_quotientOne k (q₂ - 1) r₁' r₂ (by omega)]
  dsimp [r₁']
  unfold quotientOneValue at hm ⊢
  repeat' first | omega | split at hm | split

/-- Ordinary moves flip at least one parity bit. Exceptional targets
    are excluded by their lower bounds, before looking at their exact value.
    The primed pairs describe the successor ordered by quotient, so their indices need not
    match the original coordinate identities. -/
private theorem parity_successor_ne (k q₁ q₂ q₁' q₂' r₁' r₂' : Int) (hk : 0 < k)
    (hq₁ : 2 ≤ q₁) (hqle' : q₁' ≤ q₂') (hmin : q₁ - 1 ≤ q₁')
    (hr₁' : 0 ≤ r₁' ∧ r₁' < k) (hr₂' : 0 ≤ r₂' ∧ r₂' < k)
    (hstep : q₁' % 2 ≠ q₁ % 2 ∨ (q₁' + q₂') % 2 ≠ (q₁ + q₂) % 2 ∨ (q₂' = q₁' + 1 ∧ r₂' < r₁')) :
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
    · unfold quotientParity
      omega

theorem mexAtSourceHeight_of_parity (k q₁ q₂ r₁ r₂ : Int) (hk : 0 < k)
    (hq₁ : 2 ≤ q₁) (hqle : q₁ ≤ q₂) (horder : q₁ < q₂ ∨ r₁ ≤ r₂)
    (hd : ¬ (q₂ = q₁ + 1 ∧ r₂ < r₁))
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k) : Block.MexAtSourceHeight k q₁ q₂ r₁ r₂ := by
  have hsrc := blockValue_eq_quotientParity k q₁ q₂ r₁ r₂ hq₁ hqle hd
  constructor
  · intro q₁' q₂' r₁' r₂' hmove
    rw [hsrc]
    obtain ⟨_, _, hr₁', hr₂', hm⟩ := hmove
    unfold CastleNim.Block.IsBlockShift at hm
    by_cases hqle' : q₁' ≤ q₂'
    · exact parity_successor_ne k q₁ q₂ q₁' q₂' r₁' r₂' hk hq₁ hqle' (by omega) hr₁' hr₂' (by omega)
    · rw [show blockValue k q₁' q₂' r₁' r₂' = blockValue k q₂' q₁' r₂' r₁' by
        simp [blockValue, hqle', show q₂' ≤ q₁' by omega]]
      exact parity_successor_ne k q₁ q₂ q₂' q₁' r₂' r₁' hk hq₁
        (by omega) (by omega) hr₂' hr₁' (by omega)
  · intro m hm0 hm
    rw [hsrc] at hm
    exact parity_witness k q₁ q₂ r₁ r₂ m hq₁ hqle horder hr₁ hr₂
      ⟨hm0, by unfold quotientParity at hm; omega⟩ (Or.inl hm)

theorem mexAtSourceHeight (k q₁ q₂ r₁ r₂ : Int) (hk : 0 < k)
    (hq₁ : 0 ≤ q₁) (hqle : q₁ ≤ q₂) (ho : q₁ < q₂ ∨ r₁ ≤ r₂)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (hc : ¬ (2 ≤ q₁ ∧ q₂ = q₁ + 1 ∧ r₂ < r₁)) : Block.MexAtSourceHeight k q₁ q₂ r₁ r₂ := by
  by_cases hlow : q₁ ≤ 1
  · refine ⟨fun q₁' q₂' r₁' r₂' hm =>
      low_no_hit k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' hk ⟨hq₁, hlow⟩ hqle hr₁ hr₂ hm, ?_⟩
    exact fun m hm0 hm => low_quotient_witness k q₁ q₂ r₁ r₂ m ⟨hq₁, hlow⟩ hqle hr₁ hr₂ ho hm0 hm
  · exact mexAtSourceHeight_of_parity k q₁ q₂ r₁ r₂ hk (by omega) hqle ho (by omega) hr₁ hr₂


end CastleNim.Block.NonStrip
