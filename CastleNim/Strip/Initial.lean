import CastleNim.Formula
import CastleNim.DivMod
import CastleNim.Block.Value
import CastleNim.Block.Mex

namespace CastleNim.Strip.Initial

-- The initial layer can be evaluated directly, without the old transient case framework.
theorem stripOffset_two (k r₁ r₂ : Int) (hk : 5 ≤ k)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    stripOffset k 2 r₁ r₂ = if r₂ ≤ 4 then max (r₁ - 3) (r₂ + 1) else r₂ - 4 := by
  unfold stripOffset layerOffset Stationary.onRepresentatives
  dsimp only
  rw [ite_eq_right (show ¬ k ≤ 4 by omega),
    emod_negative (k + 2) (2 - r₂ - 3) (by omega) (by omega),
    emod_negative (k + 2) (2 - r₁ - 4) (by omega) (by omega)]
  rw [show min (2 - r₂ - 3 + (k + 2)) (2 - r₁ - 4 + (k + 2)) = 2 - r₁ - 4 + (k + 2) by omega,
    show max (2 - r₂ - 3 + (k + 2)) (2 - r₁ - 4 + (k + 2)) = 2 - r₂ - 3 + (k + 2) by omega]
  unfold Chord.orderedChordOffset Chord.layerBandOffset stripBaseOffset
  simp (disch := omega) only [ite_eq_left]
  repeat' first | omega | split


def value (r₁ r₂ : Int) : Int :=
  if r₂ ≤ 4 then max (r₂ + 5) (r₁ + 1) else r₂

open Block

def smallWidthValue (k r₁ r₂ : Int) : Int :=
  if r₁ ≤ r₂ then 1 else
  if k = 2 then 4 else if k = 3 then (if r₂ = 1 then 6 else 4)
  else if r₂ = 0 then 5 else if r₂ = 1 then 7 else 6

theorem blockValue_two_three (k r₁ r₂ : Int) (hk : 2 ≤ k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k) :
    blockValue k 2 3 r₁ r₂ =
      if k ≤ 4 then smallWidthValue k r₁ r₂ else
        if r₂ < r₁ then value r₁ r₂ else 1 := by
  by_cases h : r₂ < r₁
  · by_cases hk4 : k ≤ 4
    · have hc : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hc with rfl | rfl | rfl <;>
        simp [blockValue, orderedBlockValue, adjacentStripValue, smallWidthValue, stripOffset,
          layerOffset, Stationary.onRepresentatives, smallLayerOffset, h,
          show ¬ r₁ ≤ r₂ by omega] <;>
        (repeat' first | omega | split)
    · simp [blockValue, orderedBlockValue, adjacentStripValue, h, hk4]
      rw [stripOffset_two k r₁ r₂ (by omega) hr₂.1 h hr₁.2]
      unfold value
      repeat' first | omega | split
  · simp [blockValue, orderedBlockValue, quotientParity, smallWidthValue, h, show r₁ ≤ r₂ by omega]


theorem blockMove_value_cases (k r₁ r₂ q₁' q₂' r₁' r₂' : Int)
    (hm : IsBlockMove k 2 3 r₁ r₂ q₁' q₂' r₁' r₂') :
    ((q₂' = 2 ∨ q₂' = 3 ∨ q₂' = 4) ∧ CastleNim.Block.IsBlockShift 3 r₂ q₂' r₂' ∧
      blockValue k q₁' q₂' r₁' r₂' = quotientOneValue k q₂' r₁ r₂') ∨
    (r₁ ≤ r₁' ∧ blockValue k q₁' q₂' r₁' r₂' = quotientOneValue k 2 r₁' r₂) ∨
    blockValue k q₁' q₂' r₁' r₂' = 0 ∨
    (r₁' < r₁ ∧ blockValue k q₁' q₂' r₁' r₂' = blockValue k 2 3 r₂ r₁') := by
  obtain ⟨_, _, _, _, hm⟩ := hm
  rcases hm with ⟨hq₁', hr₁', hsh⟩ | ⟨hq₂', hr₂', hsh⟩
  · subst q₁'
    subst r₁'
    have hq₂cases : q₂' = 2 ∨ q₂' = 3 ∨ q₂' = 4 := by
      unfold CastleNim.Block.IsBlockShift at hsh
      omega
    exact Or.inl ⟨hq₂cases, hsh, blockValue_quotientOne k q₂' r₁ r₂' (by omega)⟩
  · subst q₂'
    subst r₂'
    unfold CastleNim.Block.IsBlockShift at hsh
    rcases hsh with ⟨hq₁', hrle⟩ | hq₁' | ⟨hq₁', hrlt'⟩
    · subst q₁'
      exact Or.inr (Or.inl ⟨hrle, blockValue_quotientOne k 2 r₁' r₂ (by omega)⟩)
    · subst q₁'
      exact Or.inr (Or.inr (Or.inl rfl))
    · subst q₁'
      exact Or.inr (Or.inr (Or.inr ⟨hrlt', rfl⟩))

theorem no_hit (k r₁ r₂ q₁' q₂' r₁' r₂' : Int) (hk : 2 ≤ k)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k)
    (hm : IsBlockMove k 2 3 r₁ r₂ q₁' q₂' r₁' r₂') :
    blockValue k q₁' q₂' r₁' r₂' ≠ blockValue k 2 3 r₁ r₂ := by
  rw [blockValue_two_three k r₁ r₂ hk (by omega) (by omega)]
  have hr₁' := hm.2.2.1
  have hr₂' := hm.2.2.2.1
  rcases blockMove_value_cases k r₁ r₂ q₁' q₂' r₁' r₂' hm with
    ⟨hq₂cases, hsh, he⟩ | ⟨hrle, he⟩ | he | ⟨hrlt', he⟩ <;> rw [he]
  case' inl =>
    unfold CastleNim.Block.IsBlockShift at hsh
    rcases hq₂cases with rfl | rfl | rfl
  case' inr.inr.inr => rw [blockValue_two_three k r₂ r₁' hk (by omega) hr₁']
  all_goals
    try unfold quotientOneValue
    by_cases hk4 : k ≤ 4 <;>
      simp [value, smallWidthValue, hk4, hrlt, show ¬ r₁ ≤ r₂ by omega, Int.max_def] <;>
      (repeat' first | omega | split)

/-- One inverse witness rule for all initial-layer widths. -/
private theorem initial_witness (k r₁ r₂ m : Int) (hk : 2 ≤ k)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) (hm0 : 0 ≤ m)
    (hm : m < blockValue k 2 3 r₁ r₂) :
    ∃ q₁' q₂' r₁' r₂', IsBlockMove k 2 3 r₁ r₂ q₁' q₂' r₁' r₂' ∧
      LexLE q₁' r₁' 3 (max r₂ (if k ≤ 3 then 1 else 2)) ∧
      LexLE q₂' r₂' 3 (max r₂ (if k ≤ 3 then 1 else 2)) ∧ blockValue k q₁' q₂' r₁' r₂' = m := by
  have hr₂cap : r₂ ≤ max r₂ (if k ≤ 3 then 1 else 2) := Int.le_max_left _ _
  have hcaprk : max r₂ (if k ≤ 3 then 1 else 2) < k := by split <;> omega
  rw [blockValue_two_three k r₁ r₂ hk (by omega) (by omega), ite_eq_left hrlt] at hm
  by_cases hl : m ≤ 3 ∨ (m = 4 ∧ 4 ≤ k)
  · obtain ⟨q₁', q₂', r₁', r₂', hmove, hcap₁, hcap₂, hval, _⟩ :=
      initialStrip_low_witness k r₁ r₂ _ m hr₂ hrlt hr₁k hr₂cap hcaprk hm0 (by omega)
        (by split <;> omega) (by omega)
    exact ⟨q₁', q₂', r₁', r₂', hmove, hcap₁, hcap₂, hval⟩
  by_cases hquotientOne : (k ≤ 4 ∧ m = k + 2) ∨ (5 ≤ k ∧ r₂ ≤ 4 ∧ r₂ + 5 ≤ m)
  · obtain ⟨r₂', hrlo, hrhi, he⟩ :=
      (quotientOneValue_two_image k r₁ r₂ m hr₂ ⟨by omega, hr₁k⟩).2 (by
        unfold value smallWidthValue at hm
        repeat' first | omega | split at hm)
    refine ⟨1, 2, r₁, r₂', ?_, ?_, ?_, ?_⟩ <;>
      first | (unfold IsBlockMove IsBlockShift; omega) | (unfold LexLE; omega) | skip
    rwa [blockValue_quotientOne k 2 r₁ r₂' (by omega)]
  · let r₁' := if k ≤ 4 then 0 else if r₂ ≤ 4 then m - 5 else m
    have hr₁' : 0 ≤ r₁' ∧ r₁' < r₂ := by
      dsimp [r₁']
      unfold value smallWidthValue at hm
      repeat' first | omega | split | split at hm
    refine ⟨3, 2, r₁', r₂, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
      | (unfold LexLE; omega)
      | skip
    change blockValue k 2 3 r₂ r₁' = m
    rw [blockValue_two_three k r₂ r₁' hk (by omega) (by omega), ite_eq_left hr₁'.2]
    dsimp [r₁']
    unfold value smallWidthValue at hm ⊢
    repeat' first | omega | split | split at hm

theorem mexWithHeightBound (k r₁ r₂ : Int) (hk : 2 ≤ k)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    Block.MexWithHeightBound k 2 3 r₁ r₂ 3 (max r₂ (if k ≤ 3 then 1 else 2)) := by
  exact ⟨fun q₁' q₂' r₁' r₂' hm => no_hit k r₁ r₂ q₁' q₂' r₁' r₂' hk hr₂ hrlt hr₁k hm,
    fun m hm0 hm => initial_witness k r₁ r₂ m hk hr₂ hrlt hr₁k hm0 hm⟩

theorem mexAtWitnessCap (k r₁ r₂ : Nat) (hk : 0 < k)
    (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    MexAtWitnessCap k (2 * k + r₁, 2 * k + k + r₂) := by
  let capr : Int := max (r₂ : Int) (if (k : Int) ≤ 3 then 1 else 2)
  have hcapr : 0 ≤ capr ∧ capr < (k : Int) := by
    dsimp [capr]
    split <;> omega
  rw [show 2 * k + k + r₂ = 3 * k + r₂ by omega]
  apply Block.mexAtWitnessCap_of_heightBound k 2 3 r₁ r₂ 3 capr hk hr₁k (by omega) hcapr
  · unfold witnessCap
    dsimp [capr]
    rw [Nat.max_eq_right (show 2 * k + r₁ ≤ 3 * k + r₂ by omega),
      ite_eq_right (show ¬ (k ≤ 1 ∨ 3 * k + r₂ < 3 * k) by omega)]
    by_cases h : k ≤ 3 <;> simp [h] <;> omega
  · exact mexWithHeightBound k r₁ r₂ (by omega) (by omega) (by omega) (by omega)

end CastleNim.Strip.Initial
