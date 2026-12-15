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
  omega

/-- The descending initial strip has the general value with three small-width corrections. -/
def value (k r₁ r₂ : Int) : Int :=
  if k ≤ 3 ∧ r₂ = 0 then 4 else if k = 4 ∧ 1 ≤ r₂ then 8 - r₂
  else if r₂ ≤ 4 then max (r₂ + 5) (r₁ + 1) else r₂

open Block

theorem blockValue_two_three (k r₁ r₂ : Int) (hk : 2 ≤ k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k) :
    blockValue k 2 3 r₁ r₂ = if r₂ < r₁ then value k r₁ r₂ else 1 := by
  by_cases h : r₂ < r₁
  · rw [ite_eq_left h, (blockValue_adjacent_strip k 2 3 r₁ r₂ (by omega) rfl h).1]
    by_cases hk4 : k ≤ 4
    · rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl <;>
        simp [stripOffset, layerOffset, Stationary.onRepresentatives, smallLayerOffset, value] <;>
        (repeat' first | omega | split)
    · rw [stripOffset_two k r₁ r₂ (by omega) hr₂.1 h hr₁.2]
      simp (disch := omega) [value] <;> (repeat' first | omega | split)
  · rw [ite_eq_right h, blockValue_eq_quotientParity k 2 3 r₁ r₂ (by omega) (by omega) (by omega)]
    rfl

theorem no_hit (k r₁ r₂ q₁' q₂' r₁' r₂' : Int) (hk : 2 ≤ k)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k)
    (hm : IsBlockMove k 2 3 r₁ r₂ q₁' q₂' r₁' r₂') :
    blockValue k q₁' q₂' r₁' r₂' ≠ blockValue k 2 3 r₁ r₂ := by
  rw [blockValue_two_three k r₁ r₂ hk (by omega) (by omega), ite_eq_left hrlt]
  obtain ⟨_, _, hr₁', hr₂', hm⟩ := hm
  rcases hm with ⟨hq₁', hr₁'eq, hsh⟩ | ⟨hq₂', hr₂'eq, hsh⟩
  case' inl =>
    subst q₁' r₁'
    unfold IsBlockShift at hsh
    change blockValue k 1 q₂' r₁ r₂' ≠ value k r₁ r₂
    rw [blockValue_quotientOne k q₂' r₁ r₂' (by omega)]
    rcases (show q₂' = 2 ∨ q₂' = 3 ∨ q₂' = 4 by omega) with rfl | rfl | rfl
  case' inr =>
    subst q₂' r₂'
    unfold IsBlockShift at hsh
    rcases hsh with ⟨rfl, hrle⟩ | rfl | ⟨rfl, hrlt'⟩
    case' inl =>
      change blockValue k 1 2 r₁' r₂ ≠ value k r₁ r₂
      rw [blockValue_quotientOne k 2 r₁' r₂ (by omega)]
    case' inr.inl => change 0 ≠ value k r₁ r₂
    case' inr.inr =>
      change blockValue k 2 3 r₂ r₁' ≠ value k r₁ r₂
      rw [blockValue_two_three k r₂ r₁' hk (by omega) hr₁']
  all_goals
    try unfold quotientOneValue
    unfold value
    repeat' first | omega | split

/-- One inverse witness rule for all initial-layer widths. -/
private theorem initial_witness (k r₁ r₂ m : Int) (hk : 2 ≤ k)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) (hm0 : 0 ≤ m)
    (hm : m < blockValue k 2 3 r₁ r₂) :
    ∃ q₁' q₂' r₁' r₂', IsBlockMove k 2 3 r₁ r₂ q₁' q₂' r₁' r₂' ∧
      LexLE q₁' r₁' 3 (max r₂ (if k ≤ 3 then 1 else 2)) ∧
      LexLE q₂' r₂' 3 (max r₂ (if k ≤ 3 then 1 else 2)) ∧
      blockValue k q₁' q₂' r₁' r₂' = m := by
  have hr₂cap : r₂ ≤ max r₂ (if k ≤ 3 then 1 else 2) := Int.le_max_left _ _
  have hcaprk : max r₂ (if k ≤ 3 then 1 else 2) < k := by split <;> omega
  rw [blockValue_two_three k r₁ r₂ hk (by omega) (by omega), ite_eq_left hrlt] at hm
  by_cases hl : m ≤ 3 ∨ (m = 4 ∧ 4 ≤ k)
  · obtain ⟨q₁', q₂', r₁', r₂', hmove, hcap₁, hcap₂, hval, _⟩ :=
      initialStrip_low_witness k r₁ r₂ _ m hr₂ hrlt hr₁k hr₂cap hcaprk hm0 (by omega)
        (by split <;> omega) (by omega)
    exact ⟨q₁', q₂', r₁', r₂', hmove, hcap₁, hcap₂, hval⟩
  by_cases hrow : (max 3 (r₂ + 1) ≤ m ∧ m ≤ r₁) ∨
      (r₂ ≤ 1 ∧ 2 ≤ r₁ ∧ m = k + 2) ∨ (r₂ = 0 ∧ 1 ≤ r₁ ∧ m = k + 3)
  · obtain ⟨r₂', hrlo, hrhi, he⟩ :=
      (quotientOneValue_two_image k r₁ r₂ m hr₂ ⟨by omega, hr₁k⟩).2 hrow
    refine ⟨1, 2, r₁, r₂', ?_, ?_, ?_, ?_⟩ <;>
      first
      | (unfold IsBlockMove IsBlockShift; omega)
      | (unfold LexLE; omega)
      | skip
    rwa [blockValue_quotientOne k 2 r₁ r₂' (by omega)]
  · let r₁' := if k ≤ 4 then 0 else if r₂ ≤ 4 then m - 5 else m
    have hr₁' : 0 ≤ r₁' ∧ r₁' < r₂ := by
      dsimp [r₁']
      unfold value at hm
      repeat' first | omega | split | split at hm
    refine ⟨3, 2, r₁', r₂, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (unfold IsBlockMove CastleNim.Block.IsBlockShift; omega)
      | (unfold LexLE; omega)
      | skip
    change blockValue k 2 3 r₂ r₁' = m
    rw [blockValue_two_three k r₂ r₁' hk (by omega) (by omega), ite_eq_left hr₁'.2]
    dsimp [r₁']
    unfold value at hm ⊢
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
