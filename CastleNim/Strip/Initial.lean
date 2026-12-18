module

public import CastleNim.Formula
public import CastleNim.DivMod
public import CastleNim.Block.Value
public import CastleNim.Block.Mex

/-!
# Initial

Mex certificates for the initial strip layer.
-/

public section

namespace CastleNim.Strip.Initial

-- The initial layer can be evaluated directly, without the old transient case framework.
private theorem stripOffset_two (k r₁ r₂ : ℤ) (hk : 5 ≤ k)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    stripOffset k 2 r₁ r₂ = if r₂ ≤ 4 then max (r₁ - 3) (r₂ + 1) else r₂ - 4 := by
  unfold stripOffset layerOffset Stationary.onRepresentatives
  dsimp only
  rw [ite_eq_right (show ¬ k ≤ 4 by omega),
    emod_negative (k + 2) (2 - r₂ - 3) (by omega) (by omega),
    emod_negative (k + 2) (2 - r₁ - 4) (by omega) (by omega)]
  rw [show min (2 - r₂ - 3 + (k + 2)) (2 - r₁ - 4 + (k + 2)) = 2 - r₁ - 4 + (k + 2) by omega,
    show max (2 - r₂ - 3 + (k + 2)) (2 - r₁ - 4 + (k + 2)) = 2 - r₂ - 3 + (k + 2) by omega]
  unfold Cyclic.orderedOffset Cyclic.layerBandOffset stripBaseOffset
  simp (disch := omega) only [ite_eq_left]
  omega

/-- The descending initial strip has the general value with three small-width corrections. -/
@[expose] def value (k r₁ r₂ : ℤ) : ℤ :=
  if k ≤ 3 ∧ r₂ = 0 then 4 else if k = 4 ∧ 1 ≤ r₂ then 8 - r₂
  else if r₂ ≤ 4 then max (r₂ + 5) (r₁ + 1) else r₂

open Block

theorem blockValue_two_three (k r₁ r₂ : ℤ) (hk : 2 ≤ k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k) :
    blockValue k 2 3 r₁ r₂ = if r₂ < r₁ then value k r₁ r₂ else 1 := by
  by_cases h : r₂ < r₁
  · rw [ite_eq_left h, blockValue_adjacent_strip k 2 3 r₁ r₂ (by omega) rfl h]
    by_cases hk4 : k ≤ 4
    · have hsmall : ∀ a ∈ Finset.Ico (0 : ℤ) k, ∀ b ∈ Finset.Ico 0 a,
          4 + stripOffset k 2 a b = value k a b := by
        rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl <;> decide
      exact hsmall r₁ (Finset.mem_Ico.mpr hr₁) r₂ (Finset.mem_Ico.mpr ⟨hr₂.1, h⟩)
    · rw [stripOffset_two k r₁ r₂ (by omega) hr₂.1 h hr₁.2]
      unfold value
      omega
  · rw [ite_eq_right h, blockValue_eq_quotientParity k 2 3 r₁ r₂ (by omega) (by omega) (by omega)]
    rfl

private theorem no_hit (k r₁ r₂ q₁' q₂' r₁' r₂' : ℤ) (hk : 2 ≤ k)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k)
    (hm : IsBlockMove k 2 3 r₁ r₂ q₁' q₂' r₁' r₂') :
    blockValue k q₁' q₂' r₁' r₂' ≠ blockValue k 2 3 r₁ r₂ := by
  rw [blockValue_two_three k r₁ r₂ hk (by omega) (by omega), ite_eq_left hrlt]
  obtain ⟨hq₁', hr₁'⟩ := hm.fst_bounds
  obtain ⟨hq₂', hr₂'⟩ := hm.snd_bounds
  have hdir := hm.directions
  simp only [isBlockShift_iff_cases] at hdir
  have hg : q₁' = 1 ∨ (q₁' = 2 ∧ q₂' = 2) ∨
      (q₁' = 3 ∧ q₂' = 2 ∧ r₂' = r₂ ∧ r₁' < r₁) := by omega
  rcases hg with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hkeep, _⟩
  case' inl => rw [blockValue_one_left k q₂' r₁' r₂' (by omega)]; unfold quotientOneValue
  case' inr.inl => change 0 ≠ value k r₁ r₂
  case' inr.inr =>
    subst r₂'
    rw [blockValue_comm k 3 2 r₁' r₂, blockValue_two_three k r₂ r₁' hk hr₂' hr₁']
  all_goals
    unfold value
    omega

/-- One inverse witness rule for all initial-layer widths. -/
private theorem initial_witness (k r₁ r₂ m : ℤ) (hk : 2 ≤ k)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) (hm0 : 0 ≤ m)
    (hm : m < blockValue k 2 3 r₁ r₂) :
    ∃ q₁' q₂' r₁' r₂', IsBlockMove k 2 3 r₁ r₂ q₁' q₂' r₁' r₂' ∧
      LexLE q₁' r₁' 3 (max r₂ (if k ≤ 3 then 1 else 2)) ∧
      LexLE q₂' r₂' 3 (max r₂ (if k ≤ 3 then 1 else 2)) ∧
      blockValue k q₁' q₂' r₁' r₂' = m := by
  have hr₂cap : r₂ ≤ max r₂ (if k ≤ 3 then 1 else 2) := Int.le_max_left _ _
  have hcaprk : max r₂ (if k ≤ 3 then 1 else 2) < k := by split <;> omega
  rw [blockValue_two_three k r₁ r₂ hk (by omega) (by omega), ite_eq_left hrlt] at hm
  by_cases hcommon : (m ≤ 3 ∨ (m = 4 ∧ 4 ≤ k)) ∨ QuotientOneRowImage k r₁ r₂ m
  · obtain ⟨q₁', q₂', r₁', r₂', hmove, hcap₁, hcap₂, hval, _⟩ :=
      initialStrip_common_witness k r₁ r₂ _ m hr₂ hrlt hr₁k hr₂cap hcaprk hm0
        (hcommon.elim (fun h => Or.inl ⟨by omega, by split <;> omega, by omega⟩) Or.inr)
    exact ⟨q₁', q₂', r₁', r₂', hmove, hcap₁, hcap₂, hval⟩
  · have hrow : ¬ QuotientOneRowImage k r₁ r₂ m := fun h => hcommon (Or.inr h)
    rw [quotientOneRowImage_iff] at hrow
    let r₁' := if r₂ ≤ 4 then max 0 (m - 5) else m
    have hr₁' : 0 ≤ r₁' ∧ r₁' < r₂ := by
      dsimp [r₁']
      unfold value at hm
      omega
    refine ⟨3, 2, r₁', r₂, ?_, ?_, ?_, ?_⟩
    · apply IsBlockMove.of_snd (IsBlockShift.of_succ rfl (by omega)) <;> omega
    · apply (lexLE_iff _ _ _ _).2; omega
    · apply (lexLE_iff _ _ _ _).2; omega
    · change blockValue k 2 3 r₂ r₁' = m
      rw [blockValue_two_three k r₂ r₁' hk (by omega) (by omega), ite_eq_left hr₁'.2]
      dsimp [r₁']
      unfold value at hm ⊢
      repeat' first | omega | split

private theorem mexWithHeightBound (k r₁ r₂ : ℤ) (hk : 2 ≤ k)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    Block.MexWithHeightBound k 2 3 r₁ r₂ 3 (max r₂ (if k ≤ 3 then 1 else 2)) := by
  rw [Block.mexWithHeightBound_iff]
  exact ⟨fun q₁' q₂' r₁' r₂' hm => no_hit k r₁ r₂ q₁' q₂' r₁' r₂' hk hr₂ hrlt hr₁k hm,
    fun m hm0 hm => initial_witness k r₁ r₂ m hk hr₂ hrlt hr₁k hm0 hm⟩

theorem mexAtWitnessCap (k r₁ r₂ : ℕ) (hk : 0 < k)
    (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    MexAtWitnessCap k (2 * k + r₁, 2 * k + k + r₂) := by
  let capr : ℤ := max (r₂ : ℤ) (if (k : ℤ) ≤ 3 then 1 else 2)
  have hcapr : 0 ≤ capr ∧ capr < (k : ℤ) := by
    dsimp [capr]
    split <;> omega
  rw [show 2 * k + k + r₂ = 3 * k + r₂ by omega]
  apply Block.mexAtWitnessCap_of_heightBound k 2 3 r₁ r₂ 3 capr hk hr₁k (by omega) hcapr
  · rw [witnessCap_eq_of_height_ge k _ (by omega) (by dsimp; omega)]
    dsimp [capr]
    rw [Nat.max_eq_right (show 2 * k + r₁ ≤ 3 * k + r₂ by omega)]
    by_cases h : k ≤ 3 <;> simp [h] <;> omega
  · exact mexWithHeightBound k r₁ r₂ (by omega) (by omega) (by omega) (by omega)

end CastleNim.Strip.Initial
