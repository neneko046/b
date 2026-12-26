module

public import CastleNim.Strip.Cyclic.Mex

/-!
# Layer Mex

Mex certificates for small widths and later strip transitions.
-/

public section

namespace CastleNim.Strip
open Stationary

private theorem layerOffset_eq_of_ne_two (k q : ℤ) (hk : k ≤ 4) (hq : q ≠ 2) :
    layerOffset k q = layerOffset k 4 := by
  simp [layerOffset, hk, smallLayerOffset, hq]

private theorem stripOffset_eq_of_modEq (k q q' : ℤ) (hk : k ≤ 4)
    (hq : q ≠ 2) (hq' : q' ≠ 2) (h : q ≡ q' [ZMOD k + 2]) :
    stripOffset k q = stripOffset k q' := by
  funext r₁ r₂
  unfold stripOffset
  rw [layerOffset_eq_of_ne_two k q hk hq, layerOffset_eq_of_ne_two k q' hk hq']
  unfold layerOffset
  exact onRepresentatives_congr k _ ((h.sub_right r₂).sub_right 3) ((h.sub_right r₁).sub_right 4)

/-- Check the opening layer and one complete period of the small-width strip,
    directly in remainder coordinates. -/
private theorem stripMexAt_of_le_four (k q r₁ r₂ : ℤ) (hk : k ≤ 4) (hq : 3 ≤ q)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) : StripMexAt k q r₁ r₂ := by
  have hfinite : ∀ k ∈ Finset.Icc (2 : ℤ) 4, ∀ q ∈ Finset.Icc 3 (k + 5),
      ∀ a ∈ Finset.Ico 0 k, ∀ b ∈ Finset.Ico 0 a, StripMexAt k q a b := by
    simp only [stripMexAt_iff, offsetMex_iff, stripOffsets_eq, ← and_imp, ← Finset.mem_Ico]
    decide
  let q' := 4 + (q - 4) % (k + 2)
  have hq' : 4 ≤ q' ∧ q' ≤ k + 5 := by
    dsimp [q']
    have := remainder_bounds (k + 2) (q - 4) (by omega)
    omega
  have hcheck (p : ℤ) (hp : p ∈ Finset.Icc 3 (k + 5)) : StripMexAt k p r₁ r₂ :=
    hfinite k (Finset.mem_Icc.mpr (by omega)) p hp r₁ (Finset.mem_Ico.mpr (by omega))
      r₂ (Finset.mem_Ico.mpr ⟨hr₂, hrlt⟩)
  by_cases h3 : q = 3
  · exact hcheck q (Finset.mem_Icc.mpr (by omega))
  have h : q ≡ q' [ZMOD k + 2] := by
    dsimp [q']
    simpa only [show 4 + (q - 4) = q by omega] using
      ((Int.mod_modEq (q - 4) (k + 2)).symm.add_left 4)
  have hcurr := stripOffset_eq_of_modEq k q q' hk (by omega) (by omega) h
  have hprev := stripOffset_eq_of_modEq k (q - 1) (q' - 1) hk
    (by omega) (by omega) (h.sub_right 1)
  simpa only [stripMexAt_iff, stripOffsets_eq, hcurr, hprev] using
    hcheck q' (Finset.mem_Icc.mpr (by omega))

private theorem layerOffset_eq_cyclicOffset (k q : ℤ) (hk : 5 ≤ k) :
    layerOffset k q = Cyclic.offset k q := by
  unfold layerOffset Cyclic.offset
  simp only [show ¬ k ≤ 4 by omega, ite_false]

theorem stripMexAt (k q r₁ r₂ : ℤ) (hq : 3 ≤ q) (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁)
    (hr₁k : r₁ < k) : StripMexAt k q r₁ r₂ := by
  by_cases hk4 : k ≤ 4
  · exact stripMexAt_of_le_four k q r₁ r₂ hk4 hq hr₂ hrlt hr₁k
  · apply stripMexAt_of_cyclic_successors k q r₁ r₂ hr₂ hr₁k
    · intro r' hr' hr'lt
      dsimp only
      simp only [layerOffset_eq_cyclicOffset k _ (by omega : 5 ≤ k)]
      exact Cyclic.offset_eq_or_lt_of_same_layer_move k q r₁ r₂ r' hq hr' hr'lt hrlt hr₁k
    · simp only [layerOffset_eq_cyclicOffset k _ (by omega : 5 ≤ k)]
      exact Cyclic.cyclicMexAt_offset k q _ _ hq (by omega) (by omega)

end CastleNim.Strip
