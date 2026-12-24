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

private theorem cyclicMexAt_layerOffset_of_le_four (k q t d : ℤ) (hk : k ≤ 4) (hq : 3 ≤ q)
    (hd : 2 ≤ d) (hdk : d ≤ k) :
    CyclicMexAt (layerOffset k q) (layerOffset k (q - 1)) k t d := by
  rw [layerOffset_eq_of_ne_two k q hk (by omega)]
  have hbounded : ∀ k ∈ Finset.Icc (2 : ℤ) 4, ∀ q₀ ∈ ({2, 4} : Finset ℤ),
      ∀ a ∈ Finset.Ico 0 k, ∀ b ∈ Finset.Icc (a + 2) (min (k + 1) (a + k)),
        CyclicMexAt (layerOffset k 4) (layerOffset k q₀) k b (b - a) := by
    simp only [cyclicMexAt_iff, offsetMex_iff, hitsOffset_iff_mem_rayOffsets, rayOffsets_eq,
      ← and_imp, ← Finset.mem_Ico]
    decide
  have hcheck (q₀ : ℤ) (hq₀ : q₀ ∈ ({2, 4} : Finset ℤ)) :
      CyclicMexAt (layerOffset k 4) (layerOffset k q₀) k t d := by
    apply Cyclic.cyclicMexAt_of_ordered _ _ k t d hd hdk
    intro a b hv
    simp only [Cyclic.isValidPair_iff] at hv
    exact hbounded k (Finset.mem_Icc.mpr (by omega)) q₀ hq₀
      a (Finset.mem_Ico.mpr (by omega)) b (Finset.mem_Icc.mpr (by omega))
  by_cases h3 : q = 3
  · subst q
    exact hcheck 2 (by decide)
  · rw [layerOffset_eq_of_ne_two k (q - 1) hk (by omega)]
    exact hcheck 4 (by decide)

private theorem layerOffset_eq_prev_of_le_four (k q r₁ r₂ r' : ℤ) (hk : k ≤ 4) (hq : 3 ≤ q)
    (hr' : 0 ≤ r') (hr'lt : r' < r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    layerOffset k q (q - r' - 3) (q - r₂ - 4) =
      layerOffset k (q - 1) (q - r' - 3) (q - r₂ - 4) := by
  by_cases h3 : q = 3
  · subst q
    -- The wrapped same-layer interval misses the opening exception's left endpoint.
    have hleft : min (-r' % (k + 2)) ((3 - r₂ - 4) % (k + 2)) ≠ 1 := by
      by_cases hz : r' = 0 <;>
        simp (disch := omega) only [emod_centered, ite_eq_left, ite_eq_right,
          Int.min_eq_left, Int.min_eq_right] <;> omega
    simp [layerOffset, onRepresentatives, smallLayerOffset, hk, hleft]
  · rw [layerOffset_eq_of_ne_two k q hk (by omega), layerOffset_eq_of_ne_two k (q - 1) hk
      (by omega)]

private theorem layerOffset_eq_cyclicOffset (k q : ℤ) (hk : 5 ≤ k) :
    layerOffset k q = Cyclic.offset k q := by
  unfold layerOffset Cyclic.offset
  simp only [show ¬ k ≤ 4 by omega, ite_false]

private theorem cyclicMexAt_layerOffset (k q t d : ℤ) (hq : 3 ≤ q)
    (hd : 2 ≤ d) (hdk : d ≤ k) :
    CyclicMexAt (layerOffset k q) (layerOffset k (q - 1)) k t d := by
  by_cases hk4 : k ≤ 4
  · exact cyclicMexAt_layerOffset_of_le_four k q t d hk4 hq hd hdk
  · rw [layerOffset_eq_cyclicOffset k q (by omega),
      layerOffset_eq_cyclicOffset k (q - 1) (by omega)]
    exact Cyclic.cyclicMexAt_offset k q t d hq hd hdk

private theorem layerOffset_eq_or_lt_of_same_layer_move (k q r₁ r₂ r' : ℤ) (hq : 3 ≤ q)
    (hr' : 0 ≤ r') (hr'lt : r' < r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    let prev := layerOffset k (q - 1) (q - r' - 3) (q - r₂ - 4)
    let curr := layerOffset k q (q - r' - 3) (q - r₂ - 4)
    let src := layerOffset k q (q - r₂ - 3) (q - r₁ - 4)
    curr = prev ∨ (src < curr ∧ src < prev) := by
  dsimp only
  by_cases hk4 : k ≤ 4
  · exact Or.inl (layerOffset_eq_prev_of_le_four k q r₁ r₂ r' hk4 hq hr' hr'lt hrlt hr₁k)
  · rw [layerOffset_eq_cyclicOffset k q (by omega),
      layerOffset_eq_cyclicOffset k (q - 1) (by omega)]
    exact Cyclic.offset_eq_or_lt_of_same_layer_move k q r₁ r₂ r' hq hr' hr'lt hrlt hr₁k

theorem stripMexAt (k q r₁ r₂ : ℤ) (hq : 3 ≤ q) (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    StripMexAt k q r₁ r₂ := by
  exact stripMexAt_of_cyclic_successors k q r₁ r₂ hr₂ hr₁k
    (fun r' hr' hr'lt =>
      layerOffset_eq_or_lt_of_same_layer_move k q r₁ r₂ r' hq hr' hr'lt hrlt hr₁k)
    (cyclicMexAt_layerOffset k q _ _ hq (by omega) (by omega))

end CastleNim.Strip
