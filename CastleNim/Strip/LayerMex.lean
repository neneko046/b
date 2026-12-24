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
  funext x y
  simp [layerOffset, onRepresentatives, hk, smallLayerOffset, hq]

private theorem cyclicMexAt_layerOffset_of_le_four (k q t d : ℤ) (hk : k ≤ 4) (hq : 3 ≤ q)
    (hd : 2 ≤ d) (hdk : d ≤ k) :
    CyclicMexAt (layerOffset k q) (layerOffset k (q - 1)) k t d := by
  have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rw [layerOffset_eq_of_ne_two k q hk (by omega)]
  have hcheck (q₀ : ℤ) (hq₀ : q₀ = 2 ∨ q₀ = 4) :
      CyclicMexAt (layerOffset k 4) (layerOffset k q₀) k t d := by
    apply Cyclic.cyclicMexAt_of_ordered _ _ k t d hd hdk
    intro a b hv
    have hbounded : ∀ b₀ ∈ Finset.Icc (2 : ℤ) (k + 1), ∀ d₀ ∈ Finset.Icc 2 (min k b₀),
        CyclicMexAt (layerOffset k 4) (layerOffset k q₀) k b₀ d₀ := by
      simp only [cyclicMexAt_iff, offsetMex_iff, hitsOffset_iff_mem_rayOffsets, rayOffsets_eq,
        ← and_imp, ← Finset.mem_Ico]
      rcases hcases with rfl | rfl | rfl <;> rcases hq₀ with rfl | rfl <;> decide
    have hvalid := (Cyclic.isValidPair_iff k a b).1 hv
    exact hbounded b (Finset.mem_Icc.mpr (by omega)) (b - a) (Finset.mem_Icc.mpr (by omega))
  by_cases h3 : q = 3
  · subst q
    exact hcheck 2 (Or.inl rfl)
  · rw [layerOffset_eq_of_ne_two k (q - 1) hk (by omega)]
    exact hcheck 4 (Or.inr rfl)

private theorem layerOffset_eq_prev_of_le_four (k q r₁ r₂ r' : ℤ) (hk : k ≤ 4) (hq : 3 ≤ q)
    (hr' : 0 ≤ r') (hr'lt : r' < r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    layerOffset k q (q - r' - 3) (q - r₂ - 4) =
      layerOffset k (q - 1) (q - r' - 3) (q - r₂ - 4) := by
  by_cases h3 : q = 3
  · subst q
    have hcases : k = 3 ∨ k = 4 := by omega
    have hcheck : ∀ x ∈ Finset.Ico (0 : ℤ) (k - 2), ∀ y ∈ Finset.Ioo x (k - 1),
        layerOffset k 3 (3 - x - 3) (3 - y - 4) =
          layerOffset k 2 (3 - x - 3) (3 - y - 4) := by
      rcases hcases with rfl | rfl <;> decide
    exact hcheck r' (Finset.mem_Ico.mpr ⟨hr', by omega⟩) r₂ (Finset.mem_Ioo.mpr ⟨hr'lt, by omega⟩)
  · rw [layerOffset_eq_of_ne_two k q hk (by omega), layerOffset_eq_of_ne_two k (q - 1) hk
      (by omega)]

private theorem layerOffset_eq_cyclicOffset (k q : ℤ) (hk : 5 ≤ k) :
    layerOffset k q = Cyclic.offset k q := by
  funext x y
  simp [layerOffset, Cyclic.offset, onRepresentatives, show ¬ k ≤ 4 by omega]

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
