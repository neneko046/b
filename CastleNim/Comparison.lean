module

public import CastleNim.Finite

/-!
# Comparison of finite and infinite games

Exact boundary discrepancies of the explicit formulas and the associated Grundy nimbers.
-/

public section

namespace CastleNim

/-- The positions where truncating the board changes the infinite-board formula.
    The coordinates are sorted so both orientations are included.
    Board membership is a separate hypothesis of the comparison theorem. -/
@[expose] def IsBoundaryDiscrepancy (k N a b : ℕ) : Prop :=
  ((2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)) ∧
  min a b / k = 2 ∧ max a b / k = 3 ∧
  max a b % k < min a b % k ∧ min a b % k ≤ max a b % k + 3

namespace Finite
open Block

private theorem boundaryValue_ne_infiniteGrundyFormula_iff (k c a b : ℕ)
    (hk : 2 ≤ k) (hc : c ≤ 1) (hcase : c = 0 ∨ 4 ≤ k)
    (ha : a < 3 * k + 1 + c) (hb : b < 3 * k + 1 + c) :
    boundaryValue k c a b ≠ infiniteGrundyFormula k a b ↔
      min a b / k = 2 ∧ max a b / k = 3 ∧
      max a b % k < min a b % k ∧ min a b % k ≤ max a b % k + 3 := by
  have hkpos : 0 < (k : ℤ) := by omega
  have hin₁ := (insideBoundaryCoord_ediv_emod_iff k c a hkpos (by omega)).2 (by omega)
  have hin₂ := (insideBoundaryCoord_ediv_emod_iff k c b hkpos (by omega)).2 (by omega)
  have hnonneg := boundaryValueInt_nonneg k c a b hkpos (by omega)
  have hn := Formula.infiniteGrundyFormulaInt_nonneg k a b hkpos
  rw [infiniteGrundyFormula_eq_toNat]
  unfold boundaryValue
  have hcast : (boundaryValueInt k c a b).toNat ≠ (infiniteGrundyFormulaInt k a b).toNat ↔
      boundaryValueInt k c a b ≠ infiniteGrundyFormulaInt k a b := by omega
  rw [hcast, boundaryValueInt_eq_boundaryBlockValue_ediv _ _ _ _ hkpos,
    infiniteGrundyFormulaInt_eq_blockValue_ediv _ _ _ hkpos,
    boundaryBlockValue_ne_blockValue_iff _ _ _ _ _ _ (by omega) (by omega) (by omega) hin₁ hin₂]
  rcases le_total a b with hab | hba
  · have := Nat.div_le_div_right (c := k) hab
    simp only [Nat.min_eq_left hab, Nat.max_eq_right hab]
    omega
  · have := Nat.div_le_div_right (c := k) hba
    simp only [Nat.min_eq_right hba, Nat.max_eq_left hba]
    omega

end Finite

/-- Exact pointwise comparison of the two explicit formulas, on the finite board. -/
theorem finiteGrundyFormula_ne_infiniteGrundyFormula_iff (k N a b : ℕ)
    (ha : a < N) (hb : b < N) :
    finiteGrundyFormula k N a b ≠ infiniteGrundyFormula k a b ↔ IsBoundaryDiscrepancy k N a b := by
  unfold finiteGrundyFormula IsBoundaryDiscrepancy
  by_cases hN₁ : 2 ≤ k ∧ N = 3 * k + 1
  · rw [ite_eq_left hN₁]
    simp only [hN₁, true_or, true_and]
    exact Finite.boundaryValue_ne_infiniteGrundyFormula_iff k 0 a b
      hN₁.1 (by omega) (by omega) (by omega) (by omega)
  · by_cases hN₂ : 4 ≤ k ∧ N = 3 * k + 2
    · rw [ite_eq_right hN₁, ite_eq_left hN₂]
      simp only [hN₂, or_true, true_and]
      exact Finite.boundaryValue_ne_infiniteGrundyFormula_iff k 1 a b
        (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp [hN₁, hN₂]

theorem exists_grundy_finiteCastleGame_ne_infiniteGrundyFormula (k N : ℕ)
    (hN : (2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)) :
    ∃ p : Fin N × Fin N, IGame.Impartial.grundy (finiteCastleGame k p) ≠
      Nimber.of (infiniteGrundyFormula k p.1.val p.2.val) := by
  have hk : 0 < k := by omega
  have hk1 : 1 < k := by omega
  let p : Fin N × Fin N := (⟨2 * k + 1, by omega⟩, ⟨3 * k, by omega⟩)
  have hd : IsBoundaryDiscrepancy k N p.1.val p.2.val := by
    change IsBoundaryDiscrepancy k N (2 * k + 1) (3 * k)
    unfold IsBoundaryDiscrepancy
    rw [Nat.min_eq_left (show 2 * k + 1 ≤ 3 * k by omega),
      Nat.max_eq_right (show 2 * k + 1 ≤ 3 * k by omega)]
    refine ⟨hN, ?_⟩
    rw [Nat.add_comm (2 * k) 1, Nat.add_mul_div_right _ _ hk,
      Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hk1, Nat.mod_eq_of_lt hk1]
    simp [Nat.mul_div_left _ hk]
  refine ⟨p, ?_⟩
  rw [grundy_finiteCastleGame k N p, Nimber.of.injective.ne_iff, Nat.cast_injective.ne_iff]
  exact (finiteGrundyFormula_ne_infiniteGrundyFormula_iff k N p.1.val p.2.val
    p.1.isLt p.2.isLt).2 hd

/-- Exact positions where the finite and infinite games have different Grundy nimbers. -/
theorem grundy_finiteCastleGame_ne_grundy_infiniteCastleGame_iff
    (k N : ℕ) (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) ≠
      IGame.Impartial.grundy (infiniteCastleGame k (p.1.val, p.2.val)) ↔
        IsBoundaryDiscrepancy k N p.1.val p.2.val := by
  rw [grundy_finiteCastleGame k N p,
    grundy_infiniteCastleGame k (p.1.val, p.2.val),
    Nimber.of.injective.ne_iff, Nat.cast_injective.ne_iff,
    finiteGrundyFormula_ne_infiniteGrundyFormula_iff k N p.1.val p.2.val
      p.1.isLt p.2.isLt]

end CastleNim
