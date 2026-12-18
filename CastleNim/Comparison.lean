module

public import CastleNim.Finite
public import CastleNim.Strip.Initial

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

private theorem boundaryValueInt_ne_infiniteGrundyFormulaInt_iff (k c a b : ℤ)
    (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1) (hcase : c = 0 ∨ 4 ≤ k)
    (hab : a ≤ b) (hb : b ≤ 3 * k + c) :
    boundaryValueInt k c a b ≠ infiniteGrundyFormulaInt k a b ↔
      a / k = 2 ∧ b / k = 3 ∧ b % k < a % k ∧ a % k ≤ b % k + 3 := by
  by_cases h : a / k = 2 ∧ b / k = 3
  · have hr₁ := remainder_bounds k a (by omega)
    have hr₂ := remainder_bounds k b (by omega)
    have hdecomp := Int.mul_ediv_add_emod b k
    rw [h.2] at hdecomp
    have hval : infiniteGrundyFormulaInt k a b = blockValue k 2 3 (a % k) (b % k) := by
      simp only [infiniteGrundyFormulaInt, Int.min_eq_left hab, Int.max_eq_right hab,
        h.1, h.2, blockValue, Int.reduceLE, ite_true]
    rw [boundaryValueInt, ite_eq_left h, hval,
      Strip.Initial.blockValue_two_three k _ _ hk hr₁ hr₂]
    simp only [h.1, h.2, true_and]
    unfold boundaryStripValue Strip.Initial.value
    simp only [Int.max_def]
    omega
  · have hle := Int.ediv_le_ediv (show 0 < k by omega) hab
    have hn : ¬ (a / k = 3 ∧ b / k = 2) := by omega
    rw [boundaryValueInt, ite_eq_right h, ite_eq_right hn]
    exact ⟨fun he => False.elim (he rfl), fun he => False.elim (h ⟨he.1, he.2.1⟩)⟩

private theorem boundaryValue_ne_infiniteGrundyFormula_iff (k c a b : ℕ)
    (hk : 2 ≤ k) (hc : c ≤ 1) (hcase : c = 0 ∨ 4 ≤ k)
    (hab : a ≤ b) (hb : b < 3 * k + 1 + c) :
    boundaryValue k c a b ≠ infiniteGrundyFormula k a b ↔
      a / k = 2 ∧ b / k = 3 ∧ b % k < a % k ∧ a % k ≤ b % k + 3 := by
  have h :=
    boundaryValueInt_ne_infiniteGrundyFormulaInt_iff k c a b
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hnonneg := boundaryValueInt_nonneg k c a b (by omega) (by omega)
  have hn := Formula.infiniteGrundyFormulaInt_nonneg k a b (by omega)
  rw [infiniteGrundyFormula_eq_toNat]
  unfold boundaryValue
  have hcast : (boundaryValueInt k c a b).toNat ≠ (infiniteGrundyFormulaInt k a b).toNat ↔
      boundaryValueInt k c a b ≠ infiniteGrundyFormulaInt k a b := by omega
  rw [hcast, h]
  omega

end Finite

/-- Exact pointwise comparison of the two explicit formulas, on the finite board. -/
theorem finiteGrundyFormula_ne_infiniteGrundyFormula_iff (k N a b : ℕ)
    (ha : a < N) (hb : b < N) :
    finiteGrundyFormula k N a b ≠ infiniteGrundyFormula k a b ↔ IsBoundaryDiscrepancy k N a b := by
  have hordered (a₀ b₀ : ℕ) (hab₀ : a₀ ≤ b₀) (hb₀ : b₀ < N) :
      finiteGrundyFormula k N a₀ b₀ ≠ infiniteGrundyFormula k a₀ b₀ ↔
        IsBoundaryDiscrepancy k N a₀ b₀ := by
    unfold finiteGrundyFormula IsBoundaryDiscrepancy
    rw [Nat.min_eq_left hab₀, Nat.max_eq_right hab₀]
    by_cases hN₁ : 2 ≤ k ∧ N = 3 * k + 1
    · rw [ite_eq_left hN₁]
      simp only [hN₁, true_or, true_and]
      exact Finite.boundaryValue_ne_infiniteGrundyFormula_iff k 0 a₀ b₀
        hN₁.1 (by omega) (by omega) hab₀ (by omega)
    · by_cases hN₂ : 4 ≤ k ∧ N = 3 * k + 2
      · rw [ite_eq_right hN₁, ite_eq_left hN₂]
        simp only [hN₂, or_true, true_and]
        exact Finite.boundaryValue_ne_infiniteGrundyFormula_iff k 1 a₀ b₀
          (by omega) (by omega) (by omega) hab₀ (by omega)
      · simp [hN₁, hN₂]
  by_cases hab : a ≤ b
  · exact hordered a b hab hb
  · rw [finiteGrundyFormula_comm k N a b, infiniteGrundyFormula_comm k a b]
    simpa only [IsBoundaryDiscrepancy, Nat.min_comm, Nat.max_comm] using hordered b a (by omega) ha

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
  rw [grundy_finiteCastleGame k N p]
  intro he
  exact (finiteGrundyFormula_ne_infiniteGrundyFormula_iff k N p.1.val p.2.val
    p.1.isLt p.2.isLt).2 hd (Nat.cast_injective (Nimber.of.injective he))

/-- Exact positions where the finite and infinite games have different Grundy nimbers. -/
theorem grundy_finiteCastleGame_ne_grundy_infiniteCastleGame_iff
    (k N : ℕ) (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) ≠
      IGame.Impartial.grundy (infiniteCastleGame k (p.1.val, p.2.val)) ↔
        IsBoundaryDiscrepancy k N p.1.val p.2.val := by
  rw [grundy_finiteCastleGame k N p,
    grundy_infiniteCastleGame k (p.1.val, p.2.val),
    ← finiteGrundyFormula_ne_infiniteGrundyFormula_iff k N p.1.val p.2.val
      p.1.isLt p.2.isLt]
  constructor
  · intro h he
    apply h
    rw [he]
  · intro h he
    exact h (Nat.cast_injective (Nimber.of.injective he))

end CastleNim
