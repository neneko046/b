module

public import CastleNim.Infinite
public import CastleNim.GameGraph
public import CastleNim.Boundary.Mex

/-!
# Finite-board correctness

Restrict infinite witnesses or use boundary certificates, then obtain the finite Grundy formula.
-/

public section

namespace CastleNim

theorem isMex_finiteGrundyFormula (k N : ℕ) (p : ℕ × ℕ) (hp : InsideBoard N p) :
    IsMex (IsFiniteMove k N p) (fun p' => finiteGrundyFormula k N p'.1 p'.2)
      (finiteGrundyFormula k N p.1 p.2) := by
  by_cases hN₁ : 2 ≤ k ∧ N = 3 * k + 1
  · simp only [finiteGrundyFormula, ite_eq_left hN₁]
    simpa only [hN₁.2, Nat.add_zero] using
      Finite.isMex_boundaryValue k 0 hN₁.1 (by omega) (by omega) p
        (by simpa only [hN₁.2, Nat.add_zero] using hp)
  · by_cases hN₂ : 4 ≤ k ∧ N = 3 * k + 2
    · simp only [finiteGrundyFormula, ite_eq_right hN₁, ite_eq_left hN₂]
      simpa only [hN₂.2, show 3 * k + 1 + 1 = 3 * k + 2 by omega] using
        Finite.isMex_boundaryValue k 1 (by omega) (by omega) (by omega) p
          (by simpa only [hN₂.2, show 3 * k + 1 + 1 = 3 * k + 2 by omega] using hp)
    · simp only [finiteGrundyFormula, ite_eq_right hN₁, ite_eq_right hN₂]
      exact finite_mex_of_height_bound k N p (witnessCap k p) hp
        ((mexAtWitnessCap_iff k p).mp (mexAtWitnessCap k p))
        (witnessCap_lt_of_regular_board k N p hp (by omega)) False.elim

/-- Closed Grundy formula for every finite board, including the two exceptional sizes. -/
theorem grundy_finiteCastleGame (k N : ℕ)
    (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) =
      Nimber.of (finiteGrundyFormula k N p.1.val p.2.val) := by
  rw [← IGame.Impartial.grundyAux_eq_grundy Player.right, finiteCastleGame]
  apply grundyAux_eq_of_isMex (finiteCastleGraph k N)
    (fun p₀' => finiteGrundyFormula k N p₀'.1.val p₀'.2.val)
  intro p₀
  let coords := (p₀.1.val, p₀.2.val)
  have hp₀ : InsideBoard N coords := insideBoard_iff.mpr ⟨p₀.1.isLt, p₀.2.isLt⟩
  obtain ⟨hno, hwit⟩ := isMex_iff.mp (isMex_finiteGrundyFormula k N coords hp₀)
  simp only [isFiniteMove_iff, insideBoard_iff] at hno hwit
  rw [isMex_iff]
  constructor
  · intro p₀' hmove
    exact hno (p₀'.1.val, p₀'.2.val)
      ⟨insideBoard_iff.mp hp₀, hmove, p₀'.1.isLt, p₀'.2.isLt⟩
  · intro m hm
    obtain ⟨p₀', ⟨_, hmove, ha', hb'⟩, hvalue⟩ := hwit m hm
    exact ⟨(⟨p₀'.1, ha'⟩, ⟨p₀'.2, hb'⟩), hmove, hvalue⟩

theorem grundy_finiteCastleGame_eq_infiniteGrundyFormula (k N : ℕ)
    (hN : ¬ ((2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)))
    (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) =
      Nimber.of (infiniteGrundyFormula k p.1.val p.2.val) := by
  have hN₁ : ¬ (2 ≤ k ∧ N = 3 * k + 1) := fun h => hN (Or.inl h)
  have hN₂ : ¬ (4 ≤ k ∧ N = 3 * k + 2) := fun h => hN (Or.inr h)
  rw [grundy_finiteCastleGame k N p]
  simp only [finiteGrundyFormula, ite_eq_right hN₁, ite_eq_right hN₂]

end CastleNim
