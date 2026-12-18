module

public import CastleNim.Strip.Mex
public import CastleNim.Block.NonStrip
public import CastleNim.GameGraph
public import CastleNim.Grundy

/-!
# Infinite-board correctness

Bounded mex witnesses and the infinite-board Grundy formula.
-/

public section

namespace CastleNim

private theorem mexAtWitnessCap_zero (p : ℕ × ℕ) : MexAtWitnessCap 0 p := by
  rw [mexAtWitnessCap_iff, mexWithHeightBound_iff]
  constructor
  · intro p' hmove
    rw [isMove_iff] at hmove
    omega
  · intro m hm
    simp [infiniteGrundyFormula, infiniteGrundyFormulaInt, orderedBlockValue, quotientParity] at hm

private theorem mexAtWitnessCap_of_le (k a b : ℕ) (hk : 0 < k) (hab : a ≤ b) :
    MexAtWitnessCap k (a, b) := by
  have hqle : a / k ≤ b / k := Nat.div_le_div_right hab
  have hr₁k := Nat.mod_lt a hk
  have hr₂k := Nat.mod_lt b hk
  have ha : a / k * k + a % k = a := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod a k
  have hb : b / k * k + b % k = b := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod b k
  by_cases h : 2 ≤ a / k ∧ b / k = a / k + 1 ∧ b % k < a % k
  · obtain ⟨hq₁, hqadj, hrlt⟩ := h
    have hmex := CastleNim.Strip.mexAtWitnessCap k (a / k) (a % k) (b % k) hk hq₁ hrlt hr₁k
    rw [hqadj, Nat.add_mul, Nat.one_mul] at hb
    simpa only [ha, hb] using hmex
  · have hsort : a / k < b / k ∨ a % k ≤ b % k := by
      by_cases he : a / k = b / k
      · rw [he] at ha
        omega
      · omega
    simpa only [ha, hb] using
      Block.mexAtWitnessCap k (a / k) (b / k) (a % k) (b % k) hk hr₁k hr₂k
        (Block.NonStrip.mexAtSourceHeight k _ _ _ _ (by omega) (Int.natCast_nonneg _)
          (by omega) (by omega) (by omega) (by omega) (by omega))

theorem mexAtWitnessCap (k : ℕ) (p : ℕ × ℕ) : MexAtWitnessCap k p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact mexAtWitnessCap_zero p
  · obtain ⟨a, b⟩ := p
    rcases le_total a b with hab | hba
    · exact mexAtWitnessCap_of_le k a b hk hab
    · exact mexAtWitnessCap_swap k b a
        (mexAtWitnessCap_of_le k b a hk hba)

theorem isMex_infiniteGrundyFormula (k : ℕ) (p : ℕ × ℕ) :
    IsMex (IsMove k p) (fun p' => infiniteGrundyFormula k p'.1 p'.2)
      (infiniteGrundyFormula k p.1 p.2) :=
  MexWithHeightBound.toIsMex k p (witnessCap k p)
    ((mexAtWitnessCap_iff k p).mp (mexAtWitnessCap k p))

theorem grundy_infiniteCastleGame (k : ℕ) (p : ℕ × ℕ) :
    IGame.Impartial.grundy (infiniteCastleGame k p) =
      Nimber.of (infiniteGrundyFormula k p.1 p.2) := by
  rw [← IGame.Impartial.grundyAux_eq_grundy Player.right, infiniteCastleGame]
  exact grundyAux_eq_of_isMex (infiniteCastleGraph k) (fun p' => infiniteGrundyFormula k p'.1 p'.2)
    (isMex_infiniteGrundyFormula k) p

end CastleNim
