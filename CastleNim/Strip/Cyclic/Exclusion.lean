module

public import CastleNim.Strip.Cyclic.LevelSets

/-!
# Cyclic offset exclusion

Exclusion of equal offsets along legal layer transitions.
-/

public section

namespace CastleNim.Strip.Cyclic
open CastleNim.Strip.Stationary

/-- Equal ordinary labels are separated by their level-set geometry; only a
    diagonal ridge-to-ridge transition needs the internal ridge formula. -/
theorem noEqualOffset (k q : ℤ) (hq : 3 ≤ q) : NoEqualOffset k q := by
  rw [noEqualOffset_iff]
  intro a b a' b' hv hm he
  simp only [isValidPair_iff] at hv
  rw [Cyclic.isMove_iff] at hm
  rw [orderedOffset_eq_bandOffset, orderedOffset_eq_bandOffset] at he
  generalize hsrcval : bandOffset q a (b - a) (k + 2 - b) = v at he
  obtain ⟨⟨hvnonneg, hzero⟩, hordinary, hexceptional⟩ :=
    bandOffset_level_cases k q a b v (by omega) (by omega) (by omega) (by omega) hsrcval
  obtain ⟨⟨_, hzero'⟩, hordinary', hexceptional'⟩ :=
    bandOffset_level_cases k (q - 1) a' b' v (by omega) (by omega) (by omega) (by omega) he
  obtain ⟨hvpos, ha1, ha'1⟩ : 0 < v ∧ 1 ≤ a ∧ 1 ≤ a' := by omega
  by_cases hord : v ≤ 5 ∨ v ≤ k - 5
  · have hcase := hordinary hvpos hord
    have hcase' := hordinary' hvpos hord
    clear hordinary hordinary' hexceptional hexceptional' hsrcval he
    simp only [isOrdinaryLevelLine_iff] at hcase hcase'
    omega
  · have hcase := hexceptional hq (by omega) (by omega)
    have hcase' := hexceptional' (by omega) (by omega) (by omega)
    clear hordinary hordinary' hexceptional hexceptional'
    obtain ⟨haeq, hbeq, hd, hd', hsum⟩ :
        a' = a - 1 ∧ b' = b - 1 ∧ b - a = 6 ∧ b' - a' = 6 ∧ a + (k + 2 - b) ≤ v := by omega
    rw [hd] at hsrcval
    rw [hd', haeq, show k + 2 - b' = k + 2 - b + 1 by omega] at he
    have hlt := (ridge_residual_iff q a (k + 2 - b) v (by omega) (by omega)
      (by omega) (by omega) (by omega)).2 (Or.inr ⟨by omega, he⟩)
    omega

end CastleNim.Strip.Cyclic
