import CastleNim.Strip.ChordLevelSets

namespace CastleNim.Strip.Chord.Direct
open CastleNim.Strip.Chord
open CastleNim.Strip.Stationary

/-- Equal ordinary labels are separated by their level-set geometry; only a
    diagonal ridge-to-ridge transition needs the internal ridge formula. -/
theorem noHit (k q : Int) (hq : 3 ≤ q) : NoHit k q := by
  intro a b a' b' hv hm he
  unfold IsValidChord at hv
  unfold IsChordMove at hm
  rw [orderedChordOffset_eq_bandOffset, orderedChordOffset_eq_bandOffset] at he
  generalize hsrcval : bandOffset q a (b - a) (k + 2 - b) = v at he
  obtain ⟨⟨hvnonneg, hzero⟩, hordinary, hexceptional⟩ :=
    bandOffset_level_cases k q a b v (by omega) (by omega) (by omega) (by omega) hsrcval
  obtain ⟨⟨_, hzero'⟩, hordinary', hexceptional'⟩ :=
    bandOffset_level_cases k (q - 1) a' b' v (by omega) (by omega) (by omega) (by omega) he
  clear hsrcval he
  -- Zero is confined to the left boundary, which no move preserves.
  obtain ⟨hvpos, ha1, ha'1⟩ : 0 < v ∧ 1 ≤ a ∧ 1 ≤ a' := by omega
  by_cases hord : v ≤ 5 ∨ v ≤ k - 5
  · have hcase := hordinary hvpos hord
    have hcase' := hordinary' hvpos hord
    clear hordinary hordinary' hexceptional hexceptional'
    unfold IsOrdinaryLevelLine at hcase hcase'
    rcases hcase with hcase | hcase | hcase <;>
      rcases hcase' with hcase' | hcase' | hcase' <;> omega
  -- The only exceptional transition not excluded by geometry is diagonal.
  have hcase := hexceptional hq (by omega) (by omega)
  have hq4 : 4 ≤ q := by omega
  have hcase' := hexceptional' (by omega) (by omega) (by omega)
  clear hordinary hordinary' hexceptional hexceptional'
  rcases hcase with hcase | hcase <;> rcases hcase' with hcase' | hcase' <;> try omega
  all_goals
    obtain ⟨haeq, hbeq⟩ : a' = a - 1 ∧ b' = b - 1 := by omega
    rcases hcase with ⟨_, _, _, _, hsum, _, hval⟩
    rcases hcase' with ⟨_, _, _, _, _, _, hval'⟩
    rw [haeq, show k + 2 - b' = k + 2 - b + 1 by omega] at hval'
    have hlt := (ridge_residual_iff q a (k + 2 - b) v (by omega) (by omega)
      (by omega) (by omega) (by omega)).2 (Or.inr ⟨by omega, hval'.symm⟩)
    omega

end CastleNim.Strip.Chord.Direct
