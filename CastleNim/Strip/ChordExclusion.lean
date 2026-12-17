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
  have hs := bandOffset_level_geometry k q a b v (by omega) (by omega) (by omega) (by omega) hsrcval
  have ht := bandOffset_level_geometry k (q - 1) a' b' v (by omega) (by omega) (by omega) (by omega) he
  unfold IsOrdinaryLevelLine at hs ht
  have hhigh : 6 ≤ v ∧ k - 5 < v := by omega
  obtain ⟨hq5, ha3, hn, hsum, haeq, hbeq, hd, hd'⟩ :
      5 ≤ q ∧ 3 ≤ a ∧ (1 ≤ k + 2 - b ∧ k + 2 - b < 4) ∧ a + (k + 2 - b) ≤ v ∧
      a' = a - 1 ∧ b' = b - 1 ∧ b - a = 6 ∧ b' - a' = 6 := by omega
  clear hs ht
  rw [hd] at hsrcval
  rw [hd', haeq, show k + 2 - b' = k + 2 - b + 1 by omega] at he
  have hlt := (ridge_residual_iff q a (k + 2 - b) v (by omega) (by omega)
    (by omega) (by omega) (by omega)).2 (Or.inr ⟨by omega, he⟩)
  omega

end CastleNim.Strip.Chord.Direct
