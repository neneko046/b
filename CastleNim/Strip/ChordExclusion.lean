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
  have hs := bandOffset_level_cases k q a b v (by omega) (by omega) (by omega) (by omega) hsrcval
  have ht := bandOffset_level_cases k (q - 1) a' b' v (by omega) (by omega) (by omega) (by omega) he
  clear hsrcval he
  have hp : 0 < v ∧ 1 ≤ a ∧ 1 ≤ a' := by omega
  by_cases ho : v ≤ 5 ∨ v ≤ k - 5
  · have h := hs.2.1 hp.1 ho
    have h' := ht.2.1 hp.1 ho
    clear hs ht
    unfold IsOrdinaryLevelLine at h h'
    omega
  have h := hs.2.2 hq (by omega) (by omega)
  have h' := ht.2.2 (by omega) (by omega) (by omega)
  clear hs ht
  have ha : a' = a - 1 := by omega
  have hn : k + 2 - b' = k + 2 - b + 1 := by omega
  have he : v = bandOffset (q - 1) a' 6 (k + 2 - b') := by omega
  rw [ha, hn] at he
  have hlt := (ridge_residual_iff q a (k + 2 - b) v (by omega) (by omega)
    (by omega) (by omega) (by omega)).2 (Or.inr ⟨by omega, he.symm⟩)
  omega

end CastleNim.Strip.Chord.Direct
