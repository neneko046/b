import CastleNim.Strip.ChordLevelSets

namespace CastleNim.Strip.Chord.Direct
open CastleNim.Strip.Chord
open CastleNim.Strip.Stationary

private theorem ridge_ne_prev (q a n : Int)
    (hq : 5 ≤ q) (ha : 3 ≤ a) (hn : 1 ≤ n) (hn3 : n ≤ 3) :
    bandOffset (q - 1) (a - 1) 6 (n + 1) ≠ bandOffset q a 6 n := by
  intro he
  obtain ⟨h6, hsum, _⟩ := ridge_bounds q a n (by omega) (by omega) hn (by omega)
  have hres :=
    (ridge_residual_iff q a n _ (by omega) (by omega) (by omega)
      ⟨h6, by omega⟩ (Int.le_refl _)).2 (Or.inr ⟨ha, he⟩)
  exact (Int.lt_irrefl _) hres

/-- Equal ordinary labels are separated by their level-set geometry; only a
    diagonal ridge-to-ridge transition needs the internal ridge formula. -/
theorem noHit (k q : Int) (hq : 3 ≤ q) : NoHit k q := by
  intro a b a' b' hv hm he
  unfold IsValidChord at hv
  unfold IsChordMove at hm
  have ha'0 : 0 ≤ a' := by omega
  have hd' : 2 ≤ b' - a' := by omega
  have hn' : 1 ≤ k + 2 - b' := by omega
  rw [orderedChordOffset_eq_bandOffset, orderedChordOffset_eq_bandOffset] at he
  generalize hsrcval : bandOffset q a (b - a) (k + 2 - b) = v at he
  obtain ⟨⟨hvnonneg, hzero⟩, hordinary, hexceptional⟩ :=
    bandOffset_level_cases k q a b v (by omega) (by omega) (by omega) (by omega) hsrcval
  obtain ⟨⟨_, hzero'⟩, hordinary', hexceptional'⟩ :=
    bandOffset_level_cases k (q - 1) a' b' v (by omega) ha'0 hd' hn' he
  clear hsrcval he
  by_cases hz : v = 0
  · have ha0 := hzero.mp hz
    have ha'zero := hzero'.mp hz
    omega
  have hvpos : 0 < v := by omega
  have ha1 : 1 ≤ a := by omega
  have ha'1 : 1 ≤ a' := by omega
  by_cases hord : v ≤ 5 ∨ v ≤ k - 5
  · have hcase := hordinary hvpos hord
    have hcase' := hordinary' hvpos hord
    clear hordinary hordinary' hexceptional hexceptional'
    have hlt := (ordinaryLevelLine_intersection_iff k q a b v v hq ha1
      (by omega) (by omega) hvpos (Int.le_refl _) hcase).1 ⟨a', b', hm, ha'1, hcase'⟩
    omega
  have hcase := hexceptional hq (by omega) (by omega)
  have hq4 : 4 ≤ q := by rcases hcase with hcase | hcase <;> omega
  have hcase' := hexceptional' (by omega) (by omega) (by omega)
  clear hordinary hordinary' hexceptional hexceptional'
  rcases hcase with hcase | hcase <;> rcases hcase' with hcase' | hcase' <;> try omega
  all_goals
    obtain ⟨haeq, hbeq⟩ : a' = a - 1 ∧ b' = b - 1 := by omega
    have hne := ridge_ne_prev q a (k + 2 - b) (by omega) (by omega) (by omega) (by omega)
    rcases hcase with ⟨_, _, _, _, _, _, hval⟩
    rcases hcase' with ⟨_, _, _, _, _, _, hval'⟩
    rw [haeq, show k + 2 - b' = k + 2 - b + 1 by omega] at hval'
    exact hne (hval'.symm.trans hval)

end CastleNim.Strip.Chord.Direct
