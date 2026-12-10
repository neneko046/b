import CastleNim.Strip.ChordLevelSets

namespace CastleNim.Strip.Chord

/-- A single witness rule for every layer transition, using the shared level geometry. -/
theorem hitsChordOffset_of_lt (k q a b m : Int) (hk : 5 ≤ k) (hq : 3 ≤ q)
    (hv : IsValidChord k a b) (hm : 0 ≤ m) (hlt : m < orderedChordOffset k q a b) :
    HitsChordOffset k q a b m := by
  unfold IsValidChord at hv
  let v := orderedChordOffset k q a b
  have hval : bandOffset q a (b - a) (k + 2 - b) = v :=
    (orderedChordOffset_eq_bandOffset k q a b).symm
  obtain ⟨⟨_, hzero⟩, hordinary, hexceptional⟩ :=
    bandOffset_level_cases k q a b v
      (by omega) (by omega) (by omega) (by omega) hval
  change m < v at hlt
  have ha : 1 ≤ a := by omega
  by_cases hz : m = 0
  · refine ⟨0, b - 1, by unfold IsChordMove; omega, ?_⟩
    rw [orderedChordOffset_zero_left k (q - 1) (b - 1) (by omega)]
    omega
  have hline (x y : Int) (hx : 1 ≤ x) (hd : 2 ≤ y - x) (hn : 1 ≤ k + 2 - y)
      (ho : m ≤ 5 ∨ m ≤ k - 5) (h : IsOrdinaryLevelLine k (q - 1) x y m) :
      orderedChordOffset k (q - 1) x y = m :=
    (orderedChordOffset_eq_ordinary_iff k (q - 1) x y m (by omega) hx hd hn (by omega) ho).2 h
  have hhit (x y : Int) (hmove : IsChordMove k a b x y) (hx : 1 ≤ x)
      (hlevel : IsOrdinaryLevelLine k (q - 1) x y m)
      (ho : m ≤ 5 ∨ m ≤ k - 5) : HitsChordOffset k q a b m := by
    have hg := hmove
    unfold IsChordMove at hg
    exact ⟨x, y, hmove, hline x y hx (by omega) (by omega) ho hlevel⟩
  by_cases ho : v ≤ 5 ∨ v ≤ k - 5
  · obtain ⟨x, y, hmove, hx, hlevel⟩ :=
      (ordinaryLevelLine_intersection_iff k q a b v m hq ha (by omega) (by omega)
        (by omega) (by omega) (hordinary (by omega) ho)).2 hlt
    exact hhit x y hmove hx hlevel (by omega)
  rcases hexceptional hq (by omega) (by omega) with h | h
  · obtain ⟨hq4, ha2, hd, hn, hv6⟩ := h
    obtain ⟨x, y, hmove, hx, hlevel⟩ :=
      exceptionalLevelLine_intersection k q a b m hq4 (by omega)
        (by omega) (by omega) (Or.inl ⟨ha2, hd, by omega⟩)
    exact hhit x y hmove hx hlevel (by omega)
  · obtain ⟨hq4, ha2, hd, hn, _, _, hvalue⟩ := h
    by_cases hlo : m ≤ 5 ∨ m < k - 5
    · obtain ⟨x, y, hmove, hx, hlevel⟩ :=
        exceptionalLevelLine_intersection k q a b m hq4 ha2
          (by omega) (by omega) (Or.inr ⟨hd, hlo⟩)
      exact hhit x y hmove hx hlevel (by omega)
    have hres :=
      (ridge_residual_iff q a (k + 2 - b) m hq4 ha2
        (by omega) (by omega) (by omega)).1 (by omega)
    rcases hres with ⟨hleft, he⟩ | ⟨hleft, he⟩
    · refine ⟨2, b - 1, by unfold IsChordMove; omega, ?_⟩
      simpa only [orderedChordOffset_eq_bandOffset, show b - 1 - 2 = a + 3 by omega,
        show k + 2 - (b - 1) = k + 2 - b + 1 by omega] using he
    · refine ⟨a - 1, b - 1, by unfold IsChordMove; omega, ?_⟩
      simpa only [orderedChordOffset_eq_bandOffset, show b - 1 - (a - 1) = 6 by omega,
        show k + 2 - (b - 1) = k + 2 - b + 1 by omega] using he

end CastleNim.Strip.Chord
