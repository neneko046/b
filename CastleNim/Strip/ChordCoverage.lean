import CastleNim.Strip.ChordLevelSets

namespace CastleNim.Strip.Chord

/-- A single witness rule for every layer transition, using the shared level geometry. -/
theorem hitsChordOffset_of_lt (k q a b m : Int) (hk : 5 ≤ k) (hq : 3 ≤ q)
    (hv : IsValidChord k a b) (hm : 0 ≤ m) (hlt : m < orderedChordOffset k q a b) :
    HitsChordOffset k q a b m := by
  unfold IsValidChord at hv
  rw [orderedChordOffset_eq_bandOffset] at hlt
  generalize hval : bandOffset q a (b - a) (k + 2 - b) = v at hlt
  obtain ⟨⟨_, hzero⟩, hordinary, hexceptional⟩ :=
    bandOffset_level_cases k q a b v
      (by omega) (by omega) (by omega) (by omega) hval
  unfold IsOrdinaryLevelLine at hordinary
  have ha : 1 ≤ a := by omega
  by_cases hz : m = 0
  · refine ⟨0, b - 1, by unfold IsChordMove; omega, ?_⟩
    rw [orderedChordOffset_zero_left k (q - 1) (b - 1) (by omega)]
    omega
  have hline (a' b' : Int) (hmove : IsChordMove k a b a' b') (ha' : 1 ≤ a')
      (ho : m ≤ 5 ∨ m ≤ k - 5) (hlevel : IsOrdinaryLevelLine k (q - 1) a' b' m) :
      HitsChordOffset k q a b m := by
    refine ⟨a', b', hmove, ?_⟩
    unfold IsChordMove at hmove
    exact (orderedChordOffset_eq_ordinary_iff k (q - 1) a' b' m
      (by omega) ha' (by omega) (by omega) (by omega) ho).2 hlevel
  unfold IsOrdinaryLevelLine at hline
  let l := k - 3 - m
  let u := k + 2 - m
  by_cases hf : (2 ≤ a ∧ a + 1 ≤ l ∧ l < b) ∨ b < l
  · apply hline (if l < b then a - 1 else b - 1) l <;>
      try unfold IsChordMove <;> dsimp [l] at * <;> (repeat' first | omega | split)
  by_cases ho : m ≤ 5 ∨ m ≤ k - 5
  · by_cases hvord : v ≤ 5 ∨ v ≤ k - 5
    · have h := hordinary (by omega) hvord
      clear hordinary hexceptional
      rcases h with h | h | ⟨_, _, _, hleft, _⟩
      · omega
      · apply hline (b - 1) u <;> try unfold IsChordMove <;> dsimp [u, l] at * <;> omega
      · have := hleft hq
        omega
    · rcases hexceptional hq (by omega) (by omega) with h | h
      · apply hline 1 u <;> try unfold IsChordMove <;> dsimp [u, l] at * <;> omega
      · clear hordinary hexceptional
        by_cases hlow : m ≤ 5
        · apply hline (if u = b - 1 then 1 else a - 1) u <;>
            try unfold IsChordMove <;> dsimp [u, l] at * <;> (repeat' first | omega | split)
        · apply hline l (b - 1) <;> try unfold IsChordMove <;> dsimp [l, u] at * <;> omega
  · rcases hexceptional hq (by omega) (by omega) with h | h <;>
          (repeat' first | omega | split)
    rcases hgeom with h | h | h <;> exact hline _ _ h
  · rcases hexceptional hq (by omega) (by omega) with h | h <;> try omega
    obtain ⟨hq4, ha2, hd, hn, _, _, hvalue⟩ := h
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
