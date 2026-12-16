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
  have hline (a' b' : Int) (ha' : 1 ≤ a') (hd' : 2 ≤ b' - a') (hn' : 1 ≤ k + 2 - b')
      (ho : m ≤ 5 ∨ m ≤ k - 5) (h : IsOrdinaryLevelLine k (q - 1) a' b' m) :
      orderedChordOffset k (q - 1) a' b' = m :=
    (orderedChordOffset_eq_ordinary_iff k (q - 1) a' b' m (by omega) ha' hd' hn' (by omega) ho).2 h
  unfold IsOrdinaryLevelLine at hline
  let b' := k - 3 - m
  by_cases hf : (2 ≤ a ∧ a + 1 ≤ b' ∧ b' < b) ∨ b < b'
  · let a' := if b' < b then a - 1 else b - 1
    refine ⟨a', b', ?_, ?_⟩
    · unfold IsChordMove; dsimp [a', b'] at *; split <;> omega
    · apply hline <;> dsimp [a', b'] at * <;> (repeat' first | omega | split)
  by_cases ho : v ≤ 5 ∨ v ≤ k - 5
  · rcases hordinary (by omega) ho with h | h | ⟨ha_eq, hb_lower, hb_bound, hleft, _⟩
    · omega
    · exact ⟨b - 1, k + 2 - m, by unfold IsChordMove; omega, by apply hline <;> omega⟩
    · have ha₂ := hleft hq
      omega
  have hex := hexceptional hq (by omega) (by omega)
  by_cases hlow : m ≤ 5
  · have hg : 4 ≤ q ∧ 2 ≤ a ∧ 6 ≤ b - a ∧ k + 2 - b ≤ 4 := by
      rcases hex with h | h <;> omega
    let a' := if m = k + 3 - b then 1 else a - 1
    refine ⟨a', k + 2 - m, by unfold IsChordMove; dsimp [a']; split <;> omega, ?_⟩
    apply hline <;> (try dsimp [a']) <;> (repeat' first | omega | split)
  rcases hex with h | h <;> try omega
  obtain ⟨hq4, ha2, hd, hn, _, _, hvalue⟩ := h
  by_cases hbase : m ≤ k - 5
  · exact ⟨k - 3 - m, b - 1, by unfold IsChordMove; omega, by apply hline <;> omega⟩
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
