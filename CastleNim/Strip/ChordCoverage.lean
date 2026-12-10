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
  -- For a prescribed right endpoint, both directions use the same margin label.
  by_cases hfar : (2 ≤ a ∧ a + 1 ≤ k - 3 - m ∧ k - 3 - m < b) ∨ b < k - 3 - m
  · let x := if k - 3 - m < b then a - 1 else b - 1
    have hx : 1 ≤ x ∧ IsChordMove k a b x (k - 3 - m) := by
      unfold IsChordMove
      dsimp [x]
      split <;> omega
    exact ⟨x, k - 3 - m, hx.2, by
      rw [orderedChordOffset_eq_margin_sub_five k (q - 1) x _ hx.1 (by omega)]
      omega⟩
  by_cases hshort : m ≤ 5 ∧
      ((b < k + 2 - m ∧ k + 2 - m - (b - 1) ≤ 5) ∨
       (2 ≤ a ∧ a + 1 ≤ k + 2 - m ∧ k + 2 - m < b ∧ k + 2 - m - (a - 1) ≤ 5))
  · let x := if b < k + 2 - m then b - 1 else a - 1
    have hx : 1 ≤ x ∧ k + 2 - m - x ≤ 5 ∧ IsChordMove k a b x (k + 2 - m) := by
      unfold IsChordMove
      dsimp [x]
      split <;> omega
    exact ⟨x, k + 2 - m, hx.2.2, by
      rw [orderedChordOffset_eq_margin_of_gap_le_five k (q - 1) x _ hx.1 hx.2.1 (by omega)]
      omega⟩
  have ho : ¬ (v ≤ 5 ∨ v ≤ k - 5) := by
    intro ho
    rcases hordinary (by omega) ho with h | h | ⟨ha_eq, hb_lower, hb_bound, hleft, _⟩
    · omega
    · omega
    · have ha₂ := hleft hq
      omega
  rcases hexceptional hq (by omega) (by omega) with h | h
  · refine ⟨1, k + 2 - m, by unfold IsChordMove; omega, ?_⟩
    rw [orderedChordOffset_one_left k (q - 1) (k + 2 - m) (by omega) (by omega)]
    omega
  · obtain ⟨hq4, ha2, hd, hn, _, _, hvalue⟩ := h
    by_cases hnear : m = k + 3 - b
    · refine ⟨1, b - 1, by unfold IsChordMove; omega, ?_⟩
      rw [orderedChordOffset_one_left k (q - 1) (b - 1) (by omega) (by omega)]
      omega
    have hlow : 5 < m := by omega
    by_cases hbase : m < k - 5
    · refine ⟨k - 3 - m, b - 1, by unfold IsChordMove; omega, ?_⟩
      rw [orderedChordOffset_eq_left_label k (q - 1) (k - 3 - m) (b - 1) (by omega)
        (by omega) (by omega) (by omega) (by omega)]
      omega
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
