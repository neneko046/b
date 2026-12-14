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
  unfold IsOrdinaryLevelLine at hordinary
  change m < v at hlt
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
  let ℓ := k - 3 - m
  by_cases hf : (2 ≤ a ∧ a + 1 ≤ ℓ ∧ ℓ < b) ∨ b < ℓ
  · let a' := if ℓ < b then a - 1 else b - 1
    refine ⟨a', ℓ, ?_, ?_⟩
    · unfold IsChordMove; dsimp [a', ℓ] at *; split <;> omega
    · apply hline <;> dsimp [a', ℓ] at * <;> (repeat' first | omega | split)
  -- If the left horizontal line is inaccessible, only the right line or
  -- the two exceptional source shapes remain.
  have hshape : (m ≤ 5 ∧ b < k + 2 - m) ∨
      (4 ≤ q ∧ a = 2 ∧ 7 ≤ b - a ∧ k + 2 - b ≤ 4 ∧ v = 6) ∨
      (4 ≤ q ∧ 2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4 ∧ a + (k + 2 - b) ≤ v ∧
        (5 ≤ q ∧ 4 ≤ a → 7 ≤ v) ∧ v = bandOffset q a 6 (k + 2 - b)) := by
    by_cases ho : v ≤ 5 ∨ v ≤ k - 5
    · rcases hordinary (by omega) ho with h | h | ⟨ha_eq, hb_lower, hb_bound, hleft, _⟩
      · omega
      · exact Or.inl (by omega)
      · have ha₂ := hleft hq
        omega
    · exact Or.inr (hexceptional hq (by omega) (by omega))
  by_cases hlow : m ≤ 5
  · let b' := k + 2 - m
    let a' := if b < b' then b - 1 else if b' = b - 1 then 1 else a - 1
    refine ⟨a', b', ?_, ?_⟩
    · unfold IsChordMove
      dsimp [a', b', ℓ] at *
      rcases hshape with h | h | h <;> (repeat' first | omega | split)
    · apply hline <;> dsimp [a', b', ℓ] at * <;>
        rcases hshape with h | h | h <;> (repeat' first | omega | split)
  rcases hshape with h | h | ⟨hq4, ha2, hd, hn, _, _, hvalue⟩
  · omega
  · omega
  · by_cases hbase : m < k - 5
    · exact ⟨ℓ, b - 1, by unfold IsChordMove; dsimp [ℓ]; omega,
        by apply hline <;> dsimp [ℓ] <;> omega⟩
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
