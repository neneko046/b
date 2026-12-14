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
  by_cases ho : m ≤ 5 ∨ m ≤ k - 5
  · let ℓ := k - 3 - m
    let r := k + 2 - m
    let b' := if (2 ≤ a ∧ a + 1 ≤ ℓ ∧ ℓ < b) ∨ b < ℓ then ℓ
      else if m ≤ 5 then r else b - 1
    let a' := if (2 ≤ a ∧ a + 1 ≤ ℓ ∧ ℓ < b) ∨ b < ℓ then
        if ℓ < b then a - 1 else b - 1
      else if m ≤ 5 then
        if b < r then b - 1 else if r = b - 1 then 1 else a - 1
      else ℓ
    have hw : IsChordMove k a b a' b' ∧ 1 ≤ a' ∧ 2 ≤ b' - a' ∧
        1 ≤ k + 2 - b' ∧ IsOrdinaryLevelLine k (q - 1) a' b' m := by
      unfold IsChordMove IsOrdinaryLevelLine
      dsimp [a', b', ℓ, r]
      by_cases hvord : v ≤ 5 ∨ v ≤ k - 5
      · rcases hordinary (by omega) hvord with h | h | ⟨_, _, _, hleft, _⟩
        · repeat' first | omega | split
        · repeat' first | omega | split
        · have := hleft hq
          repeat' first | omega | split
      · rcases hexceptional hq (by omega) (by omega) with h | h <;>
          (repeat' first | omega | split)
    exact ⟨a', b', hw.1, (orderedChordOffset_eq_ordinary_iff k (q - 1) a' b' m
      (by omega) hw.2.1 hw.2.2.1 hw.2.2.2.1 (by omega) ho).2 hw.2.2.2.2⟩
  rcases hexceptional hq (by omega) (by omega) with h | ⟨hq4, ha2, hd, hn, _, _, hvalue⟩
  · omega
  · have hres :=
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
