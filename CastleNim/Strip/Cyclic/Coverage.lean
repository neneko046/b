module

public import CastleNim.Strip.Cyclic.LevelSets

/-!
# Cyclic offset coverage

Coverage of smaller offsets by legal transitions between layers.
-/

public section

namespace CastleNim.Strip.Cyclic

/-- A single witness rule for every layer transition, using the shared level geometry. -/
theorem hitsOffset_of_lt (k q a b m : ℤ) (hk : 5 ≤ k) (hq : 3 ≤ q)
    (hv : IsValidPair k a b) (hm : 0 ≤ m) (hlt : m < orderedOffset k q a b) :
    HitsOffset k q a b m := by
  simp only [isValidPair_iff] at hv
  let v := orderedOffset k q a b
  have hval : bandOffset q a (b - a) (k + 2 - b) = v :=
    (orderedOffset_eq_bandOffset k q a b).symm
  obtain ⟨⟨_, hzero⟩, hordinary, hexceptional⟩ :=
    bandOffset_level_cases k q a b v
      (by omega) (by omega) (by omega) (by omega) hval
  simp only [isOrdinaryLevelLine_iff] at hordinary
  change m < v at hlt
  have ha : 1 ≤ a := by omega
  by_cases hz : m = 0
  · rw [hitsOffset_iff]
    refine ⟨0, b - 1, by rw [Cyclic.isMove_iff]; omega, ?_⟩
    rw [orderedOffset_zero_left k (q - 1) (b - 1) (by omega)]
    omega
  have hline (a' b' : ℤ) (hmove : IsMove k a b a' b') (ha' : 1 ≤ a')
      (ho : m ≤ 5 ∨ m ≤ k - 5) (h : IsOrdinaryLevelLine k (q - 1) a' b' m) :
      HitsOffset k q a b m := by
    have := (Cyclic.isMove_iff k a b a' b').mp hmove
    exact (hitsOffset_iff k q a b m).mpr ⟨a', b', hmove,
      (orderedOffset_eq_ordinary_iff k (q - 1) a' b' m (by omega)
        ha' (by omega) (by omega) (by omega) ho).2 h⟩
  simp only [Cyclic.isMove_iff, isOrdinaryLevelLine_iff] at hline
  let b' := k - 3 - m
  by_cases hf : (2 ≤ a ∧ a + 1 ≤ b' ∧ b' < b) ∨ b < b'
  · let a' := if b' < b then a - 1 else b - 1
    apply hline a' b' <;> dsimp [a', b'] at * <;> omega
  -- If the first line is inaccessible, ordinary sources lie on the middle line.
  have hmiddle (ho : v ≤ 5 ∨ v ≤ k - 5) : v ≤ 5 ∧ b = k + 2 - v := by
    have := hordinary (by omega) ho
    omega
  -- All low labels now use the middle line, choosing its legal left endpoint.
  by_cases hlow : m ≤ 5
  · have hgeometry : (v ≤ 5 ∧ b = k + 2 - v) ∨
        (4 ≤ q ∧ 2 ≤ a ∧ 6 ≤ b - a ∧ k + 2 - b ≤ 4) := by
      by_cases ho : v ≤ 5 ∨ v ≤ k - 5
      · exact Or.inl (hmiddle ho)
      · have := hexceptional hq (by omega) (by omega)
        omega
    let y := k + 2 - m
    let x := if b < y then b - 1 else if y = b - 1 then 1 else a - 1
    apply hline x y <;> (try dsimp [x, y]) <;> omega
  · obtain ⟨hq4, ha2, hd, hn, _, _, hvalue⟩ :=
      (hexceptional hq (by omega) (by omega)).resolve_left (by omega)
    by_cases hbase : m ≤ k - 5
    · apply hline (k - 3 - m) (b - 1) <;> omega
    have hres :=
      (ridge_residual_iff q a (k + 2 - b) m hq4 ha2
        (by omega) (by omega) (by omega)).1 (by omega)
    rw [hitsOffset_iff]
    rcases hres with ⟨hleft, he⟩ | ⟨hleft, he⟩
    · refine ⟨2, b - 1, by rw [Cyclic.isMove_iff]; omega, ?_⟩
      simpa only [orderedOffset_eq_bandOffset, show b - 1 - 2 = a + 3 by omega,
        show k + 2 - (b - 1) = k + 2 - b + 1 by omega] using he
    · refine ⟨a - 1, b - 1, by rw [Cyclic.isMove_iff]; omega, ?_⟩
      simpa only [orderedOffset_eq_bandOffset, show b - 1 - (a - 1) = 6 by omega,
        show k + 2 - (b - 1) = k + 2 - b + 1 by omega] using he

end CastleNim.Strip.Cyclic
