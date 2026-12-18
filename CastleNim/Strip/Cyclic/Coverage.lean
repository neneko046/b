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
  rw [hitsOffset_iff]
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
  · refine ⟨0, b - 1, by apply IsMove.of_snd <;> omega, ?_⟩
    rw [orderedOffset_zero_left k (q - 1) (b - 1) (by omega)]
    omega
  have hline (a' b' : ℤ) (ha' : 1 ≤ a') (hd' : 2 ≤ b' - a') (hn' : 1 ≤ k + 2 - b')
      (ho : m ≤ 5 ∨ m ≤ k - 5) (h : IsOrdinaryLevelLine k (q - 1) a' b' m) :
      orderedOffset k (q - 1) a' b' = m :=
    (orderedOffset_eq_ordinary_iff k (q - 1) a' b' m (by omega) ha' hd' hn' (by omega) ho).2 h
  simp only [isOrdinaryLevelLine_iff] at hline
  let b' := k - 3 - m
  by_cases hf : (2 ≤ a ∧ a + 1 ≤ b' ∧ b' < b) ∨ b < b'
  · let a' := if b' < b then a - 1 else b - 1
    refine ⟨a', b', ?_, ?_⟩
    · dsimp [a', b'] at *
      split
      · apply IsMove.of_fst <;> omega
      · apply IsMove.of_snd_swap <;> omega
    · apply hline <;> dsimp [a', b'] at * <;> omega
  by_cases ho : v ≤ 5 ∨ v ≤ k - 5
  · rcases hordinary (by omega) ho with h | h | ⟨ha_eq, hb_lower, hb_bound, hleft, _⟩
    · omega
    · exact ⟨b - 1, k + 2 - m, by apply IsMove.of_snd_swap <;> omega, by apply hline <;> omega⟩
    · have ha₂ := hleft hq
      omega
  rcases hexceptional hq (by omega) (by omega) with h | h
  · exact ⟨1, k + 2 - m, by apply IsMove.of_fst <;> omega, by apply hline <;> omega⟩
  · obtain ⟨hq4, ha2, hd, hn, _, _, hvalue⟩ := h
    by_cases hnear : m = k + 3 - b
    · exact ⟨1, b - 1, by apply IsMove.of_snd <;> omega, by apply hline <;> omega⟩
    by_cases hlow : m ≤ 5
    · exact ⟨a - 1, k + 2 - m, by apply IsMove.of_fst <;> omega, by apply hline <;> omega⟩
    by_cases hbase : m ≤ k - 5
    · exact ⟨k - 3 - m, b - 1, by apply IsMove.of_snd <;> omega, by apply hline <;> omega⟩
    have hres :=
      (ridge_residual_iff q a (k + 2 - b) m hq4 ha2
        (by omega) (by omega) (by omega)).1 (by omega)
    rcases hres with ⟨hleft, he⟩ | ⟨hleft, he⟩
    · refine ⟨2, b - 1, by apply IsMove.of_snd <;> omega, ?_⟩
      simpa only [orderedOffset_eq_bandOffset, show b - 1 - 2 = a + 3 by omega,
        show k + 2 - (b - 1) = k + 2 - b + 1 by omega] using he
    · refine ⟨a - 1, b - 1, by apply IsMove.of_snd <;> omega, ?_⟩
      simpa only [orderedOffset_eq_bandOffset, show b - 1 - (a - 1) = 6 by omega,
        show k + 2 - (b - 1) = k + 2 - b + 1 by omega] using he

end CastleNim.Strip.Cyclic
