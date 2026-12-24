module

public import CastleNim.Strip.Cyclic.LevelSets

/-!
# Cyclic offset transitions

Characterization of successor labels up to the source offset.
-/

public section

namespace CastleNim.Strip.Cyclic

/-- Below or at the source, the reachable labels are precisely its nonnegative predecessors. -/
theorem hitsOffset_iff_of_le (k q a b m : ℤ) (hq : 3 ≤ q)
    (hv : IsValidPair k a b) (hle : m ≤ orderedOffset k q a b) :
    HitsOffset k a b (orderedOffset k (q - 1)) m ↔ 0 ≤ m ∧ m < orderedOffset k q a b := by
  simp only [isValidPair_iff] at hv
  generalize hval : orderedOffset k q a b = v at hle ⊢
  rw [orderedOffset_eq_bandOffset] at hval
  obtain ⟨⟨_, hzero⟩, hordinary, hexceptional⟩ :=
    bandOffset_level_cases k q a b v (by omega) (by omega) (by omega) (by omega) hval
  have targetCases (a' b' : ℤ) (hmove : IsMove k a b a' b')
      (he : orderedOffset k (q - 1) a' b' = m) :=
    let hg := (Cyclic.isMove_iff k a b a' b').mp hmove
    bandOffset_level_cases k (q - 1) a' b' m
      (by omega) (by omega) (by omega) (by omega)
      ((orderedOffset_eq_bandOffset k (q - 1) a' b').symm.trans he)
  by_cases hz : m ≤ 0
  · constructor
    · rintro hhit
      obtain ⟨a', b', hmove, he⟩ := (hitsOffset_iff k a b (orderedOffset k (q - 1)) m).mp hhit
      have ⟨hnonneg', hzero'⟩ := (targetCases a' b' hmove he).1
      rw [Cyclic.isMove_iff] at hmove
      omega
    · rintro ⟨hm, hlt⟩
      exact (hitsOffset_iff k a b (orderedOffset k (q - 1)) m).mpr
        ⟨0, b - 1, by rw [Cyclic.isMove_iff]; omega,
          (orderedOffset_zero_left k (q - 1) (b - 1) (by omega)).trans (by omega)⟩
  rw [and_iff_right (show 0 ≤ m by omega)]
  have ha : 1 ≤ a := by omega
  by_cases hord : m ≤ 5 ∨ m ≤ k - 5
  · -- The same source geometry controls exclusion and all three ordinary witness lines.
    have hsrc : ((v ≤ 5 ∨ v ≤ k - 5) ∧ IsOrdinaryLevelLine k q a b v) ∨
        (6 ≤ v ∧ k - 5 < v ∧ 4 ≤ q ∧ 2 ≤ a ∧ 6 ≤ b - a ∧
          k + 2 - b ≤ 4 ∧ (5 < m → b - a = 6)) := by
      by_cases ho : v ≤ 5 ∨ v ≤ k - 5
      · exact Or.inl ⟨ho, hordinary (by omega) ho⟩
      · have := hexceptional hq (by omega) (by omega)
        omega
    simp only [isOrdinaryLevelLine_iff] at hsrc
    constructor
    · intro hhit
      obtain ⟨a', b', hmove, he⟩ := (hitsOffset_iff k a b (orderedOffset k (q - 1)) m).mp hhit
      obtain ⟨⟨_, hzero'⟩, hline, _⟩ := targetCases a' b' hmove he
      have hline' := hline (by omega) hord
      simp only [Cyclic.isMove_iff] at hmove
      simp only [isOrdinaryLevelLine_iff] at hline'
      clear hordinary hexceptional hval he hline targetCases
      omega
    · intro hlt
      have hitLine (a' b' : ℤ) (hmove : IsMove k a b a' b') (ha' : 1 ≤ a')
          (h : IsOrdinaryLevelLine k (q - 1) a' b' m) :
          HitsOffset k a b (orderedOffset k (q - 1)) m := by
        have := (Cyclic.isMove_iff k a b a' b').mp hmove
        exact (hitsOffset_iff k a b (orderedOffset k (q - 1)) m).mpr ⟨a', b', hmove,
          (orderedOffset_eq_ordinary_iff k (q - 1) a' b' m (by omega)
            ha' (by omega) (by omega) (by omega) hord).2 h⟩
      simp only [Cyclic.isMove_iff, isOrdinaryLevelLine_iff] at hitLine
      let x := k - 3 - m
      by_cases hf : (2 ≤ a ∧ a + 1 ≤ x ∧ x < b) ∨ b < x
      · apply hitLine (if x < b then a - 1 else b - 1) x <;> dsimp [x] at * <;> omega
      by_cases hlow : m ≤ 5
      · let y := k + 2 - m
        apply hitLine (if b < y then b - 1 else if y = b - 1 then 1 else a - 1) y <;>
          dsimp [x, y] at * <;> omega
      · apply hitLine x (b - 1) <;> dsimp [x] at * <;> omega
  · -- High labels can only come from the two exceptional candidates.
    have hsrc := hexceptional hq (by omega) (by omega)
    have hhit : HitsOffset k a b (orderedOffset k (q - 1)) m ↔
        (4 ≤ a ∧ orderedOffset k (q - 1) 2 (b - 1) = m) ∨
        (3 ≤ a ∧ orderedOffset k (q - 1) (a - 1) (b - 1) = m) := by
      rw [hitsOffset_iff]
      constructor
      · rintro ⟨a', b', hmove, he⟩
        have htarget := (targetCases a' b' hmove he).2.2 (by omega) (by omega) (by omega)
        rw [Cyclic.isMove_iff] at hmove
        have hcases : (a' = 2 ∧ b' = b - 1 ∧ 4 ≤ a) ∨
            (a' = a - 1 ∧ b' = b - 1 ∧ 3 ≤ a) := by omega
        rcases hcases with ⟨rfl, rfl, hleft⟩ | ⟨rfl, rfl, hleft⟩
        · exact Or.inl ⟨hleft, he⟩
        · exact Or.inr ⟨hleft, he⟩
      · rintro (⟨hleft, he⟩ | ⟨hleft, he⟩)
        · exact ⟨2, b - 1, by rw [Cyclic.isMove_iff]; omega, he⟩
        · exact ⟨a - 1, b - 1, by rw [Cyclic.isMove_iff]; omega, he⟩
    rw [hhit]
    rcases hsrc with hf | ⟨hq4, ha2, hd, hn, _, _, hvalue⟩
    · omega
    · rw [hvalue, orderedOffset_eq_bandOffset, orderedOffset_eq_bandOffset,
        show b - 1 - 2 = a + 3 by omega, show b - 1 - (a - 1) = 6 by omega,
        show k + 2 - (b - 1) = k + 2 - b + 1 by omega]
      exact (ridge_residual_iff q a (k + 2 - b) m hq4 ha2
        (by omega) (by omega) (by omega)).symm

end CastleNim.Strip.Cyclic
