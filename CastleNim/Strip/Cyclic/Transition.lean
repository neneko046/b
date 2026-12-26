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
  have hbounds := (isValidPair_iff ..).mp hv
  generalize hval : orderedOffset k q a b = v at hle ⊢
  have hsrc := (orderedOffset_eq_level_iff k q a b v
    (by omega) (by omega) (by omega) (by omega)).mp hval
  simp only [isOrdinaryLevelLine_iff] at hsrc
  have targetEq (u w : ℤ) (hmove : IsMove k a b u w) :=
    let hg := (isMove_iff k a b u w).mp hmove
    orderedOffset_eq_level_iff k (q - 1) u w m (by omega) (by omega) (by omega) (by omega)
  by_cases hz : m ≤ 0
  · rw [hitsOffset_iff]
    constructor
    · rintro ⟨u, w, hmove, he⟩
      have ht := (targetEq u w hmove).mp he
      rw [isMove_iff] at hmove
      omega
    · rintro ⟨hm, hlt⟩
      have hmove : IsMove k a b 0 (b - 1) := by rw [isMove_iff]; omega
      exact ⟨0, b - 1, hmove, (targetEq _ _ hmove).mpr (Or.inl ⟨by omega, rfl⟩)⟩
  rw [and_iff_right (show 0 ≤ m by omega)]
  have ha : 1 ≤ a := by omega
  by_cases hord : m ≤ 5 ∨ m ≤ k - 5
  · have hc := hitsOffset_ordinary_iff_intersections k (q - 1) a b m
      hv ha (by omega) (by omega) (Or.inr hord)
    dsimp only at hc
    rw [hc]
    rcases hsrc with h | h | h <;> omega
  · -- High labels can only come from the two exceptional candidates.
    rcases hsrc with h | h | ⟨_, _, hq4, hsrc⟩
    · omega
    · omega
    have hhit : HitsOffset k a b (orderedOffset k (q - 1)) m ↔
        (4 ≤ a ∧ orderedOffset k (q - 1) 2 (b - 1) = m) ∨
        (3 ≤ a ∧ orderedOffset k (q - 1) (a - 1) (b - 1) = m) := by
      have hcandidate (u w : ℤ) :
          (IsMove k a b u w ∧ orderedOffset k (q - 1) u w = m) ↔
            (w = b - 1 ∧ ((u = 2 ∧ 4 ≤ a) ∨ (u = a - 1 ∧ 3 ≤ a))) ∧
              orderedOffset k (q - 1) u w = m := by
        apply and_congr_left
        intro he
        constructor
        · intro hmove
          have ht := (targetEq u w hmove).mp he
          simp only [isOrdinaryLevelLine_iff] at ht
          rw [isMove_iff] at hmove
          omega
        · rw [isMove_iff]; omega
      simp only [hitsOffset_iff, hcandidate, or_and_right, and_assoc, exists_or,
        exists_eq_left]
    rw [hhit]
    rcases hsrc with hf | ⟨ha2, hd, hn, _, hvalue⟩
    · omega
    · rw [hvalue, orderedOffset_eq_bandOffset, orderedOffset_eq_bandOffset,
        show b - 1 - 2 = a + 3 by omega, show b - 1 - (a - 1) = 6 by omega,
        show k + 2 - (b - 1) = k + 2 - b + 1 by omega]
      exact (ridge_residual_iff q a (k + 2 - b) m hq4 ha2
        (by omega) (by omega) (by omega)).symm

end CastleNim.Strip.Cyclic
