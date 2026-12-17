import CastleNim.Strip.Ridge

namespace CastleNim.Strip.Chord

/-- Three geometric lines supporting ordinary positive labels. -/
def IsOrdinaryLevelLine (k q a b v : Int) : Prop :=
  b = k - 3 - v ∨
  (v ≤ 5 ∧ b = k + 2 - v ∧ (k - 3 - v ≤ a ∨ a = 1 ∧ 3 ≤ q)) ∨
  (a = k - 3 - v ∧ k + 3 - v ≤ b ∧ k - 3 ≤ b ∧
    (3 ≤ q → 2 ≤ a) ∧ (4 ≤ q ∧ v ≤ 5 → 3 ≤ a ∧ k + 4 - v ≤ b))

theorem bandOffset_level_geometry (k q a b v : Int)
    (hq : 2 ≤ q) (ha : 0 ≤ a) (hd : 2 ≤ b - a) (hn : 1 ≤ k + 2 - b)
    (hval : bandOffset q a (b - a) (k + 2 - b) = v) :
    (v = 0 ∧ a = 0) ∨
    (1 ≤ a ∧ 0 < v ∧ (v ≤ 5 ∨ v ≤ k - 5) ∧ IsOrdinaryLevelLine k q a b v) ∨
    (q = 2 ∧ a = 1 ∧ 6 ≤ v ∧ v = k - 4) ∨
    (4 ≤ q ∧ 6 ≤ v ∧ k - 5 < v ∧ 2 ≤ a ∧ k + 2 - b ≤ 4 ∧
      ((a = 2 ∧ 7 ≤ b - a ∧ v = 6) ∨
       (b - a = 6 ∧ a + (k + 2 - b) ≤ v ∧
        (5 ≤ q ∧ 4 ≤ a → 7 ≤ v) ∧ v = bandOffset q a 6 (k + 2 - b)))) := by
  unfold IsOrdinaryLevelLine
  by_cases hr : 4 ≤ q ∧ 2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4
  · obtain ⟨hq4, ha2, hd6, hn4⟩ := hr
    have hridge := ridge_bounds q a (k + 2 - b) hq4 ha2 hn hn4
    rw [hd6] at hval
    rw [hval] at hridge
    exact Or.inr (Or.inr (Or.inr
      ⟨hq4, hridge.1, by omega, ha2, hn4,
        Or.inr ⟨hd6, hridge.2.1, hridge.2.2, hval.symm⟩⟩))
  · have ht : ¬ (4 ≤ q ∧ q - 1 ≤ a ∧ b - a = 6 ∧ q + (k + 2 - b) ≤ 7) := by omega
    unfold Chord.bandOffset layerBandOffset at hval
    rw [ite_eq_right ht] at hval
    unfold stripBaseOffset Stationary.bandOffset at hval
    by_cases hz : v = 0
    · refine Or.inl ⟨hz, ?_⟩
      repeat' split at hval <;> omega
    · by_cases ho : v ≤ 5 ∨ v ≤ k - 5
      · refine Or.inr (Or.inl ?_)
        repeat' split at hval <;> omega
      · by_cases hq2 : q = 2
        · refine Or.inr (Or.inr (Or.inl ?_))
          repeat' split at hval <;> omega
        · have hf : 4 ≤ q ∧ 6 ≤ v ∧ k - 5 < v ∧ 2 ≤ a ∧
              k + 2 - b ≤ 4 ∧ a = 2 ∧ 7 ≤ b - a ∧ v = 6 := by
            repeat' split at hval <;> omega
          exact Or.inr (Or.inr (Or.inr
            ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, Or.inl hf.2.2.2.2.2⟩))

-- The three ordinary label lines and the high exceptional floor or ridge.
theorem bandOffset_level_cases (k q a b v : Int)
    (hq : 2 ≤ q) (ha : 0 ≤ a) (hd : 2 ≤ b - a) (hn : 1 ≤ k + 2 - b)
    (hval : bandOffset q a (b - a) (k + 2 - b) = v) :
    (0 ≤ v ∧ (v = 0 ↔ a = 0)) ∧
    (0 < v → (v ≤ 5 ∨ v ≤ k - 5) →
      IsOrdinaryLevelLine k q a b v) ∧
    (3 ≤ q → 6 ≤ v → k - 5 < v →
      (4 ≤ q ∧ a = 2 ∧ 7 ≤ b - a ∧ k + 2 - b ≤ 4 ∧ v = 6) ∨
      (4 ≤ q ∧ 2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4 ∧ a + (k + 2 - b) ≤ v ∧
        (5 ≤ q ∧ 4 ≤ a → 7 ≤ v) ∧ v = bandOffset q a 6 (k + 2 - b))) := by
  have h := bandOffset_level_geometry k q a b v hq ha hd hn hval
  unfold IsOrdinaryLevelLine at h ⊢
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
  · intro _ _
    omega
  · intro _ _ _
    omega

/-- The ordinary positive labels are exactly the three geometric level lines. -/
theorem orderedChordOffset_eq_ordinary_iff (k q a b v : Int)
    (hq : 2 ≤ q) (ha : 1 ≤ a) (hd : 2 ≤ b - a) (hn : 1 ≤ k + 2 - b)
    (hv : 0 < v) (ho : v ≤ 5 ∨ v ≤ k - 5) :
    orderedChordOffset k q a b = v ↔ IsOrdinaryLevelLine k q a b v := by
  constructor
  · intro h
    rw [orderedChordOffset_eq_bandOffset] at h
    exact (bandOffset_level_cases k q a b v hq (by omega) hd hn h).2.1 hv ho
  · intro h
    unfold IsOrdinaryLevelLine at h
    rcases h with h | ⟨hv5, hb, hleft | ⟨ha1, hq3⟩⟩ | ⟨haeq, hb_lower, hb_bound, hq3, hq4⟩ <;>
      unfold orderedChordOffset layerBandOffset stripBaseOffset Stationary.bandOffset <;>
      simp (disch := omega) only [ite_eq_left, ite_eq_right, Int.max_eq_left, Int.max_eq_right] <;>
      (repeat' first | contradiction | omega | split)

end CastleNim.Strip.Chord
