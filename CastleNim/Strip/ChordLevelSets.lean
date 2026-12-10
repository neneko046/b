import CastleNim.Strip.Ridge

namespace CastleNim.Strip.Chord

-- The three ordinary label lines and the high exceptional floor or ridge.
theorem bandOffset_level_cases (k q a b v : Int)
    (hq : 2 ≤ q) (ha : 0 ≤ a) (hd : 2 ≤ b - a) (hn : 1 ≤ k + 2 - b)
    (hval : bandOffset q a (b - a) (k + 2 - b) = v) :
    (0 ≤ v ∧ (v = 0 ↔ a = 0)) ∧
    (0 < v → (v ≤ 5 ∨ v ≤ k - 5) →
      b = k - 3 - v ∨
        (v ≤ 5 ∧ b = k + 2 - v ∧ (k - 3 - v ≤ a ∨ a = 1 ∧ 3 ≤ q)) ∨
        (a = k - 3 - v ∧ k + 3 - v ≤ b ∧ k - 3 ≤ b ∧
          (3 ≤ q → 2 ≤ a) ∧ (4 ≤ q ∧ v ≤ 5 → 3 ≤ a ∧ k + 4 - v ≤ b))) ∧
    (3 ≤ q → 6 ≤ v → k - 5 < v →
      (4 ≤ q ∧ a = 2 ∧ 7 ≤ b - a ∧ k + 2 - b ≤ 4 ∧ v = 6) ∨
        (4 ≤ q ∧ 2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4 ∧ a + (k + 2 - b) ≤ v ∧
          (5 ≤ q ∧ 4 ≤ a → 7 ≤ v) ∧ v = bandOffset q a 6 (k + 2 - b))) := by
  by_cases hr : 4 ≤ q ∧ 2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4
  · obtain ⟨hq4, ha2, hd6, hn4⟩ := hr
    have hridge := ridge_bounds q a (k + 2 - b) hq4 ha2 hn hn4
    rw [hd6] at hval
    rw [hval] at hridge
    obtain ⟨hv6, hsum, hhigh⟩ := hridge
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    intro _ _ _
    exact Or.inr ⟨hq4, ha2, hd6, hn4, hsum, hhigh, hval.symm⟩
  · have ht : ¬ (4 ≤ q ∧ q - 1 ≤ a ∧ b - a = 6 ∧ q + (k + 2 - b) ≤ 7) := by omega
    unfold Chord.bandOffset layerBandOffset at hval
    rw [ite_eq_right ht] at hval
    unfold stripBaseOffset Stationary.bandOffset at hval
    repeat' split at hval
    all_goals
      refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
      · intro _ _
        omega
      · intro _ _ _
        omega

end CastleNim.Strip.Chord
