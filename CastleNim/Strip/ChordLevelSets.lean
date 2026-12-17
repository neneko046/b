import CastleNim.Strip.Ridge

namespace CastleNim.Strip.Chord

/-- Three geometric lines supporting ordinary positive labels. -/
def IsOrdinaryLevelLine (k q a b v : Int) : Prop :=
  b = k - 3 - v ∨
  (v ≤ 5 ∧ b = k + 2 - v ∧ (k - 3 - v ≤ a ∨ a = 1 ∧ 3 ≤ q)) ∨
  (a = k - 3 - v ∧ k + 3 - v ≤ b ∧ k - 3 ≤ b ∧
    (3 ≤ q → 2 ≤ a) ∧ (4 ≤ q ∧ v ≤ 5 → 3 ≤ a ∧ k + 4 - v ≤ b))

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
  unfold IsOrdinaryLevelLine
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
  obtain ⟨⟨hv, hz⟩, ho, he⟩ := bandOffset_level_cases k q a b v hq ha hd hn hval
  by_cases hzero : v = 0
  · exact Or.inl ⟨hzero, hz.mp hzero⟩
  · by_cases hord : v ≤ 5 ∨ v ≤ k - 5
    · exact Or.inr (Or.inl ⟨by omega, by omega, hord, ho (by omega) hord⟩)
    · by_cases hq3 : 3 ≤ q
      · have h := he hq3 (by omega) (by omega)
        refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩))
        omega
      · have hq2 : q = 2 := by omega
        have ha1 : 1 ≤ a := by omega
        subst q
        unfold Chord.bandOffset layerBandOffset at hval
        rw [ite_eq_left (by omega)] at hval
        unfold stripBaseOffset at hval
        refine Or.inr (Or.inr (Or.inl ?_))
        split at hval <;> omega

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
