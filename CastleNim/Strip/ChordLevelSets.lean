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
    rcases h with h | ⟨hv5, hb, hleft | ⟨ha1, hq3⟩⟩ | ⟨haeq, hb, hb', hq3, hq4⟩
    · rw [orderedChordOffset_eq_margin_sub_five k q a b ha (by omega)]
      omega
    · rw [orderedChordOffset_eq_margin_of_gap_le_five k q a b ha (by omega) (by omega)]
      omega
    · rw [ha1, orderedChordOffset_one_left k q b (by omega) hq3]
      omega
    · by_cases hq' : q ≤ 3
      · have ha' : q - 1 ≤ a := by omega
        unfold orderedChordOffset layerBandOffset stripBaseOffset
        rw [ite_eq_left ⟨hq', ha'⟩, ite_eq_left (by omega), Int.max_eq_left (by omega)]
        omega
      · rw [orderedChordOffset_eq_left_label k q a b (hq3 (by omega)) (by omega)
          (by omega) (by omega) (by omega)]
        omega

/-- Below or at an ordinary source label, a legal successor ray meets a
    positive target level line exactly when the target label is strictly smaller. -/
theorem ordinaryLevelLine_intersection_iff (k q a b v m : Int)
    (hq : 3 ≤ q) (ha : 1 ≤ a) (hd : 2 ≤ b - a) (hn : 1 ≤ k + 2 - b)
    (hm : 0 < m) (hle : m ≤ v) (hv : IsOrdinaryLevelLine k q a b v) :
    (∃ x y, IsChordMove k a b x y ∧ 1 ≤ x ∧
      IsOrdinaryLevelLine k (q - 1) x y m) ↔ m < v := by
  constructor
  · rintro ⟨x, y, hmove, hx, ht⟩
    by_cases he : m = v
    · subst m
      unfold IsChordMove at hmove
      unfold IsOrdinaryLevelLine at hv ht
      rcases hv with hv | hv | hv <;> rcases ht with ht | ht | ht <;> omega
    · omega
  · intro hlt
    unfold IsOrdinaryLevelLine at hv
    rcases hv with hv | hv | ⟨haeq, hb, hb', hleft, _⟩
    · refine ⟨b - 1, k - 3 - m, ?_, by omega, ?_⟩
      · unfold IsChordMove; omega
      · unfold IsOrdinaryLevelLine; omega
    · refine ⟨b - 1, k + 2 - m, ?_, by omega, ?_⟩
      · unfold IsChordMove; omega
      · unfold IsOrdinaryLevelLine; omega
    · have ha2 := hleft hq
      refine ⟨a - 1, k - 3 - m, ?_, by omega, ?_⟩
      · unfold IsChordMove; omega
      · unfold IsOrdinaryLevelLine; omega

/-- Ordinary low labels of an exceptional source are reached on the same
    three geometric level lines. The top residual range is handled by the ridge. -/
theorem exceptionalLevelLine_intersection (k q a b m : Int)
    (hq : 4 ≤ q) (ha : 2 ≤ a) (hn : 1 ≤ k + 2 - b ∧ k + 2 - b ≤ 4)
    (hm : 0 < m)
    (hs : (a = 2 ∧ 7 ≤ b - a ∧ m ≤ 5) ∨
      (b - a = 6 ∧ (m ≤ 5 ∨ m < k - 5))) :
    ∃ x y, IsChordMove k a b x y ∧ 1 ≤ x ∧
      IsOrdinaryLevelLine k (q - 1) x y m := by
  unfold IsOrdinaryLevelLine
  by_cases hl : m < k - 3 - a
  · refine ⟨a - 1, k - 3 - m, ?_, by omega, ?_⟩
    · unfold IsChordMove; omega
    · omega
  rcases hs with ⟨ha2, hd, hm5⟩ | ⟨hd, hm'⟩
  · refine ⟨1, k + 2 - m, ?_, by omega, ?_⟩
    · unfold IsChordMove; omega
    · omega
  by_cases hnear : m = k + 3 - b
  · refine ⟨1, b - 1, ?_, by omega, ?_⟩
    · unfold IsChordMove; omega
    · omega
  by_cases hlow : m ≤ 5
  · refine ⟨a - 1, k + 2 - m, ?_, by omega, ?_⟩
    · unfold IsChordMove; omega
    · omega
  refine ⟨k - 3 - m, b - 1, ?_, by omega, ?_⟩
  · unfold IsChordMove; omega
  · omega

end CastleNim.Strip.Chord
