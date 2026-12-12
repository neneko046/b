import CastleNim.Strip.Chord

namespace CastleNim.Strip.Chord

/-- Number of diagonal steps to the nearest boundary face. -/
def ridgeDistance (q a n : Int) : Int := min (q - 4) (min (a - 2) (4 - n))

/-- The invariant sum and parity of the distance determine the ridge label. -/
def ridgeDistanceValue (s t : Int) : Int :=
  if 7 ≤ s then s + t % 2
  else if t = 0 then 6 else 7 + (t - 1) % 2

theorem bandOffset_eq_ridgeDistance (q a n : Int) (hq : 4 ≤ q) (ha : 2 ≤ a)
    (hn : 1 ≤ n ∧ n ≤ 4) :
    bandOffset q a 6 n = ridgeDistanceValue (a + n) (ridgeDistance q a n) := by
  rcases (show q = 4 ∨ q = 5 ∨ q = 6 ∨ 7 ≤ q by omega) with rfl | rfl | rfl | hq7 <;>
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ 6 ≤ a by omega) with
      rfl | rfl | rfl | rfl | ha6 <;>
    simp (disch := omega) [bandOffset, layerBandOffset, transientRidgeOffset,
      Stationary.bandOffset, ridgeDistance, ridgeDistanceValue,
      Int.min_eq_left, Int.min_eq_right] <;> omega

private theorem ridge_floor (q a n : Int) (hq : 4 ≤ q) (ha : 4 ≤ a)
    (hn : 1 ≤ n ∧ n ≤ 4) :
    bandOffset (q - 1) 2 (a + 3) (n + 1) =
      if q = 4 ∨ n = 4 then a + n - 1 else max 6 (a + n - 1) := by
  by_cases hq4 : q = 4 <;> by_cases hn4 : n = 4 <;>
    simp (disch := omega) [bandOffset, layerBandOffset, stripBaseOffset,
      Stationary.bandOffset, hq4, hn4] <;> omega

/-- In the residual label range at or below the source ridge value,
    the two candidates hit precisely the strictly smaller labels. -/
theorem ridge_residual_iff (q a n m : Int) (hq : 4 ≤ q)
    (ha : 2 ≤ a) (hn : 1 ≤ n ∧ n ≤ 4) (hm : 6 ≤ m ∧ a + n - 1 ≤ m)
    (hle : m ≤ bandOffset q a 6 n) :
    m < bandOffset q a 6 n ↔
      (4 ≤ a ∧ bandOffset (q - 1) 2 (a + 3) (n + 1) = m) ∨
      (3 ≤ a ∧ bandOffset (q - 1) (a - 1) 6 (n + 1) = m) := by
  rw [bandOffset_eq_ridgeDistance q a n hq ha hn] at hle ⊢
  by_cases ha2 : a = 2
  · have ht : ridgeDistance q a n = 0 := by unfold ridgeDistance; omega
    rw [ht] at hle ⊢
    simp (disch := omega) [ridgeDistanceValue, ha2] at hle ⊢ <;> omega
  have ha3 : 3 ≤ a := by omega
  have hfloor : (4 ≤ a ∧ bandOffset (q - 1) 2 (a + 3) (n + 1) = m) ↔
      (4 ≤ a ∧ (if q = 4 ∨ n = 4 then a + n - 1 else max 6 (a + n - 1)) = m) := by
    by_cases ha4 : 4 ≤ a
    · rw [ridge_floor q a n hq ha4 hn]
    · simp [ha4]
  rw [hfloor]
  simp only [ha3, true_and]
  by_cases he : q = 4 ∨ n = 4
  · rw [ite_eq_left he]
    have ht : ridgeDistance q a n = 0 := by unfold ridgeDistance; omega
    rw [ht] at hle ⊢
    have hdiag : bandOffset (q - 1) (a - 1) 6 (n + 1) =
        if q = 4 then n + 2 else 6 := by
      rcases he with rfl | rfl <;>
        simp (disch := omega) [bandOffset, layerBandOffset, stripBaseOffset,
          Stationary.bandOffset] <;> (repeat' first | omega | split)
    rw [hdiag]
    simp (disch := omega) [ridgeDistanceValue] at hle ⊢
    (repeat' first | omega | split at hle | split)
  rw [ite_eq_right he, bandOffset_eq_ridgeDistance (q - 1) (a - 1) (n + 1)
    (by omega) (by omega) (by omega)]
  have ht : ridgeDistance (q - 1) (a - 1) (n + 1) = ridgeDistance q a n - 1 := by
    unfold ridgeDistance; omega
  have hp : 1 ≤ ridgeDistance q a n := by unfold ridgeDistance; omega
  have hleft : a = 3 → ridgeDistance q a n = 1 := by unfold ridgeDistance; omega
  rw [ht, show a - 1 + (n + 1) = a + n by omega]
  generalize hd : ridgeDistance q a n = t at *
  by_cases hs : 7 ≤ a + n <;> by_cases ht1 : t = 1 <;>
    simp (disch := omega) [ridgeDistanceValue, hs, ht1] at hle ⊢ <;> omega

theorem ridge_bounds (q a n : Int)
    (hq : 4 ≤ q) (ha : 2 ≤ a) (hn : 1 ≤ n) (hn4 : n ≤ 4) :
    6 ≤ bandOffset q a 6 n ∧ a + n ≤ bandOffset q a 6 n ∧
      (5 ≤ q ∧ 4 ≤ a → 7 ≤ bandOffset q a 6 n) := by
  rw [bandOffset_eq_ridgeDistance q a n hq ha ⟨hn, hn4⟩]
  have ht : 0 ≤ ridgeDistance q a n := by unfold ridgeDistance; omega
  have hp : 5 ≤ q → 4 ≤ a → n < 4 → 1 ≤ ridgeDistance q a n := by
    unfold ridgeDistance; omega
  unfold ridgeDistanceValue
  repeat' first | omega | split

end CastleNim.Strip.Chord
