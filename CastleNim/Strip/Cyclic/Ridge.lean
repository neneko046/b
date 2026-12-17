module

public import CastleNim.Strip.Cyclic.Basic

/-!
# Ridge

Distance and residual offset identities for the exceptional ridge.
-/

@[expose] public section

namespace CastleNim.Strip.Cyclic

/-- Number of diagonal steps to the nearest boundary face. -/
def ridgeDistance (q a n : ℤ) : ℤ := min (q - 4) (min (a - 2) (4 - n))

/-- The invariant sum and parity of the distance determine the ridge label. -/
def ridgeDistanceValue (s t : ℤ) : ℤ :=
  if 7 ≤ s then s + t % 2
  else if t = 0 then 6 else 7 + (t - 1) % 2

theorem bandOffset_eq_ridgeDistance (q a n : ℤ) (hq : 4 ≤ q) (ha : 2 ≤ a)
    (hn : 1 ≤ n ∧ n ≤ 4) :
    bandOffset q a 6 n = ridgeDistanceValue (a + n) (ridgeDistance q a n) := by
  rcases (show q = 4 ∨ q = 5 ∨ q = 6 ∨ 7 ≤ q by omega) with rfl | rfl | rfl | hq7 <;>
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl | rfl <;>
    simp (disch := omega) [bandOffset, layerBandOffset, transientRidgeOffset,
      Stationary.bandOffset, ridgeDistance, ridgeDistanceValue,
      Int.min_eq_left, Int.min_eq_right] <;> (repeat' first | omega | split)

-- Above the ordinary range, the floor can contribute only the small label six.
private theorem ridge_floor_iff (q a n m : ℤ) (hq : 4 ≤ q) (hn : 1 ≤ n ∧ n ≤ 4)
    (hm : 6 ≤ m ∧ a + n ≤ m) :
    (4 ≤ a ∧ bandOffset (q - 1) 2 (a + 3) (n + 1) = m) ↔
      (4 ≤ a ∧ 5 ≤ q ∧ n < 4 ∧ m = 6 ∧ a + n ≤ 6) := by
  by_cases ha : 4 ≤ a
  · simp (disch := omega) [bandOffset, layerBandOffset, stripBaseOffset, Stationary.bandOffset, ha]
    repeat' first | omega | split
  · simp [ha]

/-- In the residual label range at or below the source ridge value,
    the two candidates hit precisely the strictly smaller labels. -/
theorem ridge_residual_iff (q a n m : ℤ) (hq : 4 ≤ q)
    (ha : 2 ≤ a) (hn : 1 ≤ n ∧ n ≤ 4) (hm : 6 ≤ m ∧ a + n ≤ m)
    (hle : m ≤ bandOffset q a 6 n) :
    m < bandOffset q a 6 n ↔
      (4 ≤ a ∧ bandOffset (q - 1) 2 (a + 3) (n + 1) = m) ∨
      (3 ≤ a ∧ bandOffset (q - 1) (a - 1) 6 (n + 1) = m) := by
  rw [bandOffset_eq_ridgeDistance q a n hq ha hn] at hle ⊢
  rw [ridge_floor_iff q a n m hq hn hm]
  by_cases hi : 5 ≤ q ∧ 3 ≤ a ∧ n < 4
  · have ht : ridgeDistance (q - 1) (a - 1) (n + 1) = ridgeDistance q a n - 1 := by
      unfold ridgeDistance; omega
    have hp : 1 ≤ ridgeDistance q a n := by unfold ridgeDistance; omega
    have hleft : a = 3 → ridgeDistance q a n = 1 := by unfold ridgeDistance; omega
    rw [bandOffset_eq_ridgeDistance (q - 1) (a - 1) (n + 1)
      (by omega) (by omega) (by omega), ht, show a - 1 + (n + 1) = a + n by omega]
    generalize hd : ridgeDistance q a n = t at *
    by_cases hs : 7 ≤ a + n <;> by_cases ht1 : t = 1 <;>
      simp (disch := omega) [ridgeDistanceValue, hs, ht1] at hle ⊢ <;> omega
  · have ht : ridgeDistance q a n = 0 := by unfold ridgeDistance; omega
    rw [ht] at hle ⊢
    have hface : a = 2 ∨ q = 4 ∨ n = 4 := by omega
    rcases hface with rfl | rfl | rfl <;>
      simp (disch := omega) [ridgeDistanceValue, bandOffset, layerBandOffset,
        stripBaseOffset, Stationary.bandOffset] at hle ⊢ <;>
      (repeat' first | omega | split at hle | split)

theorem ridge_bounds (q a n : ℤ)
    (hq : 4 ≤ q) (ha : 2 ≤ a) (hn : 1 ≤ n) (hn4 : n ≤ 4) :
    6 ≤ bandOffset q a 6 n ∧ a + n ≤ bandOffset q a 6 n ∧
      (5 ≤ q ∧ 4 ≤ a → 7 ≤ bandOffset q a 6 n) := by
  rw [bandOffset_eq_ridgeDistance q a n hq ha ⟨hn, hn4⟩]
  have ht : 0 ≤ ridgeDistance q a n := by unfold ridgeDistance; omega
  have hp : 5 ≤ q → 4 ≤ a → n < 4 → 1 ≤ ridgeDistance q a n := by
    unfold ridgeDistance; omega
  unfold ridgeDistanceValue
  repeat' first | omega | split

end CastleNim.Strip.Cyclic
