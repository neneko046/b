import CastleNim.Strip.Chord

namespace CastleNim.Strip.Chord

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
  by_cases ha2 : a = 2
  · subst a
    simp (disch := omega) [bandOffset, layerBandOffset, Stationary.bandOffset] at hle ⊢
    omega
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
    rcases he with rfl | rfl <;>
      simp (disch := omega) [bandOffset, layerBandOffset, stripBaseOffset,
        Stationary.bandOffset, transientRidgeOffset] at hle ⊢ <;>
      (repeat' first | omega | split at hle | split)
  rw [ite_eq_right he]
  by_cases ht : q - 1 ≤ a ∧ q + n ≤ 7
  · have hq' : q = 5 ∨ q = 6 := by omega
    rcases hq' with rfl | rfl <;>
      simp (disch := omega) [bandOffset, layerBandOffset, transientRidgeOffset] at hle ⊢ <;>
      (repeat' first | omega | split at hle | split)
  · have heval (q₀ a₀ n₀ : Int) (hq₀ : 4 ≤ q₀) (ha₀ : 2 ≤ a₀) (hn₀ : 1 ≤ n₀ ∧ n₀ ≤ 4)
        (ht' : ¬ (q₀ - 1 ≤ a₀ ∧ q₀ + n₀ ≤ 7)) :
        bandOffset q₀ a₀ 6 n₀ = a₀ + n₀ + n₀ % 2 + (if a₀ ≤ 4 ∧ n₀ ≤ 2 then 2 else 0) := by
      unfold bandOffset layerBandOffset Stationary.bandOffset
      simp (disch := omega) only [true_and, ite_eq_left, ite_eq_right]
    rw [heval q a n hq ha hn ht] at hle ⊢
    rw [heval (q - 1) (a - 1) (n + 1) (by omega) (by omega) (by omega) (by omega)]
    by_cases h1 : a ≤ 4 ∧ n ≤ 2 <;> by_cases h2 : a - 1 ≤ 4 ∧ n + 1 ≤ 2 <;>
      simp only [h1, h2, true_and, ite_true, ite_false] at hle ⊢ <;> omega

theorem ridge_bounds (q a n : Int)
    (hq : 4 ≤ q) (ha : 2 ≤ a) (hn : 1 ≤ n) (hn4 : n ≤ 4) :
    6 ≤ bandOffset q a 6 n ∧ a + n ≤ bandOffset q a 6 n ∧
      (5 ≤ q ∧ 4 ≤ a → 7 ≤ bandOffset q a 6 n) := by
  unfold Chord.bandOffset layerBandOffset Stationary.bandOffset transientRidgeOffset
  simp (disch := omega) only [true_and, ite_eq_left, ite_eq_right]
  repeat' first | omega | split

end CastleNim.Strip.Chord
