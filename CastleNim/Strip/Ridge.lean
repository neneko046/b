import CastleNim.Strip.Chord

namespace CastleNim.Strip.Chord

/-- The ridge excess has only three opening corrections to the stationary bit. -/
def ridgeExcess (q a n : Int) : Int :=
  if q = 4 then max 0 (6 - a - n)
  else if q = 5 ∧ 4 ≤ a ∧ n ≤ 2 then max 1 (7 - a - n)
  else if q = 6 ∧ 5 ≤ a ∧ n = 1 then (if a = 5 then 2 else 0)
  else n % 2 + (if a ≤ 4 ∧ n ≤ 2 then 2 else 0)

theorem bandOffset_ridge_eq_add (q a n : Int) (hq : 4 ≤ q) (ha : 2 ≤ a)
    (hn : 1 ≤ n ∧ n ≤ 4) :
    bandOffset q a 6 n = a + n + ridgeExcess q a n := by
  by_cases h4 : q = 4 <;> by_cases h5 : q = 5 <;> by_cases h6 : q = 6 <;>
    simp (disch := omega) only [bandOffset, layerBandOffset, transientRidgeOffset,
      Stationary.bandOffset, ridgeExcess, ite_eq_left, ite_eq_right, true_and] <;>
    (repeat' first | omega | split)

/-- The residual mex is determined by the diagonal label relative to the floor. -/
private theorem ridgeInterior (q a n : Int) (hq : 5 ≤ q) (ha : 3 ≤ a)
    (hn : 1 ≤ n ∧ n ≤ 3) :
    let L := max 6 (a + n - 1)
    let D := a + n + ridgeExcess (q - 1) (a - 1) (n + 1)
    L ≤ D ∧ D ≤ L + 2 ∧ (a = 3 → D = L) ∧
      a + n + ridgeExcess q a n = L + (if D = L + 1 then 2 else 1) := by
  dsimp only
  rcases (show q = 5 ∨ q = 6 ∨ q = 7 ∨ 8 ≤ q by omega) with rfl | rfl | rfl | hq8 <;>
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl <;>
    rcases (show a = 3 ∨ a = 4 ∨ a = 5 ∨ 6 ≤ a by omega) with rfl | rfl | rfl | ha6 <;>
    simp (disch := omega) [ridgeExcess] <;> omega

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
    have hsrc : bandOffset q a 6 n = max 6 (a + n) := by
      rw [bandOffset_ridge_eq_add q a n hq ha hn]
      rcases he with rfl | rfl <;>
        simp (disch := omega) [ridgeExcess] <;> omega
    have hdiag : bandOffset (q - 1) (a - 1) 6 (n + 1) =
        if q = 4 then n + 2 else 6 := by
      rcases he with rfl | rfl <;>
        simp (disch := omega) [bandOffset, layerBandOffset, stripBaseOffset,
          Stationary.bandOffset] <;> (repeat' first | omega | split)
    rw [hsrc] at hle ⊢
    rw [hdiag]
    split <;> omega
  rw [ite_eq_right he]
  rw [bandOffset_ridge_eq_add q a n hq ha hn] at hle ⊢
  rw [bandOffset_ridge_eq_add (q - 1) (a - 1) (n + 1)
    (by omega) (by omega) (by omega)]
  have h := ridgeInterior q a n (by omega) ha3 (by omega)
  dsimp only at h
  split at h <;> omega

theorem ridge_bounds (q a n : Int)
    (hq : 4 ≤ q) (ha : 2 ≤ a) (hn : 1 ≤ n) (hn4 : n ≤ 4) :
    6 ≤ bandOffset q a 6 n ∧ a + n ≤ bandOffset q a 6 n ∧
      (5 ≤ q ∧ 4 ≤ a → 7 ≤ bandOffset q a 6 n) := by
  rw [bandOffset_ridge_eq_add q a n hq ha ⟨hn, hn4⟩]
  unfold ridgeExcess
  repeat' first | omega | split

end CastleNim.Strip.Chord
