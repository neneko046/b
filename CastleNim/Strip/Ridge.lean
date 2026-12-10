import CastleNim.Strip.Chord

namespace CastleNim.Strip.Chord

/-- The three regular level lines, without the opening or exceptional corrections. -/
def regularBandOffset (a d n : Int) : Int :=
  if a = 0 then 0
  else if 5 < n then n - 5
  else if a = 1 ∨ d ≤ 5 then n
  else n + d - 5

/-- On the gap-six ridge, measure the excess above the invariant sum a+n. -/
def ridgeExcess (q a n : Int) : Int :=
  if 4 ≤ q ∧ q - 1 ≤ a ∧ q + n ≤ 7 then
    if q ≤ 5 then max (q + 2 - (a + n)) (q % 2)
    else if a = 5 then 2 else 0
  else n % 2 + (if a ≤ 4 ∧ n ≤ 2 then 2 else 0)

/-- Corrections to the regular chart have explicit geometric support. -/
def bandCorrection (q a d n : Int) : Int :=
  if q ≤ 3 ∧ q - 1 ≤ a then
    if a = 1 ∧ 6 ≤ d ∧ n ≤ 5 then d - 5 else 0
  else if 2 ≤ a ∧ d = 6 ∧ n ≤ 4 then a - 1 + ridgeExcess q a n
  else if a = 2 ∧ 7 ≤ d ∧ n ≤ 4 then max 0 (11 - n - d)
  else 0

/-- Normal form for the full ridge: the diagonal predecessor preserves a+n. -/
theorem bandOffset_ridge_eq_add (q a n : Int) (hq : 4 ≤ q) (ha : 2 ≤ a)
    (hn : 1 ≤ n ∧ n ≤ 4) :
    bandOffset q a 6 n = a + n + ridgeExcess q a n := by
  unfold bandOffset layerBandOffset ridgeExcess
  simp (disch := omega) only [ite_eq_right, true_and]
  split
  · unfold transientRidgeOffset
    split <;> omega
  · simp (disch := omega) [Stationary.bandOffset] <;> omega

/-- The original chart is the regular chart plus a correction on valid bands. -/
theorem bandOffset_eq_regular_add (q a d n : Int) (hq : 2 ≤ q)
    (ha : 0 ≤ a) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    bandOffset q a d n = regularBandOffset a d n + bandCorrection q a d n := by
  by_cases he : q ≤ 3 ∧ q - 1 ≤ a
  · simp only [bandOffset, layerBandOffset, bandCorrection, he, ite_true]
    unfold regularBandOffset stripBaseOffset
    repeat' first | omega | split
  by_cases hr : 2 ≤ a ∧ d = 6 ∧ n ≤ 4
  · obtain ⟨ha2, rfl, hn4⟩ := hr
    rw [bandOffset_ridge_eq_add q a n (by omega) ha2 ⟨hn, hn4⟩]
    simp (disch := omega) [regularBandOffset, bandCorrection, he] <;> omega
  have ht : ¬ (4 ≤ q ∧ q - 1 ≤ a ∧ d = 6 ∧ q + n ≤ 7) := by omega
  unfold bandOffset layerBandOffset regularBandOffset bandCorrection
  rw [ite_eq_right he, ite_eq_right ht, ite_eq_right he, ite_eq_right hr]
  unfold Stationary.bandOffset
  repeat' first | omega | split

/-- Ridge corrections have uniformly bounded size, independent of width. -/
theorem ridgeExcess_bounds (q a n : Int) (hq : 4 ≤ q) (ha : 2 ≤ a)
    (hn : 1 ≤ n ∧ n ≤ 4) :
    0 ≤ ridgeExcess q a n ∧ ridgeExcess q a n ≤ 3 := by
  unfold ridgeExcess
  repeat' first | omega | split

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
  rw [bandOffset_ridge_eq_add q a n hq ha hn] at hle ⊢
  rw [bandOffset_ridge_eq_add (q - 1) (a - 1) (n + 1)
    (by omega) (by omega) (by omega)]
  unfold ridgeExcess at hle ⊢
  by_cases ht : 4 ≤ q ∧ q - 1 ≤ a ∧ q + n ≤ 7 <;>
    by_cases hp : 4 ≤ q - 1 ∧ q - 1 - 1 ≤ a - 1 ∧ q - 1 + (n + 1) ≤ 7 <;>
    simp only [ht, hp, ite_true, ite_false] at hle ⊢ <;>
    (repeat' first | omega | split at hle | split)

theorem ridge_bounds (q a n : Int)
    (hq : 4 ≤ q) (ha : 2 ≤ a) (hn : 1 ≤ n) (hn4 : n ≤ 4) :
    6 ≤ bandOffset q a 6 n ∧ a + n ≤ bandOffset q a 6 n ∧
      (5 ≤ q ∧ 4 ≤ a → 7 ≤ bandOffset q a 6 n) := by
  unfold Chord.bandOffset layerBandOffset Stationary.bandOffset transientRidgeOffset
  simp (disch := omega) only [true_and, ite_eq_left, ite_eq_right]
  repeat' first | omega | split

end CastleNim.Strip.Chord
