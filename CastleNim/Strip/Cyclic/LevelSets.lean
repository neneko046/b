module

public import CastleNim.Strip.Cyclic.Ridge
import Mathlib.Tactic.SplitIfs

/-!
# Cyclic level sets

Characterization of ordinary level sets and exceptional offsets.
-/

public section

namespace CastleNim.Strip.Cyclic

/-- Three geometric lines supporting ordinary positive labels. -/
def IsOrdinaryLevelLine (k q a b v : ℤ) : Prop :=
  b = k - 3 - v ∨
  (v ≤ 5 ∧ b = k + 2 - v ∧ (k - 3 - v ≤ a ∨ a = 1 ∧ 3 ≤ q)) ∨
  (a = k - 3 - v ∧ k + 3 - v ≤ b ∧ k - 3 ≤ b ∧
    (3 ≤ q → 2 ≤ a) ∧ (4 ≤ q ∧ v ≤ 5 → 3 ≤ a ∧ k + 4 - v ≤ b))

theorem isOrdinaryLevelLine_iff (k q a b v : ℤ) :
    IsOrdinaryLevelLine k q a b v ↔
      b = k - 3 - v ∨
      (v ≤ 5 ∧ b = k + 2 - v ∧ (k - 3 - v ≤ a ∨ a = 1 ∧ 3 ≤ q)) ∨
      (a = k - 3 - v ∧ k + 3 - v ≤ b ∧ k - 3 ≤ b ∧
        (3 ≤ q → 2 ≤ a) ∧ (4 ≤ q ∧ v ≤ 5 → 3 ≤ a ∧ k + 4 - v ≤ b)) :=
  Iff.rfl

/-- Every label is determined by a zero endpoint, an ordinary level line, or the
exceptional floor or ridge. In the ordinary region, the zero and exceptional
alternatives are excluded by the endpoint geometry. -/
theorem orderedOffset_eq_level_iff (k q a b v : ℤ)
    (hq : 2 ≤ q) (ha : 0 ≤ a) (hd : 2 ≤ b - a) (hn : 1 ≤ k + 2 - b) :
    let level (v : ℤ) :=
      (v = 0 ∧ a = 0) ∨
      (0 < v ∧ 1 ≤ a ∧ IsOrdinaryLevelLine k q a b v) ∨
      (6 ≤ v ∧ k - 5 < v ∧ 4 ≤ q ∧
        ((a = 2 ∧ 7 ≤ b - a ∧ k + 2 - b ≤ 4 ∧ v = 6) ∨
          (2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4 ∧
            (5 ≤ q ∧ 4 ≤ a → 7 ≤ v) ∧ v = bandOffset q a 6 (k + 2 - b))))
    orderedOffset k q a b = v ↔ level v := by
  intro level
  dsimp only [level]
  simp only [isOrdinaryLevelLine_iff]
  rw [orderedOffset_eq_bandOffset]
  by_cases hr : 4 ≤ q ∧ 2 ≤ a ∧ b - a = 6 ∧ k + 2 - b ≤ 4
  · obtain ⟨hq4, ha2, hd6, hn4⟩ := hr
    have hridge := ridge_bounds q a (k + 2 - b) hq4 ha2 hn hn4
    rw [hd6]
    omega
  · have ht : ¬ (4 ≤ q ∧ q - 1 ≤ a ∧ b - a = 6 ∧ q + (k + 2 - b) ≤ 7) := by omega
    conv =>
      lhs
      unfold Cyclic.bandOffset layerBandOffset
      rw [ite_eq_right ht]
      unfold stripBaseOffset Stationary.bandOffset
      simp only [Int.max_def]
    by_cases hz : a = 0
    · subst a
      simp [show ¬ (q ≤ 3 ∧ q - 1 ≤ 0) by omega, eq_comm]
    · by_cases hf : 4 ≤ q ∧ a = 2 ∧ 7 ≤ b - a ∧ k + 2 - b ≤ 4 ∧ k - 5 < 6
      · simp (disch := omega) only [ite_eq_left, ite_eq_right]
        omega
      · simp only [hz, ite_false, and_false, false_or]
        refine Iff.trans ?_ (or_iff_left ?_).symm
        · split_ifs <;> omega
        · omega

/-- An ordinary positive label is reachable exactly when a move ray intersects one
of its three level lines. The disjuncts describe the two horizontal intersections
and the vertical intersection, respectively, without a source-offset cap. -/
theorem hitsOffset_ordinary_iff_intersections (k q a b m : ℤ) (hv : IsValidPair k a b)
    (ha : 1 ≤ a) (hq : 2 ≤ q) (hm : 0 < m) (ho : q ≤ 3 ∨ m ≤ 5 ∨ m ≤ k - 5) :
    let x := k - 3 - m
    let y := k + 2 - m
    HitsOffset k a b (orderedOffset k q) m ↔
      ((2 ≤ a ∧ a + 1 ≤ x ∧ x < b) ∨ b < x) ∨
      (m ≤ 5 ∧ ((b < y ∧ x < b) ∨
        (2 ≤ a ∧ a + 1 ≤ y ∧ y < b ∧ (x < a ∨ 3 ≤ q ∧ (a = 2 ∨ y = b - 1))))) ∨
      (1 ≤ x ∧ (3 ≤ q → 2 ≤ x) ∧ (4 ≤ q ∧ m ≤ 5 → 3 ≤ x) ∧
        ((x < a ∧ y + 2 ≤ b ∧ k - 2 ≤ b ∧ (4 ≤ q ∧ m ≤ 5 → y + 3 ≤ b)) ∨
          (x = b - 1 ∧ 2 ≤ m ∧ (4 ≤ q ∧ m ≤ 5 → 3 ≤ m)))) := by
  simp only [isValidPair_iff] at hv
  intro x y
  have hit_iff (u w : ℤ) :
      (IsMove k a b u w ∧ orderedOffset k q u w = m) ↔
        IsMove k a b u w ∧ 1 ≤ u ∧ IsOrdinaryLevelLine k q u w m := by
    apply and_congr_right
    intro hmove
    rw [isMove_iff] at hmove
    have he := orderedOffset_eq_level_iff k q u w m hq (by omega) (by omega) (by omega)
    dsimp only at he
    rw [he]
    simp only [show m ≠ 0 by omega, false_and, false_or, hm, true_and, ← and_assoc,
      show ¬ ((6 ≤ m ∧ k - 5 < m) ∧ 4 ≤ q) by omega, or_false]
  simp only [hitsOffset_iff, hit_iff]
  simp only [isMove_iff, isOrdinaryLevelLine_iff]
  constructor
  · rintro ⟨u, w, hmove, hu, h | h | h⟩
    · left; omega
    · right; left; omega
    · right; right; omega
  · rintro (h | h | h)
    case' inl => refine ⟨if x < b then a - 1 else b - 1, x, ?_, ?_, Or.inl rfl⟩
    case' inr.inl => refine ⟨if b < y then b - 1 else if x < a then a - 1 else 1,
      y, ?_, ?_, Or.inr (Or.inl ⟨by omega, rfl, ?_⟩)⟩
    case' inr.inr => refine ⟨x, if x = b - 1 then k + 1 else b - 1,
      ?_, ?_, Or.inr (Or.inr ⟨rfl, ?_, ?_, ?_, ?_⟩)⟩
    all_goals (try split_ifs) <;> omega

end CastleNim.Strip.Cyclic
