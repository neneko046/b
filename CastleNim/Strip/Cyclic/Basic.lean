module

public import CastleNim.Formula
public import CastleNim.DivMod

/-!
# Cyclic coordinates

Ordered circular endpoints, moves and layer offsets.
-/

public section

namespace CastleNim.Strip.Cyclic

def IsValidPair (k a b : ℤ) : Prop :=
  0 ≤ a ∧ a + 2 ≤ b ∧ b < k + 2 ∧ b - a ≤ k

theorem isValidPair_iff (k a b : ℤ) :
    IsValidPair k a b ↔ 0 ≤ a ∧ a + 2 ≤ b ∧ b < k + 2 ∧ b - a ≤ k :=
  Iff.rfl

/-- Both pairs use ordered representatives; a wrap or reordering may change
    endpoint correspondence. -/
def IsMove (k a b a' b' : ℤ) : Prop :=
  (1 ≤ a ∧ a' = a - 1 ∧ a + 1 ≤ b' ∧ b' ≤ b - 1) ∨
  (a = 0 ∧ 1 ≤ a' ∧ a' ≤ b - 1 ∧ b' = k + 1) ∨
  (0 ≤ a' ∧ a' < a ∧ b' = b - 1) ∨
  (a' = b - 1 ∧ b + 1 ≤ b' ∧ b' < k + 2)

theorem isMove_iff (k a b a' b' : ℤ) :
    IsMove k a b a' b' ↔
      (1 ≤ a ∧ a' = a - 1 ∧ a + 1 ≤ b' ∧ b' ≤ b - 1) ∨
      (a = 0 ∧ 1 ≤ a' ∧ a' ≤ b - 1 ∧ b' = k + 1) ∨
      (0 ≤ a' ∧ a' < a ∧ b' = b - 1) ∨
      (a' = b - 1 ∧ b + 1 ≤ b' ∧ b' < k + 2) :=
  Iff.rfl

end CastleNim.Strip.Cyclic

namespace CastleNim.Strip.Cyclic

-- Band coordinates determine the width.
@[expose] def bandOffset (q a d n : ℤ) : ℤ := layerBandOffset (a + d + n - 2) q a d n

theorem orderedOffset_eq_bandOffset (k q a b : ℤ) :
    orderedOffset k q a b = bandOffset q a (b - a) (k + 2 - b) := by
  unfold orderedOffset bandOffset
  rw [show a + (b - a) + (k + 2 - b) - 2 = k by omega]

/-- The label image of the ordered move relation for an arbitrary chart. -/
def HitsOffset (k a b : ℤ) (g : ℤ → ℤ → ℤ) (m : ℤ) : Prop :=
  ∃ a' b', IsMove k a b a' b' ∧ g a' b' = m

theorem hitsOffset_iff (k a b : ℤ) (g : ℤ → ℤ → ℤ) (m : ℤ) :
    HitsOffset k a b g m ↔ ∃ a' b', IsMove k a b a' b' ∧ g a' b' = m :=
  Iff.rfl

private theorem orderedOffset_eq_margin_sub_five (k q a b : ℤ) (ha : 1 ≤ a) (hn : 5 < k + 2 - b) :
    orderedOffset k q a b = k + 2 - b - 5 := by
  simp (disch := omega) only [orderedOffset, layerBandOffset,
    stripBaseOffset, Stationary.bandOffset, ite_eq_left, ite_eq_right, ite_self]

open CastleNim
open CastleNim.Strip.Stationary

@[expose] def offset (k q x y : ℤ) : ℤ :=
  onRepresentatives k (orderedOffset k q) x y

-- A changed label has a large gap, and both values have the same lower bound.
private theorem orderedOffset_change_bounds (k q a b : ℤ) (hq : 3 ≤ q)
    (hc : orderedOffset k q a b ≠ orderedOffset k (q - 1) a b) :
    q - 2 ≤ a ∧ 6 ≤ b - a ∧
      (2 ≤ a → k - 3 - a ≤ min (orderedOffset k q a b) (orderedOffset k (q - 1) a b)) := by
  by_cases h : q - 2 ≤ a ∧ 6 ≤ b - a ∧ k + 2 - b ≤ 5
  · refine ⟨h.1, h.2.1, ?_⟩
    intro ha
    unfold orderedOffset layerBandOffset stripBaseOffset Stationary.bandOffset transientRidgeOffset
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    omega
  · exfalso
    apply hc
    unfold orderedOffset layerBandOffset
    by_cases ha : q - 2 ≤ a
    · have hgap : b - a ≤ 5 ∨ 5 < k + 2 - b := by omega
      rcases hgap with hd | hn <;>
        simp (disch := omega) only [stripBaseOffset, Stationary.bandOffset,
          ite_eq_left, ite_eq_right, Int.max_eq_right, ite_self]; omega
    · simp (disch := omega) only [ite_eq_right]

-- Only changed labels above the source's mex can occur on a same-layer ray.
theorem offset_eq_or_lt_of_same_layer_move (k q r₁ r₂ r' : ℤ) (hq : 3 ≤ q)
    (hr' : 0 ≤ r') (hr'lt : r' < r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    let prev := offset k (q - 1) (q - r' - 3) (q - r₂ - 4)
    let curr := offset k q (q - r' - 3) (q - r₂ - 4)
    let src := offset k q (q - r₂ - 3) (q - r₁ - 4)
    curr = prev ∨ (src < curr ∧ src < prev) := by
  dsimp only
  by_cases hc : offset k q (q - r' - 3) (q - r₂ - 4) =
      offset k (q - 1) (q - r' - 3) (q - r₂ - 4)
  · exact Or.inl hc
  right
  unfold offset onRepresentatives at hc ⊢
  obtain ⟨ha, hd, hlower⟩ := orderedOffset_change_bounds k q _ _ hq hc
  have hrem := remainder_bounds (k + 2) (q - r' - 3) (by omega)
  have hneg : q - r' - 3 < 0 := by
    by_cases h : 0 ≤ q - r' - 3
    · rw [Int.emod_eq_of_lt h (by omega)] at ha
      omega
    · omega
  simp (disch := omega) only [emod_negative, Int.min_eq_right, Int.max_eq_left] at ha hd hlower ⊢
  rw [orderedOffset_eq_margin_sub_five k q _ _ (by omega) (by omega)]
  omega

end CastleNim.Strip.Cyclic
