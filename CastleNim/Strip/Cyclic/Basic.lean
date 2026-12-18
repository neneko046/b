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

namespace IsMove

variable {k a b a' b' : ℤ}

/-- Decrement the first endpoint without wrapping or changing the order. -/
theorem of_fst (ha : 1 ≤ a) (hstep : a' = a - 1) (hlo : a + 1 ≤ b') (hhi : b' ≤ b - 1) :
    IsMove k a b a' b' :=
  Or.inl ⟨ha, hstep, hlo, hhi⟩

/-- The first endpoint wraps from zero to the last representative. -/
theorem of_fst_wrap (ha : a = 0) (hlo : 1 ≤ a') (hhi : a' ≤ b - 1) (hstep : b' = k + 1) :
    IsMove k a b a' b' :=
  Or.inr (Or.inl ⟨ha, hlo, hhi, hstep⟩)

/-- Decrement the second endpoint without changing the order. -/
theorem of_snd (hlo : 0 ≤ a') (hhi : a' < a) (hstep : b' = b - 1) :
    IsMove k a b a' b' :=
  Or.inr (Or.inr (Or.inl ⟨hlo, hhi, hstep⟩))

/-- Decrement the second endpoint and reorder the representatives. -/
theorem of_snd_swap (hstep : a' = b - 1) (hlo : b + 1 ≤ b') (hhi : b' < k + 2) :
    IsMove k a b a' b' :=
  Or.inr (Or.inr (Or.inr ⟨hstep, hlo, hhi⟩))

end IsMove

end CastleNim.Strip.Cyclic

namespace CastleNim.Strip.Cyclic

-- Band coordinates determine the width.
@[expose] def bandOffset (q a d n : ℤ) : ℤ := layerBandOffset (a + d + n - 2) q a d n

theorem orderedOffset_eq_bandOffset (k q a b : ℤ) :
    orderedOffset k q a b = bandOffset q a (b - a) (k + 2 - b) := by
  unfold orderedOffset bandOffset
  rw [show a + (b - a) + (k + 2 - b) - 2 = k by omega]

def HitsOffset (k q a b m : ℤ) : Prop :=
  ∃ a' b', IsMove k a b a' b' ∧
    orderedOffset k (q - 1) a' b' = m

theorem hitsOffset_iff (k q a b m : ℤ) :
    HitsOffset k q a b m ↔ ∃ a' b', IsMove k a b a' b' ∧ orderedOffset k (q - 1) a' b' = m :=
  Iff.rfl

def NoEqualOffset (k q : ℤ) : Prop :=
  ∀ a b a' b', IsValidPair k a b → IsMove k a b a' b' →
    orderedOffset k (q - 1) a' b' ≠ orderedOffset k q a b

theorem noEqualOffset_iff (k q : ℤ) :
    NoEqualOffset k q ↔
      ∀ a b a' b', IsValidPair k a b → IsMove k a b a' b' →
        orderedOffset k (q - 1) a' b' ≠ orderedOffset k q a b :=
  Iff.rfl

-- Uniform evaluation lemmas, independent of the transition number.
theorem orderedOffset_zero_left (k q b : ℤ) (hq : 2 ≤ q) :
    orderedOffset k q 0 b = 0 := by
  unfold orderedOffset layerBandOffset Stationary.bandOffset
  simp (disch := omega) only [ite_eq_right, ite_true]

private theorem orderedOffset_eq_margin_sub_five (k q a b : ℤ) (ha : 1 ≤ a) (hn : 5 < k + 2 - b) :
    orderedOffset k q a b = k + 2 - b - 5 := by
  simp (disch := omega) only [orderedOffset, layerBandOffset,
    stripBaseOffset, Stationary.bandOffset, ite_eq_left, ite_eq_right, ite_self]

private theorem orderedOffset_eq_margin_of_gap_le_five
    (k q a b : ℤ) (ha : 1 ≤ a) (hd : b - a ≤ 5)
    (hn : k + 2 - b ≤ 5) :
    orderedOffset k q a b = k + 2 - b := by
  simp (disch := omega) only [orderedOffset, layerBandOffset,
    stripBaseOffset, Stationary.bandOffset, ite_eq_left, ite_eq_right,
    Int.max_eq_right]; omega

open CastleNim
open CastleNim.Strip.Stationary

@[expose] def offset (k q x y : ℤ) : ℤ :=
  onRepresentatives k (orderedOffset k q) x y

theorem offset_comm (k q x y : ℤ) : offset k q x y = offset k q y x := by
  exact onRepresentatives_comm k _ x y

theorem offset_eq_orderedOffset (k q x y : ℤ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < k + 2) :
    offset k q x y = orderedOffset k q x y := by
  unfold offset onRepresentatives
  rw [Int.emod_eq_of_lt hx (by omega), Int.emod_eq_of_lt (by omega : 0 ≤ y) hy,
    Int.min_eq_left hxy, Int.max_eq_right hxy]

-- A changing label is necessarily on a pair with a large gap with small right margin.
private theorem bounds_of_orderedOffset_ne (k q a b : ℤ) (hq : 3 ≤ q)
    (hc : orderedOffset k q a b ≠ orderedOffset k (q - 1) a b) :
    q - 2 ≤ a ∧ 6 ≤ b - a ∧ k + 2 - b ≤ 5 := by
  have ha : q - 2 ≤ a := by
    apply Decidable.byContradiction
    intro h
    apply hc
    unfold orderedOffset layerBandOffset
    simp (disch := omega) only [ite_eq_right]
  by_cases h : 6 ≤ b - a ∧ k + 2 - b ≤ 5
  · exact ⟨ha, h⟩
  · exfalso
    apply hc
    by_cases hn : 5 < k + 2 - b
    · rw [orderedOffset_eq_margin_sub_five k q a b (by omega) hn,
        orderedOffset_eq_margin_sub_five k (q - 1) a b (by omega) hn]
    · rw [orderedOffset_eq_margin_of_gap_le_five k q a b (by omega) (by omega) (by omega),
        orderedOffset_eq_margin_of_gap_le_five k (q - 1) a b (by omega) (by omega) (by omega)]

private theorem sub_le_orderedOffset_of_six_le_gap (k q a b : ℤ)
    (ha : 2 ≤ a) (hd : 6 ≤ b - a) (hn : k + 2 - b ≤ 5) :
    k - 3 - a ≤ orderedOffset k q a b := by
  unfold orderedOffset layerBandOffset stripBaseOffset Stationary.bandOffset transientRidgeOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  omega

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
  obtain ⟨ha, hd, hn⟩ := bounds_of_orderedOffset_ne k q _ _ hq hc
  have hrem := remainder_bounds (k + 2) (q - r' - 3) (by omega)
  have hneg : q - r' - 3 < 0 := by
    by_cases h : 0 ≤ q - r' - 3
    · rw [Int.emod_eq_of_lt h (by omega)] at ha
      omega
    · omega
  simp (disch := omega) only [emod_negative, Int.min_eq_right, Int.max_eq_left] at ha hd hn ⊢
  rw [orderedOffset_eq_margin_sub_five k q _ _ (by omega) (by omega)]
  have hlower (q₀ : ℤ) :=
    sub_le_orderedOffset_of_six_le_gap k q₀
      (q - r₂ - 4 + (k + 2)) (q - r' - 3 + (k + 2))
      (by omega) (by omega) (by omega)
  have := hlower q
  have := hlower (q - 1)
  omega

end CastleNim.Strip.Cyclic
