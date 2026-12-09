import CastleNim.Formula
import CastleNim.DivMod

namespace CastleNim.Strip.Chord

def IsValidChord (k a b : Int) : Prop := 0 ≤ a ∧ a + 2 ≤ b ∧ b < k + 2 ∧ b - a ≤ k

/-- Both chords use ordered endpoints; a wrap or reordering may change endpoint correspondence. -/
def IsChordMove (k a b a' b' : Int) : Prop :=
  (1 ≤ a ∧ a' = a - 1 ∧ a + 1 ≤ b' ∧ b' ≤ b - 1) ∨
  (a = 0 ∧ 1 ≤ a' ∧ a' ≤ b - 1 ∧ b' = k + 1) ∨
  (0 ≤ a' ∧ a' < a ∧ b' = b - 1) ∨
  (a' = b - 1 ∧ b + 1 ≤ b' ∧ b' < k + 2)

end CastleNim.Strip.Chord


namespace CastleNim.Strip.Chord

-- Band coordinates determine the width.
def bandOffset (q a d n : Int) : Int := layerBandOffset (a + d + n - 2) q a d n

theorem orderedChordOffset_eq_bandOffset (k q a b : Int) :
    orderedChordOffset k q a b = bandOffset q a (b - a) (k + 2 - b) := by
  unfold orderedChordOffset bandOffset
  rw [show a + (b - a) + (k + 2 - b) - 2 = k by omega]

def HitsChordOffset (k q a b m : Int) : Prop := ∃ a' b', IsChordMove k a b a' b' ∧
  orderedChordOffset k (q - 1) a' b' = m

def NoHit (k q : Int) : Prop := ∀ a b a' b', IsValidChord k a b → IsChordMove k a b a' b' →
  orderedChordOffset k (q - 1) a' b' ≠ orderedChordOffset k q a b


-- Uniform evaluation lemmas, independent of the transition number.
theorem orderedChordOffset_zero_left (k q b : Int) (hq : 2 ≤ q) : orderedChordOffset k q 0 b = 0 :=
    by
  unfold orderedChordOffset layerBandOffset; (try dsimp only); unfold
    CastleNim.Strip.Stationary.bandOffset
  simp (disch := omega) only [ite_eq_right, ite_true]

theorem orderedChordOffset_eq_margin_sub_five (k q a b : Int) (ha : 1 ≤ a) (hn : 5 < k + 2 - b) :
    orderedChordOffset k q a b = k + 2 - b - 5 := by
  unfold orderedChordOffset layerBandOffset; (try dsimp only); unfold CastleNim.stripBaseOffset
    CastleNim.Strip.Stationary.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem orderedChordOffset_eq_margin_of_gap_le_five (k q a b : Int) (ha : 1 ≤ a) (hd : b - a ≤ 5)
    (hn : k + 2 - b ≤ 5) : orderedChordOffset k q a b = k + 2 - b := by
  unfold orderedChordOffset layerBandOffset; (try dsimp only); unfold CastleNim.stripBaseOffset
    CastleNim.Strip.Stationary.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

theorem orderedChordOffset_one_left (k q b : Int) (hn : k + 2 - b ≤ 5) (hq : 3 ≤ q) :
    orderedChordOffset k q 1 b = k + 2 - b := by
  unfold orderedChordOffset layerBandOffset; (try dsimp only); unfold CastleNim.stripBaseOffset
    CastleNim.Strip.Stationary.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, true_or]
  repeat' first | omega | split

/-- Away from the short-margin ridge, a long chord reads its ordinary left label. -/
theorem orderedChordOffset_eq_left_label (k q a b : Int) (ha : 2 ≤ a)
    (hd : 6 ≤ b - a) (hn : k + 2 - b ≤ 5)
    (hr : 7 ≤ b - a ∨ k + 2 - b = 5) (hf : 3 ≤ a ∨ 6 ≤ k - 3 - a) :
    orderedChordOffset k q a b = k - 3 - a := by
  unfold orderedChordOffset layerBandOffset stripBaseOffset Stationary.bandOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

open CastleNim
open CastleNim.Strip.Stationary

def chordOffset (k q x y : Int) : Int := onRepresentatives k (orderedChordOffset k q) x y

theorem chordOffset_comm (k q x y : Int) : chordOffset k q x y = chordOffset k q y x := by
  exact onRepresentatives_comm k _ x y

theorem chordOffset_eq_orderedChordOffset (k q x y : Int)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < k + 2) :
    chordOffset k q x y = orderedChordOffset k q x y := by
  unfold chordOffset onRepresentatives
  rw [Int.emod_eq_of_lt hx (by omega), Int.emod_eq_of_lt (by omega : 0 ≤ y) hy,
    show min x y = x by omega, show max x y = y by omega]

-- A changing label is necessarily on a long chord with small right margin.
theorem bounds_of_orderedChordOffset_ne (k q a b : Int) (hq : 3 ≤ q)
    (hc : orderedChordOffset k q a b ≠ orderedChordOffset k (q - 1) a b) :
    q - 2 ≤ a ∧ 6 ≤ b - a ∧ k + 2 - b ≤ 5 := by
  have ha : q - 2 ≤ a := by
    by_cases h : q - 2 ≤ a
    · exact h
    · exfalso
      apply hc
      unfold orderedChordOffset layerBandOffset
      simp (disch := omega) only [ite_eq_right]
  by_cases h : 6 ≤ b - a ∧ k + 2 - b ≤ 5
  · exact ⟨ha, h⟩
  · exfalso
    apply hc
    by_cases hn : 5 < k + 2 - b
    · rw [orderedChordOffset_eq_margin_sub_five k q a b (by omega) hn,
        orderedChordOffset_eq_margin_sub_five k (q - 1) a b (by omega) hn]
    · rw [orderedChordOffset_eq_margin_of_gap_le_five k q a b (by omega) (by omega) (by omega),
        orderedChordOffset_eq_margin_of_gap_le_five k (q - 1) a b (by omega) (by omega) (by omega)]

theorem sub_le_orderedChordOffset_of_six_le_gap (k q a b : Int)
    (ha : 2 ≤ a) (hd : 6 ≤ b - a) (hn : k + 2 - b ≤ 5) :
    k - 3 - a ≤ orderedChordOffset k q a b := by
  unfold orderedChordOffset layerBandOffset
  try dsimp only
  unfold CastleNim.stripBaseOffset CastleNim.Strip.Stationary.bandOffset
    CastleNim.transientRidgeOffset
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  repeat' first | omega | split

-- Only changed labels above the source's mex can occur on a same-layer ray.
theorem chordOffset_eq_or_lt_of_same_layer_move (k q r₁ r₂ r' : Int) (hq : 3 ≤ q)
    (hr' : 0 ≤ r') (hr'lt : r' < r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    let prev := chordOffset k (q - 1) (q - r' - 3) (q - r₂ - 4)
    let curr := chordOffset k q (q - r' - 3) (q - r₂ - 4)
    let src := chordOffset k q (q - r₂ - 3) (q - r₁ - 4)
    curr = prev ∨ (src < curr ∧ src < prev) := by
  dsimp only
  by_cases hc : chordOffset k q (q - r' - 3) (q - r₂ - 4) =
      chordOffset k (q - 1) (q - r' - 3) (q - r₂ - 4)
  · exact Or.inl hc
  right
  unfold chordOffset onRepresentatives at hc ⊢
  obtain ⟨ha, hd, hn⟩ := bounds_of_orderedChordOffset_ne k q _ _ hq hc
  have hrem := remainder_bounds (k + 2) (q - r' - 3) (by omega)
  have hneg : q - r' - 3 < 0 := by
    by_cases h : 0 ≤ q - r' - 3
    · rw [Int.emod_eq_of_lt h (by omega)] at ha
      omega
    · omega
  simp (disch := omega) only [emod_negative, Int.min_eq_right, Int.max_eq_left] at ha hd hn ⊢
  rw [orderedChordOffset_eq_margin_sub_five k q _ _ (by omega) (by omega)]
  have hlower (q₀ : Int) :=
    sub_le_orderedChordOffset_of_six_le_gap k q₀
      (q - r₂ - 4 + (k + 2)) (q - r' - 3 + (k + 2))
      (by omega) (by omega) (by omega)
  have := hlower q
  have := hlower (q - 1)
  omega

end CastleNim.Strip.Chord
