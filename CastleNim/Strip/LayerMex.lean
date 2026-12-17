module

public import CastleNim.Strip.ChordMex

/-!
# Layer Mex

Mex certificates for small widths and later strip transitions.
-/

@[expose] public section

namespace CastleNim.Strip
open Stationary

private theorem layerOffset_eq_of_ne_two (k q : ℤ) (hk : k ≤ 4) (hq : q ≠ 2) :
    layerOffset k q = layerOffset k 4 := by
  funext x y
  simp [layerOffset, onRepresentatives, hk, smallLayerOffset, hq]

section

-- Decide the existing mex predicate by enumerating bounded integer intervals.
local instance decidableBoundedForall (lo hi : ℤ) (P : ℤ → Prop)
    [DecidablePred P] :
    Decidable (∀ j, lo ≤ j → j ≤ hi → P j) :=
  decidable_of_iff (∀ i : Fin (hi - lo + 1).toNat, P (lo + i.val)) (by
    constructor
    · intro hall j hlo hhi
      simpa only [show lo + ((j - lo).toNat : ℤ) = j by omega] using
        hall ⟨(j - lo).toNat, by omega⟩
    · rintro hall ⟨i, hi⟩
      exact hall _ (by omega) (by omega))

local instance decidableBoundedExists (lo hi : ℤ) (P : ℤ → Prop)
    [DecidablePred P] :
    Decidable (∃ j, lo ≤ j ∧ j ≤ hi ∧ P j) :=
  decidable_of_iff (¬ ∀ j, lo ≤ j → j ≤ hi → ¬ P j) (by
    simp only [Classical.not_forall, Decidable.not_not]
    constructor <;> rintro ⟨j, hjlo, hjhi, hp⟩ <;> exact ⟨j, hjlo, hjhi, hp⟩)

local instance decidableBoundedForallLt (lo hi : ℤ) (P : ℤ → Prop)
    [DecidablePred P] :
    Decidable (∀ j, lo ≤ j → j < hi → P j) :=
  decidable_of_iff (∀ j, lo ≤ j → j ≤ hi - 1 → P j) (by
    simp only [show ∀ j : ℤ, j ≤ hi - 1 ↔ j < hi by intro; omega])

local instance (f g : ℤ → ℤ → ℤ) (k t d : ℤ) : Decidable (ChordMexAt f g k t d) := by
  unfold ChordMexAt OffsetMex HitsOffset; infer_instance

private theorem small_layer_mex (k q t d : ℤ) (hk : k ≤ 4) (hq : 3 ≤ q)
    (hd : 2 ≤ d) (hdk : d ≤ k) :
    ChordMexAt (layerOffset k q) (layerOffset k (q - 1)) k t d := by
  have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rw [layerOffset_eq_of_ne_two k q hk (by omega)]
  have hcheck (q₀ : ℤ) (hq₀ : q₀ = 2 ∨ q₀ = 4) :
      ChordMexAt (layerOffset k 4) (layerOffset k q₀) k t d := by
    apply (chordMexAt_emod_iff _ _ _ _ _).mpr
    have hbounded : ∀ t₀ : ℤ, 0 ≤ t₀ → t₀ ≤ k + 1 → ∀ d₀ : ℤ, 2 ≤ d₀ → d₀ ≤ k →
        ChordMexAt (layerOffset k 4) (layerOffset k q₀) k t₀ d₀ := by
      rcases hcases with rfl | rfl | rfl <;> rcases hq₀ with rfl | rfl <;> decide
    have ht := Int.emod_lt_of_pos t (show 0 < k + 2 by omega)
    exact hbounded _ (Int.emod_nonneg _ (by omega)) (by omega) d hd hdk
  by_cases h3 : q = 3
  · subst q
    exact hcheck 2 (Or.inl rfl)
  · rw [layerOffset_eq_of_ne_two k (q - 1) hk (by omega)]
    exact hcheck 4 (Or.inr rfl)

end

private theorem layerOffset_eq_prev_of_le_four (k q r₁ r₂ r' : ℤ) (hk : k ≤ 4) (hq : 3 ≤ q)
    (hr' : 0 ≤ r') (hr'lt : r' < r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    layerOffset k q (q - r' - 3) (q - r₂ - 4) =
      layerOffset k (q - 1) (q - r' - 3) (q - r₂ - 4) := by
  by_cases h3 : q = 3
  · subst q
    have hexcl : ¬ (k = 4 ∧ min ((3 - r' - 3) % (k + 2)) ((3 - r₂ - 4) % (k + 2)) = 1 ∧
        max ((3 - r' - 3) % (k + 2)) ((3 - r₂ - 4) % (k + 2)) = 4) := by
      rintro ⟨rfl, h⟩
      omega
    simp [layerOffset, onRepresentatives, hk, smallLayerOffset, hexcl]
  · rw [layerOffset_eq_of_ne_two k q hk (by omega), layerOffset_eq_of_ne_two k (q - 1) hk
      (by omega)]

private theorem layerOffset_eq_chordOffset (k q : ℤ) (hk : 5 ≤ k) :
    layerOffset k q = Chord.chordOffset k q := by
  funext x y
  simp [layerOffset, Chord.chordOffset, onRepresentatives, show ¬ k ≤ 4 by omega]

theorem chordMexAt_layerOffset (k q t d : ℤ) (hq : 3 ≤ q) (hd : 2 ≤ d) (hdk : d ≤ k) :
    ChordMexAt (layerOffset k q) (layerOffset k (q - 1)) k t d := by
  by_cases hk4 : k ≤ 4
  · exact small_layer_mex k q t d hk4 hq hd hdk
  · rw [layerOffset_eq_chordOffset k q (by omega), layerOffset_eq_chordOffset k (q - 1) (by omega)]
    exact Chord.chordMexAt_chordOffset k q t d (by omega) hq hd hdk

private theorem layerOffset_same_layer (k q r₁ r₂ r' : ℤ) (hq : 3 ≤ q)
    (hr' : 0 ≤ r') (hr'lt : r' < r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    let prev := layerOffset k (q - 1) (q - r' - 3) (q - r₂ - 4)
    let curr := layerOffset k q (q - r' - 3) (q - r₂ - 4)
    let src := layerOffset k q (q - r₂ - 3) (q - r₁ - 4)
    curr = prev ∨ (src < curr ∧ src < prev) := by
  dsimp only
  by_cases hk4 : k ≤ 4
  · exact Or.inl (layerOffset_eq_prev_of_le_four k q r₁ r₂ r' hk4 hq hr' hr'lt hrlt hr₁k)
  · rw [layerOffset_eq_chordOffset k q (by omega), layerOffset_eq_chordOffset k (q - 1) (by omega)]
    exact Chord.chordOffset_eq_or_lt_of_same_layer_move k q r₁ r₂ r' hq hr' hr'lt hrlt hr₁k

theorem stripMexAt (k q r₁ r₂ : ℤ) (hq : 3 ≤ q) (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    StripMexAt k q r₁ r₂ := by
  exact stripMexAt_of_chord_successors k q r₁ r₂ hr₂ hr₁k
    (fun r' hr' hr'lt => layerOffset_same_layer k q r₁ r₂ r' hq hr' hr'lt hrlt hr₁k)
    (chordMexAt_layerOffset k q _ _ hq (by omega) (by omega))

end CastleNim.Strip
