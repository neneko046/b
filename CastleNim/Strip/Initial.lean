module

public import CastleNim.Formula
public import CastleNim.DivMod
public import CastleNim.Block.Value
public import CastleNim.Block.Mex

/-!
# Initial

Mex certificates for the initial strip layer.
-/

public section

namespace CastleNim.Strip.Initial

-- The initial layer can be evaluated directly, without the old transient case framework.
private theorem stripOffset_two (k r₁ r₂ : ℤ) (hk : 5 ≤ k)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    stripOffset k 2 r₁ r₂ = if r₂ ≤ 4 then max (r₁ - 3) (r₂ + 1) else r₂ - 4 := by
  simp (disch := omega) only [stripOffset, layerOffset, Stationary.onRepresentatives,
    ite_eq_right, emod_negative, Int.min_eq_right, Int.max_eq_left, Cyclic.orderedOffset,
    Cyclic.layerBandOffset, ite_eq_left, stripBaseOffset]
  omega

/-- The descending initial strip has the general value with three small-width corrections. -/
@[expose] def value (k r₁ r₂ : ℤ) : ℤ :=
  if k ≤ 3 ∧ r₂ = 0 then 4 else if k = 4 ∧ 1 ≤ r₂ then 8 - r₂
  else if r₂ ≤ 4 then max (r₂ + 5) (r₁ + 1) else r₂

open Block

theorem blockValue_two_three (k r₁ r₂ : ℤ) (hk : 2 ≤ k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k) :
    blockValue k 2 3 r₁ r₂ = if r₂ < r₁ then value k r₁ r₂ else 1 := by
  by_cases h : r₂ < r₁
  · rw [ite_eq_left h, blockValue_adjacent_strip k 2 3 r₁ r₂ (by omega) rfl h]
    by_cases hk4 : k ≤ 4
    · have hsmall : ∀ a ∈ Finset.Ico (0 : ℤ) k, ∀ b ∈ Finset.Ico 0 a,
          4 + stripOffset k 2 a b = value k a b := by
        rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl <;> decide
      exact hsmall r₁ (Finset.mem_Ico.mpr hr₁) r₂ (Finset.mem_Ico.mpr ⟨hr₂.1, h⟩)
    · rw [stripOffset_two k r₁ r₂ (by omega) hr₂.1 h hr₁.2]
      unfold value
      omega
  · rw [ite_eq_right h, blockValue_eq_quotientParity k 2 3 r₁ r₂ (by omega) (by omega) (by omega)]
    rfl

/-- Up to the source value, the reversed row contributes a single half-open interval. -/
private theorem reversedRow_hits_iff (k a t m : ℤ) (ht : 0 ≤ t) (hta : t < a)
    (hak : a < k) (hm : m ≤ value k a t) :
    (∃ s, 0 ≤ s ∧ s < t ∧ blockValue k 3 2 s t = m) ↔
      let lo : ℤ := if k ≤ 3 then 4 else 5
      lo ≤ m ∧ m < lo + (if k ≤ 4 then min t 1 else if t ≤ 4 then t else t - 5) := by
  dsimp only
  constructor
  · rintro ⟨s, hs, hst, hv⟩
    rw [blockValue_comm k 3 2 s t, blockValue_two_three k t s (by omega) (by omega) (by omega),
      ite_eq_left hst] at hv
    unfold value at hm hv
    omega
  · rintro ⟨hmlo, hmhi⟩
    let s := if t ≤ 4 then max 0 (m - 5) else m
    have hs : 0 ≤ s ∧ s < t := by dsimp [s]; omega
    refine ⟨s, hs.1, hs.2, ?_⟩
    rw [blockValue_comm k 3 2 s t, blockValue_two_three k t s (by omega) (by omega) (by omega),
      ite_eq_left hs.2]
    dsimp [s]
    unfold value
    repeat' first | omega | split

/-- The exact truncated successor image. A height cap can only remove low labels
    not already supplied by the quotient-one row. -/
theorem hits_iff_of_le (k a t c m : ℤ) (ht : 0 ≤ t) (hta : t < a) (hak : a < k)
    (htc : t ≤ c) (hck : c < k) (bounded : Prop) (hm : m ≤ value k a t) :
    HitsValue k 2 3 a t 3 c (blockValue k) bounded m ↔
      0 ≤ m ∧ m < value k a t ∧
        (bounded → m ≤ max (c + 2) a ∨ (if k ≤ 3 then (3 : ℤ) else 4) < m) := by
  rw [initialStrip_hits_iff k a t c m ht hta hak htc hck bounded (blockValue k) (by intros; rfl),
    reversedRow_hits_iff k a t m ht hta hak hm, mem_quotientOneRowValues_iff]
  unfold value at hm ⊢
  by_cases hb : bounded <;> simp only [hb, true_implies, false_implies, and_true] <;> omega

/-- The exact cap criterion for the infinite label on the initial strip: the highest
    potentially missing low label must be supplied by either the cap or the row. -/
theorem mexWithHeightBound_iff (k a t c : ℤ) (ht : 0 ≤ t) (hta : t < a) (hak : a < k)
    (htc : t ≤ c) (hck : c < k) :
    Block.MexWithHeightBound k 2 3 a t 3 c (blockValue k) False ↔
      (if k ≤ 3 then (3 : ℤ) else 4) ≤ max (c + 2) a := by
  have hsrc : blockValue k 2 3 a t = value k a t := by
    rw [blockValue_two_three k a t (by omega) (by omega) (by omega), ite_eq_left hta]
  constructor
  · intro h
    let m : ℤ := if k ≤ 3 then 3 else 4
    have hm : 0 ≤ m ∧ m < value k a t := by dsimp [m]; unfold value; omega
    have hh := h.witness m hm.1 (by simpa only [hsrc] using hm.2)
    exact (((hits_iff_of_le k a t c m ht hta hak htc hck True hm.2.le).1 hh).2.2 trivial)
      |>.resolve_right (lt_irrefl m)
  · intro hc
    apply Block.MexWithHeightBound.of_image
    intro bounded _ m hm
    rw [hsrc] at hm ⊢
    rw [hits_iff_of_le k a t c m ht hta hak htc hck bounded hm]
    omega

theorem mexAtWitnessCap (k r₁ r₂ : ℕ) (hk : 0 < k)
    (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    MexAtWitnessCap k (2 * k + r₁, 2 * k + k + r₂) := by
  let capr : ℤ := max (r₂ : ℤ) (if (k : ℤ) ≤ 3 then 1 else 2)
  have hcapr : 0 ≤ capr ∧ capr < (k : ℤ) := by
    dsimp [capr]
    split <;> omega
  rw [show 2 * k + k + r₂ = 3 * k + r₂ by omega]
  apply Block.mexAtWitnessCap_of_heightBound k 2 3 r₁ r₂ 3 capr hk hr₁k (by omega) hcapr
  · rw [witnessCap_eq_of_height_ge k _ (by omega) (by dsimp; omega)]
    dsimp [capr]
    rw [Nat.max_eq_right (show 2 * k + r₁ ≤ 3 * k + r₂ by omega)]
    by_cases h : k ≤ 3 <;> simp [h] <;> omega
  · simp only [Nat.cast_ofNat]
    rw [mexWithHeightBound_iff k r₁ r₂ capr (by omega) (by omega) (by omega)
      (Int.le_max_left _ _) hcapr.2]
    dsimp [capr]
    omega

end CastleNim.Strip.Initial
