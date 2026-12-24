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
  · simp only [Block.mexWithHeightBound_iff, Nat.cast_ofNat,
      blockValue_two_three k r₁ r₂ (by omega) (by omega) (by omega),
      ite_eq_left (by omega : (r₂ : ℤ) < r₁)]
    -- The chosen cap preserves every label at or below the source value.
    have himage (bounded : Prop) (m : ℤ) (hm : m ≤ value k r₁ r₂) :=
      (initialStrip_hits_iff k r₁ r₂ capr m (by omega) (by omega) (by omega)
        (Int.le_max_left _ _) hcapr.2 bounded (blockValue k) (by intros; rfl)).trans
        (show _ ↔ 0 ≤ m ∧ m < value k r₁ r₂ from by
          constructor
          · rintro (hcommon | ⟨s, hs, hlt, hv⟩)
            · simp only [quotientOneRowImage_iff] at hcommon
              unfold value at *
              omega
            · rw [blockValue_comm k 3 2 s r₂,
                blockValue_two_three k r₂ s (by omega) (by omega) (by omega), ite_eq_left hlt] at hv
              unfold value at *
              omega
          · rintro ⟨hm0, hlt⟩
            by_cases hcommon : (m ≤ 4 ∧ (m = 4 → 4 ≤ (k : ℤ))) ∨ QuotientOneRowImage k r₁ r₂ m
            · exact Or.inl ⟨hm0, hcommon.elim (fun h => Or.inl (by dsimp [capr]; omega)) Or.inr⟩
            · simp only [quotientOneRowImage_iff] at hcommon
              let s := if (r₂ : ℤ) ≤ 4 then max 0 (m - 5) else m
              have hs : 0 ≤ s ∧ s < r₂ := by dsimp [s]; unfold value at hlt; omega
              refine Or.inr ⟨s, hs.1, hs.2, ?_⟩
              rw [blockValue_comm k 3 2 s r₂,
                blockValue_two_three k r₂ s (by omega) (by omega) (by omega), ite_eq_left hs.2]
              dsimp [s]
              unfold value at hlt ⊢
              repeat' first | omega | split)
    constructor
    · intro q₁' q₂' r₁' r₂' hmove hv
      exact (lt_irrefl _ ((himage False _ le_rfl).1 ⟨_, _, _, _, hmove, False.elim, hv⟩).2)
    · intro m hm0 hm
      simpa only [true_implies, and_assoc] using (himage True m hm.le).2 ⟨hm0, hm⟩

end CastleNim.Strip.Initial
