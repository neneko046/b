module

public import CastleNim.Strip.RayMex
public import CastleNim.Block.Mex

/-!
# Block Mex

Transport of strip certificates to capped moves in block coordinates.
-/

public section

namespace CastleNim.Strip
open Block

/-- The full successor image of a later strip consists of the four parity labels
    and the three strip-ray images translated by four. It is unchanged by the
    source-height cap. -/
theorem laterStrip_hits_iff (k q r₁ r₂ m : ℤ) (hq : 3 ≤ q)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) (bounded : Prop) :
    HitsValue k q (q + 1) r₁ r₂ (q + 1) r₂ (blockValue k) bounded m ↔
      (0 ≤ m ∧ m < 4) ∨ m - 4 ∈ stripOffsets k q r₁ r₂ := by
  rw [descendingStrip_hits_iff k q r₁ r₂ r₂ m (by omega) hr₂ hrlt hr₁k le_rfl
    (blockValue k) bounded (0 ≤ m ∧ m < 4)
    (fun hlo => parity_witness k q (q + 1) r₁ r₂ m (by omega) (by omega) (by omega)
      (by omega) (by omega) hlo (Or.inr ⟨hq, rfl, hrlt⟩) bounded)
    (by
      rintro u v x y hm _ hs rfl
      simp only [isBlockMove_iff, isBlockShift_iff_cases] at hm
      refine ⟨blockValue_nonneg k u v x y (by omega) (by omega) (by omega), ?_⟩
      exact lt_of_not_ge fun h => hs ((blockValue_ge_four_iff_adjacent k u v x y
        (by omega) (by omega) (by omega)).mp h)), mem_stripOffsets_iff]
  refine or_congr Iff.rfl (or_congr ?_ (or_congr ?_ ?_))
  all_goals
    refine exists_congr fun r => and_congr_right fun hlo => and_congr_right fun hhi => ?_
  case' refine_3 => rw [blockValue_comm]
  all_goals rw [blockValue_adjacent_strip _ _ _ _ _ (by omega) (by omega) (by omega)]
  all_goals omega

theorem mexAtSourceHeight (k q r₁ r₂ : ℤ) (hk : 0 < k) (hq : 3 ≤ q)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) (hmex : StripMexAt k q r₁ r₂) :
    Block.MexWithHeightBound k q (q + 1) r₁ r₂ (q + 1) r₂ (blockValue k) False := by
  have he := blockValue_adjacent_strip k q (q + 1) r₁ r₂ (by omega) rfl hrlt
  have hc := Formula.stripOffset_nonneg k q r₁ r₂ hk
  rw [stripMexAt_iff, offsetMex_iff] at hmex
  constructor <;> simp only [he, laterStrip_hits_iff k q r₁ r₂ _ hq hr₂ hrlt hr₁k]
  · simpa only [show ¬ 4 + stripOffset k q r₁ r₂ < 4 by omega, and_false, false_or,
      show 4 + stripOffset k q r₁ r₂ - 4 = stripOffset k q r₁ r₂ by omega] using hmex.1
  · intro m hm0 hm
    by_cases hlow : m < 4
    · exact Or.inl ⟨hm0, hlow⟩
    · exact Or.inr (hmex.2 _ (by omega) (by omega))

theorem mexAtWitnessCap_of_stripMexAt (k q r₁ r₂ : ℕ) (hk : 0 < k) (hq : 3 ≤ q)
    (hrlt : r₂ < r₁) (hr₁k : r₁ < k) (hmex : StripMexAt k q r₁ r₂) :
    MexAtWitnessCap k (q * k + r₁, q * k + k + r₂) := by
  simpa only [Nat.add_mul, Nat.one_mul] using
    mexAtWitnessCap k q (q + 1) r₁ r₂ hk hr₁k (by omega)
      (mexAtSourceHeight k q r₁ r₂ (by omega) (by omega) (by omega) (by omega) (by omega) hmex)

end CastleNim.Strip
