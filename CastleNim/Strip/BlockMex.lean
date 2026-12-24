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
    (∃ q₁' q₂' r₁' r₂', IsBlockMove k q (q + 1) r₁ r₂ q₁' q₂' r₁' r₂' ∧
      (bounded → LexLE q₁' r₁' (q + 1) r₂ ∧ LexLE q₂' r₂' (q + 1) r₂) ∧
      blockValue k q₁' q₂' r₁' r₂' = m) ↔
      (0 ≤ m ∧ m < 4) ∨ StripHits k q r₁ r₂ (m - 4) := by
  rw [stripHits_iff]
  constructor
  · rintro ⟨q₁', q₂', r₁', r₂', hm, _, rfl⟩
    simp only [isBlockMove_iff, isBlockShift_iff_cases] at hm
    by_cases hlow : blockValue k q₁' q₂' r₁' r₂' < 4
    · have hn := Formula.infiniteGrundyFormulaInt_nonneg k
        (q₁' * k + r₁') (q₂' * k + r₂') (by omega)
      rw [infiniteGrundyFormulaInt_eq_blockValue k q₁' q₂' r₁' r₂' (by omega)
        (by omega) (by omega)] at hn
      exact Or.inl ⟨hn, hlow⟩
    right
    have hg := (blockValue_ge_four_iff_adjacent k q₁' q₂' r₁' r₂'
      (by omega) (by omega) (by omega)).1 (by omega)
    -- The two lower-layer rays have the same quotients; the remaining ray wraps.
    by_cases hleft : q₁' = q - 1
    · have hq₂' : q₂' = q := by omega
      subst q₁' q₂'
      rw [blockValue_adjacent_strip k (q - 1) q r₁' r₂' (by omega) (by omega) (by omega)]
      by_cases hkeep : r₁' = r₁
      · subst r₁'
        exact Or.inl ⟨r₂', by omega, by omega, by omega⟩
      · have hr₂' : r₂' = r₂ := by omega
        subst r₂'
        exact Or.inr (Or.inl ⟨r₁', by omega, by omega, by omega⟩)
    · have ⟨hq₁', hq₂', hr₂'⟩ : q₁' = q + 1 ∧ q₂' = q ∧ r₂' = r₂ := by omega
      subst q₁' q₂' r₂'
      rw [blockValue_comm, blockValue_adjacent_strip k q (q + 1) r₂ r₁' (by omega) rfl (by omega)]
      exact Or.inr (Or.inr ⟨r₁', by omega, by omega, by omega⟩)
  · rintro (hlo | hstrip)
    · obtain ⟨q₁', q₂', r₁', r₂', hmove, hcap₁, hcap₂, hv⟩ :=
        parity_witness k q (q + 1) r₁ r₂ m (by omega) (by omega) (by omega)
          (by omega) (by omega) hlo (Or.inr ⟨hq, rfl, hrlt⟩)
      exact ⟨q₁', q₂', r₁', r₂', hmove, fun _ => ⟨hcap₁, hcap₂⟩, hv⟩
    rcases hstrip with ⟨r', hlo, hhi, hv⟩ | ⟨r', hlo, hhi, hv⟩ | ⟨r', hlo, hhi, hv⟩
    case' inl => refine ⟨q - 1, q, r₁, r', ?_, ?_, ?_⟩
    case' inr.inl => refine ⟨q - 1, q, r', r₂, ?_, ?_, ?_⟩
    case' inr.inr =>
      refine ⟨q + 1, q, r', r₂, ?_, ?_, ?value⟩
      case' value => rw [blockValue_comm]
    all_goals
      first
      | simp (disch := omega) only [blockValue_adjacent_strip, hv]; omega
      | simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff]; omega

theorem mexAtSourceHeight (k q r₁ r₂ : ℤ) (hk : 0 < k) (hq : 3 ≤ q)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) (hmex : StripMexAt k q r₁ r₂) :
    Block.MexAtSourceHeight k q (q + 1) r₁ r₂ := by
  have he := blockValue_adjacent_strip k q (q + 1) r₁ r₂ (by omega) rfl hrlt
  have hc := Formula.stripOffset_nonneg k q r₁ r₂ hk
  have hno (m : ℤ) := laterStrip_hits_iff k q r₁ r₂ m hq hr₂ hrlt hr₁k False
  have hwit (m : ℤ) := laterStrip_hits_iff k q r₁ r₂ m hq hr₂ hrlt hr₁k True
  simp only [false_implies, true_and] at hno
  simp only [true_implies, and_assoc] at hwit
  rw [Block.mexAtSourceHeight_iff, Block.mexWithHeightBound_iff]
  simp only [he, ne_eq, ← not_and, ← not_exists, hno, hwit]
  rw [stripMexAt_iff, offsetMex_iff] at hmex
  constructor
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
