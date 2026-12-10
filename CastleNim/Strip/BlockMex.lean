import CastleNim.Strip.RayMex
import CastleNim.Block.Mex

namespace CastleNim.Strip
open Block

private theorem blockValue_adjacent_strip (k q₁ q₂ r₁ r₂ : Int) (hq₁ : 2 ≤ q₁) (hq₂ : q₂ = q₁ + 1)
    (hrlt : r₂ < r₁) : blockValue k q₁ q₂ r₁ r₂ = 4 + stripOffset k q₁ r₁ r₂ ∧
    blockValue k q₂ q₁ r₂ r₁ = 4 + stripOffset k q₁ r₁ r₂ := by
  subst q₂
  have hval : blockValue k q₁ (q₁ + 1) r₁ r₂ = 4 + stripOffset k q₁ r₁ r₂ := by
    simp [blockValue, orderedBlockValue, adjacentStripValue, show q₁ ≤ q₁ + 1 by omega,
      show q₁ ≠ 1 by omega, show q₁ ≠ 0 by omega, hrlt]
  exact ⟨hval, (blockValue_comm k (q₁ + 1) q₁ r₂ r₁).trans hval⟩

/-- Every high-valued strip move belongs to one of the three rays and is capped. -/
theorem stripHits_and_caps_of_blockValue_eq (k q r₁ r₂ q₁' q₂' r₁' r₂' m : Int) (hq : 3 ≤ q)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) (hm0 : 0 ≤ m)
    (hm : IsBlockMove k q (q + 1) r₁ r₂ q₁' q₂' r₁' r₂')
    (hv : blockValue k q₁' q₂' r₁' r₂' = 4 + m) :
    StripHits k q r₁ r₂ m ∧ LexLE q₁' r₁' (q + 1) r₂ ∧ LexLE q₂' r₂' (q + 1) r₂ := by
  unfold IsBlockMove IsBlockShift at hm
  have hg : (q₂' = q₁' + 1 ∧ r₂' < r₁') ∨ (q₁' = q₂' + 1 ∧ r₁' < r₂') := by
    unfold blockValue orderedBlockValue quotientParity at hv
    simp only [show q₁' ≠ 1 by omega, show q₂' ≠ 1 by omega, ite_false] at hv
    repeat' first | omega | split at hv
  refine ⟨(stripHits_iff_rays k q r₁ r₂ m hr₂ hr₁k).2 ?_,
    by unfold LexLE; omega, by unfold LexLE; omega⟩
  have hcases :
      (q₁' = q - 1 ∧ q₂' = q ∧ r₁' = r₁ ∧ r₂ ≤ r₂' ∧ r₂' < r₁) ∨
      (q₁' = q - 1 ∧ q₂' = q ∧ r₂' = r₂ ∧ r₁ ≤ r₁') ∨
      (q₁' = q + 1 ∧ q₂' = q ∧ r₂' = r₂ ∧ r₁' < r₂) := by omega
  rcases hcases with
    ⟨hq₁', hq₂', hr₁', _, _⟩ | ⟨hq₁', hq₂', hr₂', _⟩ | ⟨hq₁', hq₂', hr₂', _⟩
  · subst q₁' q₂' r₁'
    rw [(blockValue_adjacent_strip k (q - 1) q r₁ r₂' (by omega) (by omega) (by omega)).1] at hv
    exact Or.inl ⟨r₂', by omega, by omega, by omega⟩
  · subst q₁' q₂' r₂'
    rw [(blockValue_adjacent_strip k (q - 1) q r₁' r₂ (by omega) (by omega) (by omega)).1] at hv
    exact Or.inr (Or.inl ⟨r₁', by omega, by omega, by omega⟩)
  · subst q₁' q₂' r₂'
    rw [(blockValue_adjacent_strip k q (q + 1) r₂ r₁' (by omega) rfl (by omega)).2] at hv
    exact Or.inr (Or.inr ⟨r₁', by omega, by omega, by omega⟩)

/-- The strip image is exactly the high-valued capped block successor image. -/
theorem stripHits_iff_exists_capped_blockMove (k q r₁ r₂ m : Int) (hq : 3 ≤ q)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) (hm0 : 0 ≤ m) :
    StripHits k q r₁ r₂ m ↔
      ∃ q₁' q₂' r₁' r₂', IsBlockMove k q (q + 1) r₁ r₂ q₁' q₂' r₁' r₂' ∧
        LexLE q₁' r₁' (q + 1) r₂ ∧ LexLE q₂' r₂' (q + 1) r₂ ∧
        blockValue k q₁' q₂' r₁' r₂' = 4 + m := by
  constructor
  · intro hhit
    suffices hwit : ∃ q₁' q₂' r₁' r₂',
        IsBlockMove k q (q + 1) r₁ r₂ q₁' q₂' r₁' r₂' ∧
        blockValue k q₁' q₂' r₁' r₂' = 4 + m by
      obtain ⟨q₁', q₂', r₁', r₂', hmove, hv⟩ := hwit
      obtain ⟨_, hcap₁, hcap₂⟩ := stripHits_and_caps_of_blockValue_eq k q r₁ r₂
        q₁' q₂' r₁' r₂' m hq hr₂ hrlt hr₁k hm0 hmove hv
      exact ⟨q₁', q₂', r₁', r₂', hmove, hcap₁, hcap₂, hv⟩
    rcases (stripHits_iff_rays k q r₁ r₂ m hr₂ hr₁k).1 hhit with
      ⟨r', hlo, hhi, hv⟩ | ⟨r', hlo, hhi, hv⟩ | ⟨r', hlo, hhi, hv⟩
    · refine ⟨q - 1, q, r₁, r', by unfold IsBlockMove IsBlockShift; omega, ?_⟩
      rw [(blockValue_adjacent_strip k (q - 1) q r₁ r' (by omega) (by omega) (by omega)).1, hv]
    · refine ⟨q - 1, q, r', r₂, by unfold IsBlockMove IsBlockShift; omega, ?_⟩
      rw [(blockValue_adjacent_strip k (q - 1) q r' r₂ (by omega) (by omega) (by omega)).1, hv]
    · refine ⟨q + 1, q, r', r₂, by unfold IsBlockMove IsBlockShift; omega, ?_⟩
      rw [(blockValue_adjacent_strip k q (q + 1) r₂ r' (by omega) rfl (by omega)).2, hv]
  · rintro ⟨q₁', q₂', r₁', r₂', hm, _, _, hv⟩
    exact (stripHits_and_caps_of_blockValue_eq k q r₁ r₂ q₁' q₂' r₁' r₂' m
      hq hr₂ hrlt hr₁k hm0 hm hv).1

theorem mexAtSourceHeight (k q r₁ r₂ : Int) (hk : 0 < k) (hq : 3 ≤ q)
    (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) (hmex : StripMexAt k q r₁ r₂) :
    Block.MexAtSourceHeight k q (q + 1) r₁ r₂ := by
  have he := (blockValue_adjacent_strip k q (q + 1) r₁ r₂ (by omega) rfl hrlt).1
  have hc := Formula.stripOffset_nonneg k q r₁ r₂ hk
  constructor
  · intro q₁' q₂' r₁' r₂' hm hv
    rw [he] at hv
    rcases (stripHits_and_caps_of_blockValue_eq k q r₁ r₂ q₁' q₂' r₁' r₂' _
      hq hr₂ hrlt hr₁k hc hm hv).1 with
      ⟨j, hlo, hhi, hv'⟩ | ⟨j, hlo, hhi, hv'⟩
    · exact hmex.1 j hlo hhi hv'
    · exact hmex.2.1 j hlo hhi hv'
  · intro m hm0 hm
    by_cases hlow : m < 4
    · exact parity_witness k q (q + 1) r₁ r₂ m (by omega) (by omega) (by omega)
        (by omega) (by omega) ⟨hm0, hlow⟩ (Or.inr ⟨hq, rfl, hrlt⟩)
    · rw [he] at hm
      obtain ⟨q₁', q₂', r₁', r₂', hmove, hcap₁, hcap₂, hv⟩ :=
        (stripHits_iff_exists_capped_blockMove k q r₁ r₂ (m - 4) hq hr₂ hrlt hr₁k (by omega)).1
          (hmex.2.2 _ (by omega) (by omega))
      exact ⟨q₁', q₂', r₁', r₂', hmove, hcap₁, hcap₂, by omega⟩

theorem mexAtWitnessCap_of_stripMexAt (k q r₁ r₂ : Nat) (hk : 0 < k) (hq : 3 ≤ q)
    (hrlt : r₂ < r₁) (hr₁k : r₁ < k) (hmex : StripMexAt k q r₁ r₂) :
    MexAtWitnessCap k (q * k + r₁, q * k + k + r₂) := by
  simpa only [Nat.add_mul, Nat.one_mul] using
    mexAtWitnessCap k q (q + 1) r₁ r₂ hk hr₁k (by omega)
      (mexAtSourceHeight k q r₁ r₂ (by omega) (by omega) (by omega) (by omega) (by omega) hmex)

end CastleNim.Strip
