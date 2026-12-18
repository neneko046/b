module

public import CastleNim.Formula
public import CastleNim.Block.NonStrip

/-!
# Block Mex

Successor images and mex certificates on the exceptional finite boards.
-/

public section

namespace CastleNim.Finite
open Block

def boundaryBlockValue (k c q₁ q₂ r₁ r₂ : ℤ) : ℤ :=
  if q₁ = 2 ∧ q₂ = 3 then boundaryStripValue c r₁ r₂
  else if q₁ = 3 ∧ q₂ = 2 then boundaryStripValue c r₂ r₁
  else blockValue k q₁ q₂ r₁ r₂

theorem boundaryValueInt_eq_boundaryBlockValue (k c q₁ q₂ r₁ r₂ : ℤ) (hk : 0 < k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k) :
    boundaryValueInt k c (q₁ * k + r₁) (q₂ * k + r₂) = boundaryBlockValue k c q₁ q₂ r₁ r₂ := by
  obtain ⟨hq₁, hrem₁⟩ := div_mul_add_mod k q₁ r₁ hk hr₁.1 hr₁.2
  obtain ⟨hq₂, hrem₂⟩ := div_mul_add_mod k q₂ r₂ hk hr₂.1 hr₂.2
  simp only [boundaryValueInt, hq₁, hrem₁, hq₂, hrem₂, boundaryBlockValue,
    infiniteGrundyFormulaInt_eq_blockValue k q₁ q₂ r₁ r₂ hk hr₁ hr₂]

/-- A single coordinate lies inside the entire truncated board (not only its edge). -/
def InsideBoundaryCoord (k c q r : ℤ) : Prop :=
  0 ≤ q ∧ 0 ≤ r ∧ r < k ∧ (q < 3 ∨ q = 3 ∧ r ≤ c)

theorem insideBoundaryCoord_iff (k c q r : ℤ) (hk : 0 < k) (hc : 0 ≤ c ∧ c < k)
    (hr : 0 ≤ r ∧ r < k) :
    InsideBoundaryCoord k c q r ↔ 0 ≤ q * k + r ∧ q * k + r ≤ 3 * k + c := by
  rw [blockCoord_nonneg_iff k q r hk hr, blockCoord_le_iff_lexLE k q 3 r c hk hr hc]
  unfold InsideBoundaryCoord; simp only [lexLE_iff]
  omega

def IsBoundaryBlockMove (k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' : ℤ) : Prop :=
  InsideBoundaryCoord k c q₁' r₁' ∧ InsideBoundaryCoord k c q₂' r₂' ∧
  ((q₁' = q₁ - 1 ∧ r₁' = r₁ ∧ IsBlockShift q₂ r₂ q₂' r₂') ∨
   (q₂' = q₂ - 1 ∧ r₂' = r₂ ∧ IsBlockShift q₁ r₁ q₁' r₁'))

def HitsBlockValue (k c q₁ q₂ r₁ r₂ m : ℤ) : Prop :=
  ∃ q₁' q₂' r₁' r₂' : ℤ,
    IsBoundaryBlockMove k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ∧ boundaryBlockValue k c q₁' q₂' r₁' r₂' = m

-- The finite target restriction is exactly the original block move with a cap.
theorem isBoundaryBlockMove_iff (k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' : ℤ) :
    IsBoundaryBlockMove k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ↔
      IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ∧
      LexLE q₁' r₁' 3 c ∧ LexLE q₂' r₂' 3 c := by
  unfold IsBoundaryBlockMove InsideBoundaryCoord; simp only [lexLE_iff]
  constructor
  · rintro ⟨⟨hq₁', hr₁', hr₁k', hcap₁⟩, ⟨hq₂', hr₂', hr₂k', hcap₂⟩, hm⟩
    exact ⟨IsBlockMove.of_directions hm ⟨hq₁', hr₁', hr₁k'⟩ ⟨hq₂', hr₂', hr₂k'⟩, hcap₁, hcap₂⟩
  · rintro ⟨hm, hcap₁, hcap₂⟩
    obtain ⟨hq₁', hr₁', hr₁k'⟩ := hm.fst_bounds
    obtain ⟨hq₂', hr₂', hr₂k'⟩ := hm.snd_bounds
    exact ⟨⟨hq₁', hr₁', hr₁k', hcap₁⟩, ⟨hq₂', hr₂', hr₂k', hcap₂⟩, hm.directions⟩

/-- A boundary label is hit exactly by a block successor satisfying both board caps. -/
theorem hitsBlockValue_iff_exists_capped_blockMove (k c q₁ q₂ r₁ r₂ m : ℤ) :
    HitsBlockValue k c q₁ q₂ r₁ r₂ m ↔
      ∃ q₁' q₂' r₁' r₂', IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ∧
        LexLE q₁' r₁' 3 c ∧ LexLE q₂' r₂' 3 c ∧ boundaryBlockValue k c q₁' q₂' r₁' r₂' = m := by
  simp only [HitsBlockValue, isBoundaryBlockMove_iff, and_assoc]

/-- The boundary-strip successor image is an initial interval and two conditional singletons. -/
def boundaryStripValues (k c r₁ r₂ : ℤ) : Finset ℤ :=
  Finset.Ico 0 (max (3 + c + r₂) (r₁ + 1)) ∪
    (({k + 2} : Finset ℤ).filter (fun _ => 2 ≤ r₁) ∪
      ({k + 3} : Finset ℤ).filter (fun _ => r₂ = 0))

def BoundaryStripValueImage (k c r₁ r₂ m : ℤ) : Prop :=
  m ∈ boundaryStripValues k c r₁ r₂

theorem boundaryStripValueImage_iff_mem_boundaryStripValues (k c r₁ r₂ m : ℤ) :
    BoundaryStripValueImage k c r₁ r₂ m ↔ m ∈ boundaryStripValues k c r₁ r₂ :=
  Iff.rfl

theorem boundaryStripValueImage_iff (k c r₁ r₂ m : ℤ) :
    BoundaryStripValueImage k c r₁ r₂ m ↔
      (0 ≤ m ∧ m < max (3 + c + r₂) (r₁ + 1)) ∨
      (2 ≤ r₁ ∧ m = k + 2) ∨ (r₂ = 0 ∧ m = k + 3) := by
  simp only [BoundaryStripValueImage, boundaryStripValues, Finset.mem_union,
    Finset.mem_Ico, Finset.mem_filter, Finset.mem_singleton]
  omega

theorem hitsBlockValue_iff_boundaryStripValueImage (k c r₁ r₂ m : ℤ)
    (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1)
    (hr₂ : 0 ≤ r₂ ∧ r₂ ≤ c) (hr₁ : r₂ < r₁ ∧ r₁ < k) :
    HitsBlockValue k c 2 3 r₁ r₂ m ↔ BoundaryStripValueImage k c r₁ r₂ m := by
  rw [boundaryStripValueImage_iff]
  constructor
  · rintro ⟨q₁', q₂', r₁', r₂', ⟨hin₁', hin₂', hm⟩, hv⟩
    unfold InsideBoundaryCoord at hin₁' hin₂'
    simp only [isBlockShift_iff_cases] at hm
    have hg : (q₁' = 1 ∧ q₂' = 2 ∧ ((r₁' = r₁ ∧ r₂ ≤ r₂') ∨ (r₂' = r₂ ∧ r₁ ≤ r₁'))) ∨
        (q₁' = 1 ∧ q₂' = 3 ∧ r₁' = r₁) ∨ (q₁' = 2 ∧ q₂' = 2) ∨
        (q₁' = 3 ∧ q₂' = 2 ∧ r₂' = r₂ ∧ r₁' < r₁) := by omega
    rcases hg with ⟨rfl, rfl, hcase⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, hcase⟩ <;>
      simp only [boundaryBlockValue, blockValue, orderedBlockValue, quotientParity,
        quotientOneValue, boundaryStripValue, Int.reduceEq, Int.reduceLE, true_and, false_and,
        ite_true, ite_false] at hv <;> omega
  · intro hm
    simp only [Int.max_def] at hm
    by_cases hcommon : m ≤ c + 2 ∨ QuotientOneRowImage k r₁ r₂ m
    · obtain ⟨q₁', q₂', r₁', r₂', hmove, hcap₁, hcap₂, hval, hshape⟩ :=
        initialStrip_common_witness k r₁ r₂ c m hr₂.1 hr₁.1 hr₁.2 hr₂.2 (by omega) (by omega)
          (hcommon.elim (fun h => Or.inl ⟨by omega, h, by omega⟩) Or.inr)
      refine ⟨q₁', q₂', r₁', r₂',
        (isBoundaryBlockMove_iff k c 2 3 r₁ r₂ q₁' q₂' r₁' r₂').2 ⟨hmove, hcap₁, hcap₂⟩, ?_⟩
      rcases hshape with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simpa [boundaryBlockValue, boundaryStripValue, blockValue, orderedBlockValue,
          quotientParity] using hval
    have hrow : ¬ QuotientOneRowImage k r₁ r₂ m := fun h => hcommon (Or.inr h)
    rw [quotientOneRowImage_iff] at hrow
    have hrev : m = 4 ∧ r₂ = 1 := by omega
    refine ⟨3, 2, 0, r₂,
      by
        apply (isBoundaryBlockMove_iff k c 2 3 r₁ r₂ 3 2 0 r₂).mpr
        refine ⟨?_, ?_, ?_⟩
        · apply IsBlockMove.of_snd (IsBlockShift.of_succ rfl (by omega)) <;> omega
        all_goals rw [lexLE_iff]; omega, ?_⟩
    simp [boundaryBlockValue, boundaryStripValue, hrev.2, hrev.1,
      show c = 1 by omega]

-- At any ordered nonstrip source, the corrected source value is unchanged.
private theorem boundaryBlockValue_eq_blockValue_of_not_mem_strip
    (k c q₁ q₂ r₁ r₂ : ℤ) (ho : q₁ ≤ q₂)
    (hn : ¬ (q₁ = 2 ∧ q₂ = 3 ∧ r₂ < r₁)) :
    boundaryBlockValue k c q₁ q₂ r₁ r₂ = blockValue k q₁ q₂ r₁ r₂ := by
  unfold boundaryBlockValue
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    simp [boundaryStripValue, blockValue, orderedBlockValue, quotientParity,
      show ¬ r₂ < r₁ by omega,
      show r₁ ≤ r₂ by omega]
  · rw [ite_eq_right (by omega)]

-- Any change accessible from a nonstrip source is above its mex.
private theorem blockValue_le_two_of_boundaryBlockValue_ne
    (k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' : ℤ)
    (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1) (hin₁ : InsideBoundaryCoord k c q₁ r₁)
    (hin₂ : InsideBoundaryCoord k c q₂ r₂)
    (ho : q₁ ≤ q₂) (hn : ¬ (q₁ = 2 ∧ q₂ = 3 ∧ r₂ < r₁))
    (hm : IsBoundaryBlockMove k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂')
    (hd : blockValue k q₁' q₂' r₁' r₂' ≠ boundaryBlockValue k c q₁' q₂' r₁' r₂') :
    blockValue k q₁ q₂ r₁ r₂ ≤ 2 ∧
    2 < blockValue k q₁' q₂' r₁' r₂' ∧
    2 < boundaryBlockValue k c q₁' q₂' r₁' r₂' := by
  have htarget : (q₁' = 2 ∧ q₂' = 3) ∨ (q₁' = 3 ∧ q₂' = 2) := by
    unfold boundaryBlockValue at hd
    split at hd
    · exact Or.inl (by assumption)
    · split at hd
      · exact Or.inr (by assumption)
      · exact False.elim (hd rfl)
  -- Both target remainders are bounded by c, even on the quotient-two row.
  have hg : r₁' ≤ c ∧ r₂' ≤ c ∧ 2 ≤ q₁ ∧ q₂ = 3 := by
    unfold IsBoundaryBlockMove InsideBoundaryCoord at hm
    simp only [isBlockShift_iff_cases] at hm
    unfold InsideBoundaryCoord at hin₁ hin₂
    omega
  obtain ⟨hr₁', hr₂', hq₁, hq₂⟩ := hg
  have hr₁'0 : 0 ≤ r₁' := hm.1.2.1
  have hr₂'0 : 0 ≤ r₂' := hm.2.1.2.1
  refine ⟨?_, ?_⟩
  · rw [blockValue_eq_quotientParity k q₁ q₂ r₁ r₂ hq₁ ho (by omega)]
    unfold quotientParity
    omega
  · have hv := Formula.stripOffset_nonneg k 2 r₁' r₂' (by omega)
    have hv' := Formula.stripOffset_nonneg k 2 r₂' r₁' (by omega)
    rcases htarget with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [boundaryBlockValue, boundaryStripValue, blockValue, orderedBlockValue,
        quotientParity, adjacentStripValue, Int.reduceEq, Int.reduceLE, true_and,
        false_and, ite_true, ite_false] at hd ⊢ <;> omega

-- No separate nonstrip hypothesis: use the original source-height theorem.
theorem isMex_boundaryBlockValue
    (k c q₁ q₂ r₁ r₂ : ℤ) (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1)
    (hcase : c = 0 ∨ 4 ≤ k) (hin₁ : InsideBoundaryCoord k c q₁ r₁)
    (hin₂ : InsideBoundaryCoord k c q₂ r₂)
    (ho : q₁ ≤ q₂) (hsort : q₁ < q₂ ∨ r₁ ≤ r₂) :
    ¬HitsBlockValue k c q₁ q₂ r₁ r₂ (boundaryBlockValue k c q₁ q₂ r₁ r₂) ∧
    ∀ m : ℤ, 0 ≤ m → m < boundaryBlockValue k c q₁ q₂ r₁ r₂ →
      HitsBlockValue k c q₁ q₂ r₁ r₂ m := by
  by_cases hstrip : q₁ = 2 ∧ q₂ = 3 ∧ r₂ < r₁
  · obtain ⟨rfl, rfl, hrlt⟩ := hstrip
    have hr₂ : 0 ≤ r₂ ∧ r₂ ≤ c := by
      unfold InsideBoundaryCoord at hin₂
      omega
    have hr₁ : r₂ < r₁ ∧ r₁ < k := ⟨hrlt, hin₁.2.2.1⟩
    have he : boundaryBlockValue k c 2 3 r₁ r₂ = max (3 + c + r₂) (r₁ + 1) := by
      simp [boundaryBlockValue, boundaryStripValue, show ¬ r₁ ≤ r₂ by omega]
    rw [he, hitsBlockValue_iff_boundaryStripValueImage k c r₁ r₂ _ hk hc hr₂ hr₁]
    constructor
    · rw [boundaryStripValueImage_iff]
      simp only [Int.max_def]
      split <;> omega
    · intro m hm0 hm
      apply (hitsBlockValue_iff_boundaryStripValueImage k c r₁ r₂ m hk hc hr₂ hr₁).2
      unfold BoundaryStripValueImage boundaryStripValues
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_Ico.mpr ⟨hm0, hm⟩))
  · rw [boundaryBlockValue_eq_blockValue_of_not_mem_strip k c q₁ q₂ r₁ r₂ ho hstrip]
    have hn : ¬ (2 ≤ q₁ ∧ q₂ = q₁ + 1 ∧ r₂ < r₁) := by
      unfold InsideBoundaryCoord at hin₁ hin₂
      omega
    have hmex :=
      Block.NonStrip.mexAtSourceHeight k q₁ q₂ r₁ r₂
        (by omega) hin₁.1 ho hsort
        ⟨hin₁.2.1, hin₁.2.2.1⟩ ⟨hin₂.2.1, hin₂.2.2.1⟩ hn
    rw [Block.mexAtSourceHeight_iff, Block.mexWithHeightBound_iff] at hmex
    obtain ⟨hno, hwit⟩ := hmex
    -- The boundary correction preserves every label at or below the source value.
    have hsameLabel (q₁' q₂' r₁' r₂' m : ℤ)
        (hm : IsBoundaryBlockMove k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂')
        (hle : m ≤ blockValue k q₁ q₂ r₁ r₂) :
        blockValue k q₁' q₂' r₁' r₂' = m ↔ boundaryBlockValue k c q₁' q₂' r₁' r₂' = m := by
      by_cases hd : blockValue k q₁' q₂' r₁' r₂' = boundaryBlockValue k c q₁' q₂' r₁' r₂'
      · rw [hd]
      · have hb :=
          blockValue_le_two_of_boundaryBlockValue_ne k c q₁ q₂ r₁ r₂
            q₁' q₂' r₁' r₂' hk hc hin₁ hin₂ ho hstrip hm hd
        omega
    constructor
    · rintro ⟨q₁', q₂', r₁', r₂', hm, he⟩
      exact hno q₁' q₂' r₁' r₂' ((isBoundaryBlockMove_iff k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂').1 hm).1
        ((hsameLabel q₁' q₂' r₁' r₂' _ hm (by omega)).2 he)
    · intro m hm0 hm
      obtain ⟨q₁', q₂', r₁', r₂', hblockMove, hcap₁, hcap₂, hval⟩ := hwit m hm0 hm
      have hcap : LexLE q₂ r₂ 3 c := (lexLE_iff q₂ r₂ 3 c).2 hin₂.2.2.2
      have hmove :=
        (isBoundaryBlockMove_iff k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂').2
          ⟨hblockMove, hcap₁.trans hcap, hcap₂.trans hcap⟩
      exact ⟨q₁', q₂', r₁', r₂', hmove, (hsameLabel q₁' q₂' r₁' r₂' m hmove (by omega)).1 hval⟩

end CastleNim.Finite
