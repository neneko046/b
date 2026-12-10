import CastleNim.Formula
import CastleNim.Mex.Basic
import CastleNim.Block.NonStrip

namespace CastleNim.Finite
open Block

def boundaryBlockValue (k c q₁ q₂ r₁ r₂ : Int) : Int :=
  if q₁ = 2 ∧ q₂ = 3 then boundaryStripValue c r₁ r₂
  else if q₁ = 3 ∧ q₂ = 2 then boundaryStripValue c r₂ r₁
  else blockValue k q₁ q₂ r₁ r₂

theorem boundaryValueInt_eq_boundaryBlockValue (k c q₁ q₂ r₁ r₂ : Int) (hk : 0 < k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k) :
    boundaryValueInt k c (q₁ * k + r₁) (q₂ * k + r₂) = boundaryBlockValue k c q₁ q₂ r₁ r₂ := by
  obtain ⟨hq₁, hrem₁⟩ := div_mul_add_mod k q₁ r₁ hk hr₁.1 hr₁.2
  obtain ⟨hq₂, hrem₂⟩ := div_mul_add_mod k q₂ r₂ hk hr₂.1 hr₂.2
  simp only [boundaryValueInt, hq₁, hrem₁, hq₂, hrem₂, boundaryBlockValue,
    infiniteGrundyFormulaInt_eq_blockValue k q₁ q₂ r₁ r₂ hk hr₁ hr₂]

/-- A single coordinate lies inside the entire truncated board (not only its edge). -/
def InsideBoundaryCoord (k c q r : Int) : Prop :=
  0 ≤ q ∧ 0 ≤ r ∧ r < k ∧ (q < 3 ∨ q = 3 ∧ r ≤ c)

theorem insideBoundaryCoord_iff (k c q r : Int) (hk : 0 < k) (hc : 0 ≤ c ∧ c < k)
    (hr : 0 ≤ r ∧ r < k) :
    InsideBoundaryCoord k c q r ↔ 0 ≤ q * k + r ∧ q * k + r ≤ 3 * k + c := by
  rw [blockCoord_nonneg_iff k q r hk hr, blockCoord_le_iff_lexLE k q 3 r c hk hr hc]
  unfold InsideBoundaryCoord LexLE
  omega

def IsBoundaryBlockMove (k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' : Int) : Prop :=
  InsideBoundaryCoord k c q₁' r₁' ∧ InsideBoundaryCoord k c q₂' r₂' ∧
  ((q₁' = q₁ - 1 ∧ r₁' = r₁ ∧ IsBlockShift q₂ r₂ q₂' r₂') ∨
   (q₂' = q₂ - 1 ∧ r₂' = r₂ ∧ IsBlockShift q₁ r₁ q₁' r₁'))

def HitsBlockValue (k c q₁ q₂ r₁ r₂ m : Int) : Prop :=
  ∃ q₁' q₂' r₁' r₂' : Int,
    IsBoundaryBlockMove k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ∧ boundaryBlockValue k c q₁' q₂' r₁' r₂' = m

-- The finite target restriction is exactly the original block move with a cap.
theorem isBoundaryBlockMove_iff (k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' : Int) :
    IsBoundaryBlockMove k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ↔
      IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ∧
      LexLE q₁' r₁' 3 c ∧ LexLE q₂' r₂' 3 c := by
  unfold IsBoundaryBlockMove InsideBoundaryCoord IsBlockMove LexLE
  constructor
  · rintro ⟨⟨hq₁', hr₁', hr₁k', hcap₁⟩, ⟨hq₂', hr₂', hr₂k', hcap₂⟩, hm⟩
    exact ⟨⟨hq₁', hq₂', ⟨hr₁', hr₁k'⟩, ⟨hr₂', hr₂k'⟩, hm⟩, hcap₁, hcap₂⟩
  · rintro ⟨⟨hq₁', hq₂', ⟨hr₁', hr₁k'⟩, ⟨hr₂', hr₂k'⟩, hm⟩, hcap₁, hcap₂⟩
    exact ⟨⟨hq₁', hr₁', hr₁k', hcap₁⟩, ⟨hq₂', hr₂', hr₂k', hcap₂⟩, hm⟩

/-- The boundary-strip successor image consists of an initial interval and two possible outliers. -/
def BoundaryStripValueImage (k c r₁ r₂ m : Int) : Prop :=
  (0 ≤ m ∧ m < max (3 + c + r₂) (r₁ + 1)) ∨ (r₁ ≥ 2 ∧ m = k + 2) ∨ (r₂ = 0 ∧ m = k + 3)

theorem hitsBlockValue_iff_boundaryStripValueImage (k c r₁ r₂ m : Int)
    (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1)
    (hr₂ : 0 ≤ r₂ ∧ r₂ ≤ c) (hr₁ : r₂ < r₁ ∧ r₁ < k) :
    HitsBlockValue k c 2 3 r₁ r₂ m ↔ BoundaryStripValueImage k c r₁ r₂ m := by
  constructor
  · rintro ⟨q₁', q₂', r₁', r₂', ⟨hin₁', hin₂', hm⟩, hv⟩
    unfold InsideBoundaryCoord at hin₁' hin₂'
    unfold IsBlockShift at hm
    have hg : (q₁' = 1 ∧ q₂' = 2 ∧ ((r₁' = r₁ ∧ r₂ ≤ r₂') ∨ (r₂' = r₂ ∧ r₁ ≤ r₁'))) ∨
        (q₁' = 1 ∧ q₂' = 3 ∧ r₁' = r₁) ∨ (q₁' = 2 ∧ q₂' = 2) ∨
        (q₁' = 3 ∧ q₂' = 2 ∧ r₂' = r₂ ∧ r₁' < r₁) := by omega
    unfold BoundaryStripValueImage
    rcases hg with ⟨rfl, rfl, hcase⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, hcase⟩ <;>
      simp [boundaryBlockValue, blockValue, orderedBlockValue, quotientParity, quotientOneValue,
        boundaryStripValue, Int.max_def] at hv ⊢ <;>
      (repeat' first | omega | split at hv | split)
  · intro hm
    unfold BoundaryStripValueImage at hm
    simp only [Int.max_def] at hm
    by_cases hlo : m ≤ c + 2
    · obtain ⟨q₁', q₂', r₁', r₂', hmove, hcap₁, hcap₂, hval, hshape⟩ :=
        initialStrip_low_witness k r₁ r₂ c m hr₂.1 hr₁.1 hr₁.2 hr₂.2 (by omega) (by omega)
          (by omega) hlo (by omega)
      refine ⟨q₁', q₂', r₁', r₂',
        (isBoundaryBlockMove_iff k c 2 3 r₁ r₂ q₁' q₂' r₁' r₂').2 ⟨hmove, hcap₁, hcap₂⟩, ?_⟩
      rcases hshape with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simpa [boundaryBlockValue, boundaryStripValue, blockValue, orderedBlockValue,
          quotientParity] using hval
    by_cases hrev : m = 4 ∧ r₂ = 1
    · refine ⟨3, 2, 0, r₂,
        by unfold IsBoundaryBlockMove InsideBoundaryCoord IsBlockShift; omega, ?_⟩
      simp [boundaryBlockValue, boundaryStripValue, hrev.2, hrev.1,
        show c = 1 by omega, Int.max_def]
    obtain ⟨r₂', hrlo, hrhi, he⟩ :=
      (quotientOneValue_two_image k r₁ r₂ m hr₂.1 ⟨by omega, hr₁.2⟩).2
        (by omega)
    refine ⟨1, 2, r₁, r₂',
      by unfold IsBoundaryBlockMove InsideBoundaryCoord IsBlockShift; omega, ?_⟩
    simpa [boundaryBlockValue, blockValue, orderedBlockValue] using he

-- At any ordered nonstrip source, the corrected source value is unchanged.
theorem boundaryBlockValue_eq_blockValue_of_not_mem_strip
    (k c q₁ q₂ r₁ r₂ : Int) (ho : q₁ ≤ q₂)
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

-- Both value functions exceed two on an accessible corrected strip target.
private theorem strip_target_values_gt_two (k c r₁ r₂ : Int)
    (hk : 0 < k) (hc : 0 ≤ c) (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) :
    2 < blockValue k 2 3 r₁ r₂ ∧ 2 < boundaryStripValue c r₁ r₂ := by
  have hn := Formula.stripOffset_nonneg k 2 r₁ r₂ hk
  simp [blockValue, orderedBlockValue, adjacentStripValue, boundaryStripValue, hrlt,
    show ¬ r₁ ≤ r₂ by omega]
  omega

-- Any change accessible from a nonstrip source is above its mex.
theorem blockValue_le_two_of_boundaryBlockValue_ne
    (k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' : Int)
    (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1) (hin₁ : InsideBoundaryCoord k c q₁ r₁)
    (hin₂ : InsideBoundaryCoord k c q₂ r₂)
    (ho : q₁ ≤ q₂) (hn : ¬ (q₁ = 2 ∧ q₂ = 3 ∧ r₂ < r₁))
    (hm : IsBoundaryBlockMove k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂')
    (hd : blockValue k q₁' q₂' r₁' r₂' ≠ boundaryBlockValue k c q₁' q₂' r₁' r₂') :
    blockValue k q₁ q₂ r₁ r₂ ≤ 2 ∧
    2 < blockValue k q₁' q₂' r₁' r₂' ∧
    2 < boundaryBlockValue k c q₁' q₂' r₁' r₂' := by
  have htarget : (q₁' = 2 ∧ q₂' = 3) ∨ (q₁' = 3 ∧ q₂' = 2) := by
    by_cases h23 : q₁' = 2 ∧ q₂' = 3
    · exact Or.inl h23
    · by_cases h32 : q₁' = 3 ∧ q₂' = 2
      · exact Or.inr h32
      · simp [boundaryBlockValue, h23, h32] at hd
  have hsrc : (q₁ = 2 ∧ q₂ = 3 ∧ r₁ ≤ r₂) ∨ (q₁ = 3 ∧ q₂ = 3) := by
    unfold IsBoundaryBlockMove InsideBoundaryCoord IsBlockShift at hm
    unfold InsideBoundaryCoord at hin₁ hin₂
    omega
  refine ⟨?_, ?_⟩
  · rcases hsrc with ⟨rfl, rfl, hrle⟩ | ⟨rfl, rfl⟩
    · simp [blockValue, orderedBlockValue, quotientParity, show ¬ r₂ < r₁ by omega]
    · simp [blockValue, orderedBlockValue, quotientParity]
  · rcases htarget with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hlt : r₂' < r₁'
      · simpa [boundaryBlockValue] using
          strip_target_values_gt_two k c r₁' r₂' (by omega) hc.1 hm.2.1.2.1 hlt
      · exact False.elim (hd (boundaryBlockValue_eq_blockValue_of_not_mem_strip
          k c 2 3 r₁' r₂' (by omega) (by omega)).symm)
    · by_cases hlt : r₁' < r₂'
      · simpa [boundaryBlockValue, blockValue] using
          strip_target_values_gt_two k c r₂' r₁' (by omega) hc.1 hm.1.2.1 hlt
      · exact False.elim (hd (by simp [boundaryBlockValue, blockValue, orderedBlockValue,
          quotientParity, boundaryStripValue, hlt, show r₂' ≤ r₁' by omega]))

-- No separate nonstrip hypothesis: use the original source-height theorem.
theorem isMex_boundaryBlockValue
    (k c q₁ q₂ r₁ r₂ : Int) (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1)
    (hcase : c = 0 ∨ 4 ≤ k) (hin₁ : InsideBoundaryCoord k c q₁ r₁)
    (hin₂ : InsideBoundaryCoord k c q₂ r₂)
    (ho : q₁ ≤ q₂) (hsort : q₁ < q₂ ∨ r₁ ≤ r₂) :
    ¬HitsBlockValue k c q₁ q₂ r₁ r₂ (boundaryBlockValue k c q₁ q₂ r₁ r₂) ∧
    ∀ m : Int, 0 ≤ m → m < boundaryBlockValue k c q₁ q₂ r₁ r₂ →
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
    · unfold BoundaryStripValueImage
      simp only [Int.max_def]
      split <;> omega
    · intro m hm0 hm
      exact (hitsBlockValue_iff_boundaryStripValueImage k c r₁ r₂ m hk hc hr₂ hr₁).2
        (Or.inl ⟨hm0, hm⟩)
  · rw [boundaryBlockValue_eq_blockValue_of_not_mem_strip k c q₁ q₂ r₁ r₂ ho hstrip]
    have hn : ¬ (2 ≤ q₁ ∧ q₂ = q₁ + 1 ∧ r₂ < r₁) := by
      unfold InsideBoundaryCoord at hin₁ hin₂
      omega
    obtain ⟨hno, hwit⟩ :=
      Block.NonStrip.mexAtSourceHeight k q₁ q₂ r₁ r₂
        (by omega) hin₁.1 ho hsort
        ⟨hin₁.2.1, hin₁.2.2.1⟩ ⟨hin₂.2.1, hin₂.2.2.1⟩ hn
    -- First restrict the original successor image to the finite board.
    let baseHits (m : Int) : Prop :=
      ∃ q₁' q₂' r₁' r₂', IsBoundaryBlockMove k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ∧
        blockValue k q₁' q₂' r₁' r₂' = m
    have hbase : IsIntMex baseHits (blockValue k q₁ q₂ r₁ r₂) := by
      constructor
      · rintro ⟨q₁', q₂', r₁', r₂', hm, he⟩
        exact hno q₁' q₂' r₁' r₂'
          ((isBoundaryBlockMove_iff k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂').1 hm).1 he
      · intro m hm0 hm
        obtain ⟨q₁', q₂', r₁', r₂', hblockMove, hcap₁, hcap₂, hval⟩ := hwit m hm0 hm
        have hcap : LexLE q₂ r₂ 3 c := hin₂.2.2.2
        exact ⟨q₁', q₂', r₁', r₂',
          (isBoundaryBlockMove_iff k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂').2
            ⟨hblockMove, hcap₁.trans hcap, hcap₂.trans hcap⟩, hval⟩
    -- Then transport the certificate through changes above the source label.
    refine hbase.transport (hits' := HitsBlockValue k c q₁ q₂ r₁ r₂) ?_
    intro m hle
    have hsameLabel (q₁' q₂' r₁' r₂' : Int)
        (hm : IsBoundaryBlockMove k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂') :
        blockValue k q₁' q₂' r₁' r₂' = m ↔ boundaryBlockValue k c q₁' q₂' r₁' r₂' = m := by
      by_cases hd : blockValue k q₁' q₂' r₁' r₂' = boundaryBlockValue k c q₁' q₂' r₁' r₂'
      · rw [hd]
      · have hb :=
          blockValue_le_two_of_boundaryBlockValue_ne k c q₁ q₂ r₁ r₂
            q₁' q₂' r₁' r₂' hk hc hin₁ hin₂ ho hstrip hm hd
        omega
    constructor
    · rintro ⟨q₁', q₂', r₁', r₂', hm, he⟩
      exact ⟨q₁', q₂', r₁', r₂', hm, (hsameLabel q₁' q₂' r₁' r₂' hm).1 he⟩
    · rintro ⟨q₁', q₂', r₁', r₂', hm, he⟩
      exact ⟨q₁', q₂', r₁', r₂', hm, (hsameLabel q₁' q₂' r₁' r₂' hm).2 he⟩

end CastleNim.Finite
