module

public import CastleNim.Formula
public import CastleNim.Block.NonStrip
import CastleNim.Strip.Initial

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

theorem boundaryValueInt_eq_boundaryBlockValue_ediv (k c a b : ℤ) (hk : 0 < k) :
    boundaryValueInt k c a b = boundaryBlockValue k c (a / k) (b / k) (a % k) (b % k) := by
  simp only [boundaryValueInt, boundaryBlockValue,
    infiniteGrundyFormulaInt_eq_blockValue_ediv _ _ _ hk]

theorem boundaryValueInt_eq_boundaryBlockValue (k c q₁ q₂ r₁ r₂ : ℤ) (hk : 0 < k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k) :
    boundaryValueInt k c (q₁ * k + r₁) (q₂ * k + r₂) = boundaryBlockValue k c q₁ q₂ r₁ r₂ := by
  obtain ⟨hq₁, hrem₁⟩ := div_mul_add_mod k q₁ r₁ hk hr₁.1 hr₁.2
  obtain ⟨hq₂, hrem₂⟩ := div_mul_add_mod k q₂ r₂ hk hr₂.1 hr₂.2
  rw [boundaryValueInt_eq_boundaryBlockValue_ediv _ _ _ _ hk, hq₁, hq₂, hrem₁, hrem₂]

/-- A single coordinate lies inside the entire truncated board (not only its edge). -/
def InsideBoundaryCoord (k c q r : ℤ) : Prop :=
  0 ≤ q ∧ 0 ≤ r ∧ r < k ∧ (q < 3 ∨ q = 3 ∧ r ≤ c)

theorem insideBoundaryCoord_iff (k c q r : ℤ) (hk : 0 < k) (hc : 0 ≤ c ∧ c < k)
    (hr : 0 ≤ r ∧ r < k) :
    InsideBoundaryCoord k c q r ↔ 0 ≤ q * k + r ∧ q * k + r ≤ 3 * k + c := by
  rw [blockCoord_nonneg_iff k q r hk hr, blockCoord_le_iff_lexLE k q 3 r c hk hr hc]
  unfold InsideBoundaryCoord; simp only [lexLE_iff]
  omega

theorem insideBoundaryCoord_ediv_emod_iff (k c a : ℤ) (hk : 0 < k) (hc : 0 ≤ c ∧ c < k) :
    InsideBoundaryCoord k c (a / k) (a % k) ↔ 0 ≤ a ∧ a ≤ 3 * k + c := by
  rw [insideBoundaryCoord_iff _ _ _ _ hk hc (remainder_bounds k a hk), Int.ediv_mul_add_emod]

/-- The boundary correction differs from the infinite label precisely on the first
    three descending diagonals of the initial strip, in either orientation. -/
theorem boundaryBlockValue_ne_blockValue_iff (k c q₁ q₂ r₁ r₂ : ℤ)
    (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1) (hcase : c = 0 ∨ 4 ≤ k)
    (hin₁ : InsideBoundaryCoord k c q₁ r₁) (hin₂ : InsideBoundaryCoord k c q₂ r₂) :
    boundaryBlockValue k c q₁ q₂ r₁ r₂ ≠ blockValue k q₁ q₂ r₁ r₂ ↔
      (q₁ = 2 ∧ q₂ = 3 ∧ r₂ < r₁ ∧ r₁ ≤ r₂ + 3) ∨
      (q₁ = 3 ∧ q₂ = 2 ∧ r₁ < r₂ ∧ r₂ ≤ r₁ + 3) := by
  have hstrip (a b : ℤ) (ha : InsideBoundaryCoord k c 2 a) (hb : InsideBoundaryCoord k c 3 b) :
      boundaryStripValue c a b ≠ blockValue k 2 3 a b ↔ b < a ∧ a ≤ b + 3 := by
    rw [Strip.Initial.blockValue_two_three k a b hk ⟨ha.2.1, ha.2.2.1⟩ ⟨hb.2.1, hb.2.2.1⟩]
    unfold InsideBoundaryCoord at ha hb
    unfold boundaryStripValue Strip.Initial.value
    omega
  by_cases h23 : q₁ = 2 ∧ q₂ = 3
  · obtain ⟨rfl, rfl⟩ := h23
    simpa [boundaryBlockValue] using hstrip r₁ r₂ hin₁ hin₂
  · by_cases h32 : q₁ = 3 ∧ q₂ = 2
    · obtain ⟨rfl, rfl⟩ := h32
      rw [blockValue_comm k 3 2 r₁ r₂]
      simpa [boundaryBlockValue] using hstrip r₂ r₁ hin₂ hin₁
    · simp [boundaryBlockValue, ← and_assoc, h23, h32]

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
  simp only [IsBoundaryBlockMove, InsideBoundaryCoord, isBlockMove_iff, lexLE_iff,
    and_assoc, and_left_comm, and_comm]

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
    Finset.mem_Ico, Finset.mem_filter, Finset.mem_singleton, and_comm]

theorem hitsBlockValue_iff_boundaryStripValueImage (k c r₁ r₂ m : ℤ)
    (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1)
    (hr₂ : 0 ≤ r₂ ∧ r₂ ≤ c) (hr₁ : r₂ < r₁ ∧ r₁ < k) :
    HitsBlockValue k c 2 3 r₁ r₂ m ↔ BoundaryStripValueImage k c r₁ r₂ m := by
  have himage := initialStrip_hits_iff k r₁ r₂ c m hr₂.1 hr₁.1 hr₁.2 hr₂.2 (by omega)
    True (boundaryBlockValue k c) (by
      rintro q₁' q₂' r₁' r₂' (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩) <;>
        simp [boundaryBlockValue, boundaryStripValue, blockValue, orderedBlockValue,
          quotientParity, *])
  simp only [true_implies, and_assoc] at himage
  rw [boundaryStripValueImage_iff, hitsBlockValue_iff_exists_capped_blockMove, himage,
    quotientOneRowImage_iff]
  constructor
  · rintro (hcommon | ⟨s, hs, hlt, hv⟩)
    · omega
    · simp [boundaryBlockValue, boundaryStripValue, show ¬ r₂ ≤ s by omega] at hv
      omega
  · intro hm
    by_cases hrev : m = 4 ∧ r₂ = 1
    · exact Or.inr ⟨0, by omega, by omega, by
        simp [boundaryBlockValue, boundaryStripValue, hrev.2, hrev.1, show c = 1 by omega]⟩
    · omega

-- A boundary correction can only change labels above a nonstrip source's mex.
private theorem boundaryBlockValue_eq_iff_of_le
    (k c q₁ q₂ r₁ r₂ : ℤ) (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1) (hcase : c = 0 ∨ 4 ≤ k)
    (hin₁ : InsideBoundaryCoord k c q₁ r₁) (hin₂ : InsideBoundaryCoord k c q₂ r₂)
    (ho : q₁ ≤ q₂) (hn : ¬ (q₁ = 2 ∧ q₂ = 3 ∧ r₂ < r₁))
    (q₁' q₂' r₁' r₂' m : ℤ) (hm : IsBoundaryBlockMove k c q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂')
    (hle : m ≤ blockValue k q₁ q₂ r₁ r₂) :
    blockValue k q₁' q₂' r₁' r₂' = m ↔ boundaryBlockValue k c q₁' q₂' r₁' r₂' = m := by
  by_cases hd : blockValue k q₁' q₂' r₁' r₂' = boundaryBlockValue k c q₁' q₂' r₁' r₂'
  · rw [hd]
  have htarget := (boundaryBlockValue_ne_blockValue_iff k c q₁' q₂' r₁' r₂'
    hk hc hcase hm.1 hm.2.1).1 (fun he => hd he.symm)
  have hg : 2 ≤ q₁ ∧ q₂ = 3 := by
    unfold IsBoundaryBlockMove InsideBoundaryCoord at hm
    simp only [isBlockShift_iff_cases] at hm
    unfold InsideBoundaryCoord at hin₁ hin₂
    omega
  have hr₁'0 : 0 ≤ r₁' := hm.1.2.1
  have hr₂'0 : 0 ≤ r₂' := hm.2.1.2.1
  have hv := (blockValue_ge_four_iff_adjacent k q₁' q₂' r₁' r₂'
    (by omega) (by omega) (by omega)).2 (by omega)
  rw [blockValue_eq_quotientParity k q₁ q₂ r₁ r₂ hg.1 ho (by omega)] at hle
  unfold quotientParity at hle
  rcases htarget with ⟨rfl, rfl, hlt, _⟩ | ⟨rfl, rfl, hlt, _⟩ <;>
    simp (disch := omega) only [boundaryBlockValue, boundaryStripValue,
      ite_eq_left, ite_eq_right] <;> omega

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
    simp only [he, hitsBlockValue_iff_boundaryStripValueImage k c r₁ r₂ _ hk hc hr₂ hr₁,
      boundaryStripValueImage_iff]
    exact ⟨by omega, fun m hm0 hm => Or.inl ⟨hm0, hm⟩⟩
  · have he : boundaryBlockValue k c q₁ q₂ r₁ r₂ = blockValue k q₁ q₂ r₁ r₂ := by
      by_contra hne
      have := (boundaryBlockValue_ne_blockValue_iff k c q₁ q₂ r₁ r₂ hk hc hcase hin₁ hin₂).1 hne
      omega
    rw [he]
    have hn : ¬ (2 ≤ q₁ ∧ q₂ = q₁ + 1 ∧ r₂ < r₁) := by
      unfold InsideBoundaryCoord at hin₁ hin₂
      omega
    have hmex :=
      Block.NonStrip.mexAtSourceHeight k q₁ q₂ r₁ r₂
        (by omega) hin₁.1 ho hsort
        ⟨hin₁.2.1, hin₁.2.2.1⟩ ⟨hin₂.2.1, hin₂.2.2.1⟩ hn
    rw [Block.mexAtSourceHeight_iff, Block.mexWithHeightBound_iff] at hmex
    obtain ⟨hno, hwit⟩ := hmex
    have hsameLabel :=
      boundaryBlockValue_eq_iff_of_le k c q₁ q₂ r₁ r₂ hk hc hcase hin₁ hin₂ ho hstrip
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
