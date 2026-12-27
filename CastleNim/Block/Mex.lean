module

public import CastleNim.Block.Move
public import CastleNim.Block.Value
public import CastleNim.Mex

/-!
# Mex

Bounded mex certificates in block coordinates and transport to board coordinates.
-/

public section

namespace CastleNim.Block

/-- A label hit by a block move, optionally restricted by a height cap. -/
def HitsValue (k q₁ q₂ r₁ r₂ capq capr : ℤ) (g : ℤ → ℤ → ℤ → ℤ → ℤ)
    (bounded : Prop) (m : ℤ) : Prop :=
  ∃ u v x y, IsBlockMove k q₁ q₂ r₁ r₂ u v x y ∧
    (bounded → LexLE u x capq capr ∧ LexLE v y capq capr) ∧ g u v x y = m

theorem hitsValue_iff_exists {k q₁ q₂ r₁ r₂ capq capr : ℤ} {g : ℤ → ℤ → ℤ → ℤ → ℤ}
    {bounded : Prop} {m : ℤ} :
    HitsValue k q₁ q₂ r₁ r₂ capq capr g bounded m ↔
      ∃ u v x y, IsBlockMove k q₁ q₂ r₁ r₂ u v x y ∧
        (bounded → LexLE u x capq capr ∧ LexLE v y capq capr) ∧ g u v x y = m :=
  Iff.rfl

structure MexWithHeightBound (k q₁ q₂ r₁ r₂ capq capr : ℤ)
    (g : ℤ → ℤ → ℤ → ℤ → ℤ) (restrictExclusion : Prop) : Prop where
  no_hit : ¬ HitsValue k q₁ q₂ r₁ r₂ capq capr g restrictExclusion (g q₁ q₂ r₁ r₂)
  witness : ∀ m, 0 ≤ m → m < g q₁ q₂ r₁ r₂ →
    HitsValue k q₁ q₂ r₁ r₂ capq capr g True m

/-- Recover both mex obligations from the truncated image. -/
theorem MexWithHeightBound.of_image {k q₁ q₂ r₁ r₂ capq capr : ℤ}
    {g : ℤ → ℤ → ℤ → ℤ → ℤ} {restrictExclusion : Prop}
    (h : ∀ (bounded : Prop), (restrictExclusion → bounded) → ∀ m, m ≤ g q₁ q₂ r₁ r₂ →
      (HitsValue k q₁ q₂ r₁ r₂ capq capr g bounded m ↔
        0 ≤ m ∧ m < g q₁ q₂ r₁ r₂)) :
    MexWithHeightBound k q₁ q₂ r₁ r₂ capq capr g restrictExclusion :=
  ⟨fun hh => lt_irrefl _ ((h restrictExclusion id _ le_rfl).1 hh).2,
    fun m hm0 hm => (h True (fun _ => trivial) m hm.le).2 ⟨hm0, hm⟩⟩

/-- Increasing the witness cap preserves the image at or below the source label.
    Restricted exclusion requires a bounded query and the original cap. -/
theorem MexWithHeightBound.image {k q₁ q₂ r₁ r₂ capq capr capq' capr' : ℤ}
    {g : ℤ → ℤ → ℤ → ℤ → ℤ} {restrictExclusion : Prop}
    (h : MexWithHeightBound k q₁ q₂ r₁ r₂ capq capr g restrictExclusion)
    (hg : ∀ u v x y, 0 ≤ x ∧ x < k → 0 ≤ y ∧ y < k → 0 ≤ g u v x y)
    (hc : LexLE capq capr capq' capr')
    (bounded : Prop) (he : restrictExclusion → bounded ∧ LexLE capq' capr' capq capr)
    (m : ℤ) (hle : m ≤ g q₁ q₂ r₁ r₂) :
    HitsValue k q₁ q₂ r₁ r₂ capq' capr' g bounded m ↔
      0 ≤ m ∧ m < g q₁ q₂ r₁ r₂ := by
  constructor
  · rintro ⟨u, v, x, y, hm, hcap, rfl⟩
    obtain ⟨_, _, hx, hy, _⟩ := isBlockMove_iff.mp hm
    refine ⟨hg u v x y hx hy, lt_of_le_of_ne hle (fun hv => h.no_hit ⟨u, v, x, y, hm, ?_, hv⟩)⟩
    intro hr
    obtain ⟨hb, hback⟩ := he hr
    exact ⟨(hcap hb).1.trans hback, (hcap hb).2.trans hback⟩
  · rintro ⟨hm0, hm⟩
    obtain ⟨u, v, x, y, hmove, hcap, hv⟩ := h.witness m hm0 hm
    exact ⟨u, v, x, y, hmove, fun _ => ⟨(hcap trivial).1.trans hc, (hcap trivial).2.trans hc⟩, hv⟩

/-- The initial-strip successors split into low labels, the quotient-one row and
    the reversed descending row. Only the low labels depend on the cap. -/
theorem initialStrip_hits_iff
    (k r₁ r₂ capr m : ℤ) (hr₂ : 0 ≤ r₂) (hrlt : r₂ < r₁) (hr₁k : r₁ < k)
    (hr₂cap : r₂ ≤ capr) (hcaprk : capr < k) (bounded : Prop)
    (g : ℤ → ℤ → ℤ → ℤ → ℤ)
    (hcommon : ∀ q₁' q₂' r₁' r₂',
      (q₁' = 1 ∨ (q₁' = 2 ∧ q₂' = 2) ∨ (q₁' = 3 ∧ q₂' = 2 ∧ r₂' ≤ r₁')) →
      g q₁' q₂' r₁' r₂' = blockValue k q₁' q₂' r₁' r₂') :
    HitsValue k 2 3 r₁ r₂ 3 capr g bounded m ↔
    (0 ≤ m ∧ m ≤ 4 ∧ (m = 4 → 4 ≤ k) ∧ (bounded → m ≤ capr + 2)) ∨
      m ∈ quotientOneRowValues k r₁ r₂ ∨ ∃ s, 0 ≤ s ∧ s < r₂ ∧ g 3 2 s r₂ = m := by
  constructor
  · rintro ⟨q₁', q₂', r₁', r₂', hm, hc, hv⟩
    simp only [isBlockMove_iff, isBlockShift_iff_cases] at hm
    simp only [lexLE_iff] at hc
    by_cases hrev : q₁' = 3 ∧ q₂' = 2 ∧ r₁' < r₂'
    · obtain ⟨rfl, rfl, hlt⟩ := hrev
      have hkeep : r₂' = r₂ := by omega
      subst r₂'
      exact Or.inr (Or.inr ⟨r₁', by omega, hlt, hv⟩)
    · rw [hcommon _ _ _ _ (by omega)] at hv
      rw [mem_quotientOneRowValues_iff]
      have hg : q₁' = 1 ∨ (q₁' = 2 ∧ q₂' = 2) ∨ (q₁' = 3 ∧ q₂' = 2) := by omega
      rcases hg with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [blockValue_one_left k _ _ _ (by omega)] at hv
        unfold quotientOneValue at hv
        by_cases hb : bounded <;> simp only [hb, true_implies, false_implies, and_true]
        · have := hc hb
          omega
        · omega
      · change 0 = m at hv; omega
      · simp [blockValue, orderedBlockValue, quotientParity, show ¬ r₂' > r₁' by omega] at hv
        omega
  · rintro (hlo | hrow | ⟨s, hs, hlt, hv⟩)
    case' inl =>
      rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm
      case' inl => refine ⟨2, 2, 0, r₂, ?_, ?_, (hcommon _ _ _ _ (by omega)).trans rfl⟩
      case' inr.inl =>
        refine ⟨3, 2, r₂, r₂, ?_, ?_, (hcommon _ _ _ _ (by omega)).trans ?value⟩
        case value => simp [blockValue, orderedBlockValue, quotientParity]
      case' inr.inr =>
        refine ⟨1, 3, r₁, m - 2, ?_, ?_, (hcommon _ _ _ _ (by omega)).trans ?value⟩
        case value =>
          rw [blockValue_one_left k 3 r₁ (m - 2) (by omega)]
          simp [quotientOneValue]; omega
    case' inr.inl =>
      obtain ⟨r₂', hrlo, hrhi, he⟩ :=
        (quotientOneValue_two_image_iff k r₁ r₂ m hr₂ ⟨by omega, hr₁k⟩).2 hrow
      refine ⟨1, 2, r₁, r₂', ?_, ?_, (hcommon _ _ _ _ (Or.inl rfl)).trans ?value⟩
      case value => rwa [blockValue_one_left k 2 r₁ r₂' (by omega)]
    case' inr.inr => refine ⟨3, 2, s, r₂, ?_, ?_, hv⟩
    all_goals try (intro hb; have := hlo.2.2.2 hb)
    all_goals simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff]
    all_goals omega

/-- The complete low-label image above quotient two consists of three ordinary
    parity candidates and a wrapped candidate on descending strips. At quotient
    two, the same description applies at or below the source parity. -/
theorem parity_hits_iff_candidates
    (k q₁ q₂ r₁ r₂ m : ℤ) (hq₁ : 2 ≤ q₁) (hqle : q₁ ≤ q₂)
    (ho : q₁ < q₂ ∨ r₁ ≤ r₂) (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (hm : m < 4) (hsafe : 3 ≤ q₁ ∨ m ≤ quotientParity q₁ q₂) (bounded : Prop) :
    HitsValue k q₁ q₂ r₁ r₂ q₂ r₂ (blockValue k) bounded m ↔
      (3 ≤ q₁ ∧ m = quotientParity (q₁ - 1) (q₂ - 1)) ∨
      (3 ≤ q₁ ∧ m = quotientParity (q₁ - 1) q₂) ∨
      (q₁ < q₂ ∧ m = quotientParity q₁ (q₂ - 1)) ∨
      (q₂ = q₁ + 1 ∧ r₂ < r₁ ∧ m = quotientParity q₁ q₂) := by
  constructor
  · rw [hitsValue_iff_exists]
    rintro ⟨u, v, x, y, hmove, _, he⟩
    obtain ⟨_, _, hx, hy, hshift⟩ := isBlockMove_iff.mp hmove
    simp only [isBlockShift_iff_cases] at hshift
    have hlo₁ := Formula.quotientOneValue_ge_two k v x y (by omega) hx.1 hy.1
    have hlo₂ := Formula.quotientOneValue_ge_two k u y x (by omega) hy.1 hx.1
    have hs₁ := Formula.stripOffset_nonneg k u x y (by omega)
    have hs₂ := Formula.stripOffset_nonneg k v y x (by omega)
    have hpos : u ≠ 0 ∧ v ≠ 0 := by omega
    -- Sort the target once; only ordinary labels can occur in this range.
    by_cases hle : u ≤ v <;>
      simp only [blockValue, hle, orderedBlockValue, adjacentStripValue,
        hpos.1, hpos.2, ite_true, ite_false] at he
    all_goals
      split at he
      · exfalso
        unfold quotientParity at hsafe
        omega
      · split at he
        · omega
        · -- In the safe quotient-two range, the smaller target quotient is even.
          have hsmall : q₁ = 2 → min u v % 2 = 0 := by
            intro hq
            unfold quotientParity at he hsafe
            simp (disch := omega) only [Int.min_eq_left, Int.min_eq_right]
            omega
          simp (disch := omega) only [Int.min_eq_left, Int.min_eq_right] at hsmall
          rw [← he]
          simp only [quotientParity_eq_iff_modEq, Int.ModEq]
          clear he hsafe hm hlo₁ hlo₂ hs₁ hs₂
          rcases hshift with ⟨rfl, rfl, hs⟩ | ⟨rfl, rfl, hs⟩ <;>
            rcases hs with ⟨rfl, _⟩ | rfl | ⟨rfl, _⟩ <;> omega
  · rintro (⟨hq, he⟩ | ⟨hq, he⟩ | ⟨hq, he⟩ | ⟨hadj, hlt, he⟩)
    case' inl => refine ⟨q₁ - 1, q₂ - 1, r₁, k - 1, ?_, ?_, ?_⟩
    case' inr.inl => refine ⟨q₁ - 1, q₂, r₁, r₂, ?_, ?_, ?_⟩
    case' inr.inr.inl => refine ⟨q₁, q₂ - 1, 0, r₂, ?_, ?_, ?_⟩
    case' inr.inr.inr =>
      refine ⟨q₂, q₁, r₂, r₂, ?_, ?_, ?value⟩
      case' value => rw [blockValue_comm]
    all_goals
      first
      | rw [blockValue_eq_quotientParity k _ _ _ _ (by omega) (by omega) (by omega), ← he]
      | simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff]; omega

/-- Ordinary blocks and later strips share the same capped parity witnesses. -/
theorem parity_witness
    (k q₁ q₂ r₁ r₂ m : ℤ) (hq₁ : 2 ≤ q₁) (hqle : q₁ ≤ q₂)
    (ho : q₁ < q₂ ∨ r₁ ≤ r₂) (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (hm : 0 ≤ m ∧ m < 4)
    (hc : m < quotientParity q₁ q₂ ∨ (3 ≤ q₁ ∧ q₂ = q₁ + 1 ∧ r₂ < r₁))
    (bounded : Prop) : HitsValue k q₁ q₂ r₁ r₂ q₂ r₂ (blockValue k) bounded m := by
  apply (parity_hits_iff_candidates k q₁ q₂ r₁ r₂ m hq₁ hqle ho hr₁ hr₂ hm.2
    (by omega) bounded).mpr
  unfold quotientParity at hc ⊢
  omega

/-- Transport successor labels. `bounded` is `False` for unrestricted hits
    and `True` for capped hits. -/
theorem hitsValue_iff
    (k q₁ q₂ r₁ r₂ capq capr : ℤ) (hk : 0 < k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k) (hcapr : 0 ≤ capr ∧ capr < k)
    (f : ℤ → ℤ → ℤ) (g : ℤ → ℤ → ℤ → ℤ → ℤ)
    (he : ∀ q₁' q₂' r₁' r₂',
      0 ≤ r₁' ∧ r₁' < k → 0 ≤ r₂' ∧ r₂' < k →
      f (q₁' * k + r₁') (q₂' * k + r₂') = g q₁' q₂' r₁' r₂') (bounded : Prop) (m : ℤ) :
    (∃ a' b', IntPosition.IsMove k (q₁ * k + r₁) (q₂ * k + r₂) a' b' ∧
      (bounded → max a' b' ≤ capq * k + capr) ∧ f a' b' = m) ↔
      HitsValue k q₁ q₂ r₁ r₂ capq capr g bounded m := by
  have hcoord (q₁' q₂' r₁' r₂' : ℤ)
      (hr₁' : 0 ≤ r₁' ∧ r₁' < k) (hr₂' : 0 ≤ r₂' ∧ r₂' < k) :
      (IntPosition.IsMove k (q₁ * k + r₁) (q₂ * k + r₂)
        (q₁' * k + r₁') (q₂' * k + r₂') ∧
        (bounded → max (q₁' * k + r₁') (q₂' * k + r₂') ≤ capq * k + capr) ∧
        f (q₁' * k + r₁') (q₂' * k + r₂') = m) ↔
      IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ∧
        (bounded → LexLE q₁' r₁' capq capr ∧ LexLE q₂' r₂' capq capr) ∧
        g q₁' q₂' r₁' r₂' = m := by
    rw [intMove_iff_isBlockMove k q₁ q₂ r₁ r₂ _ _ _ _ hk hr₁ hr₂ hr₁' hr₂',
      Int.max_le, blockCoord_le_iff_lexLE k q₁' capq r₁' capr hk hr₁' hcapr,
      blockCoord_le_iff_lexLE k q₂' capq r₂' capr hk hr₂' hcapr, he _ _ _ _ hr₁' hr₂']
  constructor
  · rintro ⟨a', b', h⟩
    refine ⟨a' / k, b' / k, a' % k, b' % k,
      (hcoord _ _ _ _ (remainder_bounds k a' hk) (remainder_bounds k b' hk)).1 ?_⟩
    simpa only [Int.ediv_mul_add_emod] using h
  · rintro ⟨q₁', q₂', r₁', r₂', h⟩
    obtain ⟨_, _, hr₁', hr₂', _⟩ := isBlockMove_iff.mp h.1
    exact ⟨_, _, (hcoord _ _ _ _ hr₁' hr₂').2 h⟩

theorem MexWithHeightBound.toInt {k q₁ q₂ r₁ r₂ capq capr : ℤ} (hk : 0 < k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (hcapr : 0 ≤ capr ∧ capr < k)
    {f : ℤ → ℤ → ℤ} {g : ℤ → ℤ → ℤ → ℤ → ℤ} {restrictExclusion : Prop}
    (he : ∀ u v x y, 0 ≤ x ∧ x < k → 0 ≤ y ∧ y < k →
      f (u * k + x) (v * k + y) = g u v x y)
    (hmex : Block.MexWithHeightBound k q₁ q₂ r₁ r₂ capq capr g restrictExclusion) :
    IntPosition.MexWithHeightBound k (q₁ * k + r₁) (q₂ * k + r₂) (capq * k + capr)
      f restrictExclusion := by
  have hhits := hitsValue_iff k q₁ q₂ r₁ r₂ capq capr hk hr₁ hr₂ hcapr f g he
  constructor <;> rw [he _ _ _ _ hr₁ hr₂]
  · intro a' b' hm hc hv
    exact hmex.no_hit ((hhits restrictExclusion _).1 ⟨a', b', hm, hc, hv⟩)
  · intro m hm0 hm
    simpa only [true_implies, and_assoc] using (hhits True m).2 (hmex.witness m hm0 hm)

theorem mexAtWitnessCap_of_heightBound (k q₁ q₂ r₁ r₂ : ℕ) (capq capr : ℤ) (hk : 0 < k)
    (hr₁ : r₁ < k) (hr₂ : r₂ < k) (hcapr : 0 ≤ capr ∧ capr < k)
    (hcaple : capq * k + capr ≤ witnessCap k (q₁ * k + r₁, q₂ * k + r₂))
    (hm : Block.MexWithHeightBound k q₁ q₂ r₁ r₂ capq capr (blockValue k) False) :
    MexAtWitnessCap k (q₁ * k + r₁, q₂ * k + r₂) := by
  apply IntPosition.MexWithHeightBound.toWitnessCap k _ _ (capq * k + capr) hk hcaple
  simpa only [Int.natCast_add, Int.natCast_mul] using
    hm.toInt (by omega) (by omega) (by omega) hcapr
      (fun u v x y hx hy => infiniteGrundyFormulaInt_eq_blockValue k u v x y (by omega) hx hy)

theorem mexAtWitnessCap (k q₁ q₂ r₁ r₂ : ℕ) (hk : 0 < k)
    (hr₁ : r₁ < k) (hr₂ : r₂ < k)
    (hm : Block.MexWithHeightBound k q₁ q₂ r₁ r₂ q₂ r₂ (blockValue k) False) :
    MexAtWitnessCap k (q₁ * k + r₁, q₂ * k + r₂) := by
  apply mexAtWitnessCap_of_heightBound k q₁ q₂ r₁ r₂ q₂ r₂ hk hr₁ hr₂ (by omega) _ hm
  have hc := height_le_witnessCap k (q₁ * k + r₁, q₂ * k + r₂)
  simp only [← Int.natCast_mul, ← Int.natCast_add]
  omega

end CastleNim.Block
