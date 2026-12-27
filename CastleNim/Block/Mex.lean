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

/-- The successor image of a descending strip separates its three descending
    rays from the remaining labels. Every descending target respects the source cap;
    the other labels can be supplied by any witnesses. -/
theorem descendingStrip_hits_iff (k q a t c m : ℤ) (hq : 1 ≤ q)
    (ht : 0 ≤ t) (hta : t < a) (hak : a < k) (htc : t ≤ c)
    (g : ℤ → ℤ → ℤ → ℤ → ℤ) (bounded low : Prop)
    (hlo : low → HitsValue k q (q + 1) a t (q + 1) c g bounded m)
    (hother : ∀ u v x y, IsBlockMove k q (q + 1) a t u v x y →
      (bounded → LexLE u x (q + 1) c ∧ LexLE v y (q + 1) c) →
      ¬ ((v = u + 1 ∧ y < x) ∨ (u = v + 1 ∧ x < y)) → g u v x y = m → low) :
    HitsValue k q (q + 1) a t (q + 1) c g bounded m ↔
      low ∨ (∃ r, t ≤ r ∧ r < a ∧ g (q - 1) q a r = m) ∨
      (∃ r, a ≤ r ∧ r < k ∧ g (q - 1) q r t = m) ∨
      (∃ r, 0 ≤ r ∧ r < t ∧ g (q + 1) q r t = m) := by
  constructor
  · rintro ⟨u, v, x, y, hm, hc, hv⟩
    by_cases hs : (v = u + 1 ∧ y < x) ∨ (u = v + 1 ∧ x < y)
    · simp only [isBlockMove_iff, isBlockShift_iff_cases] at hm
      have h : (u = q - 1 ∧ v = q ∧ x = a ∧ t ≤ y ∧ y < a) ∨
          (u = q - 1 ∧ v = q ∧ y = t ∧ a ≤ x ∧ x < k) ∨
          (u = q + 1 ∧ v = q ∧ y = t ∧ 0 ≤ x ∧ x < t) := by omega
      rcases h with ⟨rfl, rfl, rfl, hlo, hhi⟩ |
        ⟨rfl, rfl, rfl, hlo, hhi⟩ | ⟨rfl, rfl, rfl, hlo, hhi⟩
      · exact Or.inr (Or.inl ⟨y, hlo, hhi, hv⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨x, hlo, hhi, hv⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, hlo, hhi, hv⟩))
    · exact Or.inl (hother u v x y hm hc hs hv)
  · rintro (hl | ⟨r, hlo, hhi, hv⟩ | ⟨r, hlo, hhi, hv⟩ | ⟨r, hlo, hhi, hv⟩)
    · exact hlo hl
    case' inr.inl => refine ⟨q - 1, q, a, r, ?_, ?_, hv⟩
    case' inr.inr.inl => refine ⟨q - 1, q, r, t, ?_, ?_, hv⟩
    case' inr.inr.inr => refine ⟨q + 1, q, r, t, ?_, ?_, hv⟩
    all_goals simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff]; omega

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
  let low := 0 ≤ m ∧ m ≤ 4 ∧ (m = 4 → 4 ≤ k) ∧ (bounded → m ≤ capr + 2)
  have himage := descendingStrip_hits_iff k 2 r₁ r₂ capr m (by omega)
    hr₂ hrlt hr₁k hr₂cap g bounded low
  simp only [show (2 : ℤ) + 1 = 3 by omega, show (2 : ℤ) - 1 = 1 by omega] at himage
  have hlow : low → HitsValue k 2 3 r₁ r₂ 3 capr g bounded m := by
    intro hl
    dsimp [low] at hl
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
    all_goals try (intro hb; have := hl.2.2.2 hb)
    all_goals simp [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff]
    all_goals omega
  rw [himage hlow (by
    intro u v x y hm hc hs hv
    simp only [isBlockMove_iff, isBlockShift_iff_cases] at hm
    simp only [lexLE_iff] at hc
    rw [hcommon _ _ _ _ (by omega)] at hv
    dsimp [low]
    have hg : u = 1 ∨ (u = 2 ∧ v = 2) ∨ (u = 3 ∧ v = 2) := by omega
    rcases hg with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [blockValue_one_left k _ _ _ (by omega)] at hv
      unfold quotientOneValue at hv
      by_cases hb : bounded <;> simp only [hb, true_implies, false_implies, and_true]
      · have := hc hb
        omega
      · omega
    · change 0 = m at hv; omega
    · simp [blockValue, orderedBlockValue, quotientParity, show ¬ y > x by omega] at hv
      omega)]
  have hrow (x y : ℤ) : g 1 2 x y = quotientOneValue k 2 x y :=
    (hcommon _ _ _ _ (Or.inl rfl)).trans (blockValue_one_left k 2 x y (by omega))
  simp only [hrow, quotientOneValue_two_image_iff k r₁ r₂ m hr₂ ⟨by omega, hr₁k⟩]
  have hrow₂ : (∃ r, r₁ ≤ r ∧ r < k ∧ quotientOneValue k 2 r r₂ = m) →
      m ∈ quotientOneRowValues k r₁ r₂ := by
    rintro ⟨r, hlo, hhi, hv⟩
    rw [mem_quotientOneRowValues_iff]
    unfold quotientOneValue at hv
    omega
  exact or_congr Iff.rfl (or_assoc.symm.trans (or_congr (or_iff_left_of_imp hrow₂) Iff.rfl))

/-- Ordinary blocks and later strips share the same capped parity witnesses. -/
theorem parity_witness
    (k q₁ q₂ r₁ r₂ m : ℤ) (hq₁ : 2 ≤ q₁) (hqle : q₁ ≤ q₂)
    (ho : q₁ < q₂ ∨ r₁ ≤ r₂) (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (hm : 0 ≤ m ∧ m < 4)
    (hc : m < quotientParity q₁ q₂ ∨ (3 ≤ q₁ ∧ q₂ = q₁ + 1 ∧ r₂ < r₁))
    (bounded : Prop) : HitsValue k q₁ q₂ r₁ r₂ q₂ r₂ (blockValue k) bounded m := by
  unfold quotientParity at hc
  by_cases hs : m / 2 = q₁ % 2 ∧ m % 2 = 1
  · have hstrip : q₂ = q₁ + 1 ∧ r₂ < r₁ := by omega
    refine ⟨q₂, q₁, r₂, r₂,
      by simp [isBlockMove_iff, isBlockShift_iff_cases]; omega,
      by simp [lexLE_iff]; omega, ?_⟩
    rw [blockValue_comm k q₂ q₁ r₂ r₂,
      blockValue_eq_quotientParity k q₁ q₂ r₂ r₂ hq₁ hqle (by omega)]
    unfold quotientParity
    omega
  -- The two quotient parities are recovered independently from the label.
  let δ₁ := (q₁ - m / 2) % 2
  let δ₂ := (q₂ - (m - m / 2)) % 2
  let r₁' := if δ₁ = 1 then r₁ else 0
  let r₂' := if δ₁ = 1 ∧ δ₂ = 1 then k - 1 else r₂
  have hbits : (q₁ - δ₁) % 2 = m / 2 ∧ (q₁ + q₂ - δ₁ - δ₂) % 2 = m % 2 ∧
      0 ≤ δ₁ ∧ δ₁ ≤ 1 ∧ 0 ≤ δ₂ ∧ δ₂ ≤ 1 := by
    dsimp only [δ₁, δ₂]; omega
  obtain ⟨hlo, hle, hstrip, hmove, hcap₁, hcap₂⟩ :
      2 ≤ q₁ - δ₁ ∧ q₁ - δ₁ ≤ q₂ - δ₂ ∧
      ¬ (q₂ - δ₂ = q₁ - δ₁ + 1 ∧ r₂' < r₁') ∧
      IsBlockMove k q₁ q₂ r₁ r₂ (q₁ - δ₁) (q₂ - δ₂) r₁' r₂' ∧
      LexLE (q₁ - δ₁) r₁' q₂ r₂ ∧ LexLE (q₂ - δ₂) r₂' q₂ r₂ := by
    simp only [isBlockMove_iff, isBlockShift_iff_cases, lexLE_iff]
    dsimp only [r₁', r₂']
    omega
  refine ⟨q₁ - δ₁, q₂ - δ₂, r₁', r₂', hmove, fun _ => ⟨hcap₁, hcap₂⟩, ?_⟩
  rw [blockValue_eq_quotientParity k _ _ _ _ hlo hle hstrip]
  unfold quotientParity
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
