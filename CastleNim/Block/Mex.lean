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

def MexWithHeightBound (k q₁ q₂ r₁ r₂ capq capr : ℤ) : Prop :=
  (∀ q₁' q₂' r₁' r₂', IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' →
    blockValue k q₁' q₂' r₁' r₂' ≠ blockValue k q₁ q₂ r₁ r₂) ∧
  (∀ m, 0 ≤ m → m < blockValue k q₁ q₂ r₁ r₂ →
    ∃ q₁' q₂' r₁' r₂', IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ∧
      LexLE q₁' r₁' capq capr ∧ LexLE q₂' r₂' capq capr ∧ blockValue k q₁' q₂' r₁' r₂' = m)

theorem mexWithHeightBound_iff (k q₁ q₂ r₁ r₂ capq capr : ℤ) :
    Block.MexWithHeightBound k q₁ q₂ r₁ r₂ capq capr ↔
      (∀ q₁' q₂' r₁' r₂', IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' →
        blockValue k q₁' q₂' r₁' r₂' ≠ blockValue k q₁ q₂ r₁ r₂) ∧
      (∀ m, 0 ≤ m → m < blockValue k q₁ q₂ r₁ r₂ →
        ∃ q₁' q₂' r₁' r₂', IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ∧
          LexLE q₁' r₁' capq capr ∧ LexLE q₂' r₂' capq capr ∧ blockValue k q₁' q₂' r₁' r₂' = m) :=
  Iff.rfl

/-- Mex with witnesses capped at the second coordinate, i.e. the source height
    for an ordered source. -/
def MexAtSourceHeight (k q₁ q₂ r₁ r₂ : ℤ) : Prop :=
  Block.MexWithHeightBound k q₁ q₂ r₁ r₂ q₂ r₂

theorem mexAtSourceHeight_iff (k q₁ q₂ r₁ r₂ : ℤ) :
    Block.MexAtSourceHeight k q₁ q₂ r₁ r₂ ↔ Block.MexWithHeightBound k q₁ q₂ r₁ r₂ q₂ r₂ :=
  Iff.rfl

/-- Low labels and the descending quotient-one row have capped witnesses
    unchanged by the boundary correction. -/
theorem initialStrip_common_witness
    (k r₁ r₂ capr m : ℤ) (hr₂ : 0 ≤ r₂)
    (hrlt : r₂ < r₁) (hr₁k : r₁ < k) (hr₂cap : r₂ ≤ capr)
    (hcaprk : capr < k) (hm0 : 0 ≤ m)
    (hm : (m ≤ 4 ∧ m ≤ capr + 2 ∧ (m = 4 → 4 ≤ k)) ∨ QuotientOneRowImage k r₁ r₂ m) :
    ∃ q₁' q₂' r₁' r₂', IsBlockMove k 2 3 r₁ r₂ q₁' q₂' r₁' r₂' ∧
      LexLE q₁' r₁' 3 capr ∧ LexLE q₂' r₂' 3 capr ∧
      blockValue k q₁' q₂' r₁' r₂' = m ∧
      (q₁' = 1 ∨ (q₁' = 2 ∧ q₂' = 2) ∨ (q₁' = 3 ∧ q₂' = 2 ∧ r₁' = r₂')) := by
  rcases hm with hlo | hrow
  case' inl =>
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm
    case' inl =>
      refine ⟨2, 2, 0, r₂, by apply IsBlockMove.of_snd (IsBlockShift.of_eq rfl) <;> omega,
        ?_, ?_, rfl, by omega⟩
    case' inr.inl =>
      refine ⟨3, 2, r₂, r₂,
        by apply IsBlockMove.of_snd (IsBlockShift.of_succ rfl hrlt) <;> omega,
        ?_, ?_, ?value1, by omega⟩
      case value1 => simp [blockValue, orderedBlockValue, quotientParity]
    case' inr.inr =>
      refine ⟨1, 3, r₁, m - 2, by apply IsBlockMove.of_fst (IsBlockShift.of_eq rfl) <;> omega,
        ?_, ?_, ?value2, by omega⟩
      case value2 =>
        rw [blockValue_one_left k 3 r₁ (m - 2) (by omega)]
        simp [quotientOneValue]; omega
  case' inr =>
    obtain ⟨r₂', hrlo, hrhi, he⟩ :=
      (quotientOneValue_two_image_iff k r₁ r₂ m hr₂ ⟨by omega, hr₁k⟩).2 hrow
    refine ⟨1, 2, r₁, r₂', by apply IsBlockMove.of_fst (IsBlockShift.of_pred rfl hrlo) <;> omega,
      ?_, ?_, ?value, Or.inl rfl⟩
    case value => rwa [blockValue_one_left k 2 r₁ r₂' (by omega)]
  all_goals (apply (lexLE_iff _ _ _ _).2; omega)

/-- Ordinary blocks and later strips share the same capped parity witnesses. -/
theorem parity_witness
    (k q₁ q₂ r₁ r₂ m : ℤ) (hq₁ : 2 ≤ q₁) (hqle : q₁ ≤ q₂)
    (ho : q₁ < q₂ ∨ r₁ ≤ r₂) (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (hm : 0 ≤ m ∧ m < 4)
    (hc : m < quotientParity q₁ q₂ ∨ (3 ≤ q₁ ∧ q₂ = q₁ + 1 ∧ r₂ < r₁)) :
    ∃ q₁' q₂' r₁' r₂', IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ∧
      LexLE q₁' r₁' q₂ r₂ ∧ LexLE q₂' r₂' q₂ r₂ ∧
      blockValue k q₁' q₂' r₁' r₂' = m := by
  unfold quotientParity at hc
  by_cases hs : m / 2 = q₁ % 2 ∧ m % 2 = 1
  · have hstrip : q₂ = q₁ + 1 ∧ r₂ < r₁ := by omega
    refine ⟨q₂, q₁, r₂, r₂,
      by apply IsBlockMove.of_snd (IsBlockShift.of_succ hstrip.1 hstrip.2) <;> omega,
      by apply (lexLE_iff _ _ _ _).2; omega, by apply (lexLE_iff _ _ _ _).2; omega, ?_⟩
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
  obtain ⟨hlo, hle, hstrip, hcap₁, hcap₂⟩ :
      2 ≤ q₁ - δ₁ ∧ q₁ - δ₁ ≤ q₂ - δ₂ ∧
      ¬ (q₂ - δ₂ = q₁ - δ₁ + 1 ∧ r₂' < r₁') ∧
      LexLE (q₁ - δ₁) r₁' q₂ r₂ ∧ LexLE (q₂ - δ₂) r₂' q₂ r₂ := by
    simp only [lexLE_iff]
    dsimp only [r₁', r₂']
    omega
  have hmove : IsBlockMove k q₁ q₂ r₁ r₂ (q₁ - δ₁) (q₂ - δ₂) r₁' r₂' := by
    have hr₁' : 0 ≤ r₁' ∧ r₁' < k := by
      dsimp only [r₁']; split <;> omega
    have hr₂' : 0 ≤ r₂' ∧ r₂' < k := by
      dsimp only [r₂']; split <;> omega
    by_cases hd₁ : δ₁ = 1
    · have he₁ : r₁' = r₁ := by simp [r₁', hd₁]
      apply IsBlockMove.of_fst
      · by_cases hd₂ : δ₂ = 1
        · apply IsBlockShift.of_pred (by omega)
          simp [r₂', hd₁, hd₂]; omega
        · apply IsBlockShift.of_eq; omega
      all_goals omega
    · have he₂ : r₂' = r₂ := by simp [r₂', hd₁]
      apply IsBlockMove.of_snd (IsBlockShift.of_eq (by omega)) <;> omega
  refine ⟨q₁ - δ₁, q₂ - δ₂, r₁', r₂', hmove, hcap₁, hcap₂, ?_⟩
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
      ∃ q₁' q₂' r₁' r₂', IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ∧
        (bounded → LexLE q₁' r₁' capq capr ∧ LexLE q₂' r₂' capq capr) ∧
        g q₁' q₂' r₁' r₂' = m := by
  have hbounds (q₁' q₂' r₁' r₂' : ℤ) (hr₁' : 0 ≤ r₁' ∧ r₁' < k) (hr₂' : 0 ≤ r₂' ∧ r₂' < k) :
      max (q₁' * k + r₁') (q₂' * k + r₂') ≤ capq * k + capr ↔
        LexLE q₁' r₁' capq capr ∧ LexLE q₂' r₂' capq capr := by
    rw [Int.max_le, blockCoord_le_iff_lexLE k q₁' capq r₁' capr hk hr₁' hcapr,
      blockCoord_le_iff_lexLE k q₂' capq r₂' capr hk hr₂' hcapr]
  constructor
  · rintro ⟨a', b', hm, hb, hv⟩
    have hr₁' := remainder_bounds k a' hk
    have hr₂' := remainder_bounds k b' hk
    have ha' : a' / k * k + a' % k = a' := by simpa [Int.mul_comm] using quotient_remainder_eq k a'
    have hb' : b' / k * k + b' % k = b' := by simpa [Int.mul_comm] using quotient_remainder_eq k b'
    rw [← ha', ← hb'] at hm hb hv
    exact ⟨a' / k, b' / k, a' % k, b' % k,
      (intMove_iff_isBlockMove k q₁ q₂ r₁ r₂ _ _ _ _ hk hr₁ hr₂ hr₁' hr₂').1 hm,
      fun hbnd => (hbounds _ _ _ _ hr₁' hr₂').1 (hb hbnd), (he _ _ _ _ hr₁' hr₂').symm.trans hv⟩
  · rintro ⟨q₁', q₂', r₁', r₂', hm, hb, hv⟩
    have hr₁' := hm.fst_bounds.2
    have hr₂' := hm.snd_bounds.2
    exact ⟨q₁' * k + r₁', q₂' * k + r₂',
      (intMove_iff_isBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' hk hr₁ hr₂ hr₁' hr₂').2 hm,
      fun h' => (hbounds q₁' q₂' r₁' r₂' hr₁' hr₂').2 (hb h'),
      (he q₁' q₂' r₁' r₂' hr₁' hr₂').trans hv⟩

theorem mexWithHeightBound_toInt (k q₁ q₂ r₁ r₂ capq capr : ℤ) (hk : 0 < k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (hcapr : 0 ≤ capr ∧ capr < k)
    (hmex : Block.MexWithHeightBound k q₁ q₂ r₁ r₂ capq capr) :
    IntPosition.MexWithHeightBound k (q₁ * k + r₁) (q₂ * k + r₂) (capq * k + capr) := by
  rw [IntPosition.mexWithHeightBound_iff]
  rw [infiniteGrundyFormulaInt_eq_blockValue k q₁ q₂ r₁ r₂ hk hr₁ hr₂]
  have hhits :=
    hitsValue_iff k q₁ q₂ r₁ r₂ capq capr hk hr₁ hr₂ hcapr
      (infiniteGrundyFormulaInt k) (blockValue k)
      (fun q₁' q₂' r₁' r₂' hr₁' hr₂' =>
        infiniteGrundyFormulaInt_eq_blockValue k q₁' q₂' r₁' r₂' hk hr₁' hr₂')
  have hcovered := hhits True
  simp only [true_implies, and_assoc] at hcovered
  constructor
  · intro a' b' hm hv
    obtain ⟨q₁', q₂', r₁', r₂', hmove, _, hval⟩ := (hhits False _).1 ⟨a', b', hm, False.elim, hv⟩
    exact hmex.1 q₁' q₂' r₁' r₂' hmove hval
  · exact fun m hm0 hm => (hcovered m).2 (hmex.2 m hm0 hm)

theorem mexAtWitnessCap_of_heightBound (k q₁ q₂ r₁ r₂ : ℕ) (capq capr : ℤ) (hk : 0 < k)
    (hr₁ : r₁ < k) (hr₂ : r₂ < k) (hcapr : 0 ≤ capr ∧ capr < k)
    (hcaple : capq * k + capr ≤ witnessCap k (q₁ * k + r₁, q₂ * k + r₂))
    (hm : Block.MexWithHeightBound k q₁ q₂ r₁ r₂ capq capr) :
    MexAtWitnessCap k (q₁ * k + r₁, q₂ * k + r₂) := by
  apply IntPosition.MexWithHeightBound.toWitnessCap k _ _ (capq * k + capr) hk hcaple
  simpa only [Int.natCast_add, Int.natCast_mul] using
    mexWithHeightBound_toInt k q₁ q₂ r₁ r₂ capq capr (by omega) (by omega) (by omega) hcapr hm

theorem mexAtWitnessCap (k q₁ q₂ r₁ r₂ : ℕ) (hk : 0 < k)
    (hr₁ : r₁ < k) (hr₂ : r₂ < k) (hm : Block.MexAtSourceHeight k q₁ q₂ r₁ r₂) :
    MexAtWitnessCap k (q₁ * k + r₁, q₂ * k + r₂) := by
  apply mexAtWitnessCap_of_heightBound k q₁ q₂ r₁ r₂ q₂ r₂ hk hr₁ hr₂ (by omega) _ hm
  have hc := height_le_witnessCap k (q₁ * k + r₁, q₂ * k + r₂)
  simp only [← Int.natCast_mul, ← Int.natCast_add]
  omega

end CastleNim.Block
