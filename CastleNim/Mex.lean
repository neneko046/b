module

public import CastleNim.Mex.Basic
public import CastleNim.Rules
public import CastleNim.Formula

/-!
# Mex

Height-bounded mex certificates and their transfer to finite boards.
-/

public section

namespace CastleNim

def witnessCap (k : ℕ) (p : ℕ × ℕ) : ℕ :=
  let height := max p.1 p.2
  if k ≤ 1 ∨ height < 3 * k then height
  else max height (3 * k + (if k ≤ 3 then 1 else 2))

/-- Above the initial height threshold the cap includes the exceptional board margin. -/
theorem witnessCap_eq_of_height_ge (k : ℕ) (p : ℕ × ℕ)
    (hk : 2 ≤ k) (hh : 3 * k ≤ max p.1 p.2) :
    witnessCap k p = max (max p.1 p.2) (3 * k + (if k ≤ 3 then 1 else 2)) := by
  unfold witnessCap
  dsimp only
  rw [ite_eq_right (by omega)]

theorem height_le_witnessCap (k : ℕ) (p : ℕ × ℕ) :
    max p.1 p.2 ≤ witnessCap k p := by
  dsimp only [witnessCap]
  split <;> omega

def MexWithHeightBound (k : ℕ) (p : ℕ × ℕ) (cap : ℕ) : Prop :=
  (∀ p', IsMove k p p' → infiniteGrundyFormula k p'.1 p'.2 ≠ infiniteGrundyFormula k p.1 p.2) ∧
  (∀ m, m < infiniteGrundyFormula k p.1 p.2 →
    ∃ p', IsMove k p p' ∧ infiniteGrundyFormula k p'.1 p'.2 = m ∧ max p'.1 p'.2 ≤ cap)

theorem mexWithHeightBound_iff (k : ℕ) (p : ℕ × ℕ) (cap : ℕ) :
    MexWithHeightBound k p cap ↔
      (∀ p', IsMove k p p' → infiniteGrundyFormula k p'.1 p'.2 ≠ infiniteGrundyFormula k p.1 p.2) ∧
      (∀ m, m < infiniteGrundyFormula k p.1 p.2 →
        ∃ p', IsMove k p p' ∧ infiniteGrundyFormula k p'.1 p'.2 = m ∧ max p'.1 p'.2 ≤ cap) :=
  Iff.rfl

def MexAtWitnessCap (k : ℕ) (p : ℕ × ℕ) : Prop :=
  CastleNim.MexWithHeightBound k p (witnessCap k p)

theorem mexAtWitnessCap_iff (k : ℕ) (p : ℕ × ℕ) :
    MexAtWitnessCap k p ↔ MexWithHeightBound k p (witnessCap k p) :=
  Iff.rfl

theorem MexWithHeightBound.toIsMex (k : ℕ) (p : ℕ × ℕ) (cap : ℕ)
    (h : MexWithHeightBound k p cap) :
    IsMex (IsMove k p) (fun p' => infiniteGrundyFormula k p'.1 p'.2)
      (infiniteGrundyFormula k p.1 p.2) := by
  rw [isMex_iff]
  constructor
  · exact h.1
  · intro m hm
    obtain ⟨p', hmove, hvalue, _⟩ := h.2 m hm
    exact ⟨p', hmove, hvalue⟩

theorem mexAtWitnessCap_swap (k a b : ℕ)
    (h : MexAtWitnessCap k (a, b)) :
    MexAtWitnessCap k (b, a) := by
  have hcap : witnessCap k (b, a) = witnessCap k (a, b) := by
    simp [witnessCap, Nat.max_comm]
  constructor
  · intro p' hmove
    have hm := (isMove_swap_iff k (b, a) p').mp hmove
    simpa only [infiniteGrundyFormula_comm] using h.1 (p'.2, p'.1) hm
  · intro m hm
    rw [infiniteGrundyFormula_comm k b a] at hm
    obtain ⟨p', hp', hv, hh⟩ := h.2 m hm
    refine ⟨(p'.2, p'.1), (isMove_swap_iff k (a, b) p').mp hp', ?_, ?_⟩
    · simpa only [infiniteGrundyFormula_comm] using hv
    · simpa only [hcap, Nat.max_comm] using hh

def IntPosition.MexWithHeightBound (k a b cap : ℤ) : Prop :=
  (∀ a' b', IntPosition.IsMove k a b a' b' →
    infiniteGrundyFormulaInt k a' b' ≠ infiniteGrundyFormulaInt k a b) ∧
  (∀ m, 0 ≤ m → m < infiniteGrundyFormulaInt k a b →
    ∃ a' b', IntPosition.IsMove k a b a' b' ∧ max a' b' ≤ cap ∧
      infiniteGrundyFormulaInt k a' b' = m)

theorem IntPosition.mexWithHeightBound_iff (k a b cap : ℤ) :
    IntPosition.MexWithHeightBound k a b cap ↔
      (∀ a' b', IntPosition.IsMove k a b a' b' →
        infiniteGrundyFormulaInt k a' b' ≠ infiniteGrundyFormulaInt k a b) ∧
      (∀ m, 0 ≤ m → m < infiniteGrundyFormulaInt k a b →
        ∃ a' b', IntPosition.IsMove k a b a' b' ∧ max a' b' ≤ cap ∧
          infiniteGrundyFormulaInt k a' b' = m) :=
  Iff.rfl

-- Transfer exclusion through the nonnegative integer labels.
theorem nat_no_hit_of_int (f : ℤ → ℤ → ℤ) (a b : ℕ) (p' : ℕ × ℕ)
    (hf : ∀ x y, 0 ≤ f x y) (hne : f p'.1 p'.2 ≠ f a b) :
    (f p'.1 p'.2).toNat ≠ (f a b).toNat := by
  have hsrc := hf a b
  have htgt := hf p'.1 p'.2
  omega

theorem nat_witness_of_int (f : ℤ → ℤ → ℤ) (k a b : ℕ) (cap : ℤ)
    (hwit : ∀ m : ℤ, 0 ≤ m → m < f a b →
      ∃ a' b', IntPosition.IsMove k a b a' b' ∧
        max a' b' ≤ cap ∧ f a' b' = m)
    (m : ℕ) (hm : m < (f a b).toNat) :
    ∃ p' : ℕ × ℕ, IsMove k (a, b) p' ∧ (f p'.1 p'.2).toNat = m ∧
      (max p'.1 p'.2 : ℤ) ≤ cap := by
  obtain ⟨a', b', hmove, hheight, hval⟩ := hwit m (by omega) (by omega)
  obtain ⟨ha', hb'⟩ := IntPosition.IsMove.target_nonneg _ _ _ _ _ hmove
  refine ⟨(a'.toNat, b'.toNat), (isMove_iff_intPositionIsMove k (a, b) _).2 ?_, ?_, ?_⟩
  · simpa only [Int.toNat_of_nonneg ha', Int.toNat_of_nonneg hb'] using hmove
  · simp [Int.toNat_of_nonneg ha', Int.toNat_of_nonneg hb', hval]
  · dsimp only
    omega

theorem IntPosition.MexWithHeightBound.toNat (k a b : ℕ) (cap : ℤ) (C : ℕ)
    (hk : 0 < k) (hc : cap ≤ C) (hm : IntPosition.MexWithHeightBound k a b cap) :
    CastleNim.MexWithHeightBound k (a, b) C := by
  constructor
  · intro p' hp'
    exact nat_no_hit_of_int (infiniteGrundyFormulaInt k) a b p'
      (fun x y => Formula.infiniteGrundyFormulaInt_nonneg k x y (by omega))
      (hm.1 p'.1 p'.2 ((isMove_iff_intPositionIsMove k (a, b) p').1 hp'))
  · intro m hlt
    obtain ⟨p', hmove, hval, hcap⟩ :=
      nat_witness_of_int (infiniteGrundyFormulaInt k) k a b cap hm.2 m hlt
    exact ⟨p', hmove, hval, by omega⟩

theorem IntPosition.MexWithHeightBound.toWitnessCap (k a b : ℕ) (cap : ℤ) (hk : 0 < k)
    (hc : cap ≤ witnessCap k (a, b)) (hm : IntPosition.MexWithHeightBound k a b cap) :
    MexAtWitnessCap k (a, b) :=
  IntPosition.MexWithHeightBound.toNat k a b cap (witnessCap k (a, b)) hk hc hm

theorem finite_mex_of_height_bound (k N : ℕ) (p : ℕ × ℕ) (cap : ℕ)
    (hp : InsideBoard N p) (h : CastleNim.MexWithHeightBound k p cap)
    (hc : cap < N) :
    IsMex (IsFiniteMove k N p) (fun p' => infiniteGrundyFormula k p'.1 p'.2)
      (infiniteGrundyFormula k p.1 p.2) := by
  simp only [isMex_iff, isFiniteMove_iff]
  refine ⟨fun p' hmove => h.1 p' hmove.2.1, ?_⟩
  intro m hm
  obtain ⟨p', hmove, hvalue, hheight⟩ := h.2 m hm
  exact ⟨p', ⟨hp, hmove, by rw [insideBoard_iff]; constructor <;> omega⟩, hvalue⟩

theorem witnessCap_lt_of_regular_board (k N : ℕ) (p : ℕ × ℕ)
    (hp : InsideBoard N p)
    (hN : ¬ ((2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2))) :
    witnessCap k p < N := by
  have hheight := Nat.max_lt.mpr (insideBoard_iff.mp hp)
  dsimp only [witnessCap]
  split
  · exact hheight
  · split <;> omega

end CastleNim
