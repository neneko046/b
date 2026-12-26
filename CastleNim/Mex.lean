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

/-- A mex certificate with capped witnesses. When `restrictExclusion` holds,
    exclusion is required only for moves within the same cap. -/
structure MexWithHeightBound (k : ℕ) (p : ℕ × ℕ) (cap : ℕ)
    (f : ℕ → ℕ → ℕ) (restrictExclusion : Prop) : Prop where
  no_hit : ∀ p', IsMove k p p' → (restrictExclusion → max p'.1 p'.2 ≤ cap) → f p'.1 p'.2 ≠ f p.1 p.2
  witness : ∀ m, m < f p.1 p.2 →
    ∃ p', IsMove k p p' ∧ f p'.1 p'.2 = m ∧ max p'.1 p'.2 ≤ cap

def MexAtWitnessCap (k : ℕ) (p : ℕ × ℕ) : Prop :=
  CastleNim.MexWithHeightBound k p (witnessCap k p) (infiniteGrundyFormula k) False

theorem mexAtWitnessCap_iff (k : ℕ) (p : ℕ × ℕ) :
    MexAtWitnessCap k p ↔ MexWithHeightBound k p (witnessCap k p) (infiniteGrundyFormula k) False :=
  Iff.rfl

theorem MexWithHeightBound.toIsMex (k : ℕ) (p : ℕ × ℕ) (cap : ℕ) {f : ℕ → ℕ → ℕ}
    (h : MexWithHeightBound k p cap f False) : IsMex (IsMove k p) (fun p' => f p'.1 p'.2)
      (f p.1 p.2) := by
  rw [isMex_iff]
  constructor
  · exact fun p' hp' => h.no_hit p' hp' False.elim
  · intro m hm
    obtain ⟨p', hmove, hvalue, _⟩ := h.witness m hm
    exact ⟨p', hmove, hvalue⟩

theorem MexWithHeightBound.swap {k a b cap : ℕ} {f : ℕ → ℕ → ℕ} {restrictExclusion : Prop}
    (h : MexWithHeightBound k (a, b) cap f restrictExclusion) (hf : ∀ x y, f x y = f y x) :
    MexWithHeightBound k (b, a) cap f restrictExclusion := by
  obtain ⟨hno, hwit⟩ := h
  constructor
  · simp only [Prod.forall] at hno ⊢
    simpa only [isMove_swap_iff k (a, b), hf, Nat.max_comm] using forall_comm.mp hno
  · intro m hm
    have hw := hwit m (by simpa only [hf] using hm)
    simp only [Prod.exists] at hw ⊢
    simpa only [isMove_swap_iff k (a, b), hf, Nat.max_comm] using exists_comm.mp hw

theorem mexAtWitnessCap_swap (k a b : ℕ) (h : MexAtWitnessCap k (a, b)) :
    MexAtWitnessCap k (b, a) := by
  rw [mexAtWitnessCap_iff] at h ⊢
  rw [show witnessCap k (b, a) = witnessCap k (a, b) by simp [witnessCap, Nat.max_comm]]
  exact h.swap (infiniteGrundyFormula_comm k)

structure IntPosition.MexWithHeightBound (k a b cap : ℤ) (f : ℤ → ℤ → ℤ)
    (restrictExclusion : Prop) : Prop where
  no_hit : ∀ a' b', IntPosition.IsMove k a b a' b' →
    (restrictExclusion → max a' b' ≤ cap) → f a' b' ≠ f a b
  witness : ∀ m, 0 ≤ m → m < f a b →
    ∃ a' b', IntPosition.IsMove k a b a' b' ∧ max a' b' ≤ cap ∧ f a' b' = m

/-- Transfer both mex obligations through the nonnegative integer labels.
    A larger natural cap is allowed when exclusion is unrestricted. -/
theorem IntPosition.MexWithHeightBound.toNat (k a b : ℕ) (cap : ℤ) (C : ℕ)
    {f : ℤ → ℤ → ℤ} {restrictExclusion : Prop} (hf : ∀ x y, 0 ≤ f x y)
    (hc : cap ≤ C) (hbound : restrictExclusion → (C : ℤ) ≤ cap)
    (hm : IntPosition.MexWithHeightBound k a b cap f restrictExclusion) :
    CastleNim.MexWithHeightBound k (a, b) C (fun x y => (f x y).toNat) restrictExclusion := by
  constructor
  · intro p' hp' hcap he
    change (f p'.1 p'.2).toNat = (f a b).toNat at he
    have hn := hm.no_hit p'.1 p'.2 ((isMove_iff_intPositionIsMove k (a, b) p').1 hp') (fun hb => by
      have := hcap hb
      have := hbound hb
      omega)
    have hsrc := hf a b
    have htgt := hf p'.1 p'.2
    omega
  · intro m hlt
    change m < (f a b).toNat at hlt
    obtain ⟨a', b', hmove, hheight, hval⟩ := hm.witness m (by omega) (by omega)
    obtain ⟨ha', hb'⟩ := IntPosition.IsMove.target_nonneg _ _ _ _ _ hmove
    refine ⟨(a'.toNat, b'.toNat), (isMove_iff_intPositionIsMove k (a, b) _).2 ?_, ?_, ?_⟩
    · simpa only [Int.toNat_of_nonneg ha', Int.toNat_of_nonneg hb'] using hmove
    · simp [Int.toNat_of_nonneg ha', Int.toNat_of_nonneg hb', hval]
    · dsimp only
      omega

theorem IntPosition.MexWithHeightBound.toWitnessCap (k a b : ℕ) (cap : ℤ) (hk : 0 < k)
    (hc : cap ≤ witnessCap k (a, b))
    (hm : IntPosition.MexWithHeightBound k a b cap (infiniteGrundyFormulaInt k) False) :
    MexAtWitnessCap k (a, b) :=
  hm.toNat k a b cap (witnessCap k (a, b))
    (fun x y => Formula.infiniteGrundyFormulaInt_nonneg k x y (by omega)) hc False.elim

theorem finite_mex_of_height_bound (k N : ℕ) (p : ℕ × ℕ) (cap : ℕ) {f : ℕ → ℕ → ℕ}
    {restrictExclusion : Prop} (hp : InsideBoard N p)
    (h : CastleNim.MexWithHeightBound k p cap f restrictExclusion)
    (hc : cap < N) (hbound : restrictExclusion → N ≤ cap + 1) :
    IsMex (IsFiniteMove k N p) (fun p' => f p'.1 p'.2) (f p.1 p.2) := by
  simp only [isMex_iff, isFiniteMove_iff]
  refine ⟨fun p' hmove => h.no_hit p' hmove.2.1 (fun hb => by
    have := Nat.max_lt.mpr (insideBoard_iff.mp hmove.2.2)
    have := hbound hb
    omega), ?_⟩
  intro m hm
  obtain ⟨p', hmove, hvalue, hheight⟩ := h.witness m hm
  exact ⟨p', ⟨hp, hmove, insideBoard_iff.mpr (Nat.max_lt.mp (by omega))⟩, hvalue⟩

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
