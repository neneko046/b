module

public import CastleNim.Basic

/-!
# Rules

The Castle Nim move relations and their elementary properties.
-/

public section

namespace CastleNim

def IntPosition.IsMove (k a b a' b' : ℤ) : Prop :=
  0 ≤ a' ∧ 0 ≤ b' ∧
  ((a' = a - k ∧ -k ≤ b' - b ∧ b' - b < k) ∨
   (b' = b - k ∧ -k ≤ a' - a ∧ a' - a < k))

theorem IntPosition.isMove_iff (k a b a' b' : ℤ) :
    IntPosition.IsMove k a b a' b' ↔
      0 ≤ a' ∧ 0 ≤ b' ∧
        ((a' = a - k ∧ -k ≤ b' - b ∧ b' - b < k) ∨
         (b' = b - k ∧ -k ≤ a' - a ∧ a' - a < k)) :=
  Iff.rfl

@[expose] def IsMove (k : ℕ) (p p' : ℕ × ℕ) : Prop :=
  max (Int.natAbs ((p.1 : ℤ) - p'.1)) (Int.natAbs ((p.2 : ℤ) - p'.2)) = k ∧
    p'.1 + p'.2 < p.1 + p.2

/-- Directional characterization of a legal move. -/
theorem isMove_iff (k : ℕ) (p p' : ℕ × ℕ) :
    IsMove k p p' ↔
      (p'.1 + k = p.1 ∧ p.2 ≤ p'.2 + k ∧ p'.2 < p.2 + k) ∨
      (p'.2 + k = p.2 ∧ p.1 ≤ p'.1 + k ∧ p'.1 < p.1 + k) := by
  unfold IsMove
  omega

theorem isMove_iff_intPositionIsMove (k : ℕ) (p p' : ℕ × ℕ) :
    IsMove k p p' ↔ IntPosition.IsMove k p.1 p.2 p'.1 p'.2 := by
  rw [isMove_iff]
  unfold IntPosition.IsMove
  omega

theorem isMove_swap_iff (k : ℕ) (p p' : ℕ × ℕ) :
    IsMove k p p' ↔ IsMove k (p.2, p.1) (p'.2, p'.1) := by
  simp only [isMove_iff]
  exact or_comm

theorem IntPosition.IsMove.target_nonneg (k a b a' b' : ℤ) (hm : IntPosition.IsMove k a b a' b') :
    0 ≤ a' ∧ 0 ≤ b' :=
  ⟨hm.1, hm.2.1⟩

theorem IsMove.sum_lt (k : ℕ) (p p' : ℕ × ℕ) (h : IsMove k p p') :
    p'.1 + p'.2 < p.1 + p.2 := h.2

def InsideBoard (N : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 < N ∧ p.2 < N

theorem insideBoard_iff {N : ℕ} {p : ℕ × ℕ} :
    InsideBoard N p ↔ p.1 < N ∧ p.2 < N :=
  Iff.rfl

def IsFiniteMove (k N : ℕ) (p p' : ℕ × ℕ) : Prop :=
  InsideBoard N p ∧ IsMove k p p' ∧ InsideBoard N p'

theorem isFiniteMove_iff {k N : ℕ} {p p' : ℕ × ℕ} :
    IsFiniteMove k N p p' ↔ InsideBoard N p ∧ IsMove k p p' ∧ InsideBoard N p' :=
  Iff.rfl

theorem isFiniteMove_swap_iff (k N : ℕ) (p p' : ℕ × ℕ) :
    IsFiniteMove k N p p' ↔ IsFiniteMove k N (p.2, p.1) (p'.2, p'.1) := by
  constructor
  · rintro ⟨⟨hp₁, hp₂⟩, hm, hp₁', hp₂'⟩
    exact ⟨⟨hp₂, hp₁⟩, (isMove_swap_iff k p p').mp hm, hp₂', hp₁'⟩
  · rintro ⟨⟨hp₂, hp₁⟩, hm, hp₂', hp₁'⟩
    exact ⟨⟨hp₁, hp₂⟩, (isMove_swap_iff k p p').mpr hm, hp₁', hp₂'⟩

end CastleNim
