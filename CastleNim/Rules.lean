import Init

namespace CastleNim

def IntPosition.IsMove (k a b a' b' : Int) : Prop :=
  0 ≤ a' ∧ 0 ≤ b' ∧
  ((a' = a - k ∧ -k ≤ b' - b ∧ b' - b < k) ∨
   (b' = b - k ∧ -k ≤ a' - a ∧ a' - a < k))

def IsMove (k : Nat) (p p' : Nat × Nat) : Prop :=
  max (Int.natAbs ((p.1 : Int) - p'.1)) (Int.natAbs ((p.2 : Int) - p'.2)) = k ∧
    p'.1 + p'.2 < p.1 + p.2

/-- Directional characterization of a legal move. -/
theorem isMove_iff (k : Nat) (p p' : Nat × Nat) :
    IsMove k p p' ↔
      (p'.1 + k = p.1 ∧ p.2 ≤ p'.2 + k ∧ p'.2 < p.2 + k) ∨
      (p'.2 + k = p.2 ∧ p.1 ≤ p'.1 + k ∧ p'.1 < p.1 + k) := by
  unfold IsMove
  omega

theorem isMove_iff_intPositionIsMove (k : Nat) (p p' : Nat × Nat) :
    IsMove k p p' ↔ IntPosition.IsMove k p.1 p.2 p'.1 p'.2 := by
  rw [isMove_iff]
  unfold IntPosition.IsMove
  omega

theorem isMove_swap_iff (k : Nat) (p p' : Nat × Nat) :
    IsMove k p p' ↔ IsMove k (p.2, p.1) (p'.2, p'.1) := by
  simp only [isMove_iff]
  exact or_comm

theorem IntPosition.IsMove.target_nonneg (k a b a' b' : Int) (hm : IntPosition.IsMove k a b a' b') :
    0 ≤ a' ∧ 0 ≤ b' :=
  ⟨hm.1, hm.2.1⟩

theorem IsMove.sum_lt (k : Nat) (p p' : Nat × Nat) (h : IsMove k p p') :
    p'.1 + p'.2 < p.1 + p.2 := h.2

def InsideBoard (N : Nat) (p : Nat × Nat) : Prop :=
  p.1 < N ∧ p.2 < N

def IsFiniteMove (k N : Nat) (p p' : Nat × Nat) : Prop :=
  InsideBoard N p ∧ IsMove k p p' ∧ InsideBoard N p'

theorem isFiniteMove_swap_iff (k N : Nat) (p p' : Nat × Nat) :
    IsFiniteMove k N p p' ↔ IsFiniteMove k N (p.2, p.1) (p'.2, p'.1) := by
  constructor
  · rintro ⟨⟨hp₁, hp₂⟩, hm, hp₁', hp₂'⟩
    exact ⟨⟨hp₂, hp₁⟩, (isMove_swap_iff k p p').mp hm, hp₂', hp₁'⟩
  · rintro ⟨⟨hp₂, hp₁⟩, hm, hp₂', hp₁'⟩
    exact ⟨⟨hp₁, hp₂⟩, (isMove_swap_iff k p p').mpr hm, hp₁', hp₂'⟩

end CastleNim
