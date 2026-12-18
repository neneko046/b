module

public import CastleNim.Basic

/-!
# Generic mex certificates

Exclusion of the proposed value and coverage of all smaller natural labels.
-/

public section

namespace CastleNim

def IsMex {α : Type} (move : α → Prop) (value : α → ℕ) (n : ℕ) : Prop :=
  (∀ x, move x → value x ≠ n) ∧
  (∀ m, m < n → ∃ x, move x ∧ value x = m)

theorem isMex_iff {α : Type} {move : α → Prop} {value : α → ℕ} {n : ℕ} :
    IsMex move value n ↔
      (∀ x, move x → value x ≠ n) ∧ (∀ m, m < n → ∃ x, move x ∧ value x = m) :=
  Iff.rfl

end CastleNim
