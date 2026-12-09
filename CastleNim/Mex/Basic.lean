import Init

/-!
# Generic mex certificates

Exclusion of the proposed value and coverage of all smaller natural labels.
-/

namespace CastleNim

def IsMex {α : Type} (move : α → Prop) (value : α → Nat) (n : Nat) : Prop :=
  (∀ x, move x → value x ≠ n) ∧
  (∀ m, m < n → ∃ x, move x ∧ value x = m)

end CastleNim
