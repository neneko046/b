import Init

/-!
# Generic mex certificates

Exclusion of the proposed value and coverage of all smaller natural labels.
-/

namespace CastleNim

def IsMex {α : Type} (move : α → Prop) (value : α → Nat) (n : Nat) : Prop :=
  (∀ x, move x → value x ≠ n) ∧
  (∀ m, m < n → ∃ x, move x ∧ value x = m)

/-- An integer mex certificate depends only on the set of reachable labels. -/
def IsIntMex (hits : Int → Prop) (n : Int) : Prop :=
  (¬ hits n) ∧ (∀ m : Int, 0 ≤ m → m < n → hits m)

/-- Labels strictly above the proposed mex are irrelevant to its certificate. -/
theorem IsIntMex.transport {hits hits' : Int → Prop} {n : Int}
    (h : IsIntMex hits n)
    (hiff : ∀ m, m ≤ n → (hits m ↔ hits' m)) :
    IsIntMex hits' n := by
  refine ⟨fun he => h.1 ((hiff n (Int.le_refl n)).2 he), ?_⟩
  intro m hm0 hm
  exact (hiff m (Int.le_of_lt hm)).1 (h.2 m hm0 hm)

end CastleNim
