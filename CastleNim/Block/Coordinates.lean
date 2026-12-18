module

public import CastleNim.DivMod
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Coordinates

Quotient and remainder coordinates, and their lexicographic order.
-/

@[expose] public section

namespace CastleNim.Block

theorem div_mul_add_mod (k q r : ℤ) (hk : 0 < k)
    (hr0 : 0 ≤ r) (hrk : r < k) :
    (q * k + r) / k = q ∧ (q * k + r) % k = r := by
  apply (Int.ediv_emod_unique hk).2
  refine ⟨?_, hr0, hrk⟩
  simp only [Int.mul_comm, Int.add_comm]

theorem blockCoord_lt_of_quotient_lt (k q₁ q₂ r₁ r₂ : ℤ) (hk : 0 < k)
    (hq : q₁ < q₂) (hr₁k : r₁ < k) (hr₂0 : 0 ≤ r₂) :
    q₁ * k + r₁ < q₂ * k + r₂ := by
  have h := Int.mul_le_mul_of_nonneg_right (show q₁ + 1 ≤ q₂ by omega) (show 0 ≤ k by omega)
  rw [Int.add_mul, Int.one_mul] at h
  omega

/-- The standard lexicographic order on quotient-remainder coordinates. -/
def LexLE (q₁ r₁ q₂ r₂ : ℤ) : Prop :=
  toLex (q₁, r₁) ≤ toLex (q₂, r₂)

theorem lexLE_iff (q₁ r₁ q₂ r₂ : ℤ) :
    LexLE q₁ r₁ q₂ r₂ ↔ q₁ < q₂ ∨ (q₁ = q₂ ∧ r₁ ≤ r₂) :=
  Prod.Lex.toLex_le_toLex

theorem LexLE.trans {q₁ r₁ q₂ r₂ q₃ r₃ : ℤ}
    (h₁ : LexLE q₁ r₁ q₂ r₂) (h₂ : LexLE q₂ r₂ q₃ r₃) :
    LexLE q₁ r₁ q₃ r₃ :=
  le_trans h₁ h₂

theorem blockCoord_le_iff_lexLE (k q₁ q₂ r₁ r₂ : ℤ) (hk : 0 < k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k) :
    q₁ * k + r₁ ≤ q₂ * k + r₂ ↔ LexLE q₁ r₁ q₂ r₂ := by
  rw [lexLE_iff]
  rcases Int.lt_trichotomy q₁ q₂ with h | rfl | h
  · have hh := blockCoord_lt_of_quotient_lt k q₁ q₂ r₁ r₂ hk h hr₁.2 hr₂.1
    omega
  · omega
  · have hh := blockCoord_lt_of_quotient_lt k q₂ q₁ r₂ r₁ hk h hr₂.2 hr₁.1
    omega

theorem blockCoord_eq_iff (k q₁ q₂ r₁ r₂ : ℤ) (hk : 0 < k)
    (hr₁0 : 0 ≤ r₁) (hr₁k : r₁ < k) (hr₂0 : 0 ≤ r₂) (hr₂k : r₂ < k) :
    q₁ * k + r₁ = q₂ * k + r₂ ↔ q₁ = q₂ ∧ r₁ = r₂ := by
  have h₁ := div_mul_add_mod k q₁ r₁ hk hr₁0 hr₁k
  have h₂ := div_mul_add_mod k q₂ r₂ hk hr₂0 hr₂k
  constructor
  · intro h
    have hq := congrArg (fun x : ℤ => x / k) h
    have hr := congrArg (fun x : ℤ => x % k) h
    rw [h₁.1, h₂.1] at hq
    rw [h₁.2, h₂.2] at hr
    exact ⟨hq, hr⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem blockCoord_nonneg_iff (k q r : ℤ) (hk : 0 < k)
    (hr : 0 ≤ r ∧ r < k) :
    0 ≤ q * k + r ↔ 0 ≤ q := by
  have hh := blockCoord_le_iff_lexLE k 0 q 0 r hk (by omega) hr
  simp only [Int.zero_mul, Int.zero_add, lexLE_iff] at hh
  omega

end CastleNim.Block
