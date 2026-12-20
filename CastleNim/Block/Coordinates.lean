module

public import CastleNim.DivMod
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Coordinates

Quotient and remainder coordinates, and their lexicographic order.
-/

public section

namespace CastleNim.Block

theorem div_mul_add_mod (k q r : ℤ) (hk : 0 < k)
    (hr0 : 0 ≤ r) (hrk : r < k) :
    (q * k + r) / k = q ∧ (q * k + r) % k = r := by
  apply (Int.ediv_emod_unique hk).2
  refine ⟨?_, hr0, hrk⟩
  simp only [Int.mul_comm, Int.add_comm]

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
  have h₁ := (Int.ediv_lt_iff_lt_mul (a := q₁ * k + r₁) (b := q₂) hk)
  have h₂ := (Int.ediv_lt_iff_lt_mul (a := q₂ * k + r₂) (b := q₁) hk)
  rw [(div_mul_add_mod k q₁ r₁ hk hr₁.1 hr₁.2).1] at h₁
  rw [(div_mul_add_mod k q₂ r₂ hk hr₂.1 hr₂.2).1] at h₂
  rw [lexLE_iff]
  rcases lt_trichotomy q₁ q₂ with h | rfl | h <;> omega

theorem blockCoord_eq_iff (k q₁ q₂ r₁ r₂ : ℤ) (hk : 0 < k)
    (hr₁0 : 0 ≤ r₁) (hr₁k : r₁ < k) (hr₂0 : 0 ≤ r₂) (hr₂k : r₂ < k) :
    q₁ * k + r₁ = q₂ * k + r₂ ↔ q₁ = q₂ ∧ r₁ = r₂ := by
  obtain ⟨hq₁, hrem₁⟩ := div_mul_add_mod k q₁ r₁ hk hr₁0 hr₁k
  obtain ⟨hq₂, hrem₂⟩ := div_mul_add_mod k q₂ r₂ hk hr₂0 hr₂k
  rw [Int.ext_ediv_emod_iff k, hq₁, hq₂, hrem₁, hrem₂]

theorem blockCoord_nonneg_iff (k q r : ℤ) (hk : 0 < k)
    (hr : 0 ≤ r ∧ r < k) :
    0 ≤ q * k + r ↔ 0 ≤ q := by
  simpa only [Int.zero_mul, (div_mul_add_mod k q r hk hr.1 hr.2).1] using
    (Int.le_ediv_iff_mul_le (a := 0) (b := q * k + r) hk).symm

end CastleNim.Block
