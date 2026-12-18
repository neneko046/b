module

public import CastleNim.Rules
public import CastleNim.Block.Coordinates

/-!
# Move

Characterization of legal moves in quotient and remainder coordinates.
-/

public section

namespace CastleNim.Block

def IsBlockShift (q r q' r' : ℤ) : Prop :=
  (q' = q - 1 ∧ r ≤ r') ∨ q' = q ∨ (q' = q + 1 ∧ r' < r)

theorem isBlockShift_iff_cases (q r q' r' : ℤ) :
    IsBlockShift q r q' r' ↔ (q' = q - 1 ∧ r ≤ r') ∨ q' = q ∨ (q' = q + 1 ∧ r' < r) :=
  Iff.rfl

theorem isBlockShift_iff (k q r q' r' : ℤ) (hk : 0 < k)
    (hr0 : 0 ≤ r) (hrk : r < k) (hr0' : 0 ≤ r') (hrk' : r' < k) :
    (-k ≤ q' * k + r' - (q * k + r) ∧ q' * k + r' - (q * k + r) < k) ↔
      IsBlockShift q r q' r' := by
  have hlo := blockCoord_le_iff_lexLE k (q - 1) q' r r' hk ⟨hr0, hrk⟩ ⟨hr0', hrk'⟩
  have hhi := blockCoord_le_iff_lexLE k (q + 1) q' r r' hk ⟨hr0, hrk⟩ ⟨hr0', hrk'⟩
  rw [Int.sub_mul, Int.one_mul] at hlo
  rw [Int.add_mul, Int.one_mul] at hhi
  unfold IsBlockShift at *; simp only [lexLE_iff] at *
  omega

def IsBlockMove (k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' : ℤ) : Prop :=
  0 ≤ q₁' ∧ 0 ≤ q₂' ∧ (0 ≤ r₁' ∧ r₁' < k) ∧ (0 ≤ r₂' ∧ r₂' < k) ∧
  ((q₁' = q₁ - 1 ∧ r₁' = r₁ ∧ IsBlockShift q₂ r₂ q₂' r₂') ∨
   (q₂' = q₂ - 1 ∧ r₂' = r₂ ∧ IsBlockShift q₁ r₁ q₁' r₁'))

theorem isBlockMove_iff {k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' : ℤ} :
    IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' ↔
      0 ≤ q₁' ∧ 0 ≤ q₂' ∧ (0 ≤ r₁' ∧ r₁' < k) ∧ (0 ≤ r₂' ∧ r₂' < k) ∧
        ((q₁' = q₁ - 1 ∧ r₁' = r₁ ∧ IsBlockShift q₂ r₂ q₂' r₂') ∨
         (q₂' = q₂ - 1 ∧ r₂' = r₂ ∧ IsBlockShift q₁ r₁ q₁' r₁')) :=
  Iff.rfl

theorem intMove_iff_isBlockMove
    (k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' : ℤ) (hk : 0 < k)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < k) (hr₂ : 0 ≤ r₂ ∧ r₂ < k)
    (hr₁' : 0 ≤ r₁' ∧ r₁' < k) (hr₂' : 0 ≤ r₂' ∧ r₂' < k) :
    IntPosition.IsMove k (q₁ * k + r₁) (q₂ * k + r₂) (q₁' * k + r₁') (q₂' * k + r₂') ↔
      IsBlockMove k q₁ q₂ r₁ r₂ q₁' q₂' r₁' r₂' := by
  simp only [IsBlockMove, hr₁', hr₂', true_and]
  rw [← blockCoord_nonneg_iff k q₁' r₁' hk hr₁', ← blockCoord_nonneg_iff k q₂' r₂' hk hr₂',
    ← isBlockShift_iff k q₂ r₂ q₂' r₂' hk hr₂.1 hr₂.2 hr₂'.1 hr₂'.2,
    ← isBlockShift_iff k q₁ r₁ q₁' r₁' hk hr₁.1 hr₁.2 hr₁'.1 hr₁'.2,
    ← (and_assoc : ((q₁' = q₁ - 1 ∧ r₁' = r₁) ∧ _) ↔ _),
    ← (and_assoc : ((q₂' = q₂ - 1 ∧ r₂' = r₂) ∧ _) ↔ _),
    ← blockCoord_eq_iff k q₁' (q₁ - 1) r₁' r₁ hk hr₁'.1 hr₁'.2 hr₁.1 hr₁.2,
    ← blockCoord_eq_iff k q₂' (q₂ - 1) r₂' r₂ hk hr₂'.1 hr₂'.2 hr₂.1 hr₂.2]
  simp only [IntPosition.isMove_iff, Int.sub_mul, Int.one_mul]
  omega

end CastleNim.Block
