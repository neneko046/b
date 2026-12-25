module

public import CastleNim.Boundary.BlockMex
public import CastleNim.Formula

/-!
# Mex

Transport of exceptional-board mex certificates to board coordinates.
-/

public section

namespace CastleNim
namespace Finite
open Block

-- Transport the complete block-coordinate result to the actual move relation.
theorem boundaryValueInt_mex (k c a b : ℤ) (hk : 2 ≤ k) (hc : 0 ≤ c ∧ c ≤ 1)
    (hcase : c = 0 ∨ 4 ≤ k) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 * k + c) :
    (∀ a' b', IntPosition.IsMove k a b a' b' → max a' b' ≤ 3 * k + c →
      boundaryValueInt k c a' b' ≠ boundaryValueInt k c a b) ∧
    (∀ m, 0 ≤ m → m < boundaryValueInt k c a b →
      ∃ a' b', IntPosition.IsMove k a b a' b' ∧ max a' b' ≤ 3 * k + c ∧
        boundaryValueInt k c a' b' = m) := by
  let q₁ := a / k
  let q₂ := b / k
  let r₁ := a % k
  let r₂ := b % k
  have hr₁ := remainder_bounds k a (by omega)
  have hr₂ := remainder_bounds k b (by omega)
  have hdecomp₁ : q₁ * k + r₁ = a := Int.ediv_mul_add_emod a k
  have hdecomp₂ : q₂ * k + r₂ = b := Int.ediv_mul_add_emod b k
  have hsort := (blockCoord_le_iff_lexLE k q₁ q₂ r₁ r₂ (by omega) hr₁ hr₂).1 (by omega)
  simp only [lexLE_iff] at hsort
  have hkpos : 0 < k := by omega
  have hck : 0 ≤ c ∧ c < k := by omega
  have hin₁ := (insideBoundaryCoord_ediv_emod_iff k c a hkpos hck).2 (by omega)
  have hin₂ := (insideBoundaryCoord_ediv_emod_iff k c b hkpos hck).2 (by omega)
  have himage := boundary_hits_iff_of_le k c q₁ q₂ r₁ r₂ hk hc hcase hin₁ hin₂
    (by omega) (by omega)
  have hhits :=
    hitsValue_iff k q₁ q₂ r₁ r₂ 3 c hkpos hr₁ hr₂ hck
      (boundaryValueInt k c) (boundaryBlockValue k c)
      (fun q₁' q₂' r₁' r₂' hr₁' hr₂' =>
        boundaryValueInt_eq_boundaryBlockValue k c q₁' q₂' r₁' r₂' hkpos hr₁' hr₂') True
  simp only [hdecomp₁, hdecomp₂, true_implies] at hhits
  rw [boundaryValueInt_eq_boundaryBlockValue_ediv _ _ _ _ hkpos]
  have h (m : ℤ) (hle : m ≤ boundaryBlockValue k c q₁ q₂ r₁ r₂) :=
    (hhits m).trans (himage m hle)
  exact ⟨fun a' b' hm hheight he => lt_irrefl _ ((h _ le_rfl).1 ⟨a', b', hm, hheight, he⟩).2,
    fun m hm0 hm => (h m hm.le).2 ⟨hm0, hm⟩⟩

theorem isMex_boundaryValue (k c : ℕ) (hk : 2 ≤ k) (hc : c ≤ 1)
    (hcase : c = 0 ∨ 4 ≤ k) (p : ℕ × ℕ) (hp : InsideBoard (3 * k + 1 + c) p) :
    IsMex (IsFiniteMove k (3 * k + 1 + c) p) (fun p' => boundaryValue k c p'.1 p'.2)
      (boundaryValue k c p.1 p.2) := by
  have hordered (a b : ℕ) (hab : a ≤ b) (hb : b < 3 * k + 1 + c) :
      IsMex (IsFiniteMove k (3 * k + 1 + c) (a, b)) (fun p' => boundaryValue k c p'.1 p'.2)
        (boundaryValue k c a b) := by
    obtain ⟨hno, hwit⟩ :=
      boundaryValueInt_mex k c a b
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [isMex_iff, isFiniteMove_iff, insideBoard_iff]
    constructor
    · intro p' hp'
      exact nat_no_hit_of_int (boundaryValueInt k c) a b p'
        (fun x y => boundaryValueInt_nonneg k c x y (by omega) (by omega))
        (hno p'.1 p'.2 ((isMove_iff_intPositionIsMove k (a, b) p').1 hp'.2.1)
          (by have := Nat.max_lt.mpr hp'.2.2; omega))
    · intro m hm
      obtain ⟨p', hmove, hvalue, hheight⟩ :=
        nat_witness_of_int (boundaryValueInt k c) k a b
          (3 * (k : ℤ) + c) hwit m hm
      exact ⟨p', ⟨⟨by omega, hb⟩, hmove, Nat.max_lt.mp (by omega)⟩, hvalue⟩
  rcases p with ⟨a, b⟩
  obtain ⟨ha, hb⟩ := insideBoard_iff.mp hp
  by_cases h : a ≤ b
  · exact hordered a b h hb
  · have h := isMex_iff.mp (hordered b a (by omega) ha)
    simp only [isMex_iff, Prod.forall, Prod.exists] at h ⊢
    refine ⟨?_, fun m hm => ?_⟩
    · simpa only [isFiniteMove_swap_iff k (3 * k + 1 + c) (b, a), boundaryValue_comm] using
        forall_comm.mp h.1
    · have hw := h.2 m (by simpa only [boundaryValue_comm] using hm)
      simpa only [isFiniteMove_swap_iff k (3 * k + 1 + c) (b, a), boundaryValue_comm] using
        exists_comm.mp hw

end Finite

end CastleNim
