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
  have hdecomp₁ : q₁ * k + r₁ = a := by simpa [q₁, r₁, Int.mul_comm] using quotient_remainder_eq k a
  have hdecomp₂ : q₂ * k + r₂ = b := by simpa [q₂, r₂, Int.mul_comm] using quotient_remainder_eq k b
  have hsort := (blockCoord_le_iff_lexLE k q₁ q₂ r₁ r₂ (by omega) hr₁ hr₂).1 (by omega)
  simp only [lexLE_iff] at hsort
  have hkpos : 0 < k := by omega
  have hck : 0 ≤ c ∧ c < k := by omega
  have hin₁ := (insideBoundaryCoord_iff k c q₁ r₁ hkpos hck hr₁).2 (by omega)
  have hin₂ := (insideBoundaryCoord_iff k c q₂ r₂ hkpos hck hr₂).2 (by omega)
  obtain ⟨hno, hwit⟩ :=
    isMex_boundaryBlockValue k c q₁ q₂ r₁ r₂ hk hc hcase hin₁ hin₂
      (by omega) (by omega)
  have hhits :=
    hitsValue_iff k q₁ q₂ r₁ r₂ 3 c hkpos hr₁ hr₂ hck
      (boundaryValueInt k c) (boundaryBlockValue k c)
      (fun q₁' q₂' r₁' r₂' hr₁' hr₂' =>
        boundaryValueInt_eq_boundaryBlockValue k c q₁' q₂' r₁' r₂' hkpos hr₁' hr₂') True
  simp only [true_implies, and_assoc] at hhits
  simp only [hitsBlockValue_iff_exists_capped_blockMove] at hno hwit
  rw [← hdecomp₁, ← hdecomp₂, boundaryValueInt_eq_boundaryBlockValue k c q₁ q₂ r₁ r₂ hkpos hr₁ hr₂]
  exact ⟨fun a' b' hm hheight he => hno ((hhits _).1 ⟨a', b', hm, hheight, he⟩),
    fun m hm0 hm => (hhits m).2 (hwit m hm0 hm)⟩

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
    rw [isMex_iff]
    constructor
    · intro p' hp'
      exact nat_no_hit_of_int (boundaryValueInt k c) a b p'
        (fun x y => boundaryValueInt_nonneg k c x y (by omega) (by omega))
        (hno p'.1 p'.2 ((isMove_iff_intPositionIsMove k (a, b) p').1 hp'.toIsMove)
          (by have := hp'.target_inside.max_lt; omega))
    · intro m hm
      obtain ⟨p', hmove, hvalue, hheight⟩ :=
        nat_witness_of_int (boundaryValueInt k c) k a b
          (3 * (k : ℤ) + c) hwit m hm
      exact ⟨p', IsFiniteMove.of_move hmove (InsideBoard.of_lt (by omega) hb)
        (InsideBoard.of_max_lt (by omega)), hvalue⟩
  rcases p with ⟨a, b⟩
  have ha := hp.fst_lt
  have hb := hp.snd_lt
  by_cases h : a ≤ b
  · exact hordered a b h hb
  · obtain ⟨hno, hwit⟩ := isMex_iff.mp (hordered b a (by omega) ha)
    rw [isMex_iff]
    constructor
    · intro p' hp' he
      exact hno (p'.2, p'.1) ((isFiniteMove_swap_iff k (3 * k + 1 + c) _ _).1 hp')
        (by simpa only [boundaryValue_comm] using he)
    · intro m hm
      rw [boundaryValue_comm k c a b] at hm
      obtain ⟨p', hp', he⟩ := hwit m hm
      exact ⟨(p'.2, p'.1), (isFiniteMove_swap_iff k (3 * k + 1 + c) _ _).1 hp',
        (boundaryValue_comm k c p'.2 p'.1).trans he⟩
end Finite

end CastleNim
