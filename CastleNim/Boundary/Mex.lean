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
    IntPosition.MexWithHeightBound k a b (3 * k + c) (boundaryValueInt k c) True := by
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
  have hsrc := boundaryValueInt_eq_boundaryBlockValue_ediv k c a b hkpos
  have h (m : ℤ) (hle : m ≤ boundaryBlockValue k c q₁ q₂ r₁ r₂) :=
    (hhits m).trans (himage m hle)
  constructor <;> rw [hsrc]
  · intro a' b' hm hheight he
    exact lt_irrefl _ ((h _ le_rfl).1 ⟨a', b', hm, hheight trivial, he⟩).2
  · exact fun m hm0 hm => (h m hm.le).2 ⟨hm0, hm⟩

theorem isMex_boundaryValue (k c : ℕ) (hk : 2 ≤ k) (hc : c ≤ 1)
    (hcase : c = 0 ∨ 4 ≤ k) (p : ℕ × ℕ) (hp : InsideBoard (3 * k + 1 + c) p) :
    IsMex (IsFiniteMove k (3 * k + 1 + c) p) (fun p' => boundaryValue k c p'.1 p'.2)
      (boundaryValue k c p.1 p.2) := by
  have hordered (a b : ℕ) (hab : a ≤ b) (hb : b < 3 * k + 1 + c) :
      MexWithHeightBound k (a, b) (3 * k + c) (boundaryValue k c) True := by
    exact (boundaryValueInt_mex k c a b
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).toNat
      k a b (3 * (k : ℤ) + c) (3 * k + c)
      (fun x y => boundaryValueInt_nonneg k c x y (by omega) (by omega))
      (by omega) (fun _ => by omega)
  have hm : MexWithHeightBound k p (3 * k + c) (boundaryValue k c) True := by
    rcases p with ⟨a, b⟩
    obtain ⟨ha, hb⟩ := insideBoard_iff.mp hp
    by_cases h : a ≤ b
    · exact hordered a b h hb
    · exact (hordered b a (by omega) ha).swap (boundaryValue_comm k c)
  exact finite_mex_of_height_bound k (3 * k + 1 + c) p (3 * k + c) hp hm
    (by omega) (fun _ => by omega)

end Finite

end CastleNim
