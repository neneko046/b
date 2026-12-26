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
  have hkpos : 0 < k := by omega
  have hck : 0 ≤ c ∧ c < k := by omega
  have hr₁ := remainder_bounds k a hkpos
  have hr₂ := remainder_bounds k b hkpos
  have hsort := (blockCoord_le_iff_lexLE k (a / k) (b / k) (a % k) (b % k)
    hkpos hr₁ hr₂).1 (by simpa only [Int.ediv_mul_add_emod] using hab)
  simp only [lexLE_iff] at hsort
  have hin₁ := (insideBoundaryCoord_ediv_emod_iff k c a hkpos hck).2 (by omega)
  have hin₂ := (insideBoundaryCoord_ediv_emod_iff k c b hkpos hck).2 (by omega)
  have hmex : Block.MexWithHeightBound k (a / k) (b / k) (a % k) (b % k)
      3 c (boundaryBlockValue k c) True := by
    apply Block.MexWithHeightBound.of_image
    intro bounded hbounded m hm
    simpa only [hbounded trivial] using boundary_hits_iff_of_le k c _ _ _ _ hk hc hcase
      hin₁ hin₂ (by omega) (by omega) m hm
  simpa only [Int.ediv_mul_add_emod] using
    hmex.toInt hkpos hr₁ hr₂ hck
      (fun u v x y hx hy => boundaryValueInt_eq_boundaryBlockValue k c u v x y hkpos hx hy)

theorem isMex_boundaryValue (k c : ℕ) (hk : 2 ≤ k) (hc : c ≤ 1)
    (hcase : c = 0 ∨ 4 ≤ k) (p : ℕ × ℕ) (hp : InsideBoard (3 * k + 1 + c) p) :
    IsMex (IsFiniteMove k (3 * k + 1 + c) p) (fun p' => boundaryValue k c p'.1 p'.2)
      (boundaryValue k c p.1 p.2) := by
  have hordered (a b : ℕ) (hab : a ≤ b) (hb : b < 3 * k + 1 + c) :
      CastleNim.MexWithHeightBound k (a, b) (3 * k + c) (boundaryValue k c) True := by
    exact (boundaryValueInt_mex k c a b
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).toNat
      k a b (3 * (k : ℤ) + c) (3 * k + c)
      (fun x y => boundaryValueInt_nonneg k c x y (by omega) (by omega))
      (by omega) (fun _ => by omega)
  have hm : CastleNim.MexWithHeightBound k p (3 * k + c) (boundaryValue k c) True := by
    rcases p with ⟨a, b⟩
    obtain ⟨ha, hb⟩ := insideBoard_iff.mp hp
    by_cases h : a ≤ b
    · exact hordered a b h hb
    · exact (hordered b a (by omega) ha).swap (boundaryValue_comm k c)
  exact finite_mex_of_height_bound k (3 * k + 1 + c) p (3 * k + c) hp hm
    (by omega) (fun _ => by omega)

end Finite

end CastleNim
