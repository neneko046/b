module

public import CastleNim.Basic

/-!
# Div Mod

Integer quotient and remainder identities used in coordinate proofs.
-/

@[expose] public section

namespace CastleNim

theorem quotient_remainder_eq (k a : ℤ) :
    k * (a / k) + a % k = a := by
  exact Int.mul_ediv_add_emod a k

theorem remainder_bounds (k a : ℤ) (hk : 0 < k) :
    0 ≤ a % k ∧ a % k < k := by
  constructor
  · exact Int.emod_nonneg _ (by omega)
  · exact Int.emod_lt_of_pos _ hk

theorem emod_negative (L z : ℤ) (hzL : -L < z) (hzU : z < 0) :
    z % L = z + L := by
  calc
    z % L = (z + L) % L := Int.emod_eq_add_self_emod
    _ = z + L := Int.emod_eq_of_lt (by omega) (by omega)

theorem emod_centered (L z : ℤ) (hzL : -L < z) (hzU : z < L) :
    z % L = if z < 0 then z + L else z := by
  split
  · exact emod_negative L z hzL (by assumption)
  · exact Int.emod_eq_of_lt (by omega) hzU

end CastleNim
