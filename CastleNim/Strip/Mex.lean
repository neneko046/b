module

public import CastleNim.Strip.LayerMex
public import CastleNim.Strip.Initial
public import CastleNim.Strip.BlockMex

/-!
# Mex

Assembly of strip mex certificates for all layers.
-/

@[expose] public section

namespace CastleNim.Strip

theorem mexAtWitnessCap (k q r₁ r₂ : ℕ) (hk : 0 < k)
    (hq : 2 ≤ q) (hrlt : r₂ < r₁) (hr₁k : r₁ < k) :
    MexAtWitnessCap k (q * k + r₁, q * k + k + r₂) := by
  by_cases hq3 : 3 ≤ q
  · apply mexAtWitnessCap_of_stripMexAt k q r₁ r₂ hk hq3 hrlt hr₁k
    exact stripMexAt k q r₁ r₂ (by omega) (by omega) (by omega) (by omega)
  have he : q = 2 := by omega
  subst q
  exact Initial.mexAtWitnessCap k r₁ r₂ hk hrlt hr₁k

end CastleNim.Strip
