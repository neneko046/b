module

public import CastleNim.DivMod

/-!
# Formula

Explicit infinite- and finite-board Grundy formulas and their elementary properties.
The formula definitions are exposed so that downstream kernel-checked computations can reduce them.
-/

public section

namespace CastleNim

@[expose] def stripBaseOffset (d n : ℤ) : ℤ :=
  if n ≤ 5 then n - 5 + max d 5 else n - 5

@[expose] def transientRidgeOffset (k q a : ℤ) : ℤ :=
  if q ≤ 5 then max (q + 2) (k - 4 + q % 2)
  else k - 4 + (if a = 5 then 2 else 0)

namespace Strip.Stationary

-- a: left endpoint, d: gap, n: right margin.
@[expose] def bandOffset (a d n : ℤ) : ℤ :=
  if a = 0 then 0
  else if 5 < n then n - 5
  else if a = 1 ∨ d ≤ 5 then n
  else if d = 6 ∧ n ≤ 4 then
    a + n + n % 2 + (if a ≤ 4 ∧ n ≤ 2 then 2 else 0)
  else if a = 2 ∧ n ≤ 4 then max (n + d - 5) 6
  else n + d - 5

@[expose] def onRepresentatives (k : ℤ) (f : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ :=
  f (min (x % (k + 2)) (y % (k + 2))) (max (x % (k + 2)) (y % (k + 2)))

theorem onRepresentatives_comm (k : ℤ) (f : ℤ → ℤ → ℤ) (x y : ℤ) :
    onRepresentatives k f x y = onRepresentatives k f y x := by
  simp only [onRepresentatives, Int.min_comm, Int.max_comm]

end Strip.Stationary

namespace Strip.Cyclic

-- a: left endpoint, d: gap, n: right margin; k = a+d+n-2.
@[expose] def layerBandOffset (k q a d n : ℤ) : ℤ :=
  if q ≤ 3 ∧ q - 1 ≤ a then stripBaseOffset d n
  else if 4 ≤ q ∧ q - 1 ≤ a ∧ d = 6 ∧ q + n ≤ 7 then transientRidgeOffset k q a
  else Stationary.bandOffset a d n

-- Ordered representative view of the single band value definition.
@[expose] def orderedOffset (k q a b : ℤ) : ℤ :=
  layerBandOffset k q a (b - a) (k + 2 - b)

end Strip.Cyclic

namespace Strip

/-- Small widths have a separate finite chart, including one opening exception. -/
@[expose] def smallLayerOffset (k q a b : ℤ) : ℤ :=
  if k ≤ 3 then
    if a = 0 then 1 else if k = 3 ∧ a = 1 ∧ b - a = 2 then 2 else 0
  else if k = 4 ∧ q = 2 ∧ a = 1 ∧ b = 4 then 3
  else if a = 0 then 0
  else if b - a = 2 ∧ a ≤ 2 then a + 1
  else k + 2 - b

/-- The layer label on the circle of length `k+2`. -/
@[expose] def layerOffset (k q : ℤ) : ℤ → ℤ → ℤ :=
  Stationary.onRepresentatives k fun a b =>
    if k ≤ 4 then smallLayerOffset k q a b else Cyclic.orderedOffset k q a b

end Strip

/-- Strip offset: sort the two circular endpoints and read the layer chart. -/
@[expose] def stripOffset (k q r₁ r₂ : ℤ) : ℤ :=
  Strip.layerOffset k q (q - r₂ - 3) (q - r₁ - 4)

@[expose] def quotientOneValue (k q₂ r₁ r₂ : ℤ) : ℤ :=
  if q₂ = 1 then max r₁ r₂ + 2
  else if q₂ = 2 then
    if r₁ = 0 ∧ r₂ = 0 then k + 2
    else if r₂ ≤ 1 ∧ r₁ > r₂ then k + 3 - r₂
    else if r₁ > r₂ then r₂ + 1 else 2
  else if q₂ = 3 ∧ r₂ = 2 ∧ k ≥ 4 then 4
  else 2 + (q₂ + (if r₂ = 0 then 1 else 0)) % 2

@[expose] def quotientParity (q₁ q₂ : ℤ) : ℤ :=
  2 * (q₁ % 2) + ((q₁ + q₂) % 2)

@[expose] def adjacentStripValue (k q r₁ r₂ : ℤ) : ℤ :=
  if q = 0 then r₂ + 2 else 4 + stripOffset k q r₁ r₂

@[expose] def orderedBlockValue (k q₁ q₂ r₁ r₂ : ℤ) : ℤ :=
  if q₁ = 1 then quotientOneValue k q₂ r₁ r₂
  else if q₂ = q₁ + 1 ∧ r₁ > r₂ then adjacentStripValue k q₁ r₁ r₂
  else quotientParity q₁ q₂

@[expose] def infiniteGrundyFormulaInt (k a b : ℤ) : ℤ :=
  let a₀ := min a b
  let b₀ := max a b
  orderedBlockValue k (a₀ / k) (b₀ / k) (a₀ % k) (b₀ % k)

@[expose] def infiniteGrundyFormula (k a b : ℕ) : ℕ :=
  (infiniteGrundyFormulaInt k a b).toNat

theorem infiniteGrundyFormula_eq_toNat (k a b : ℕ) :
    infiniteGrundyFormula k a b = (infiniteGrundyFormulaInt k a b).toNat := rfl

theorem infiniteGrundyFormulaInt_comm (k a b : ℤ) :
    infiniteGrundyFormulaInt k a b = infiniteGrundyFormulaInt k b a := by
  simp only [infiniteGrundyFormulaInt, Int.min_comm, Int.max_comm]

theorem infiniteGrundyFormula_comm (k a b : ℕ) :
    infiniteGrundyFormula k a b = infiniteGrundyFormula k b a := by
  simp only [infiniteGrundyFormula_eq_toNat, infiniteGrundyFormulaInt_comm]

namespace Finite

@[expose] def boundaryStripValue (c r₁ r₂ : ℤ) : ℤ :=
  if r₁ ≤ r₂ then 1 else max (3 + c + r₂) (r₁ + 1)

@[expose] def boundaryValueInt (k c a b : ℤ) : ℤ :=
  if a / k = 2 ∧ b / k = 3 then boundaryStripValue c (a % k) (b % k)
  else if a / k = 3 ∧ b / k = 2 then boundaryStripValue c (b % k) (a % k)
  else infiniteGrundyFormulaInt k a b

theorem boundaryValueInt_comm (k c a b : ℤ) :
    boundaryValueInt k c a b = boundaryValueInt k c b a := by
  unfold boundaryValueInt
  by_cases h23 : a / k = 2 ∧ b / k = 3
  · simp [h23]
  · by_cases h32 : a / k = 3 ∧ b / k = 2
    · simp [h32]
    · have h23swap : ¬ (b / k = 2 ∧ a / k = 3) := by omega
      have h32swap : ¬ (b / k = 3 ∧ a / k = 2) := by omega
      simp [h23, h32, h23swap, h32swap, infiniteGrundyFormulaInt_comm]

@[expose] def boundaryValue (k c a b : ℕ) : ℕ := (boundaryValueInt k c a b).toNat

theorem boundaryValue_comm (k c a b : ℕ) :
    boundaryValue k c a b = boundaryValue k c b a := by
  unfold boundaryValue
  rw [boundaryValueInt_comm]

end Finite

-- Public closed formula for every finite board.
@[expose] def finiteGrundyFormula (k N a b : ℕ) : ℕ :=
  if 2 ≤ k ∧ N = 3 * k + 1 then Finite.boundaryValue k 0 a b
  else if 4 ≤ k ∧ N = 3 * k + 2 then Finite.boundaryValue k 1 a b
  else infiniteGrundyFormula k a b

/-- The finite formula is invariant under swapping the two coordinates. -/
theorem finiteGrundyFormula_comm (k N a b : ℕ) :
    finiteGrundyFormula k N a b = finiteGrundyFormula k N b a := by
  unfold finiteGrundyFormula
  split
  · exact Finite.boundaryValue_comm k 0 a b
  · split
    · exact Finite.boundaryValue_comm k 1 a b
    · exact infiniteGrundyFormula_comm k a b

end CastleNim

namespace CastleNim.Formula

theorem quotientParity_bounded (q₁ q₂ : ℤ) :
    0 ≤ quotientParity q₁ q₂ ∧ quotientParity q₁ q₂ ≤ 3 := by
  unfold quotientParity
  omega

theorem quotientOneValue_ge_two
    (k q₂ r₁ r₂ : ℤ) (hk : 0 < k)
    (hr₁0 : 0 ≤ r₁) (hr₂0 : 0 ≤ r₂) :
    2 ≤ quotientOneValue k q₂ r₁ r₂ := by
  unfold quotientOneValue
  omega

theorem stripOffset_nonneg (k q r₁ r₂ : ℤ) (hk : 0 < k) :
    0 ≤ stripOffset k q r₁ r₂ := by
  unfold stripOffset Strip.layerOffset Strip.Stationary.onRepresentatives
  dsimp only
  have hx := remainder_bounds (k + 2) (q - r₂ - 3) (by omega)
  have hy := remainder_bounds (k + 2) (q - r₁ - 4) (by omega)
  generalize ha : min ((q - r₂ - 3) % (k + 2)) ((q - r₁ - 4) % (k + 2)) = a
  generalize hb : max ((q - r₂ - 3) % (k + 2)) ((q - r₁ - 4) % (k + 2)) = b
  have ha0 : 0 ≤ a := by omega
  have hab : a ≤ b := by omega
  have hn : 1 ≤ k + 2 - b := by omega
  split
  · unfold Strip.smallLayerOffset
    omega
  · unfold Strip.Cyclic.orderedOffset Strip.Cyclic.layerBandOffset
      Strip.Stationary.bandOffset stripBaseOffset transientRidgeOffset
    omega

theorem infiniteGrundyFormulaInt_nonneg (k a b : ℤ) (hk : 0 < k) :
    0 ≤ infiniteGrundyFormulaInt k a b := by
  unfold infiniteGrundyFormulaInt orderedBlockValue
  dsimp only
  have hr₁ := remainder_bounds k (min a b) hk
  have hr₂ := remainder_bounds k (max a b) hk
  by_cases hq₁one : min a b / k = 1
  · rw [ite_eq_left hq₁one]
    exact Int.le_trans (by omega) (quotientOneValue_ge_two k _ _ _ hk hr₁.1 hr₂.1)
  · rw [ite_eq_right hq₁one]
    by_cases hadj :
        max a b / k = min a b / k + 1 ∧
        min a b % k > max a b % k
    · rw [ite_eq_left hadj]
      unfold adjacentStripValue
      split
      · omega
      · have h :=
          stripOffset_nonneg k (min a b / k) (min a b % k) (max a b % k) hk
        omega
    · rw [ite_eq_right hadj]
      exact (quotientParity_bounded _ _).1

end CastleNim.Formula

namespace CastleNim.Finite

theorem boundaryStripValue_nonneg (c r₁ r₂ : ℤ) (hc : 0 ≤ c) (hr₂ : 0 ≤ r₂) :
    0 ≤ boundaryStripValue c r₁ r₂ := by
  unfold boundaryStripValue
  split
  · omega
  · exact Int.le_trans (show 0 ≤ 3 + c + r₂ by omega) (Int.le_max_left _ _)

theorem boundaryValueInt_nonneg (k c a b : ℤ) (hk : 0 < k) (hc : 0 ≤ c) :
    0 ≤ boundaryValueInt k c a b := by
  unfold boundaryValueInt
  have hr₁ := remainder_bounds k a hk
  have hr₂ := remainder_bounds k b hk
  split
  · exact boundaryStripValue_nonneg c (a % k) (b % k) hc hr₂.1
  · split
    · exact boundaryStripValue_nonneg c (b % k) (a % k) hc hr₁.1
    · exact Formula.infiniteGrundyFormulaInt_nonneg k a b hk

end CastleNim.Finite
