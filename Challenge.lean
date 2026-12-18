module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import CombinatorialGames.Game.Graph
public import CombinatorialGames.Game.Impartial.Grundy

/-!
# Castle Nim

Grundy numbers for BOJ 25626 on infinite and finite boards, with zero-based coordinates.
-/

@[expose] public section

namespace CastleNim

/-- Move exactly `k` in Chebyshev distance, strictly decreasing the coordinate sum. -/
def IsMove (k : ℕ) (p p' : ℕ × ℕ) : Prop :=
  max (Int.natAbs ((p.1 : ℤ) - p'.1)) (Int.natAbs ((p.2 : ℤ) - p'.2)) = k ∧
    p'.1 + p'.2 < p.1 + p.2

/-- The natural-number move relation is well founded by coordinate sum. -/
theorem IsMove.sum_lt (k : ℕ) (p p' : ℕ × ℕ) (h : IsMove k p p') :
    p'.1 + p'.2 < p.1 + p.2 := h.2

/-- Both players have exactly the legal Castle Nim moves. -/
def infiniteCastleGraph (k : ℕ) : GameGraph (ℕ × ℕ) where
  moves _ p := {p' | IsMove k p p'}

/-- Every infinite-board move decreases the coordinate sum. -/
theorem infiniteCastleGraph_wf (k : ℕ) :
    WellFounded (fun a b : ℕ × ℕ => ∃ p, a ∈ (infiniteCastleGraph k).moves p b) :=
  Subrelation.wf
    (fun h => Exists.elim h (fun _ hp => IsMove.sum_lt k _ _ hp))
    (measure fun p : ℕ × ℕ => p.1 + p.2).wf

instance (k : ℕ) : (infiniteCastleGraph k).WellFounded where
  wf := infiniteCastleGraph_wf k

/-- The impartial game at a zero-based position on the infinite board. -/
noncomputable def infiniteCastleGame (k : ℕ) (p : ℕ × ℕ) : IGame.{0} :=
  (infiniteCastleGraph k).toIGame p

instance (k : ℕ) (p : ℕ × ℕ) : IGame.Impartial (infiniteCastleGame k p) :=
  (infiniteCastleGraph k).impartial_toIGame rfl p

/-- The move graph on an `N × N` board. The position type enforces both bounds. -/
def finiteCastleGraph (k N : ℕ) : GameGraph (Fin N × Fin N) where
  moves _ p := {p' | IsMove k (p.1.val, p.2.val) (p'.1.val, p'.2.val)}

/-- Every finite-board move decreases the coordinate sum. -/
theorem finiteCastleGraph_wf (k N : ℕ) :
    WellFounded (fun a b : Fin N × Fin N => ∃ p, a ∈ (finiteCastleGraph k N).moves p b) :=
  Subrelation.wf
    (fun h => Exists.elim h (fun _ hp => IsMove.sum_lt k _ _ hp))
    (measure fun p : Fin N × Fin N => p.1.val + p.2.val).wf

instance (k N : ℕ) : (finiteCastleGraph k N).WellFounded where
  wf := finiteCastleGraph_wf k N

/-- The impartial game at a zero-based position on a finite board. -/
noncomputable def finiteCastleGame (k : ℕ) {N : ℕ} (p : Fin N × Fin N) : IGame.{0} :=
  (finiteCastleGraph k N).toIGame p

instance (k : ℕ) {N : ℕ} (p : Fin N × Fin N) : IGame.Impartial (finiteCastleGame k p) :=
  (finiteCastleGraph k N).impartial_toIGame rfl p

def stripBaseOffset (d n : ℤ) : ℤ :=
  if n ≤ 5 then n - 5 + max d 5 else n - 5

def transientRidgeOffset (k q a : ℤ) : ℤ :=
  if q ≤ 5 then max (q + 2) (k - 4 + q % 2)
  else k - 4 + (if a = 5 then 2 else 0)

namespace Strip.Stationary

-- a: left endpoint, d: gap, n: right margin.
def bandOffset (a d n : ℤ) : ℤ :=
  if a = 0 then 0
  else if 5 < n then n - 5
  else if a = 1 ∨ d ≤ 5 then n
  else if d = 6 ∧ n ≤ 4 then
    a + n + n % 2 + (if a ≤ 4 ∧ n ≤ 2 then 2 else 0)
  else if a = 2 ∧ n ≤ 4 then max (n + d - 5) 6
  else n + d - 5

def onRepresentatives (k : ℤ) (f : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ :=
  f (min (x % (k + 2)) (y % (k + 2))) (max (x % (k + 2)) (y % (k + 2)))

end Strip.Stationary

namespace Strip.Cyclic

-- a: left endpoint, d: gap, n: right margin; k = a+d+n-2.
def layerBandOffset (k q a d n : ℤ) : ℤ :=
  if q ≤ 3 ∧ q - 1 ≤ a then stripBaseOffset d n
  else if 4 ≤ q ∧ q - 1 ≤ a ∧ d = 6 ∧ q + n ≤ 7 then transientRidgeOffset k q a
  else Stationary.bandOffset a d n

-- Ordered representative view of the single band value definition.
def orderedOffset (k q a b : ℤ) : ℤ := layerBandOffset k q a (b - a) (k + 2 - b)

end Strip.Cyclic

namespace Strip

/-- Small widths have a separate finite chart, including one opening exception. -/
def smallLayerOffset (k q a b : ℤ) : ℤ :=
  if k ≤ 3 then
    if a = 0 then 1 else if k = 3 ∧ a = 1 ∧ b - a = 2 then 2 else 0
  else if k = 4 ∧ q = 2 ∧ a = 1 ∧ b = 4 then 3
  else if a = 0 then 0
  else if b - a = 2 ∧ a ≤ 2 then a + 1
  else k + 2 - b

/-- The layer label on the circle of length `k+2`. -/
def layerOffset (k q : ℤ) : ℤ → ℤ → ℤ :=
  Stationary.onRepresentatives k fun a b =>
    if k ≤ 4 then smallLayerOffset k q a b else Cyclic.orderedOffset k q a b

end Strip

/-- Strip offset: sort the two circular endpoints and read the layer chart. -/
def stripOffset (k q r₁ r₂ : ℤ) : ℤ :=
  Strip.layerOffset k q (q - r₂ - 3) (q - r₁ - 4)

def quotientOneValue (k q₂ r₁ r₂ : ℤ) : ℤ :=
  if q₂ = 1 then max r₁ r₂ + 2
  else if q₂ = 2 then
    if r₁ = 0 ∧ r₂ = 0 then k + 2
    else if r₂ ≤ 1 ∧ r₁ > r₂ then k + 3 - r₂
    else if r₁ > r₂ then r₂ + 1 else 2
  else if q₂ = 3 ∧ r₂ = 2 ∧ k ≥ 4 then 4
  else 2 + (q₂ + (if r₂ = 0 then 1 else 0)) % 2

def quotientParity (q₁ q₂ : ℤ) : ℤ :=
  2 * (q₁ % 2) + ((q₁ + q₂) % 2)

def adjacentStripValue (k q r₁ r₂ : ℤ) : ℤ :=
  if q = 0 then r₂ + 2 else 4 + stripOffset k q r₁ r₂

def orderedBlockValue (k q₁ q₂ r₁ r₂ : ℤ) : ℤ :=
  if q₁ = 1 then quotientOneValue k q₂ r₁ r₂
  else if q₂ = q₁ + 1 ∧ r₁ > r₂ then adjacentStripValue k q₁ r₁ r₂
  else quotientParity q₁ q₂

def infiniteGrundyFormulaInt (k a b : ℤ) : ℤ :=
  let a₀ := min a b
  let b₀ := max a b
  orderedBlockValue k (a₀ / k) (b₀ / k) (a₀ % k) (b₀ % k)

def infiniteGrundyFormula (k a b : ℕ) : ℕ :=
  (infiniteGrundyFormulaInt k a b).toNat

namespace Finite

def boundaryStripValue (c r₁ r₂ : ℤ) : ℤ := if r₁ ≤ r₂ then 1 else max (3 + c + r₂) (r₁ + 1)

def boundaryValueInt (k c a b : ℤ) : ℤ :=
  if a / k = 2 ∧ b / k = 3 then boundaryStripValue c (a % k) (b % k)
  else if a / k = 3 ∧ b / k = 2 then boundaryStripValue c (b % k) (a % k)
  else infiniteGrundyFormulaInt k a b

def boundaryValue (k c a b : ℕ) : ℕ := (boundaryValueInt k c a b).toNat

end Finite

def finiteGrundyFormula (k N a b : ℕ) : ℕ :=
  if 2 ≤ k ∧ N = 3 * k + 1 then Finite.boundaryValue k 0 a b
  else if 4 ≤ k ∧ N = 3 * k + 2 then Finite.boundaryValue k 1 a b
  else infiniteGrundyFormula k a b

/-- The infinite-board Grundy nimber is given by the explicit infinite-board formula. -/
theorem grundy_infiniteCastleGame (k : ℕ) (p : ℕ × ℕ) :
    IGame.Impartial.grundy (infiniteCastleGame k p) =
      Nimber.of (infiniteGrundyFormula k p.1 p.2) := by
  sorry

/-- The formula is correct at every position outside the two exceptional families. -/
theorem grundy_finiteCastleGame_eq_infiniteGrundyFormula (k N : ℕ)
    (hN : ¬ ((2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)))
    (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) =
      Nimber.of (infiniteGrundyFormula k p.1.val p.2.val) := by
  sorry

/-- Each exceptional board has a position where the formula gives the wrong Grundy nimber. -/
theorem exists_grundy_finiteCastleGame_ne_infiniteGrundyFormula (k N : ℕ)
    (hN : (2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)) :
    ∃ p : Fin N × Fin N, IGame.Impartial.grundy (finiteCastleGame k p) ≠
      Nimber.of (infiniteGrundyFormula k p.1.val p.2.val) := by
  sorry

/-- Closed Grundy formula for every finite board, including exceptional sizes. -/
theorem grundy_finiteCastleGame (k N : ℕ)
    (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) =
      Nimber.of (finiteGrundyFormula k N p.1.val p.2.val) := by
  sorry

/-- The positions where truncating the board changes the infinite-board formula.
    The coordinates are sorted so both orientations are included.
    Board membership is a separate hypothesis of the comparison theorem. -/
def IsBoundaryDiscrepancy (k N a b : ℕ) : Prop :=
  ((2 ≤ k ∧ N = 3 * k + 1) ∨ (4 ≤ k ∧ N = 3 * k + 2)) ∧
  min a b / k = 2 ∧ max a b / k = 3 ∧
  max a b % k < min a b % k ∧ min a b % k ≤ max a b % k + 3

/-- Exact positions where the finite and infinite games have different Grundy nimbers. -/
theorem grundy_finiteCastleGame_ne_grundy_infiniteCastleGame_iff
    (k N : ℕ) (p : Fin N × Fin N) :
    IGame.Impartial.grundy (finiteCastleGame k p) ≠
      IGame.Impartial.grundy (infiniteCastleGame k (p.1.val, p.2.val)) ↔
        IsBoundaryDiscrepancy k N p.1.val p.2.val := by
  sorry

end CastleNim
