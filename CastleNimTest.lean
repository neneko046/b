module

public import CastleNim.Formula
import CastleNim.Strip.RayMex

/-!
# Castle Nim regression tests

The official BOJ 25626 sample uses one-based coordinates and a board of side
length `10^15`. The finite-board regressions below use zero-based coordinates.
-/

public section

namespace CastleNimTest

open CastleNim

-- Official sample input: https://www.acmicpc.net/problem/25626
def sample : List (ℕ × ℕ × ℕ) :=
  [(10, 37, 61), (5, 72, 66), (10, 39, 48), (9, 143, 135),
   (10, 19, 21), (10, 21, 16), (9, 73, 50), (5, 20, 13),
   (9, 50, 20), (10, 76, 62), (5, 36, 11), (7, 130, 123),
   (5, 26, 41), (8, 89, 88)]

def sampleGrundy : List ℕ :=
  sample.map fun (k, a, b) => finiteGrundyFormula k (10^15) (a - 1) (b - 1)

def prefixWinners (nimSum : ℕ) : List ℕ → List String
  | [] => []
  | g :: gs =>
    let next := Nat.xor nimSum g
    (if next = 0 then "Beatrice" else "Adriana") :: prefixWinners next gs

-- Individual nimbers, independently checked by the mex recurrence.
example : sampleGrundy = [3, 3, 6, 6, 13, 13, 3, 1, 1, 1, 1, 3, 3, 5] := by decide

-- Official sample output, in prefix-game order.
example : prefixWinners 0 sampleGrundy =
  ["Adriana", "Beatrice", "Adriana", "Beatrice", "Adriana", "Beatrice",
   "Adriana", "Adriana", "Adriana", "Adriana", "Adriana", "Beatrice",
   "Adriana", "Adriana"] := by decide

-- Both exceptional board families, with coordinate symmetry.
example : finiteGrundyFormula 2 7 5 6 = 3 := by decide
example : finiteGrundyFormula 2 7 6 5 = 3 := by decide
example : infiniteGrundyFormula 2 5 6 = 4 := by decide

example : finiteGrundyFormula 4 14 9 12 = 4 := by decide
example : finiteGrundyFormula 4 14 12 9 = 4 := by decide
example : infiniteGrundyFormula 4 9 12 = 5 := by decide

-- A strip position whose value is unchanged, and a small nonexceptional board.
example : finiteGrundyFormula 5 16 14 15 = 5 := by decide
example : infiniteGrundyFormula 5 14 15 = 5 := by decide
example : finiteGrundyFormula 3 11 7 9 = 4 := by decide
example : infiniteGrundyFormula 3 7 9 = 4 := by decide

-- Zero width: no legal moves, hence both formulas are zero.
example : infiniteGrundyFormula 0 5 6 = 0 := by decide
example : finiteGrundyFormula 0 7 5 6 = 0 := by decide

-- A separate importing module computes with the ray-image API, not its hidden body.
example (k d : ℤ) (first second : ℤ → ℤ) :
    Strip.rayOffsets k d first second =
      (Finset.Icc 2 d).image first ∪ (Finset.Icc d k).image second := by
  fail_if_success rfl
  exact Strip.rayOffsets_eq k d first second

example : Strip.HitsOffset 3 2 id id 3 := by
  rw [Strip.hitsOffset_iff_mem_rayOffsets, Strip.rayOffsets_eq]
  decide

end CastleNimTest
