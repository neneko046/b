module

import CastleNim.Formula
meta import CastleNim.Formula

/-!
# Castle Nim regression tests

The official BOJ 25626 sample uses one-based coordinates and a board of side
length `10^15`. The finite-board regressions below use zero-based coordinates.
-/

namespace CastleNimTest

open CastleNim

-- Official sample input: https://www.acmicpc.net/problem/25626
private meta def sample : List (ℕ × ℕ × ℕ) :=
  [(10, 37, 61), (5, 72, 66), (10, 39, 48), (9, 143, 135),
   (10, 19, 21), (10, 21, 16), (9, 73, 50), (5, 20, 13),
   (9, 50, 20), (10, 76, 62), (5, 36, 11), (7, 130, 123),
   (5, 26, 41), (8, 89, 88)]

private meta def sampleGrundy : List ℕ :=
  sample.map fun (k, a, b) => finiteGrundyFormula k (10^15) (a - 1) (b - 1)

private meta def prefixWinners (nimSum : ℕ) : List ℕ → List String
  | [] => []
  | g :: gs =>
    let next := Nat.xor nimSum g
    (if next = 0 then "Beatrice" else "Adriana") :: prefixWinners next gs

-- Individual nimbers, independently checked by the mex recurrence.
#guard sampleGrundy == [3, 3, 6, 6, 13, 13, 3, 1, 1, 1, 1, 3, 3, 5]

-- Official sample output, in prefix-game order.
#guard prefixWinners 0 sampleGrundy ==
  ["Adriana", "Beatrice", "Adriana", "Beatrice", "Adriana", "Beatrice",
   "Adriana", "Adriana", "Adriana", "Adriana", "Adriana", "Beatrice",
   "Adriana", "Adriana"]

-- Both exceptional board families, with coordinate symmetry.
#guard finiteGrundyFormula 2 7 5 6 == 3
#guard finiteGrundyFormula 2 7 6 5 == 3
#guard infiniteGrundyFormula 2 5 6 == 4

#guard finiteGrundyFormula 4 14 9 12 == 4
#guard finiteGrundyFormula 4 14 12 9 == 4
#guard infiniteGrundyFormula 4 9 12 == 5

-- A strip position whose value is unchanged, and a small nonexceptional board.
#guard finiteGrundyFormula 5 16 14 15 == 5
#guard infiniteGrundyFormula 5 14 15 == 5
#guard finiteGrundyFormula 3 11 7 9 == 4
#guard infiniteGrundyFormula 3 7 9 == 4

-- Zero width: no legal moves, hence both formulas are zero.
#guard infiniteGrundyFormula 0 5 6 == 0
#guard finiteGrundyFormula 0 7 5 6 == 0

end CastleNimTest
