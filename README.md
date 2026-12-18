# Castle Nim

Lean formalization of the Grundy number formula for [BOJ 25626](https://www.acmicpc.net/problem/25626).
`grundy_infiniteCastleGame` establishes the formula on the infinite board.
On an `N × N` board the same formula holds at every position except for the two families:

- `N = 3*k + 1`, `k ≥ 2`;
- `N = 3*k + 2`, `k ≥ 4`.

For these board sizes, put `c = N - 3*k - 1`.
At an ordered position `(2*k+r₁, 3*k+r₂)` with `0 ≤ r₂ < r₁ < k`, the finite Grundy number is `max (3+c+r₂) (r₁+1)`.
All other positions use the infinite-board formula.
The two values differ precisely at these strip positions with `r₁ ≤ r₂+3`, up to swapping coordinates.

The specification is in [`Challenge.lean`](Challenge.lean).

## Proof

Order the coordinates `a ≤ b` and write `a = q₁*k + r₁`, `b = q₂*k + r₂`, with `0 ≤ r₁,r₂ < k`.
Outside the adjacent strip (`2 ≤ q₁`, `q₂ = q₁ + 1`, `r₂ < r₁`), the quotient-zero, quotient-one and parity cases give the mex certificates.

In the strip, the infinite-board formula is `4 + stripOffset k q₁ r₁ r₂`.
The two representatives of `q₁-r₂-3` and `q₁-r₁-4` modulo `k+2` determine the band coordinates.
For `k ≥ 5`, a common cyclic mex argument handles the early and periodic layers from quotient three onward.
The quotient-two boundary and `k ≤ 4` cases are handled separately.
Successor labels are represented by finite interval images and unions, with
conditional singleton labels for the exceptional rows. Small-width checks use
kernel-checked `decide` on finite integer intervals.

Mex witnesses have height at most `H = max a b` below `3*k`, and at most `max H (3*k+2)` otherwise.
This bound gives finite-board transfer outside the exceptional sizes.
For the two boundary sizes, the truncated strip has its own mex certificate; the remaining positions retain their infinite-board values.

## Source organization

`Rules` defines the elementary move relations, while `GameGraph` constructs the concrete game graphs.
`Mex/Basic` defines generic mex certificates, and `Grundy` transfers them to
nimbers independently of the concrete graphs.
`Formula` and `Mex` provide the Castle Nim formulas and bounded mex transfer lemmas.
`DivMod` provides the integer division and remainder facts.
`Block/` handles quotient coordinates and non-strip cases, `Strip/` the initial and cyclic-coordinate strip proofs, and `Boundary/` the truncated-board analysis.
`Infinite`, `Finite`, and `Comparison` assemble the final theorems.

## Build

Use the pinned `lean-toolchain`.

```sh
lake exe cache get
lake build CastleNim Challenge
lake test
lake lint
```

On Linux with Bubblewrap installed:

```sh
lake comparator --paranoid
```
