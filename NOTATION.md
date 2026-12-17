# Mathematical variable notation

Prefer short mathematical names whose letters, subscripts and primes express
the roles and relationships of the quantities. Prioritize readability over
mechanical consistency.

## Positions

Use `p` for a board position and `p'` for its successor, or `a b` and
`a' b'` for explicit coordinates. Use `k` for the move width and `N`
for the finite board size. Use `x` for a generic element in a mex predicate.
Use subscript zero for auxiliary or normalized coordinates or positions
(`a₀ b₀`, `p₀ p₀'`).

## Block coordinates

Write a coordinate as `q * k + r`, where `k` is the block width, `q`
the quotient and `r` the remainder. For multiple coordinates, use matching
Unicode subscripts: `q₁ r₁`, `q₂ r₂`, `q₃ r₃`.

```lean
def LexLE (q₁ r₁ q₂ r₂ : ℤ) : Prop :=
  toLex (q₁, r₁) ≤ toLex (q₂, r₂)
```

The arithmetic characterization `lexLE_iff` gives
`q₁ < q₂ ∨ (q₁ = q₂ ∧ r₁ ≤ r₂)` for use in symbolic proofs.
Use primes for corresponding quantities before and after a transformation.

```lean
def IsBlockShift (q r q' r' : ℤ) : Prop :=
  (q' = q - 1 ∧ r ≤ r') ∨ q' = q ∨ (q' = q + 1 ∧ r' < r)
```

For a two-coordinate move, the pairs `q₁ r₁`, `q₂ r₂` correspond to
`q₁' r₁'`, `q₂' r₂'`. If sorting changes this correspondence, make
the exception explicit.

Use `δ` for a displacement or quotient decrement, `cap` for an absolute
height cap, `capq capr` for its block quotient and remainder, and `c` for
the boundary correction parameter.

See [Block/Coordinates.lean](CastleNim/Block/Coordinates.lean) and
[Block/Move.lean](CastleNim/Block/Move.lean).

## Cyclic coordinates

Use `a b` for ordered representatives of a cyclic pair and `a' b'` for the ordered successor.
Wrapping or reordering may change the correspondence between endpoints.
Use `x y` for arbitrary, not necessarily ordered, representatives.

For a band, use `a` for the left endpoint, `d = b - a` for the gap and
`n = k + 2 - b` for the right margin. Thus `k = a + d + n - 2`.
For a directed cyclic pair, use the anchor `t` and gap `d`, with endpoints
`t` and `t - d` modulo `k + 2`. In ray mex predicates, `d` is the
split index and `j` is the ray index.

Use `Int.ModEq` for congruent representatives, reserving explicit remainders
for the ordered-coordinate computations. Bounded successor labels use
`Finset.Icc`, `Finset.Ico`, images and unions.

Use `n` for a source label and `m` for a requested smaller label.
Use `v` for a source or common label when `n` denotes the right margin.
Use `prev`, `curr` and `src` for previous-layer, current-layer and source labels.

See [Strip/Cyclic/Basic.lean](CastleNim/Strip/Cyclic/Basic.lean) and
[Strip/RayMex.lean](CastleNim/Strip/RayMex.lean).

## Hypotheses and local names

Prefix proof-valued locals with `h`: for example, `hk`, `hr₁`, `hr₂`,
`hmove` and `horder`. Use `hr₁'` for the corresponding target remainder
bound, not a second bound on the same remainder. Use `hlo hhi` for paired
bounds and `hno hwit` for mex exclusion and witness proofs.

Avoid unnecessary indices. Use different letters for different quantities
when their roles need to be distinguished.

## Declaration naming

Use lower camel case for definitions (`blockValue`, `stripOffset`) and
upper camel case for predicates (`IsMove`, `IsMex`). Theorem names follow [Mathlib naming conventions](https://mathlib.org/contribute/naming.html):
prefer the conclusion, with hypotheses included only where needed for disambiguation.
Preserve definition names and separate mathematical relationships with underscores
(`blockCoord_le_iff_lexLE`, `ridge_bounds`, `parity_witness`).

## Source formatting

- Break after `:=` when a definition or local assignment has a long body.
- Indent continued function arguments consistently.
- Prefer simplifying proof structure to mechanically reformatting tactics.
- Destructure hypotheses at introduction when their components are used
  separately; use `rfl` patterns when they replace subsequent substitutions.
- Use existing hypotheses and direct lemma applications rather than redundant
  automation. Extract shared lemmas for repeated mathematical arguments.
- Organize proofs by logical steps, not individual tactics. Keep short, closely
  related tactic sequences inline when their intermediate states are unimportant.
- Combine consecutive substitutions using `subst x y` when pattern matching
  does not already eliminate them.
- Put substantial `first` alternatives on separate lines.
- Use a space after negation, as in `¬ (a = b)`.
- Aim for lines of at most 100 characters without forcing awkward line breaks.
- Use one blank line between declarations.
- Introduce explicit `section` declarations only when justified by the length,
  structure or scoping requirements of the file.
