---
rg: 2
id: reversible-automata-over-integers-are-block-permutation-words
kind: claim
title: Every reversible cellular automaton over the integers is, after grouping cells into blocks, a composition of partial shifts and block permutations
artifacts:
  - research/artifacts/partitioned-and-regrouped-formalizability-2026-09-12.md
  - research/artifacts/gk-vf-nonlinear-verification-2026-09-12.md
---

**OPEN here, as an imported statement not read from source.** Let `A` be finite and `F` a bijective
automaton on `A^Z`. After grouping cells into blocks of a common length, `F` is a finite composition of
block permutations (one permutation of patterns, applied in every interval of a partition of `Z` into
intervals of a common length) and of *partial shifts*: the alphabet of blocks is written as a finite product, and each coordinate is shifted by its own
integer.

**Corrected on 16 December 2026; the page was false before.** It had one translation of the whole
configuration and two block permutations in place of the word above. That form fails for four symbols. Let `A = {0,1}^2` and let `F` shift the
first bit by one cell to the right and keep the second. Suppose `F = T P Q` with a translation `T` and block
permutations `P`, `Q`; the place of `T` does not matter, since a translation conjugates a block
permutation to a block permutation. Then `H = P Q = T^(-1) F` shifts the two bits by `s + 1` and `s` cells to the right, for
some integer `s`. Fix `x` to the left of a cut `a` between two blocks of `Q`, let the rest of `x` vary, and let `d` be a
cut between two blocks of `P` far to the right. Then `H(x)` takes exactly `4^(d-a)` values to the left of `d`,
because `Q` permutes the patterns on `[a, ∞)` and `P` those on `(-∞, d)` and on `[d, ∞)`. Counted from the
shifts the number is `2^(2(d-a) - 2s - 1)`, an odd power of 2. The two disagree.

## Attempts

- **Source.** Kari, "Representation of reversible cellular automata with block permutations",
  Math. Systems Theory 29 (1996). The statement is recalled, not read verbatim here, and no established
  node depends on it. The form with partial shifts is the one that Q. Gu gives for Kari's theorem
  (<https://hexagonmath.org/abs/2612.02449v1>), see `three-dimensional-ca-not-locally-reversible`.
- **Partition lemma, partly derived** (artifact, Section 5), for neighbourhoods `{0,1}` and inverse
  `{−1,0}`:
  - the local rule factors as `f(a, b) = h(rho(a), lambda(b))`;
  - `a -> (lambda(a), rho(a))` is injective.
  Not re-derived: the counting step `|A| = |L| |R|` that makes both maps bijective.
- **Radius reduction regroups.** Reducing a general radius to those neighbourhoods groups cells into
  blocks, i.e., passes to `mZ`. With identity tracks and `Z`-equivariant representatives no radius
  reduction is known.
