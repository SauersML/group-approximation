---
rg: 2
id: balanced-trivial-presentations-split-proof
kind: route
title: The upper relators are a nonsingular system over the lower group, so the lower group is trivial
target: balanced-trivial-presentations-split
requires: [nonsingular-systems-over-groups-are-solvable]
---

Notation as in the target. Write `A = ⟨X | R⟩`.

**The lower group is trivial.** Take the matrix of exponent sums, with one row for each relator and one column for
each generator. The rows of `R` are zero in the columns of `Y`, so the determinant is `det(R in X) · det(S in Y)`.
The group is trivial, hence so is its abelianisation, and the determinant is `1` or `-1`. So both factors are `1`
or `-1`. In particular the rows of `S` in the columns of `Y` are linearly independent over `Q`. So `S` is a system of
equations over `A` in the unknowns `Y` to which `nonsingular-systems-over-groups-are-solvable` applies, and
`A -> (A * F(Y))/⟨⟨S⟩⟩` is injective. The group on the right is `⟨X, Y | R, S⟩ = 1`. So `A = 1`, which is part 1.

**The moves.** As `A = 1`, every `x` in `X` is, inside `F(X)`, a product of conjugates of elements of `R` and their
inverses. Let `s` be in `S`, and let `s'` be `s` with all letters of `X` deleted. Then `s'^{-1} s` lies in the kernel
of `F(X ∪ Y) -> F(Y)`, which is the normal closure of `X`. So `s = s' c_1 ... c_m`, where each `c_k` is a conjugate in
`F(X ∪ Y)` of an element of `R` or of its inverse. Now remove the factors from the right. For `k = m, ..., 1`:
- conjugate the element `r` of `R` letter by letter (AC3), and invert it if necessary (AC2), until it is `c_k^{-1}`;
- multiply `s` by it on the right (AC1; `r` and `s` are different relators);
- undo the changes to `r`.

At the end `s` has become `s'`, and `R` is unchanged. No new generator was used. This is part 2.

**The upper group is trivial.** The moves do not change the group. So `⟨X, Y | R, S'⟩` is trivial, and `⟨Y | S'⟩` is
its quotient by `X`. This is part 3.

**The two consequences.** If the moves trivialise `⟨X | R⟩` and `⟨Y | S'⟩`, the same moves, done one after the
other in `F(X ∪ Y)`, trivialise `⟨X, Y | R, S'⟩`. If `Y` has one element `y`, then `S'` is one word in `y` with exponent
sum `1` or `-1`, that is, `y` or `y^{-1}`.
