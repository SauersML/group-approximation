VERDICT: correct
REVIEWER: op-squarepeg-rev3
PROVER: op-squarepeg

Files read (sha1): proof a89a8b3d6f47, statement 3fe08ed68e56, script d5f265ce44e1 (`scripts/spiral_germ_exact.py`). The lemma
`op-squarepeg-mod2-count-lemma` is taken as proved; from its proof only Steps 0, 1 and 3 were read as far as they are quoted.
Own code: `rev3_check.py` in this folder.

## (a) Reduction to finite lists: holds

- `E_0` is on `x = 1`, so `|z|` is increasing on it; scaling gives the rest. `G`, `G'`, `J_k` are simple. `mu G = G`.
- Largest index `K`: four corners, at most one is `0`, so it exists. A corner at a vertex has two possible edges; any choice of
  one edge per corner works, because the only facts used are "index 0 implies `|z| >= 1`" and "index `<= -M-1` implies
  `|z| <= d`", true for closed edges. The case split (some chosen index `<= -M-1` or corner `0` / none) is complete.
- Two corners in `D`: if adjacent, the side is `<= 2d`; if opposite, the side is `<= sqrt(2) d`. In both cases every corner has
  `|z| <= d + 2 sqrt(2) d < 0.044 < 1`, against the corner of index 0. So one corner at most is in `D`.
- (A2): the three other corners have index `>= -M`, so in the order of `G` they are before `w` (on `alpha`) or after it (on
  `nu alpha`). The cyclic order `w`, corners on `nu alpha`, corners on `alpha` is the one in the script (`trip[j:]+trip[:j]`).
- Part 2, corner on the chord and `K >= M+1`: after scaling the chord is in `D`, the other indices are `K-M..K` or in `D`. So exactly
  one corner, the one on the chord, is in `D`, and the scaled edges are edges of `G`. (A2) was excluded for all `w` in a box
  that contains `D`, so it does not matter that `w` is on a chord and not on `G`. Two corners on the chord can occur only in the finite list.
- Three corners on one edge: impossible for a square; for weakly increasing 4-tuples this is `t0 = t2` or `t1 = t3`, as in the script.
  The chord is treated in the same way.
- Two corners on one edge: strict increase of the parameters is needed and tested. This also removes the only size 0
  solutions, `(a,a,b,b)` at a common vertex.
- Degenerate systems: in (A2) a zero determinant is counted as undecided (none occurs). In (A1) and (B) a singular consistent system
  would be reported with parameters `None` (none occurs); a singular system with a non-zero Cramer numerator has no solution.

## (b) The script, and an independent check

Read line by line. Checked by hand: `1/mu = (144-60i)/169`; divisibility of the scale factors; the edge lists (2(M+1) = 114 edges, in
curve order, plus the chord between `E_0` and `nu E_0` in B); the formulas for `2 z1`, `2 z3`; both 2x2 systems, Cramer signs, normalisation
of the four parameters; the quick range tests; the affine functions of `w` for `p, z1, z2, z3` and their ranges on the box; the box half-width,
which is rounded up. The number of cases of (A2) is `2 (2*6555 - 114 - 2) = 25988`, as printed. No error found. The run reproduces the
output quoted in the proof. With M = 20, 40, 70 its lists A1 and B are the same; its (A2) test leaves 137, 9, 0 cases undecided, which for the
small M is only the coarseness of the test (see below).

Own check, with other formulas. Free parameters are the positions `(s,t)` of two *neighbouring* corners (A1, B), or of the two corners next to
`w` (A2). Every condition "corner on edge", "`w` in the box" is relaxed by EPS, and the convex polygon of admissible `(s,t)` is computed by clipping.
Nothing is divided by a determinant. Each tuple with a non-empty relaxed polygon is then decided in exact rational arithmetic from a 4x4 system.
Floating point errors are of order 1e-12, EPS is 1e-6; A1 and B also with 1e-4 and 1e-9, A2 also with 1e-3.

- A1, M = 56: 999826 tuples with orientation covered (the full number); the only candidates are the four size 0 solutions at the vertices `1` and `nu`.
  No square.
- A2, M = 56: 25988 cases, none feasible even after relaxation. The same holds for M = 40, 20 and 17, where the box has half-width 0.256; so the
  exclusion has a very large margin. (M = 17 already satisfies `d + 2 sqrt(2) d < 1`, so it would do for the proof.) Positive control: for M = 7,
  where `D` contains the scaled chord corners of the first two squares of part 2, the test does find those two cases.
- B, M = 56: 519802 tuples with orientation covered; exactly three squares, the ones in the proof:
  `a8,a4,c,b4` parameters .993800 .006353 .095872 .713396; `a7,a6,c,b1` parameters .650046 .742479 .935023 .687991;
  `a4,a2,c,c` parameters .522768 .251521 .398592 .871871. In exact rational arithmetic: four equal sides, four right angles, corners in the
  order of the curve, all parameters strictly inside (0,1).
- The 4x4 Jacobian of the lemma's `F` along the edges, computed exactly from the definition of `F`, is non-zero at all three.
- Test of item 3 as a whole: for one explicit closing polygon, all cyclic squares of `J_k` were listed for k = 8, 9, 12, 15, 20, 25: 11, 13, 13, 19, 21, 25
  squares, all transverse, always an odd number as the lemma demands. For k >= 9 the three scaled squares are there, the number of the others is even.

## (c) Transversality and item 3: hold

- `F` is a submersion at a square: `(z0+z1+z2+z3, z0-z1+z2-z3, d0, d1)` are linear coordinates of `C^4`, and the differentials of `|d0|^2-|d1|^2` and
  `d0.d1` with respect to `d0` are `2 d0` and `d1`, non-zero and perpendicular. The zero set near the square is the linear space for the given `o`,
  so it is the kernel of `dF`. Its intersection with the edge directions is zero exactly if the homogeneous system in `(t0,..,t3)` has only the zero
  solution; since `D1, D3` are non-zero this is the 2x2 determinant of the script.
- `J`: finite length, polygon away from `0` (consecutive edges of a simple polygon are not folded back), not monotone at `0` since `z.v = 0`
  infinitely often. No small cyclic squares: compactness, Step 3 of the lemma, part 1. So every `e <= e0` is admissible for `J`.
- `J_k`: a cyclic square of size `<= e` without a corner on `C_k` is one of `J`, excluded. With a corner on `C_k` it stays in `|z| < 1`, where `J_k` and
  `mu^(-k) G'` coincide with the same order, so part 2 applies; conversely the three images are there for large `k`. So `1 = I_e(J_k) + 3` mod 2, `I_e(J) = 0`.
- General `c_n`: items 2 and 3 of the lemma give `I_e(c_n) = 0`, total 1, so the rest is odd. The order of the quantifiers (first `e`, then `n`) is right.

## Weakest point, and small remarks (none affects the verdict)

The weakest point is that items 1 and 2 rest on a computer search. It was redone here by a different method with a large margin, so I regard it as safe.

1. `total = I_e(J_k) + (number of squares of size <= e)` uses that the mod 2 count is additive over disjoint compact open sets of zeros, and that a transverse
   zero counts 1 even if other squares of `J_k` are not transverse. This is in Step 1 of the lemma's *proof*, not in its statement. A reference would help.
2. Transversality needs a parametrisation that is smooth near the corners. Say once that `J` and `J_k` are parametrised affinely on each edge. (Nothing depends on it:
   the count does not change under a change of parameter.)
3. The text says what happens to a zero determinant only for (A2). Add for (A1) and part 2: "no singular consistent system occurs".
4. "No rounding": the half-width of the box in (A2) is rounded, upwards, as the script says. Harmless.
5. Statement, item 3: "smooth curves" has to mean smooth curves with non-zero derivative; it is covered by the hypothesis "locally monotone".
6. The title says the squares are lost "at one point" for "every fine approximation". This file proves the place `0` only for the polygons `J_k`; for general
   `c_n` it proves only that an odd number has size `<= e`. The statement itself does not claim more. Either adjust the title ("every fine locally monotone
   approximation loses an odd number of squares") or refer to `op-squarepeg-local-index-of-wild-set` for the place.
7. The artifact path `research/artifacts/op-squarepeg/spiral_germ_exact.py` was not available to me; I reviewed the copy in `scripts/` with the sha1 above.
8. The remarks under "Meaning" (Asano and Ike; openness of the cyclic question) are not part of the proof and were not checked.
