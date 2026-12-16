VERDICT: correct
REVIEWER: op-squarepeg-rev4
PROVER: op-squarepeg

**What I checked.** Every line of the proof by hand, and the two conclusions on random polygons.

- *Opening facts.* Inner domain bounded, connected, boundary the whole curve, equal to the interior of its closure: Schoenflies. The curve may have positive area; only the areas of the open domains are used.
- *Lemma.* If `A_1`, `A_2` are disjoint, then `A_1` misses the boundary `K u A_2` of `D_2`, so it is inside `D_2` or outside it. In the second case `D_2` misses the boundary `K u A_1` of
  `D_1` (here `K n D_2` empty is used) and meets `D_1`, so `D_2` is in `D_1`. The same with the indices exchanged. The four combinations are all covered: either both `A_1` in `D_2` and `A_2` in `D_1`, or one domain contains the other.
  The first is excluded by the maximum of `L`: it is positive, so not on `K`; it is on `A_1` or `A_2`, so in an open set on which a non-constant linear function has no
  maximum. With `K` not empty `L` is not constant, since it takes values `<= 0` and `> 0`. In the second, equal finite areas give `D_1 \ closure(D_2)` open of measure zero, so empty; then `D_1 = D_2` by the
  interior property, and `A_1 = A_2` as boundary minus `K`. Correct, also for `K` empty.
- *Half turn.* `0` is in the closed disc by Brouwer. An involution of the circle with exactly one fixed point is impossible; the sign change argument for the line is correct. So `0` is in `D` and in `iD`.
  The lemma with `K` empty gives `p` in `J` and `iJ`, `p != 0` because `0` is not on `J`. `p, ip, -p, -ip` are on `J`. Correct.
- *Reflection, fixed points.* `D` meets the axis by connectedness; there are at least two fixed points on `J`. After removing one fixed point one has a non-trivial involution of a line, which is
  decreasing and has exactly one fixed point. So exactly two in all. The two open arcs are exchanged, since a preserved open arc would carry an involution of a line without fixed points. Each arc misses the axis, so one is in `u > 0`.
- *Half domain.* `A u I` is a Jordan curve. `{u <= 0} \ I` is connected (each axis point off `I` is a limit of `u < 0`), unbounded, and misses the curve, so `R` is in `u > 0`.
- *Shear.* Determinant `1`, fixes the axis, preserves `u > 0`; `f(R)` is the inner domain of `f(A) u I`. Same area.
- *Half disc.* The closures of `A` and `f(A)` meet the axis only in `P, Q`, so a small `H` about an inner point `m` of `I` misses both. `m` is a boundary point of `R`, and `R` is in `u > 0`, so `R` meets `H`;
  `H` is connected and misses the boundary, so `H` is in `R`. The same for `f(R)`. Correct.
- *Hypotheses of the lemma* for `K = I`, `L = u`: `I` is on the axis, both domains and both arcs are in `u > 0`. All satisfied.
- *Final square.* `q = f(p)`, `u(q) = u(p) = k > 0`, `q - p = (0, 2k)`. With the mirror images: corners `(+-k, v)`, `(+-k, v + 2k)`. Four different points of `J`, a square of side `2k`, symmetric
  about the axis, two sides perpendicular to it. This is the statement.

**Tests.** 157 random simple polygons with half turn symmetry, not star shaped in general: `J n iJ` was never empty. 150 random simple polygons with reflection symmetry: the right half always met its image under the shear off the axis.

**Weakest point.** None that affects the proof. The most condensed place is "one domain contains the other" in the lemma, which needs the short case distinction above. I did not check the
bibliographic data or that the cited paper states exactly these two items; the proof does not use the paper.
