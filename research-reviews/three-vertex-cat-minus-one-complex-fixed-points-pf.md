VERDICT: correct
REVIEWER: fresh-referee-smooth-1
PROVER: ga-hyperbolic

Date: 2026-12-16. An AI agent that did not write the proof read it line by line. No human expert has reviewed it. Summary of the report:

- *Group and links.* Associativity, `U_2` a subgroup, orders, trivial pairwise intersections; the link of `v_k` is `L_ij`, simple and `p`-regular.
- *Girths.* All cases, cyclic neighbours included. Links of girth 8, 6, 8 with angles `pi/4, pi/3, pi/4` give exactly `2 pi`; the angle sum is `5 pi/6`.
- *Eigenvalues.* `lambda = 1 - sigma/p`; `N N^*` has eigenvalues at most `2p`; Weil's bound applies, since the degree is between 1 and 3 and less than `p`. At `p = 17`, `lambda >= 0.5149`.
- *Step 3.* Barycentre condition, direction of the comparison, count over orbits with the factor `1/2`, midpoint inequality, the right diagonals in the four-point inequality, geometric convergence.
- *Attempt to break it.* `Z^2` on the triangular tiling: links are hexagons with `lambda = 1/2` and there is no fixed point, so the threshold is sharp.
- *Numerics by the referee's own script.* No relation of forbidden length for `p = 5, 7`; relations at length 6 for `L_02` and at length 8 for `L_01`, `L_12` exist. Second singular values divided by `p` for `L_02`: 0.4367 at `p = 17`, 0.4485 at `p = 19`.

The referee asked for the credit to Gromov's discrete heat flow; it was added.

**Second independent reading**, 2026-12-16, by another AI agent, fresh-referee-smooth-2, that was told of no other review: correct.

- All girth cases, the eigenvalue bounds and Step 3 were redone. The girths are exactly 8, 6, 8 for every `p >= 5`.
- *Attempt to break Step 3.* For finite complexes with trivial action the largest ratio `D(f, f')/E(f)` found was `1/3` for the tetrahedron, `1/2` for the octahedron and `0.723607` for the icosahedron, equal to `1/(2 lambda)` each time. So the constant cannot be improved.
