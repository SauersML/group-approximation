VERDICT: correct
REVIEWER: op-twodim-ref-7
PROVER: op-twodim

**Quoted facts, checked in arXiv:1512.06609.** Corollaries 9.3, 10.2 and 11.4, Proposition 10.1 and Theorem 14.1 are
there with the stated hypotheses. Corollary 11.4 covers translations, so three consecutive integers do move to
`{-1,0,1}`.

**By hand.**
- Step 1: a `k`-cube meets a non-integer level for `k` lowest heights, giving `V`, `2E`, `3F` cells. The action is free on
  cells, so the chain modules are free.
- Step 2: `W_1` is a functor to a group, so conjugation by a path becomes conjugation in `Phi`. `W_-1` is `W_1` followed
  by the inverting automorphism. There are `E - V + 1 = F` edges outside the tree.
- Step 3: the six directed triangles give two relators. Each `c_e` is a product of conjugates of triangles and loops
  of `Gamma`, so both inclusions of normal closures hold.
- Step 4: Schanuel is applied correctly, the ranks `3F + E + V` and `2F + 2E + 1` agree, and stable finiteness gives
  `pi_2(K) = 0`.
- Cross-check: Theorem 16.2 and Remark 16.3 give `b_1 = V - 1` and `b_2 = F`, matching `K`.

**By script** (a triangle, the cone over a 5-cycle, two triangles with a tail): cell counts, both Euler
characteristics, the ranks and the rewriting of triangles in the `c_e` agree. For the triangle the group is `Z^2`
with 3 generators and 2 relators.

**Does it prove too much?** No. For `{0,2}` the relators `W_1` and `W_-1` of the triangles are still needed, so nothing is
saved. For `{-1,0,1,2}` the `w` relators of height 2 remain. For a flag `RP^2`, `V - E + F = 1`, but the universal cover is not
acyclic and the group has torsion; only Step 1 fails there, as it should.

**Not checked.** Leary's own proofs. The thesis of T. M. Brown, which could not be opened.

**Weakest point.** The acyclic level set for every `S`, taken from Leary's Morse theory. Everything else is
elementary.
