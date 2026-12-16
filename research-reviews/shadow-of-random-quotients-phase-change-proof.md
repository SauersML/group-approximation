VERDICT: correct
REVIEWER: aec757b1a95630a9d
PROVER: ga-cite-groups

**Part 1, step 1.** `g -> (s, g s^-1)` is injective, so the count is right. `h(M) < h(G)` follows from Coulon, Dal'Bo, Sambusetti because `F_m` is not amenable. The union bound needs
only `d h(G) < 2c`.

**Step 2.** Right. Word length is additive on normal forms of `H * F_m`. A root-fixing automorphism of the `2m`-regular tree preserves the turning places, so it permutes the normal forms with given
`(q_i)`, and it is transitive on spheres. So the image is uniform given its length.

**Step 3.** I redid the three estimates. (a) Cancelling `s` letters at each end has probability `O((2m-1)^-s)`. (b) For a fixed cancellation length a cyclic subword is at most two disjoint blocks of
`w_i`, so it equals a given word with probability `O((2m-1)^-t)`; then sum over pairs and polynomially many places. (c) Overlapping equal copies force `t` letters; a word and its inverse
cannot overlap in a reduced word. The stated exponent `t/2` is generous. Since `|c_i| >= 16t`, wrapping causes no trouble. A proper power would repeat a subword of length `t`. So `C'(1/6)` holds, and
torsion-freeness, Greendlinger, Wise and Agol apply.

**Part 2.** Corollary 1 of the prerequisite applies: `G` is torsion-free, non-elementary and not in `P`.

**Part 3.** Balls do inject at every density below `1/2`. Ollivier's `mainprop2` gives `|∂D| >= α_1 l |D''| + α_2 |D'|` for strongly reduced `D` with `D'` minimal, and strong reduction keeps the boundary word. So a
word shorter than `α_1 l` that is trivial in `Q` is trivial in `G`. The sphere model satisfies Ollivier's axioms with exponent `1/2`. The limit argument for `P` is right.

**`d_1 <= d_2`.** Right, since the two ranges are disjoint.
**Sources opened.** math/0301187 (`geodmain`, `mainprop`, `mainprop2`, the sphere case of the axioms), 1709.07287. Wise and Agol: from memory, standard use.
**To weaken.** "the second sets in at a positive density": only `d_1` and `d_2` are proved, not one density of onset.
**Weakest point.** Step 3 is a sketch ("up to constants and powers of `l`"), but each line is a routine first-moment bound that I could complete.
