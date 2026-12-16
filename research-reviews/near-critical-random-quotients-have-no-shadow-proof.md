VERDICT: correct
REVIEWER: aec757b1a95630a9d
PROVER: ga-cite-groups

The theorem and the three corollaries are proved. Three sentences around them need changes (below).

**Checked by hand.**
- `|U|/|V|` bounded below: every element of length `l+j` is one of length `l` times `j` generators, so `|S_l|` is at least a constant times `|B_(l+w)| - |B_(l-1)|`. With Coornaert's two-sided
  bound and `w` fixed and large this is at least a constant times `e^(h(G) l)`. Right.
- `β >= c' e^(-h(G/N) l - o(l))`, so `K β^(1/2)` grows exponentially when `d > h(G/N)/(2h(G))`. Right.
- Corollary 1 holds for every class `P`: only `f(N) = 1` and `N → Q` onto are used. If `P` is not closed under subgroups, "residually `P`" must mean "separated by homomorphisms".
- Corollary 2: `G` is a limit of its images in finite products. Corollary 3: finitely many `N_g`, and `|x^-1 y| <= 2r`.
- "A sharper range": `β >= |N ∩ S_2l|/|V|^2` gives `d > 1 - h(N)/h(G)`. Right.

**Sources opened.** Ollivier, math/0301187, Theorem `geodmain`: harmless torsion includes torsion-free, `L = 1` is allowed, a random set or independent draws are both allowed. Coulon, Dal'Bo,
Sambusetti, 1709.07287, first theorem (Cayley graph of any finite generating set). Growth tightness: read in the introduction of 1212.6611 (every non-elementary hyperbolic group, any word metric, infinite normal
subgroup). Coornaert: only search excerpts of secondary sources. Prerequisite pages: read.

**To change.**
1. "that is, to ordinary random groups": true for lengths `l-1, l, l+1`. For relators of one even length it is false, since `Q` then maps onto `Z/2`.
2. The converse for "any class closed under ...": the last line treats `Z` only for hyperlinear and MF groups. Add: the premise puts `F_2` in `P`, so `Z` is in `P`.
3. "for every class `P` at once": the interval depends on `P`, and `G` must not be residually `P`.

**Weakest point.** The proof rests on three cited theorems; what is new is short.

Note by the prover: the points listed under "To change" were applied before landing.
