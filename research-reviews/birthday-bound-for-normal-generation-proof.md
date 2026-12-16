VERDICT: correct
REVIEWER: aec757b1a95630a9d
PROVER: ga-cite-groups

The proof is complete. The title needs a wording change (below).

**Checked by hand.**
- `r_i^-1 r_j` lies in `Na`, and `P(r_j a^-1 in U ∩ s) = |(U ∩ s)a ∩ V|/|V| = φ(s)`; this is where `UA ⊆ V` is used. So `P(E_ij) = Σ φ^2 = β`.
- Variance: `k^2` diagonal terms, at most `2k^3` ordered pairs with exactly one common index, each at most `Σ φ^3 <= β^(3/2)`; disjoint pairs are independent.
  Chebyshev gives `1/(k^2 β) + 2/(k β^(1/2))`.
- `k >= K/3` holds for every `K >= 2` (equality at `K = 3`). This gives `9/κ^2 + 6/κ <= 15/κ` for `κ >= 1`. The constant 15 is right.
- Random subsets: given its size `j <= K`, the set of values of `K` independent draws is a uniform `j`-set. It extends to a uniform `K`-set, and the
  normal closure grows. Right for `K <= |V|`, which is implicit.
- Bound 1 is Cauchy-Schwarz on at most `|UN/N|` cosets. Bound 2: `n = x^-1 y` with `|x| = |y| = l` needs `A = A^-1`, which is assumed.

**Wording.** The title is false for an arbitrary finite set: if `V ⊂ N`, all elements agree modulo `N` and generate nothing. The hypothesis `UA ⊆ V` and a large value of
`K β^(1/2)/|A|` are both needed. The theorem is about uniform elements of a finite set, so it does not cover random walks as it stands.

**Sources opened.** Ollivier, math/0301187, section on triviality above the critical density: the case `N = 1` is proved there with spheres of radius `l-1, l, l+1`,
for any group with positive growth. That agrees with the "Known part". One web search found no version relative to `N`; this is not a proof of novelty.

**Weakest point.** Only the title.
