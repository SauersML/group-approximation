VERDICT: correct
REVIEWER: ref-17
PROVER: ga-inclusions

STATEMENT: whether-full-groups-have-hotels-depends-on-the-action.md, SHA-256 2966f4cee74518e2
PROOF: digits-make-hotels-and-bigger-groups-keep-them.md, SHA-256 fe0c2f92a3e5c161
PAGE: hotels-and-what-they-exclude.md, SHA-256 a2c9005ff810beb8 (only the parts that differ from base-hotels.md)

The checksums above are those of the final version. The sections below were written about version 1; what changed since then
is in the last section, "Final version".

The title, the three parts of the theorem, the corollary and the proof are correct. I tried to break each step by hand and did
not succeed. One sentence on Matui needs the words "on the Cantor set".

## Part 1

- `k -> kC` is locally constant on the compact group `K` (how close is close enough depends on `k`, which does no harm), so `C` has finitely many translates. `P_n` is
  finite, invariant under `G`, and finer than the first partition. Correct.
- The clopen sets on which `c` is constant have positive distance, so `c` is constant on the pieces of `P_m` for all large `m`. Then `f` maps pieces onto pieces, and it is injective, so it permutes them.
  `f^(r_m)` moves no point by more than `1/m`. Correct. Freeness and minimality are not used.
- `[[G, X]]` acts faithfully on `X`, so "acts trivially" gives `[A, A] = 1`. Correct.
- Residually finite groups: the action on the inverse limit is free because the intersection of the `G_n` is trivial. Correct.

## Lifting

- Lemma 1. The cocycle is unique exactly because of topological freeness on `X`. `c_(fg)(x) = c_f(g(x)) c_g(x)` has the right order for left actions. The
  lift is a homomorphism, `(f^-1)'` is its inverse, and it is injective because `p` is onto. The action on `M` need not be faithful. Correct.
- Lemma 2. `(g u)(k) = u(kg)` is a left action: `(g(g'u))(k) = u(kgg')`. It preserves `u(hg) = h u(g)`, and `(hu)(1) = u(h) = h u(1)`. Correct.
  `Y` is not empty, also if `H` has a kernel or if `X` is finite, because values are chosen on right cosets `Hg`.
- `M` has a free action of an infinite group, so it is infinite, and by minimality it has no isolated point. Correct. The product with `Z` is needed: the action on `Y` alone need not be free.
- If `X` is finite, topological freeness makes `H` finite and `X = H`. The lemma holds.

*A remark: dimension 0 is not needed in part 3.* Let `X` be any non-empty compact metrizable space, and `q : C -> X` a continuous map of the Cantor set onto `X`. Use maps `u : G -> C` with `q(u(hg)) = h q(u(g))`, and
`p(u, z) = q(u(1))`. The rest of the proof does not change.

## Part 2, BS(1,m)

- Relation: `s^-1` moves the digit at place 1 to place 0, so `s a s^-1` adds 1 at place 1, which is adding `m` at place 0. Correct, also for `m` not prime.
- `a_(-n)^m = a_(-n+1)`, so `D` is an increasing union of infinite cyclic groups, and every element is `h s^k`. Correct.
- Minimality: the numbers `0 <= j < m^(2n+1)` give every word at the places `-n, ..., n`. Correct.
- Topological freeness, `k = 0`: `q != 0` is not 0 in the `m`-adic integers. `k != 0`: `h` does not touch the places `i < -n`, and far to the left the digits at `i` and `i - k` can be chosen different. Correct. This is checked for elements of the abstract group, so the action is faithful too.
- Blocks: `w + (q(w) - w) = q(w)` lies in `0, ..., m^B - 1`, so there is neither a carry nor a borrow, also if `q(w) - w < 0`. The value `q(w) - w` is locally constant. So `e_q` is in the full group. Correct.
- `s^(kB) e_q s^(-kB)` acts on the places `kB, ..., kB + B - 1`. Correct.

## Part 2, L wr Z

- `s l s^-1 = (l_(i-1))` agrees with the action. Minimality and topological freeness are correct; `V` has at least two points because `L != 1` acts freely.
- `e_q e_q' = e_(qq')`, because `g_(q(q'(i))) g_(q'(i))^-1 g_(q'(i)) g_i^-1 = g_(qq'(i)) g_i^-1`. Its cocycle has values in `L^B` and is locally constant. It is injective because `U` is not empty. Correct.

## Wreath product, title, corollary

- The rooms act on disjoint coordinates of a product space, so they generate their direct sum; `t^k` with `k != 0` changes infinitely many places of some point. So `A wr Z` really embeds. Correct.
- One action works for all finite `F`: `X`, and so `M`, does not depend on `N`. Correct.
- "No wreath product of a non-abelian group with `Z`" follows, because such a group contains a hotel. Correct.
- `BS(1,m)` is residually finite (matrices), `L wr Z` with `L` finite and abelian too (Gruenberg). Both are amenable. The support of an invariant measure is closed and invariant. Correct.

## Quotations, compared with the texts in the folder src

- Cortez and Medynets, arXiv:1508.01766. Proposition 4.6 gives `[[G]]` as the inductive limit of the groups `G_n^[G:G_n] x| S_[G:G_n]`, but only for free *exact* odometers (normal subgroups). The general free minimal
  equicontinuous case is in the proof of their Corollary 4.9: Theorem 2.7, a proposition of Cortez and Petite, and Lemma 4.8. So the quotation is right as a summary. Lemma 4.8 is called folklore there, as quoted. It is stated for any factor, without freeness; without topological
  freeness the lift in its proof is not well defined. So Lemma 1 here is the safer statement.
- Matui, arXiv:1111.3134, Theorem 2.4: right, for *Cantor* minimal systems. For a finite cycle, also a minimal action of `Z`, the quoted sentence is false: the full group is finite, and Matui's odometers are infinite.
- Szoke, arXiv:1808.09882, Theorem B: quoted correctly.
- Aubrun, Barbieri and Thomasse, arXiv:1507.03369, Theorem 2.4: every countable group has a non-empty strongly aperiodic subshift; they credit Gao, Jackson and Seward. Quoted correctly.

I found no earlier source for parts 2 and 3 in four short searches. Near by: V. Salo, "Graph and wreath products in topological full groups of full shifts", arXiv:2103.06663, on abelian lamps and full shifts, which are not minimal. I saw only excerpts.

## The page: "Full groups: the action decides", open question 1

- The two examples follow from the theorem. `BS(1,m)` needs `m >= 2` there, and `m^B >= 3`.
- "Bigger groups keep hotels" leaves out that the big group is countable and that the space is a compact metrizable space of dimension 0. By the remark above it is true for every compact metrizable space, but this is not in the cited page.
- "So the odometers are again the case in which powers come back" is true, but only one half is proved. The other half: if `f^k`, with some `k >= 1`, is uniformly close enough to the identity, then it maps each piece of a given finite clopen partition to itself. So if powers of
  `f` come back, every clopen set has finitely many translates, `f` is equicontinuous, and a minimal equicontinuous homeomorphism of the Cantor set is an odometer.
- Question 1: the claims about `BS(1,m)`, `L wr Z` and polycyclic groups are right (all subgroups of a polycyclic group are finitely generated). The theorem gives *free* actions; the question should say whether it asks for free ones.
- Question 3 has the answer no. See my other review, `powers-near-the-identity-make-guests-commute.md` in this folder.

## Not checked

`a-hotel-with-an-invariant-measure-needs-fast-orbits`, which is used only in the remarks, and the older parts of the page.

## Final version (2026-12-16)

I read the final files and compared them line by line with version 1 (SHA-256 of version 1: statement dbc1a62ec99638ae, proof f9f7a3cf80aec9ea, page 6827636d9ffa40b8).
The verdict "correct" holds for the final version.

*Part 3 without dimension 0.* I went through every place that used it.

- `q : C -> X` exists for every non-empty compact metrizable space `X`, finite ones included.
- `Y` is a closed subset of `C^G`, because `q` and the action of `H` are continuous. It is compact, metrizable and of dimension 0, because `C` is; the dimension of `X` plays no role.
- `Y` is not empty: choose `u(r)` for the representatives `r`, then `u(h r)` in the preimage of `h q(u(r))` for `h != 1`. Then `q(u(h'h r)) = h'h q(u(r)) = h' q(u(h r))`, as required.
- `(g u)(k) = u(kg)` preserves `Y`, because the condition concerns the left side only.
- `p(u, z) = q(u(1))` commutes with `H`, and it is onto by minimality.
- `M` is a Cantor set: closed in `Y x Z`, both of dimension 0, and without isolated points as before. `Z` still needs dimension 0, and has it.
- Lemma 1 and the definition of the full group never used the dimension of `X`. On a connected `X` the locally constant map is constant, which does no harm.
- Part 2 uses its own spaces `X`, which have dimension 0, and applies the lemma to them. Correct.

*Other changes.* Matui's theorem is now quoted for the Cantor set. The quotation of Cortez and Medynets now names the proof of Corollary 4.9, and the remark on their Lemma 4.8 is right. On the page, "Bigger groups keep hotels", the
conditions `m >= 2` and `m^B >= 3`, the sentence on odometers and the word "free" in question 1 are right. Question 3 is taken out; see my other review.
