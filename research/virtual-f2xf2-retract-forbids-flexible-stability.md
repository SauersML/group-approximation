---
rg: 2
id: virtual-f2xf2-retract-forbids-flexible-stability
kind: claim
title: A group with a finite-index subgroup that retracts onto F2 x F2 is not very flexibly stable, in Hilbert-Schmidt or in operator norm
distinct_from:
  flexible-hs-stability-descends-to-retracts-finite-index: that passes flexible stability to finite-index subgroups of Kazhdan groups; this needs no property (T), covers the very flexible notion, and is a statement of instability.
  f2xf2-asymptotic-homs-without-ucp-approximation: that is the input for F3 x F3.
---
Let G be a countable group. *Very flexibly stable* (for a norm) means: maps S_k: G -> U(d_k) that are asymptotically multiplicative at each pair of group elements are asymptotically close, at each group element, to compressions of finite-dimensional unitary representations. *Flexibly stable* asks in addition that the dimensions of the representations are (1+o(1)) d_k.

**A (criterion).** The following are equivalent.

1. Some finite-index subgroup of G retracts onto a subgroup isomorphic to F_2 x F_2.
2. There are a finite-index subgroup G_0 of G, homomorphisms q_1, q_2 from G_0 to free groups, and elementwise commuting subgroups A, B of G such that q_1(A cap G_0) and q_2(B cap G_0) are not abelian.

**B (instability).** If they hold, there are maps S_k: G -> U(d_k) with || S_k(gh) - S_k(g) S_k(h) || -> 0 in the *operator norm* for all g, h in G, for which there are no unital completely positive maps phi_k: C*(G) -> M_{d_k} with || phi_k(g) - S_k(g) ||_2 -> 0 for all g in G (normalised Hilbert-Schmidt norm). In particular S_k is not close, in ||.||_2 or in the operator norm, to compressions of unitary representations of G, of any finite or infinite dimension. So G is not very flexibly stable, hence not flexibly stable and not stable, for the normalised Hilbert-Schmidt norm, for the normalised Schatten p-norms with 1 <= p < infinity, and for the operator norm.

**C (examples).** This applies to

1. G_1 x G_2, if each G_i has a finite-index subgroup with a non-abelian free quotient. Examples of such G_i: SL_2(Z), closed orientable surface groups of genus at least 2, non-elementary virtually free groups;
2. the right-angled Coxeter group of a finite graph L that has an induced subgraph L_1 * L_2 (join), where each L_i is a graph on three vertices with at most one edge. For L = K_{3,3} this answers a question of Spaas;
3. the right-angled Artin group of a finite graph with an induced square (known from Ioana's theorem);
4. the braid groups B_n for n >= 5, the mapping class groups of the sphere with n >= 6 marked points, and the mapping class group of the closed surface of genus 2.

**Literature (checked 2026-12-15).** P. Spaas, *Hilbert-Schmidt stability for graph products*, https://arxiv.org/abs/2603.02058, version 1, page 6, Remark 12, writes: "whether for instance the right-angled Coxeter groups on the pentagon and on K_{3,3} are HS-stable seems to be open." His notion is strict stability (same dimension); part B refutes even the very flexible one, so the answer for K_{3,3} is no in every sense. Fournier-Facio and Willett, https://arxiv.org/abs/2603.18456, Example 7.15, prove that F_2 x F_2, and every right-angled Artin group with an induced square, is not very flexibly stable in operator norm, and say that the Hilbert-Schmidt case "seems to be open". That case, and part B here, rest on unrefereed preprints of November and December 2026: Ioana, https://arxiv.org/abs/2611.36797 (Proposition 4.1, for F_3 x F_3), Roydor, https://arxiv.org/abs/2611.31147, and Ma, https://arxiv.org/abs/2612.03988 (for F_2 x F_2 itself). Part A does not use them. For F_2 x F_2 and the operator norm, the example of Fournier-Facio and Willett gives instability without them; we have not written out part B from that input. What is added here is the passage to groups that only virtually retract onto F_2 x F_2, and the criterion A. The induction argument is the standard one; for permutations it is Lemma 3.3 of Ioana, https://arxiv.org/abs/1909.00282. We found no paper that treats stability for K_{3,3}. For braid groups we found no printed question about Hilbert-Schmidt or operator-norm stability. For mapping class groups, Becker and Lubotzky, https://arxiv.org/abs/1809.00632, version 2, page 4, prove that MCG(g), g >= 3, Aut(F_n) and Out(F_n), n >= 3, are not stable in permutations and add: "We do not know if the theorem also holds for HS-stability." C4 covers genus 2 only and does not answer this. The graphs in C2 are exactly those whose right-angled Coxeter group contains F_2 x F_2, by Genevois, https://arxiv.org/abs/2605.20419, Corollary 1.9. The pentagon group does not contain F_2 x F_2, and it is flexibly Hilbert-Schmidt stable: `polygon-coxeter-groups-are-flexibly-hs-stable` (strict stability stays open). For the class of graphs where the presence of F_2 x F_2 is known to decide flexible stability see `right-angled-coxeter-flexible-stability-dichotomy`.

**What it says about soficity.** Nothing new: the specific groups named in C (not every group covered by C1) are residually finite, hence sofic. It says that stability cannot be used for them, or for a group assembled from them by a method that needs their stability.

**Comparison.** F_2 is stable and F_2 x F_2 is not even very flexibly stable; by `surface-groups-are-flexibly-hs-stable` and C1 the same happens for products of surface groups (flexibly stable factors). If one factor has property (T) or is amenable, products behave well (de la Salle, https://arxiv.org/abs/2204.07084; Ioana and Spaas).
