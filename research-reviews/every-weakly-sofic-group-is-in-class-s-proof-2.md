VERDICT: correct
REVIEWER: weak-palm
PROVER: field-map

**Why a second review.** `gem-weakly-sofic-groups-closed-under-extensions` now rests on this theorem. One agent read the whole proof again on 2026-12-17, line by line and by hand. It was not a blind reading: the reviewer had seen the verdicts in
`every-weakly-sofic-group-is-in-class-s-proof.md` before starting. No human mathematician has read the proof.

## The imported theorem

Compared with the pages of arXiv:1102.3037v6 themselves (stamp 13 Dec 2011), pages 1 to 5 and 9.

- *Theorem 1.2* is quoted exactly in `nikolov-segal-generation-by-conjugates-citation`: hypotheses, order of the product, and the bound `f_1 = f_1(r, d(G)) = O(r^2 d(G)) = O(r^3)`. The conventions also agree: all groups of that subsection are finite,
  `[x, g] = x^-1 g^-1 x g`, `[H, y]` is the set of the `[x, y]` with `x in H`, and `X^(*f)` is the set of products of exactly `f` elements of `X`. "Symmetric" means closed under inverses.
- *Its use in Lemma 1 is allowed.* `G = H = C/U` is finite, and the distinct images of the `e_i^(+-1)` are a symmetric generating set with `r <= 2k` elements, while `d(C/U) <= k`. The theorem holds for every order of the generators, so also for the order in `X`.
  Repeated images may be dropped and a smaller exponent filled up, because `1 in [C, e]`. The maximum is over finitely many pairs `(r, d)`, so it does not depend on `U`.
- *Shorter.* Theorem 1.6 of the same paper is the profinite form: for a profinite group `G` with a symmetric topological generating set `{y_1, ..., y_r}` and a closed normal subgroup `H`, the same equation holds. With `G = H = C` it is Lemma 1, and it shows that the abstract derived group of `C` is already closed.
- The sentence "We take as given the classification of finite simple groups" is on page 9, in Section 1.3.

## The proof

- *Lemma 1.* Correct, see above. The compactness step is right: `X^(*f)` is compact, so it is the intersection of the `X^(*f) U`.
- *The module `I` is free on the `x - 1`.* The reviewer did not look up the references. A direct reason: continuous derivations from `F^` to a finite module `V` are the continuous lifts of `F^` to `V x| F^`, so they are given by arbitrary values on `X`. They are also the continuous module homomorphisms from `I` to `V`.
- *Lemma 2 (ii).* `D_x(gng^-1) = D_x(g) + g D_x(n) - gng^-1 D_x(g)`, and the outer terms cancel modulo `C` on the left. This only needs `gng^-1 in C`.
- *Lemma 2 (i).* The kernel is exactly `C'`. Each step was derived again: the description of the kernel `K` of `A -> Z^[[C\F^]]`; that `K (x - 1)` lies in the closed span of the `(c - 1)a` with `a in I`; that `theta` is left `B`-linear, preserves augmentations and is the identity on `B`, which uses `s(C) = 1`;
  and that `B -> C/C'` kills `(c - 1)(d - 1)`. Nothing here needs `C` to be normal, open or finitely generated.
- *Section 3.* `delta(h)` and the `delta(e_i)` are integral and finitely supported although the `g_i` are only in `F^`, because `D_x(n_i)` and `D_x(h)` lie in `Z[F]`. Finitely many points of `C\F^` are independent over `Z^`. The passage from `Z^` to `Z` is right. The kernel of `delta` gives `z in C'`, and Lemma 1 finishes.
- *Corollary, part 1.* The order of the choices is right: first `h`, the `r_j` and `m`, then `eps`. `m` does not depend on the approximation, and this is what the theorem is for. The reduction to finitely generated groups uses the local property in part 2 of `closure-weakly-sofic-class-permanence`; its proof and Lemma 1 there were read as well and are correct.
- *Corollary, part 3.* Correct: `J` is a normal subgroup and closure-closed, and the map does not depend on the lifts and is injective.
- *Remark on finite versions.* The example was computed in the group `R` of order 4096: `|C| = 16`, the kernel has order 8, `|C'C^2| = 4`, as stated.
- *Section 5.* Correct, with the converse by the Baire category theorem.

## What the extension theorem uses

Only part 1 of the corollary, "weakly sofic implies `S`", and Lemma 1 of `closure-weakly-sofic-class-permanence-proof`. The step from `S` to cover-sofic, Section 2 (c) of the proof for cover-sofic quotients, and the theorem in Section 3 there were read too: no gap found. So the chain from Nikolov--Segal to closure under all extensions is complete.

**A shorter way to parts 2 and 3.** They now follow from part 1 and closure under extensions, without part 4 of `closure-weakly-sofic-class-permanence` and without completed group rings. This is not circular, since closure under extensions uses part 1 only.

- *Part 3:* the kernel `F_p[H]` is abelian and the quotient is `H`.
- *Part 2:* it is enough to treat finite graphs. Let `v` be a vertex with group `A_v`, let `A` be the graph product over the other vertices and `C <= A` the one over the neighbours of `v`. Then the graph product is `A *_C (C x A_v)`. Its map to `A x A_v` is injective on both factors, so the kernel acts freely on the Bass--Serre tree and is free.
  By induction on the number of vertices `A x A_v` is weakly sofic, and free groups are residually finite, so the graph product is an extension of weakly sofic groups.

## Not checked

The proof of the theorem of Nikolov--Segal, and the numbering in its published version (Invent. Math. 190 (2012), 513--602); one web search showed no correction to that paper. The numbers cited from the books of Ribes--Zalesskii and Neukirch--Schmidt--Wingberg. Parts 3 and 4 of `closure-weakly-sofic-class-permanence`, so part 2 of the corollary
was checked only by the shorter way above. The paragraph on the literature, and priority.
