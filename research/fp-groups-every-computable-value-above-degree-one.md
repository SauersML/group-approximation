---
rg: 2
id: fp-groups-every-computable-value-above-degree-one
kind: claim
title: In every degree k at least 2, every computable real number x at least 0 is the k-th L2-Betti number of a finitely presented group whose other L2-Betti numbers are 0
distinct_from:
  torsion-groups-have-every-first-l2-betti-number: there the groups are finitely generated and torsion, and the degree is one; here the groups are finitely presented and the degree is at least two.
---

Write `β_k(G)` for the `k`-th L2-Betti number of a group `G`. A real number is *computable* if a program can print rational approximations with any prescribed error; `√2`, `π` and `e` are computable. A real number is *computable from below* if a program can print an increasing sequence of rational numbers that converges to it, without telling how close it is.

**Theorem.** Let `k ≥ 2` and `x ≥ 0`.

1. If `x` is computable, there is a finitely presented group `G` with `β_k(G) = x` and `β_j(G) = 0` for all `j ≠ k`.
2. If `k ≥ 3`, it is enough that `x` is computable from below.

**What it says.** L2-Betti numbers of finitely presented groups need not be rational: `√2` occurs, and so does `π`. The proof does not reach degree one. Whether the *first* L2-Betti number of a finitely presented group can be irrational stays open, as far as we know.

**How this fits with the known questions.** Grabowski (arXiv:1004.2030, Question 4) asks: "Are l²-Betti numbers of a countable discrete group rational?" Without a finiteness condition the answer is no, by Lück and by Gaboriau (below). Fournier-Facio and Sauer (arXiv:2601.00074) call it the main open question whether a group of type `FP_(k+1)(Q)` can have irrational `β_k`; they refer to Grabowski's question. *The theorem does not answer this in any degree.* Our groups are finitely presented, so of type `FP_2(Q)`; for `k ≥ 2` the question asks for more, and for `k = 1` we have nothing. Gaboriau asks the same for the cost (2000, VI.15): "Les groupes de présentation finie sont-ils de coûts rationnels ?"

**The idea.** Let `S` be an infinite finitely generated group inside a finitely presented group `P`. Glue two copies of `P × Z` along `S`. All L2-Betti numbers of `P × Z` are 0, so the only thing that the glued group can see is `S`, one degree higher: `β_(j+1) = β_j(S)`. The glued group is finitely presented. By Higman's theorem `P` exists as soon as a program can list the relations of `S`. So we need a finitely generated group with `β_1 = x` whose relations can be listed. Gaboriau has written down such groups: an infinite chain of finite 2-groups, whose sizes follow the binary digits of `x`, tied together by a lamplighter group.

**What was known.** Nearly all parts of the proof.
- Gaboriau (Invent. Math. 139, 2000, Proposition VI.16): finitely generated groups of every cost `≥ 1`, after Dunwoody's inaccessible groups. That `β_1` is the cost minus 1 for them, and the other L2-Betti numbers are 0, is written out for irrational cost between `1` and `1 + 1/8` by Ioana and Tucker-Drob (arXiv:2512.04531, proof of Proposition 5.1). The proof page computes it directly. We only add that the relations can be listed if `x` is computable.
- The gluing that raises the degree by one: last section of Fournier-Facio and Sauer.
- Lück (arXiv:dg-ga/9707011, Section 9), who refers to Cheeger and Gromov: every sequence in `[0, ∞]` is the sequence of L2-Betti numbers in degrees `≥ 1` of a countable group, and of a finitely generated one if the first number is rational. So finitely generated groups with any `β_2` were known in 1997.
- For the wider notion "L2-Betti numbers arising from a group" (kernels of matrices over the group ring) finitely presented groups with irrational values are known: Grabowski (arXiv:1004.2030), Pichot, Schick and Żuk (arXiv:1005.1147). They also use Higman's theorem.

We did not find the theorem stated; searched on 2026-12-16 by topic, a few short searches by the author and two by the reviewer. It is a short consequence of the results above, and this is not a priority claim.

**Not decided here.** Which numbers that are not computable occur in degree 2. The exact set of values in any degree `≥ 1`. Whether the groups can have better finiteness properties. Degree one.

Route: `fp-groups-every-computable-value-above-degree-one-proof`. Overview for the first L2-Betti number: `notes/which-values-can-the-first-l2-betti-number-take.md`.
