---
rg: 2
id: cheeger-constants-fill-an-interval
kind: claim
title: "The Cheeger constants of finitely generated groups fill a whole interval: for one fixed number k of generators, every real number c with 1 - 8/k <= c < 1 - 6/k occurs"
artifacts:
  - research/artifacts/cheeger-interval/density_check.py
---

**In one sentence.** How large a share of its edges must a finite piece of a group lose? For groups with a fixed number of generators, this share can be any real number in a whole interval.

![Above: a finite set in the Cayley graph, seen from a point o, runs through several glued finite graphs; in the outermost one a small seam near the entry is orange and the far side, which has no edges to other parts, is blue. Below: the interval from 1 - 8/k to 1 - 6/k on the line from 0 to 1](artifacts/cheeger-interval/outermost.svg)

**The question.** For a group `G` with a finite symmetric generating set `S` of `k` elements, the Cheeger constant is the infimum of `|E(X, G \ X)| / (k|X|)` over all finite nonempty sets `X` in the Cayley graph. It is positive exactly for nonamenable groups. Kassabov and Pak (arXiv:2404.10870, Section 6; Groups Geom. Dyn. 20 (2026), 1493-1521) derive from a conjecture that it takes continuum many values. They write: "The conclusion of the proposition remains an open problem in the area." The conjecture is false ([our page](speed-and-cheeger-can-ignore-a-free-kernel.md)). The conclusion is true, in a stronger form.

**Theorem.** There is a number `k` such that for every real `d` with `6 < d <= 8` there is a group `G` with a symmetric generating set of `k` elements whose Cheeger constant is exactly `1 - d/k`.

In other words: `d` is the supremum of the average degrees of finite subgraphs of the Cayley graph. So average degrees of finite pieces of groups can be prescribed.

The numbers 6 and 8 have no deeper meaning. The proof gives no good value for `k`; it is very large.

**Why it is true.**

- *Build.* For a fraction slightly below `d` there are finite graphs with this average degree, without short cycles, and such that no part of them is denser than the whole. Take a sequence of such graphs `Theta_1, Theta_2, ...` with average degrees increasing to `d`. Label their edges by finitely many letters so that no long word can be read in two places (Osajda). Take the group in which all closed paths in these graphs are trivial. Its Cayley graph contains all `Theta_j`. So `d` is reached in the limit.
- *Nothing is denser.* Suppose a finite set `Y` in the Cayley graph has average degree above `d`, and take the smallest one. Look from a point of `Y` and find the copy of some `Theta_j` that is farthest out. All edges of `Y` near the far side of this copy lie in the copy itself. So this part of `Y` can be cut off, and it is not denser than `Theta_j`, up to a small seam. The number of its points is exponential in the girth. The seam is exponential too, but with a much smaller exponent. So the rest of `Y` is still too dense and smaller. This is a contradiction.
- *The race.* The seam costs something. This is paid by the gap between the average degree of `Theta_j` and `d`. The gap shrinks as slowly as we like, because the girth of `Theta_j` is chosen after the gap.

**Used from the literature.** Labellings of graphs of large girth: Osajda, arXiv:1406.5015, Theorem 1. Geometry of the groups: Gruber and Sisto, arXiv:1408.4488 (copies are convex), and Strebel's curvature formula. Expansion of `SL_2(p)`: Bourgain and Gamburd, Ann. of Math. 167 (2008), 625-642.

**Searched** on 2026-12-16: the web (Cheeger constants of Cayley graphs and their possible values; strict monotonicity under quotients; graphical small cancellation), this graph, and a list of titles of recent machine-made proofs. We found no earlier answer.

**Status.** Proved in [the route](cheeger-constants-fill-an-interval-proof.md). One AI reader, who had not seen it before, derived every step again. The first version had two places that did not hold as written: a statement about equal labels that is false for paths with backtracking, and a minimality argument in Lemma 2. The reader found both and gave the repairs, which are now in the text. The reader did not check the proofs of the cited theorems. No human expert has read it. The picture is a sketch; it was added later, and the reader has not seen it. The program checks property 4 of Section 1 (the density count) exactly for small primes. It does not check the group.

**What stays open.**

1. Which numbers in `(0,1)` are Cheeger constants? Is the set for a fixed `k` closed? Does it contain an interval that begins at 0?
2. The same for the spectral radius: is every number in `(0,1]` the spectral radius of a group (printed in arXiv:2404.10870)? Cutting off a part does not work there in the same way, because the spectral radius sees all scales at once.
3. A good value of `k`. Do two generators and their inverses (`k = 4`) suffice for continuum many values?

## Attempts

- *Free products*, given up for this question. In the free products with an amenable factor that we looked at, the best finite sets have bounded size in the factors, or the constant does not see the factor at all. Such a mechanism gives only countably many values. This is a rough computation, not a theorem.
- *Strict inequality for a chain of quotients*, given up. An uncountable chain of quotients with strict inequalities would give continuum many values. But a kernel can be invisible. The page about free kernels has an example, there with short elements. A kernel with only long elements may be invisible too, because a good set need not contain long closed paths. The last sentence is a remark, not a result.
