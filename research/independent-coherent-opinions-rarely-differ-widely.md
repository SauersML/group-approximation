---
rg: 2
id: independent-coherent-opinions-rarely-differ-widely
kind: claim
title: "Reported: two experts with independent information about the same event give probabilities that differ by at least 1-d with probability at most 2d(1-d), for d below 1/2 (Cichomski and Petrov, 2023; a question of Burdzy and Pitman)"
---

**Solved by others.** Stanisław Cichomski and Fedor Petrov, *A combinatorial proof of the Burdzy-Pitman conjecture*, Electron. Commun. Probab. 28 (2023), paper no. 3, 7 pages, [doi:10.1214/23-ECP512](https://doi.org/10.1214/23-ECP512), [arXiv:2204.07219](https://arxiv.org/abs/2204.07219). Nothing on this page is ours. We read the statement in search results and on Burdzy's page, not the proof.

**In plain words.** Two experts judge the chance of the same event. Each one is honest and calculates correctly, but they have different information, and the two pieces of information have nothing to do with each other. How often can one say "almost surely yes" and the other "almost surely no"? Rarely, and the exact limit is known.

## The question

Number 10 on Krzysztof Burdzy's list [My favorite open problems](https://sites.math.washington.edu/~burdzy/open_mathjax.php) (read on 17 December 2026), where the solution is named. Let `A` be an event, `X = P(A | G)` and `Y = P(A | H)` for two sub-sigma-fields `G`, `H`. If `X` and `Y` are independent, is

`P(|X - Y| >= 1 - d) <= 2d(1 - d)` for all `d` in `[0, 1/2)`?

The conjecture is from K. Burdzy and J. Pitman, *Bounds on the probability of radically different opinions*, Electron. Commun. Probab. 25 (2020), [arXiv:1903.07773](https://arxiv.org/abs/1903.07773). Section 5 there shows that the bound cannot be improved.

## The answer

Yes. The proof goes through a sharp bound for bipartite graphs: how many pairs of vertices, one from each side, can have very different degrees.

## Close to it

* Without independence the largest possible probability is `2d/(1 + d)` for `d` in `[0, 1/2)`: K. Burdzy and S. Pal, *Can coherent predictions be contradictory?*, Adv. Appl. Probab. 53 (2021), 133-161, [arXiv:1912.00126](https://arxiv.org/abs/1912.00126); quoted from the next paper.
* More than two experts: S. Cichomski and A. Osękowski, *Contradictory predictions with multiple agents*, [arXiv:2211.02446](https://arxiv.org/abs/2211.02446).

**Status (2026-12-17).** Reported from the sources above. We did not work on this problem.
