---
rg: 2
id: every-number-is-a-spectral-radius
kind: claim
title: "Every real number in (0,1] is the spectral radius of the simple random walk on some finitely generated group"
artifacts:
  - research/artifacts/spectral-radius/rho_check.py
  - research/artifacts/spectral-radius/pic3.py
---

**In one sentence.** Walk at random on a group; the chance to be back at the start after `n` steps decays like `rho^n`, and every number `rho` with `0 < rho <= 1` occurs.

![Logarithmic chart over eight levels: the blue line, all relations of the next level together, stays above the orange line, one relation of this level; black dots, the distance that is left to the target, fall below the orange line](artifacts/spectral-radius/greedy.svg)

**The question.** Let `G` be a group with a finite symmetric generating set `S`, and let `p_n` be the probability that the simple random walk (each step is a uniformly chosen element of `S`) is back at the identity after `n` steps. The spectral radius is `rho(G,S) = limsup p_n^(1/n)`. By Kesten it is `1` exactly for amenable groups. Kassabov and Pak (arXiv:2404.10870; Groups Geom. Dyn. 20 (2026), 1493-1521) print as an open problem that the set of all spectral radii is `(0,1]`, and add: "Between ourselves, we disagree whether one should believe or disbelieve this claim. While our results seem to suggest a positive answer, they give no intuition whether `X_rho` is closed or dense." (`X_rho` is the set of all spectral radii.) They prove that there are continuum many values, and that for each number `k >= 3` of generators no value is isolated. They also note that the values for eight generators contain a Cantor set (version 2, Section 7.4). Bell, Liu and Mishna (arXiv:2110.00089) ask which numbers occur as `|S| rho(G,S)`, the growth rate of the number of closed paths. They show that no number strictly between `1` and `2`, or between `2` and `2 sqrt 2`, occurs, and ask whether every number from `2 sqrt 2` on does.

**Theorem.**

1. Every real number in `(0,1]` is `rho(G,S)` for some finitely generated group `G` and finite symmetric generating set `S`.
2. For every `k >= 65` the spectral radii of groups with a symmetric generating set of `k` elements contain an interval of positive length.
3. There is a number `y_0` such that every real number `y >= y_0` is `|S| rho(G,S)` for some `(G,S)`.

Part 1 answers the open problem of Kassabov and Pak: the claim is true. Part 3 answers the question of Bell, Liu and Mishna for large numbers only.

**Idea.** Take a group with infinitely many independent central elements `c_g` of order 2, one for each pair `{g, g^-1}` in a free group, where `c_g` is the commutator of a fixed element `a` with its conjugate by `g`. For each set `I` kill the `c_g` with `g` in `I`. This gives groups `G_I`. The more is killed, the more often the walk returns.

- *Why a free product.* The spectral radius of `G_I` itself does not depend on `I`, because the kernels are amenable. In the free product of `G_I` with a free group it does. There it is the minimum of an explicit function made from the return probabilities of `G_I`. So two sets `I` can be compared by comparing return probabilities.
- *Why no value is jumped over.* To use the relation `c_g = 1` a closed path must cross the distance `|g|` four times. So one relation of length `n` adds only about `epsilon^(4n)` to the chances of return. All relations of length `n+1` together add about `3^n epsilon^(4n)`, because the free group has that many elements. (The two `epsilon` are not quite equal. The proof needs that the fourth power of their quotient is less than `3`.) So each relation is outweighed by the later ones. Now fix a target `t`, go through the relations in order, and accept each one that does not push the spectral radius above `t`. In the limit one lands exactly on `t`. (This is how one shows that the sums of subseries of a slowly decreasing series fill an interval.)
- *From an interval to everything.* Direct products multiply spectral radii, or average them with `1`, depending on the generating set. Averages of the interval with `1` fill a whole neighbourhood of `1`. Powers of numbers near `1` give everything.

**What is easy, and what is not.** That the set of spectral radii is *dense* in `(0,1]` takes a few lines. For a finite group `F` the pair `(H x F, S x F)` has the same spectral radius as `(H,S)` and `|F|` times as many generators. So, by direct products as in "Averages" (Section 5 of the proof), every average of two spectral radii with rational weights is a spectral radius. The number `1` occurs, and free groups give values as near to `0` as one likes. It is also easy that one interval gives all numbers (Section 5). The point of the page is the interval: that nothing is left out.

**Nearest earlier work.** For subgroups of free groups the same kind of statement is known. Louvaris, Wise and Yehuda (arXiv:2505.10650) show that every number in `[1, 2r-1]` is the growth rate of a subgroup of the free group `F_r`. With Grigorchuk's cogrowth formula, in its form for regular graphs, this gives every possible spectral radius for the graphs of cosets of such subgroups. These subgroups are not normal in general, so it does not answer the question for groups. Two later papers extend this kind of result. Coulon, Louvaris, Wise and Yehuda (arXiv:2607.02147, Theorem A) show that all growth rates between `0` and that of the whole group occur for subgroups of free groups and closed surface groups, for suitable actions on hyperbolic spaces. Kwon (arXiv:2607.21294, Theorem 1.1) shows it for groups that act on biregular trees. Both are about subgroups, not about quotients. About quotients, Tamuz and Zheng (arXiv:1903.01312, Theorem 1.4) show: if `G` is a proper quotient of a free group, then between the free group and `G` there are quotients whose spectral radius is smaller than that of `G`, by as little as one likes.

**Status.** Written here on 16 December 2026 with AI assistance. One fresh AI agent, who had no part in it, derived every step again and found the proof correct ([report](../research-reviews/every-number-is-a-spectral-radius-proof.md)). It asked for no change in the mathematics. After its remarks on wording a reason was added in "Continuity" (Section 4) and in "Averages" (Section 5) of the proof, and the paragraph on the nearest earlier work was added here. The reader then read both pages once more and kept its verdict; only the last sentence of that paragraph, and the words on regular graphs in it, were changed after that, at its request. Its own number tests of Lemma 1 and Lemma 4 agree with the proof. Later that day a second AI agent went through the proof line by line, computed the constants at `z = 0.7` again and found no gap, and a third one searched again for earlier answers and found none. At their request the paragraph "What is easy, and what is not" and the papers of Tamuz and Zheng, of Coulon and coauthors and of Kwon were added; the first reader has not seen these additions. The interval of Theorem 1 is far too short for a test by numbers. No human expert has read it. Searched on that day: the web for the set of spectral radii, for cogrowth and its gaps, and for later work on the two papers; the paper of Bodart and Osin (arXiv:2404.17840), which proves that the spectral radius is continuous on groups with `C'(1/6)` presentations; the titles and abstracts of 2026 in the DataCite registry; the result lists of two AI projects that answer printed questions (OpenAI, nilradical.ai); and this graph. We found no earlier answer.

**About the program.** `rho_check.py` lists all words of at most 8 letters and compares the rule "cross four times" with exact multiplication in the group (a weak test: only 8 of these words have a nontrivial central value); it checks the inequality between one relation and the later ones for some values of the parameter, and the place of the minimum. It does not compute a spectral radius of one of the groups. The picture is a toy with invented numbers (`pic3.py`); it shows why no target is jumped over. The reader has not seen it.

**What stays open.**

1. Does every number from `2 sqrt 2` on occur as `|S| rho(G,S)`? The `y_0` of the proof is very large.
2. For fixed `k`, is the set of spectral radii closed? Is it the whole interval from the value of the tree to `1`? For the quotients of one free group with one fixed step distribution, Tamuz and Zheng (end of Section 1.2) write: "It is not known whether this set of spectral radii is closed." By their theorem every value of a proper quotient is a limit of smaller values. We say nothing about this question.
3. The groups here are given by infinitely many relations. A finitely presented group has only countably many possibilities. Which numbers are spectral radii of finitely presented groups? Such a number can be approximated from below by an algorithm, and it can be transcendental (Bodart and Osin).

## Attempts

- *Small cancellation.* On groups with `C'(1/6)` presentations the spectral radius is continuous, and it grows strictly when a relation is added (Bodart and Osin). This gives a Cantor set of values, as Kassabov and Pak have it too, but no interval: one would have to compare the gain from one long relation with the gain from all longer ones, and the known estimates are too weak for that. The free product replaces these estimates by a formula.
- *A largest set of relations.* One can take a largest `C'(1/6)` set of relations with spectral radius at most `t`. It need not reach `t`: very long relations can block all further ones.
