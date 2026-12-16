---
rg: 2
id: speed-and-cheeger-can-ignore-a-free-kernel
kind: claim
title: "Dividing by a free normal subgroup can keep the speed of the random walk, or the Cheeger constant; still the speeds of groups with six generators have the cardinality of the continuum"
artifacts:
  - research/artifacts/monotone-parameters/mono_check.py
---

**What is ours.** Dividing by a nonamenable normal subgroup need not lower the speed of the random walk or the Cheeger constant: both conjectures of Kassabov and Pak, in the version they intend, fail for `F_2 x F_2` with suitable generators. The examples are very short. For the rate of growth the authors themselves point to `F_k x F_k` (after Proposition 6.7, p. 15 of the [newest copy](https://www.math.ucla.edu/~pak/papers/Nonamenable24.pdf) of their paper).

**In one sentence.** Dividing a group by a nonamenable normal subgroup always makes the spectral radius larger and the entropy smaller, but it need not change the speed of the random walk, and it need not change the Cheeger constant.

**The questions.** Kassabov and Pak (arXiv:2404.10870, Section 6; Groups Geom. Dyn. 20 (2026), 1493-1521, Conjectures 6.2 and 6.5) study numbers attached to a group `G` with a finite symmetric generating set `S`. Let `N` be a normal subgroup and `S'` the image of `S` in `G/N`. Here and below `S'` is counted with multiplicity: if five generators have the same image, this image counts five times, for steps and for edges. This is the convention of the paper, where generating sets are ordered lists of a fixed length. For edges it matters. If edges with the same two ends were counted once, but still divided by the length of the list, then `phi(G/N,S')` would be `1/4` in part 2 below, and the example would refute nothing. The inequality `1 - rho <= phi`, which the paper quotes with a spectral radius `rho` that counts words in the list, rules this count out: it would fail for `F_2` with each of its four letters listed four times, because `1 - sqrt(3)/2 > 1/8`. They print two conjectures.

- Conjecture on the Cheeger constant `phi`: for finitely generated `N`, the inequality between `phi(G,S)` and `phi(G/N,S')` is strict if and only if `N` is nonamenable.
- Conjecture on the speed `sigma`: for finitely generated nonamenable `N`, the inequality between `sigma(G,S)` and `sigma(G/N,S')` is strict.

In the arXiv text (version 2) and in the journal both inequalities are printed as `(G,S) < (G/N,S')`. Both numbers can only go down in a quotient, as the paper itself says, so `>` must be meant; the paper also defines "strictly increasing" with the larger number on the side of `G`. (As printed they fail for `N = G = F_2`.) The examples below give equality, so they refute both versions.

Here `sigma(G,S) = lim E|x_n|/n` for the simple random walk, and `phi(G,S)` is the infimum of `|E(X, G \ X)| / (|S| |X|)` over finite nonempty sets `X`.

**Theorem.** Let `F_2 = <a,b>`, let `<t,u>` be a second free group of rank two, `G = <a,b> x <t,u>` and `N = 1 x <t,u>`.

1. For `S = {a, a^-1, b, b^-1} x {1, t, t^-1, u, u^-1}` (20 elements), `sigma(G,S) = sigma(G/N,S') = 1/2`.
2. For `T = {(a,1), (a,t), (b,1), (b,u)}` and the inverses (8 elements), `phi(G,T) = phi(G/N,T') = 1/2`.

   In 1 and 2 it does not matter whether the image is counted with multiplicity or as a set.
3. In free products with `Z` the speed does see everything. Let `A` be a nontrivial finitely generated group, and take for `A * Z` the generators of `A` together with those of `Z`. If `M` is any nontrivial normal subgroup of `A * Z`, amenable or not, finitely generated or not, then `sigma(A * Z) > sigma((A * Z)/M)`, with the images of the generators counted with multiplicity.
4. There are groups `Gamma_x`, one for each real number `x`, each with a symmetric generating set of six elements, such that `x -> sigma(Gamma_x)` is strictly decreasing.

So both conjectures are false, already for the direct product of two free groups. In the paper, the conjecture on speed was meant to give continuum many values of the speed. By part 4 that conclusion is true all the same.

**Why it is true.**

- *Speed.* In part 1 every step moves the first coordinate, and it may move the second one at the same time. An element `(q,n)` can be reached in `|q|` steps as soon as `|n| <= |q|`, because the second coordinate rides along for free. The first coordinate runs at speed 1/2, the second only at speed 2/5. So from some time on the second coordinate costs nothing.
- *Cheeger constant.* In part 2 the elements `(a,1)` and `(a,t)` generate a copy of `Z^2`. With their inverses they are half of all generators. Large squares in this `Z^2` lose only about half of their edges. No finite set in the free group `<a,b>` does better.
- *Free products.* The walk on `A * Z` writes every fixed word with positive frequency, so also a word from `M`. The quotient deletes it. The position of the walker becomes shorter by a fixed share.

**In Lean.** Parts 1 and 2 of the theorem, and that both conjectures are false, are proved in Lean 4 with Mathlib, without assumptions beyond Lean's three standard axioms (commit 6411e3d4a, folder `GroupApproximation/KassabovPak/`): `speedExample`, `cheegerExample`, `not_conjecture62` and `not_conjecture65` in [Main.lean](../GroupApproximation/KassabovPak/Main.lean). The forms with the printed sign, and those where `S'` is a set, are refuted there too. For the Cheeger constant Lean takes the eight generators `(x,1)` and `(x,x)`, where `x` runs through `a`, `b` and their inverses; with `t` and `u` for the second copies of `a` and `b` this is the set `T` above. Lean also proves that both numbers never go up in a quotient (`cheeger_proj_le`, `speed_proj_le`) and that the limit in the definition of the speed exists (`tendsto_speed`). Parts 3 and 4, and the case of amenable `N`, are not in Lean. An AI agent that did not write it compared the Lean statements with the paper. No human expert has read them.

**What remains of the conjectures.** The other half of the first one is true and easy: if `N` is amenable, then `phi(G,S) = phi(G/N,S')`. The proof page has the argument.

**Literature.** Kesten: the spectral radius is strict exactly for nonamenable `N`. Kaimanovich: the entropy is strict for nonamenable `N` (both cited in arXiv:2404.10870). For the rate of exponential growth the same thing was known: the paper says (journal version, p. 1513) that it is not strictly increasing, with `G = F_k x F_k` as the example, and refers for this to R. Grigorchuk and P. de la Harpe, J. Dyn. Control Syst. 3 (1997), 51-89, Section 2. With the free generators of both factors the balls of `F_k x F_k` grow at the rate of one factor. Searched on 2026-12-16: the web (speed under quotients and its possible values; Cheeger constants of Cayley graphs and their possible values), this graph, and a list of titles of recent machine-made proofs. We found no earlier answer. The examples are short, so they may be known to experts.

**Status.** Proved in [the route](speed-and-cheeger-can-ignore-a-free-kernel-proof.md). Two AI readers read it independently, without contact with each other. Both derived all steps again and found no error in the proof. Both asked for corrections of the wording, above all for the words "with multiplicity": without them part 3 is false. All corrections are made. Both read an earlier text, in which part 3 treated only normal subgroups of the factor `A`. The general form of part 3 was proposed by the second reader and checked only by the same reader. No human expert has read it. The program compares the length formula of part 1 with a search through all elements of length at most 3 and computes the boundary of squares in part 2.

**What stays open.**

1. Do the Cheeger constants of finitely generated groups take continuum many values? The conjecture was meant to give this too. By part 2 it cannot be used as it stands. *Answered later on the same day by another method:* they fill a whole interval ([page](cheeger-constants-fill-an-interval.md)).
2. For which generating sets is the inequality strict? For the Cheeger constant it is strict if `S` itself contains generators of a nonamenable subgroup of `N` (proof page).
