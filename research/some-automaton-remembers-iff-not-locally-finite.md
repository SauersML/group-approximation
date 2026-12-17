---
rg: 2
id: some-automaton-remembers-iff-not-locally-finite
kind: claim
title: "A countable group carries a probabilistic cellular automaton with positive rates and two invariant measures exactly if it is not locally finite, and one with two reversible measures exactly if some finitely generated subgroup is infinite and not virtually Z"
---

**Setting.** `G` is a countable group, `A` a finite alphabet. In a probabilistic cellular automaton with *positive rates* the letters at time `t + 1` are independent given the configuration `x` at time `t`, and the letter at `g` has law `p(· | (x(gk))_(k ∈ S))` for a finite set `S`, with all probabilities positive.

**Theorem.**
1. Some such automaton over `G` has more than one invariant measure if and only if `G` is not locally finite.
2. The following are equivalent:
   - `G` has a finitely generated infinite subgroup that is not virtually `Z`;
   - some `G`-invariant interaction of finite range, with finite values and a finite alphabet, has more than one Gibbs measure;
   - some automaton as above has more than one reversible measure.

   In this case two letters are enough, with `p(u | x)` proportional to `exp(βu Σ_(s ∈ S) x(gs))`, `u = ±1`.

So there are three kinds of groups. Locally finite groups forget. `Z`, `Q` and all other groups whose finitely generated subgroups are finite or virtually `Z`, but not all finite, have automata that remember, but none with two reversible measures. All other groups remember in equilibrium, among them all infinite finitely generated torsion groups.

**What is not shown.** The automata over groups without elements of infinite order remember under one special noise, that of an Ising model. Is there, for every group that is not locally finite, a rule that keeps a bit under *all* small noise that is independent in space and time, as Toom's rule does over `Z²` and Gács's over `Z`? For groups with a subgroup that maps onto a product of two infinite
finitely generated groups, for example Grigorchuk's, the answer is yes, see `two-infinite-directions-protect-any-automaton` and `product-quotients-are-enough-for-reliable-computation`. For the other amenable torsion groups it is open here.

**This is an assembly of known theorems.** For groups of superlinear growth it rests on Duminil-Copin, Goswami, Raoufi, Severo and Yadin, *Existence of phase transition for percolation using the Gaussian free field* (https://arxiv.org/abs/1806.07733), for `Z` on Gács, *Reliable cellular automata with self-organization* (2001, corrected version 2024,
https://arxiv.org/abs/math/0003117). For noise that is not independent see `noise-a-group-can-resist`.
