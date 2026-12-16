---
rg: 2
id: delignes-group-forgets-the-entropy-of-the-lagrangians
kind: claim
title: "The least forgetting per move of Deligne's group in genus g at least 5 is g + 1 times the sum of the positive Lyapunov exponents, which is the entropy of the space of Lagrangian subspaces, for walks in which the first exponent dominates"
distinct_from:
  forgetting-is-the-exponent-of-a-random-traveller: "That says what the forgetting rate F counts, for every group. There no value is computed for a group that is not sofic. This computes one."
  thom-deligne-extensions-nonsofic-in-genus-at-least-5: "That says that these groups are not sofic, so F > 0. This computes the number."
---
**The group.** `E_g` is the inverse image of `Sp(2g,Z)` in the universal cover of `G = Sp(2g,R)`: Deligne's extension of `Sp(2g,Z)` by an infinite cyclic central subgroup. For `g >= 5` it is not sofic (Thom, a preprint: `thom-deligne-extensions-nonsofic-in-genus-at-least-5`).

**The number.** Let `mu` be a probability on a countable group whose support generates it as a semigroup. `F(.,mu)` is the least entropy that finite machines must lose per move if they follow the group better and better while random elements come in with the law `mu`. This is the definition of `finite-machines-follow-every-group-but-must-forget`; here the support may be infinite, see section 0 of the proof.

**The exponents.** `mu` has a *finite first moment* if the mean of `log |s|` is finite, where `|s|` is the norm of the image of `s` in `Sp(2g,Z)`. Then the random products `s_n ... s_1` have Lyapunov exponents `l_1 >= ... >= l_g >= 0`: the `i`-th longest axis of the image of a ball grows like `e^(l_i n)`. Let

    h_k = (2g + 1 - k) (l_1 + ... + l_k),        k = 1, ..., g.

We call `mu` a *Furstenberg measure* if its image on `Sp(2g,Z)` has full support and a finite first moment, and the Poisson boundary of the image walk is `G/P`, the space of full isotropic flags, with the probability that is invariant under a maximal compact subgroup.

**Theorem.** Let `g >= 5`.

1. *(From above.)* `F(E_g,mu) <= (g+1)(l_1 + ... + l_g)` for every `mu` with finite first moment, also if its support is finite.
2. *(From below.)* `F(E_g,mu) >= min(h_1, ..., h_g)` for every Furstenberg measure `mu`.
3. *(The value.)* So if `h_g` is the smallest of the numbers `h_k`, then

        F(E_g, mu)  =  (g + 1) (l_1 + l_2 + ... + l_g).

   There are such Furstenberg measures, with finite entropy, and for them `F/h` comes as close as one likes to `(g+1)/(2g)`, where `h` is the entropy of the walk; for the measures constructed here `h = 2g l_1 + (2g-2) l_2 + ... + 2 l_g`.

Part 2 rests on Thom's theorem and on a theorem of Boutonnet and Houdayer (Publ. Math. IHES 133 (2021), [arXiv:1908.07812](https://arxiv.org/abs/1908.07812), Theorem B; after Nevo and Zimmer). Part 1 rests on nothing of this kind.

**A principle behind part 2.** *If a countable group is not sofic, then `F` is at least the infimum of the Furstenberg entropies of its ergodic stationary actions that do not preserve the measure.* So wherever a rigidity theorem describes such actions, as for lattices in higher rank, `F` is at least the smallest of a few explicit numbers.

**In plain words.** Deligne's group cannot be followed by finite machines that never forget. How much must they forget? The random walk of the group moves the Lagrangian subspaces of a symplectic space. (A Lagrangian subspace is a largest one on which the symplectic form vanishes; for `g = 1` these are the lines in the plane.) How much does one step of the walk say about where such a subspace will end up? For the walks of part 3 this amount is what a machine must forget per move, and it need not forget more. If the first exponent is much larger than the others, this is a little more than half of the entropy of the walk.

**Why the Lagrangian subspaces.** The bad part of Deligne's group is hidden in its centre. Over the stabilizer of a Lagrangian subspace the extension is almost split, and nothing bad is left: this stabilizer is residually finite. So a machine can give up the position among the rational Lagrangian subspaces again and again, and be exact in everything else. For the walks of part 3 no cheaper way is possible: every ergodic stationary action that does not preserve its measure has some space of isotropic subspaces as a factor, by the rigidity theorem, and among these the Lagrangian subspaces are the cheapest.

**Prediction first.** The value was put on `main` as a prediction before a proof was written: commit 4b7a25936, 16 December 2026, 11:15. The proof followed the two reasons given there. Two hypotheses are stronger than in the prediction, because the rigidity theorem is stated for them. There the measure on the flag space could be any measure in the natural class; here it is the one that is invariant under a maximal compact subgroup. There the support of `mu` had only to generate `E_g`; here its image must also be all of `Sp(2g,Z)`.

**What stays open.**

- *(Prediction 2 of the same page.)* For every Furstenberg measure `F(E_g,mu)` should be the smallest of those `h_k` for which `E_(g-k)` is sofic. That it is not larger is shown in section 5 of the proof. For the other half one has to show that a limit of machines over the space of isotropic `k`-spaces makes `E_(g-k)` sofic.
- *Walks with finite support.* Part 1 holds for them, but the lower bound of part 2, and with it the equation of part 3, fails for some of them: there are walks with finite support and bounded entropy for which `l_1`, and so every `h_k`, is as large as one likes, and `F` is at most the entropy (section 6 of the proof; for `SL(d)` compare Kaimanovich and Le Prince, [arXiv:0807.1015](https://arxiv.org/abs/0807.1015)). We have not checked whether `h_g` is the smallest of the `h_k` for these walks. A candidate for the right value is the Furstenberg entropy of the stationary measure on the space of Lagrangian subspaces, if it is the smallest among the spaces of isotropic `k`-dimensional subspaces. The rigidity theorem is known only for Furstenberg measures, and these have infinite support.

**What is not claimed.** This is a value for one law of the walk at a time, not for a generating set. We found no earlier exact value of a number of this kind for a group that is not sofic; the search was short.
