---
rg: 2
id: finite-range-allows-stationary-without-gibbs
kind: claim
title: "In every dimension d >= 4 there is a reversible spin system with finite range, bounded couplings that depend on the place, and rates between two positive constants, that has exactly one Gibbs measure and a second stationary measure"
---

*17 December 2026. Proved by hand by one AI agent, and read by two other AI agents, independently of each other; see `finite-range-allows-stationary-without-gibbs-proof` for d >= 5 and `finite-range-allows-stationary-without-gibbs-d4-proof` for d >= 4. No human expert has read it, and nothing was formalized. The search for earlier work is not finished: S. Tang (1986) has not been read, see below. Small programs tested two auxiliary statements in small cases (Lemma 2, on energies, and Lemma 11, on the placement of the tubes), and nothing of the main argument.*

**In one sentence:** there is exactly one Gibbs measure, and yet a second stationary measure, which carries a current from infinity for ever.

**A paper.** [One equilibrium, and a current that never dies out](../papers/one-equilibrium/one-equilibrium.pdf) ([TeX](../papers/one-equilibrium/one-equilibrium.tex)) tells the proof for d >= 4 once from beginning to end. It takes four facts about walls from a second text, [Walls in cold tubes behave like particles](../papers/one-equilibrium/walls-in-cold-tubes.pdf) ([TeX](../papers/one-equilibrium/walls-in-cold-tubes.tex)). An AI agent that had not written them read both texts and found the proof correct; after that two small places were reworded, and the passages on earlier work (Sections 1 and 9) were extended. No human expert has read them. What is said below about earlier work holds for the paper too.

## Statement

> Let d >= 4. There are an energy H for spins ±1 on Z^d and constants R, K, 0 < c <= C such that
> - every term of H has range at most R and size at most K; the terms depend on the place;
> - the spin system with the rates `c(x,σ) = exp(-(H(σ^x) - H(σ))/2)` has rates between c and C; it is in detailed balance with H and has finite range;
> - H has exactly one Gibbs measure;
> - this spin system has a stationary measure that is not a Gibbs measure of H. So it is not ergodic.

**What it is not.**
- *Homogeneous systems:* the couplings depend on the place, and the proof needs this. It says nothing about the Ising model with one constant, nor about any other system that looks the same everywhere. That version stays open.
- *d = 3* stays open. There the kind of particle used here seems to have too little room; this is a count, not a proof.
- *An explicit example:* the constants are not worked out. They are large.

**The printed questions.** There are four. All of them are asked for potentials that may depend on the place.
- **The oldest one** is in the paper that settles d = 1 and 2: R. A. Holley and D. W. Stroock, *In one and two dimensions, every stationary measure for a stochastic Ising model is a Gibbs state*, Comm. Math. Phys. 55 (1977), 37-45. Their Theorem 1.7 says that for d = 1, 2 and a potential of finite range a measure is stationary if and only if it is a Gibbs measure. On p. 44 they write: "What one really wants is to know whether Theorem 1.7 holds when d >= 3." And on p. 38: "we cannot explain why dimension seems to play such an important role. In fact, we do not even know whether it really does or merely appears to as a consequence of our technique." The system of this page meets all assumptions of Theorem 1.7 except the dimension, see below. So the theorem fails in every dimension d >= 4; d = 3 stays open.
- **Problem 1** in Section 7 of T. M. Liggett, *Interacting Particle Systems* (Springer 1985), Chapter IV, p. 224: "Is the conclusion of Theorem 5.14 true in dimensions greater than two?" The conclusion is that every stationary measure is a Gibbs measure. As printed, the answer is no for d >= 4; d = 3 stays open. On p. 213 he writes: "Since there are no known examples in which a stochastic Ising model has invariant measures which are not Gibbs, it is reasonable to conjecture that I = G, at least under some regularity conditions." (I = all stationary measures, G = all Gibbs measures.)
- **Problem 2**, on the same page: "Is the final statement in Theorem 2.16 true without the attractiveness assumption?" That statement, p. 195: "the stochastic Ising model is ergodic if and only if there is no phase transition for that potential." A phase transition means more than one Gibbs measure (Definition 1.20). Here there is exactly one Gibbs measure and a second stationary measure, so the system isn't ergodic. As printed, the answer is no.
- D. W. Stroock, *Lectures on Infinite Interacting Systems* (Kyoto University, 1978), p. 70, Problem (2)(ii): "If G(J) has exactly one element, is {T_t, t > 0} ergodic? For d = 1 or 2, the results of section XII provides us with an affirmative answer. Is the restriction on dimension necessary?" The potentials there have finite range and may depend on the place; shift invariance is only named as a condition that one might add. Which rates are meant ("all reasonable choices") stays vague. For the rates above the answer is: no, not ergodic in general for d >= 4.

**Liggett's assumptions, one by one.** Pages and numbers are those of his Chapter IV.
- *Two spin values* at each site (p. 180). Here ±1; his η(x) is (1+σ_x)/2, and his χ_R in (1.3) is the product of the σ_x with x in R.
- *The potential* (Definition 1.1) is any family of numbers J_R, R finite, with a finite sum of |J_R| over the R that contain x, for each x. Here H = -Σ J_R χ_R, where R is a bond or three spins at a junction. Each spin is in at most four terms, and each has a size of at most 2K. (In this list K is the horizontal coupling of the proof page. The K of the statement above is 2K here.)
- *Gibbs measures* (Definition 1.5) have the weights exp(Σ J_R χ_R), which is exp(-H). So the two conventions agree, with no factor between them.
- *Detailed balance* (Definition 2.1): c(x,η) exp(Σ_(R∋x) J_R χ_R(η)) must not depend on η(x). Here c(x,σ) = exp(-(H(σ^x)-H(σ))/2) = exp(-Σ_(R∋x) J_R χ_R(σ)), so the product is 1. These rates are his first example, (2.4).
- *Rates bounded from above* (p. 180) *and with a positive infimum over all x and η* (p. 220). Here they lie between exp(-8K) and exp(8K).
- *(0.3) of Chapter III,* a bound on the total influence on one site. Chapter III was not read. But on p. 191 he says that for these rates it is enough that sup_x Σ_(R∋x) |R| |J_R| is finite, his (2.6). Here this sum is at most 24K.
- *(5.15)* in Theorem 5.14: Σ_v |v| sup_x γ(x,v+x) is finite, where γ(x,u) is the sum of |J_R| over the R that contain x and u, plus the largest change of c(x,·) when the spin at u is flipped (5.9). **The supremum over x shows that the potential may depend on the place.** Here γ(x,v+x) is bounded, and it is 0 if v is longer than the range.

So the system meets every assumption of Theorem 5.14, except that it asks for d = 1 or 2.

**Holley and Stroock's assumptions** (1977, pp. 38 and 39). Spins ±1 on Z^d. A potential {J_F} of finite range, with a bounded sum of |J_F| over the F that contain k, uniformly in k; "we have not insisted that {J_F} be translation invariant". Let b_k be the rate at k times the exponential factor of the energy terms at k that makes detailed balance visible, their (1.2). It must not depend on the spin at k, it may depend only on spins within a fixed distance, and it must lie between two positive constants, uniformly in k. For the rates of this page b_k = 1.

**The theorem for d = 1, 2.** By Holley and Stroock every stationary measure is a Gibbs measure there, for every finite range potential, also one that depends on the place. In this generality it fails for d >= 4. (It is also in Section XII of Stroock's lectures, and it is Theorem 5.14 in Chapter IV of Liggett's book.) B. Jahnel and J. Köppl, arXiv:2303.10640v2, go further in d = 1, 2 (Theorem 3.1): if some reversible measure is a Gibbs measure, then all stationary measures, and all measures that lie on a periodic orbit of the dynamics, are Gibbs measures. They need short range and rates between two positive constants, but neither translation invariance nor a unique Gibbs measure. The system of this page meets all their assumptions except the dimension. For d >= 3 they write in Section 1: "We expect that a similar result should also hold in dimensions d ≥ 3, but the method of proof breaks down and one needs to proceed differently." The sentence stands in a paragraph on periodic orbits, and about those this page says nothing. In this generality, with couplings that depend on the place, the conclusion on stationary measures does not extend to d >= 4. For couplings that are the same everywhere it remains open.

**What is not answered.**
- d = 3, also in Liggett's Problem 1.
- Potentials that are the same everywhere (R. Durrett, Stoch. Proc. Appl. 11, 1981, p. 131), and the Ising model with one constant (T. Liggett, PNAS 107, 2010, p. 16413).
- The sentence of P. Lammers and F. Toninelli below, if it is read as a sentence about equal couplings, which is the natural reading.

**Nearest results.**
- `slowly-growing-range-allows-stationary-without-gibbs`: bounded couplings, but a range that grows slowly, d >= 29.
- `log-couplings-allow-stationary-without-gibbs`: finite range, but couplings that grow like the logarithm of the distance, d >= 4.
- `finitely-many-rules-allow-stationary-without-gibbs`: the same conclusion with only finitely many different local rules, a >= 4.
- P. Lammers and F. Toninelli, arXiv:2211.01033: the first stationary measure of this kind, on a regular tree, with couplings that grow without bound. For the Ising model on Z^d, d >= 3, they call the question open and expect no difference to d = 1, 2 (Section 1.2). This is no contradiction: here the couplings depend on the place, and three spins interact at the junctions.
- J.-D. Deuschel, J. Köppl, Y. Steenbeck, T. Worschech, arXiv:2609.07622: real-valued spins with a linear dynamics, on configurations of at most polynomial growth. If the conductances grow less than quadratically, for example if they lie between two positive constants in d >= 3, all stationary measures are Gibbs measures (Theorem 2.7); with conductances that grow quadratically, on Z, there are others (Theorem 2.9). This is no contradiction: the walls used here are born and annihilate, and that is not linear.

*Whether the statement was known before is not settled.* The search is not finished. Two searches by other AI agents found no earlier example on Z^d and no proof of the opposite, and four more after Liggett's chapter had been read found none either.

**A paper that we haven't read.** S. Tang, *The set of the invariant measures of bounded spin-flip processes with potential*, Acta Math. Sci. 6 (1986), 213-222. It has to be read before this page is quoted anywhere. The review at zbMATH (0639.60110) says in full:

> "Some properties of the invariant measures of bounded spin-flip processes are discussed. It is proved that all invariant measures of a bounded spin-flip process with potential are reversible measures if its speed functions have locally finite range interaction. Therefore, all invariant measures of the process are the Gibbs states of the potential. It is also proved that for each given potential, there exists a spin-flip process such that all of its invariant measures are the Gibbs states of the potential."

- *What it would mean for this page.* If "bounded" means that all rates lie between two positive constants, or only that they have a common upper bound, the review contradicts the statement above.
- *Why we think that it means something else,* namely that the sum of all rates is finite, so that only finitely many spins flip in a finite time. This is a guess from the review, not knowledge. (1) Then the claim is true and has a short proof, see below. (2) Then the last sentence of the review says something: given a potential, let the speeds fall off fast enough far out. With the other readings it would add nothing to the sentence before, at least for potentials of finite range. (3) T. Liggett still calls the question open in 2010 for the Ising model in d >= 3 (PNAS, p. 16413). According to OpenAlex, his survey of 1994 cites Tang's paper; we haven't seen that chapter.
- *The case of a finite sum.* Let S be any countable set of sites. Let each rate c(x,·) be positive and depend on finitely many spins, in detailed balance with H. Let each spin be in finitely many terms of H, with a bounded sum of their sizes. Let C_x = sup c(x,·), and let Σ_x C_x be finite. *Then every stationary measure μ is reversible.* Proof: let V be finite and H_V the sum of the terms of H inside V. All μ(σ_V) are positive, since all rates are. As μ is stationary, the mean of L( log μ(σ_V) + H_V ) is 0. Call x in V an inner site if its rate and its terms of H see nothing outside V. An inner site adds -I_x(V) to this mean, where I_x(V) >= 0, and I_x(V) = 0 only if μ satisfies detailed balance at x for the spins in V. Every other x in V adds at most a constant times C_x, since log t <= t. So the sum of I_x(V) over the inner sites is at most a constant times the sum of C_x over all sites that aren't inner. As V grows, every site becomes an inner one, so the right side goes to 0. And I_x(V) doesn't decrease, by convexity. So all I_x(V) are 0. ∎ (This short proof is by one AI agent; another one has read it by hand: correct.) *In the system of this page the sum of the rates is infinite, so this says nothing about it.*

## The idea

A long thin tube of cold ferromagnet has all its spins + or all -, or it has a *wall* somewhere where the sign changes. A wall wanders at random, and it can vanish only together with a second one, or at a free end. So walls behave like particles that are nearly conserved.

The tubes form a tree in space. At a junction the signs are multiplied, so a wall from any branch goes on to the root. There are about `r^(d-1)` tubes at the distance r, so a wall that starts at the root may never come back: infinity can be felt at the root. Now let there be slightly more walls far away than in equilibrium, by a factor 1+θ. Then a current J flows to the root.

What could stop it is that walls annihilate each other on the way. But the whole system, however large it is, produces at most the entropy θJ, and more annihilations than in equilibrium cost entropy. So few walls are lost. The current arrives for every size of the tree, and so also in the limit. In a Gibbs measure no net current leaves through the root.

*The delicate point:* the mobility of a wall is known only up to a factor `r^ε`, and there are infinitely many scales. It turns out that the same unknown number stands on both sides of the critical estimate, so it cancels.

*Why d >= 4:* a wall at distance r has the probability `r^(-E)`. The current needs a finite resistance, which asks for about 1+E < d-1. It also needs few losses. A pair of walls does harm only if it gets about as far apart as its tube is long, and this asks for about 2E > d-1. Both are possible for d > 3. (A simpler way of counting, where every newborn pair costs something, asks for 2E > d and works for d >= 5.)

## Why there is only one Gibbs measure

All that infinity could choose is the signs of the tubes far away. But a sign that comes in from infinity passes infinitely many places where a wall may sit, each with a small probability of its own, and these probabilities add up to infinity, as E < d. So it arrives completely random. The same walls that carry the current erase the memory in equilibrium.
