# The cold Ising model on the torus: polynomial time from a random ground state

At low temperature the Glauber dynamics of the Ising model is slow in general: large regions of plus and of minus block each other. The two ground states, all plus and all minus, are different starts. R. Gheissari and A. Sinclair ([arXiv:2106.11296](https://arxiv.org/abs/2106.11296), 2021) study the torus with N sites, started from all plus or all minus with probability 1/2 each. At every temperature below the critical one they bound the mixing time from this start by N^(1+o(1)) in dimension two and by a quasi-polynomial in higher dimensions. The first open problem in their section 1.4 is:

> The most immediate such extension is of course improving the quasi-polynomial bounds of Theorem 1.1 in d≥3 to polynomial, or even N^{1+o(1)} bounds.

T. Helmuth, W. Perkins and G. Regts ([arXiv:1806.11548](https://arxiv.org/abs/1806.11548), 2018, section 7.3 of the version of 2023) pose a wider problem about the algorithm that picks a ground state at random and runs the dynamics from it: to prove that it samples efficiently from the Potts model below the critical temperature, and from the hard-core model at high fugacity. For the hard-core model on expander graphs the same start is an open problem in a paper of M. Jenssen, P. Keevash and W. Perkins ([arXiv:1807.04804](https://arxiv.org/abs/1807.04804)), and Z. Chen, A. Galanis, L. A. Goldberg, W. Perkins, J. Stewart and E. Vigoda ([arXiv:1901.06653](https://arxiv.org/abs/1901.06653)) name it again as future work.

**The answer here is "polynomial" at low temperature,** in every dimension d ≥ 2, with an exponent that depends on d alone.

## The theorems

A configuration gives each site a spin, plus or minus. Its weight is exp(-b k), where k is the number of pairs of neighbours with unequal spins. Each spin is drawn anew at rate one from its conditional law, given the other spins. Distances are in total variation. One unit of time is about one update per site; Theorem 1.1 of Gheissari and Sinclair counts single updates, which gives a further factor of about N.

**The torus.** Let d ≥ 2. There are b₁ and c such that for each b ≥ b₁ there is an a > 0 with the following property. For all large n and all ε between exp(-a n) and 1, the dynamics on (ℤ/n)^d, started from all plus or all minus with probability 1/2 each, is within ε of its equilibrium at all times t ≥ (n/ε)^c.

**The box with plus outside.** Let d ≥ 2, b ≥ 2 log(128 d²) and K ≥ 0. For all large L the dynamics in the box of side L, started from all plus, is within L^(-K) of its equilibrium at all times t ≥ L^(33d + 12K + 14).

**A flat interface in dimension three.** Take the box with base {1, …, L}² that reaches from the height -p to the height q - 1, with minus outside below the height 0 and plus outside from the height 0 on. There are C, b₀ and c such that for each b ≥ b₀, all large L and all p, q between C log L and 2L, every function f of the configuration with values in [m, M] satisfies Var f ≤ L^(cb) · E(f) + L^(-60) · (M - m)². Here Var is the variance in equilibrium and E the energy (Dirichlet form) of the dynamics. This is not the answer to a printed question.

## The idea

Do not follow the dynamics from all plus. Put it between two processes that are easy to follow. It always lies above the equilibrium, because all plus is the largest start. And it lies below a process that starts with all spins frozen at plus and frees them one at a time. That process is never far from equilibrium, because freeing one spin changes the equilibrium only by a bounded factor.

**The box.**

1. *Contours.* With plus outside, a configuration is a family of contours, the closed surfaces between plus and minus. If b is large, long contours are rare.
2. *Contours can be removed one at a time.* Let each contour vanish at rate one, and let new ones appear at the rate that keeps the equilibrium. Two copies of this process approach each other at a constant rate, so it has a Poincaré inequality whose constant does not depend on the box.
3. *Back to single spins.* A contour with at most m plaquettes is removed by flipping the spins inside it in a good order, at a cost of exp(3bm). Longer contours go into an error term. This gives a weak Poincaré inequality: for each m,
   Var f ≤ |Λ|² exp(3bm) · E(f) + |Λ| exp(-(b - b₀)m) · (max f - min f)², with b₀ = log(128 d²).
4. *Free the sites one by one.* Each equilibrium is a warm start for the next one, with a density of at most 1 + exp(2db). The errors of the L^d steps add up. With m of order (log L)/b the total time is a power of L, and b cancels in the exponent.

**The torus.**

5. *The plus phase.* Call a configuration short if no connected set of plaquettes between unequal spins has m or more elements. By Peierls' argument all but a part 2d n^d exp(-m) of the equilibrium is short. A short configuration is plus or minus with small islands. This defines the plus phase G and its mirror image.
6. *The plus phase is hard to leave.* One flip leads out of G only through rare configurations. So the equilibrium conditioned on G hardly moves for a long time, and all plus stays above it.
7. *From above.* At each site the chance of a plus is at most the one in a small box with plus outside, and there the bound from steps 3 and 4 applies, now with m of order log(n/ε)/b. In G each site lies in a small region with plus all around it, so its chance of a plus is almost as large as in that box. Two ordered laws whose chances at each site almost agree are close to each other.
8. *Symmetry.* The same holds for all minus and the mirror image of G, and the equilibrium is almost the mean of the two.

**The flat interface.** The variance of f is the mean of its variance given the interface, which is treated as in steps 2 and 3, plus the variance of its conditional mean, which depends on the interface alone. The interface is described by Dobrushin's walls, the places where it is not flat; walls that are close to each other form groups. A group with many additional plaquettes is rare, and groups far from each other hardly influence each other, so removing whole groups one at a time gives a Poincaré inequality as in step 2. A group is removed by single flips: the columns over it are first made regular and then lowered to the height 0 one after the other, so that additional plaquettes arise only near the group or along a part of one row. For a typical interface there are at most of order log L of them, so along the path the probability falls at most by a factor L^(cb). All other interfaces together have a probability below a high power of 1/L if b is large, and they go into the error term with the long contours.

## What this builds on

**What was known.**

* *Dimension two.* Gheissari and Sinclair have N^(1+o(1)) on the torus at every temperature below the critical one. S. Ganguly and R. Gheissari ([arXiv:2611.31180](https://arxiv.org/abs/2611.31180)) have a polynomial bound with plus outside, from all plus in every domain (Lemma 3.9) and from the worst start in a square (Theorem 1.1), again at every temperature below the critical one. At low temperature, for the box with plus outside and the start from all plus, F. Martinelli and F. L. Toninelli ([arXiv:0905.3040](https://arxiv.org/abs/0905.3040), Corollary 1.9) have convergence already after the time exp(c (log L)^ε), for every ε > 0. So in dimension two the box theorem here adds only the explicit range of b and the rate L^(-K).
* *Dimension three and higher.* Gheissari and Sinclair have N^O((log N)^(d-1)) at every temperature below the critical one, and exp(C (log N)^(d-2) log log N) at low temperature (Remark 3.6). For d = 3 the latter is N^O(log log N), so what is removed here is the factor log log N in the exponent. The first version of their paper stated bounds of order N log N, for this start on the torus (Theorem 1.1) and for the box with plus outside, started from all plus (Theorem 1.5, for d ≥ 3 at low temperature). In the later versions the torus has the bounds given here, and the statement about the box does not appear.
* *The worst start.* For the box with plus outside, in dimension three and higher and at low temperature, the best bound we found is that of N. Sugimine (J. Math. Kyoto Univ. 42, 2002, 751–788, Theorem 1.1): the spectral gap is at least exp(-C L^(d-2) (log L)²) up to a constant factor. Whether a power of L is enough from every start is open, and it is not answered here.
* *Updates of whole blocks.* T. Bergamaschi, R. Gheissari and Y. Liu ([arXiv:2507.10976](https://arxiv.org/abs/2507.10976)) show that a dynamics that updates blocks of polylogarithmic size, started from a ground state, mixes in polylogarithmic time.
* *Other algorithms* sample this model in polynomial time at low temperature, for instance those of Helmuth, Perkins and Regts. The theorems here are about the dynamics that updates one spin at a time.
* *Interfaces.* For the SOS surface, a simpler model of an interface in dimension three, P. Caputo, E. Lubetzky, F. Martinelli, A. Sly and F. L. Toninelli ([arXiv:1205.6884](https://arxiv.org/abs/1205.6884), Theorem 3) bound the mixing time from the worst start by exp(L^(1/2+o(1))), at low temperature and without a floor, and they expect a polynomial. That is not answered here: the inequality for the flat interface is about the Ising model, and it has an error term.

**Whose ideas these are.**

* The plan of steps 3 and 4, adding the sites one by one with a weak Poincaré inequality at each step, is that of Ganguly and Gheissari (Lemmas 3.2 and 3.9). They prove the inequality by cut-width in dimension two; here it comes from contours.
* The plan for the torus, steps 5 to 8, is that of Gheissari and Sinclair (section 1.1): a phase that is hard to leave, little influence of distant spins within the phase (they call it weak spatial mixing within a phase, and prove it at every temperature below the critical one), comparison with a small box with plus outside, and the equilibrium as almost the mean of the two phases. For the box their Theorem 3.1 needs only a bound from all plus, and they put in known bounds from the worst start. Here such a bound from all plus is proved, and the property within the phase is proved from contours. The bound does not give the exponential rate at all times that their condition (3.1) asks for, but the proof needs it only at one time. P. Smolarova's thesis *Rapid mixing beyond worst-case initialisation* (Oxford 2026, [doi:10.5287/ora-6r9mxqbob](https://doi.org/10.5287/ora-6r9mxqbob)) turns their method into a general criterion for monotone models (Theorem 1.5 and Section 3.1.3) and applies it to random graphs.
* Step 3, from objects that are removed as a whole back to single spins, has a model in the paper of Chen and others named above (sections 5.1 to 5.3), for expander graphs. J. Stewart (*Randomised algorithms for low temperature spin systems*, thesis, Oxford 2022, Theorem 7.2.4) has a Markov chain for ℤ^d with one colour outside that samples in polynomial time; it adds and removes whole contours.
* Contours and the bound for long ones go back to R. Peierls. A process in which contours appear and vanish, and which approaches its equilibrium at an exponential rate, is studied by R. Fernández, P. A. Ferrari and N. L. Garcia ([arXiv:math/9806131](https://arxiv.org/abs/math/9806131)). Step 2 uses the contraction method of M.-F. Chen and the path coupling of R. Bubley and M. Dyer. Weak Poincaré inequalities are due to M. Röckner and F.-Y. Wang (2001).
* The comparisons use the inequalities of C. Fortuin, P. Kasteleyn and J. Ginibre and of R. Holley; Mathlib has both.
* The form of the inequality for the flat interface is that of Lemma 2.2 of Ganguly and Gheissari, a weak Poincaré inequality in dimension two, where the interface is diagonal.
* Walls, their groups and the use of the cluster expansion for the law of an interface are due to R. L. Dobrushin (Theory Probab. Appl. 17, 1972, 582–600), who showed in this way that the interface is flat at low temperature in dimension three. Sugimine's paper named above already uses walls for the dynamics. The condition for the cluster expansion has the form of the one of R. Kotecký and D. Preiss (Comm. Math. Phys. 103, 1986, 491–498).
* Comparison along paths for Markov chains goes back to M. Jerrum and A. Sinclair and to P. Diaconis and D. Stroock (Ann. Appl. Probab. 1, 1991, 36–61).
* Lean 4 and Mathlib, with the work of all their contributors.

Sugimine's paper and Stewart's thesis were read in part; the other works named here without a link were not opened for this text. We claim no approval by anybody cited here.

## What can be used elsewhere

* `FiniteMarkov.variance_le_of_family`: a Poincaré inequality for a random finite family of objects that are removed one at a time, if one more object changes the birth rates of the others only little.
* `FiniteMarkov.WeakPoincare.tv_push_le`: if Var f ≤ α E(f) + δ (max f - min f)² for all f, and a start has density at most B, then the distance from equilibrium at time t is at most B (exp(-t/α) + √δ).
* `FiniteMarkov.tv_push_conditioned_le`: started from the equilibrium conditioned on A, a reversible chain is at time t within t · flux(A) / μ(A) of that law.
* `LinkedSets.card_linked_le`: in a graph with degrees at most Δ, at most (3Δ)^n connected sets with n vertices contain a given vertex.

## What is not covered

The theorems need low temperature and do not reach the critical one. They give no bound N^(1+o(1)), they say nothing about other starts, and on the torus they do not cover errors below exp(-a n); the algorithm of Helmuth, Perkins and Regts on the torus (Theorem 1.3) has a range of the same form. Models other than Ising are not treated. The inequality for the flat interface has an error term, so it is no bound for the spectral gap, and it gives fast convergence only from a start whose density with respect to the equilibrium is well below L^30.

AI agents, directed by Sauers, found and formalized the argument and wrote this text. The AI systems used are not named here. No human expert has checked this work.

Released under the Apache License 2.0.
