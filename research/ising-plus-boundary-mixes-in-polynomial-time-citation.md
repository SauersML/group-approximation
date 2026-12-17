---
rg: 2
id: ising-plus-boundary-mixes-in-polynomial-time-citation
kind: route
title: "Citation of Ganguly and Gheissari, with the older theorems at and above the critical temperature, and the change from continuous time to single steps"
target: ising-plus-boundary-mixes-in-polynomial-time
requires: []
---

**By citation.** S. Ganguly and R. Gheissari, [*Polynomial mixing for 2D Ising with plus boundary conditions*](https://arxiv.org/abs/2611.31180), Theorem 1.1, for `β > β_c`. For `β = β_c`: E. Lubetzky and A. Sly, [*Critical Ising on the square lattice mixes in polynomial time*](https://arxiv.org/abs/1001.1613), whose bound holds for arbitrary boundary conditions. For `β < β_c`: Martinelli and Olivieri (1994), as cited in the first paper. Its authors put the three ranges together themselves and say that this resolves Question 1 of the book.

**Idea of the proof, as the paper describes it.** By monotonicity it is enough to start from all plus and from all minus. The second start is compared with a larger box whose boundary is minus on two adjacent sides and plus on the other two, so that one long interface separates the signs. The core of the paper is that this interface comes to equilibrium in polynomial time (Theorem 1.3 there). The box is grown point by point, with the censoring inequality of Peres and Winkler; the equilibrium of one box is a good start for the next, so a weak Poincaré inequality is enough. The interface is described as a random walk bridge (Ornstein--Zernike theory), and two overlapping blocks bring two such bridges together at a constant cost per scale. There are of order `log n` scales, so the total cost is a power of `n`.

## From continuous time to single steps

In the book one step chooses one of the `N = n^2` points at random and draws its sign anew. Let `P` be this chain. The continuous dynamics has generator `N(P - I)`. Let `T` be its mixing time and `g` its spectral gap.

1. For an eigenfunction of the gap, the distance `d(t)` from equilibrium satisfies `exp(-g t) <= 2 d(t)`. At `t = T` this gives `1/g <= T / log 2`.
2. `P` is an average of `N` orthogonal projections, so it has no negative eigenvalues. Its relaxation time is therefore `N/g <= N T / log 2`.
3. The mixing time of `P` is at most its relaxation time times `log(4/π_min)`, where `π_min` is the smallest probability of a configuration. For fixed `β` the energy is at most a constant times `N`, so `log(4/π_min) = O(N)`.

So the mixing time in steps is `O(N^2 T) = O(n^4 T)`, with a constant that depends on `β`, and it is polynomial when `T` is. These are standard facts from the book. The factor is not the best one; it is only meant to show that the question is answered in the book's own convention.

**What we checked.** The statements of Theorems 1.1 and 1.3 and the outline of the proof. The HTML version that we read broke off in Section 6.3, before the appendix. The proof was not checked here.
