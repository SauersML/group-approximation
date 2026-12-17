---
rg: 2
id: one-sided-rate-for-the-hyperfinite-factor
kind: claim
title: "Three of four generators of the hyperfinite II_1 factor can always be matched at one rate that depends only on S: for S with discrete spectrum there is φ_S that tends to infinity such that for every ergodic T and every projection p some isomorphism of the crossed products gives u_T and p φ_S-decay and puts u_S into L^∞(X)"
distinct_from:
  no-rate-for-generators-of-the-hyperfinite-factor: "That says that no rate works if a generator q of L^∞(Y) must be matched too. This says that without q one rate works for all T. There it was shown, in Theorem 2, for special T only."
  one-way-dye-theorem: "That is about orbit equivalences, and bounds one cocycle. Here the isomorphism turns the unitary of one side into a function on the other side, so it does not come from an orbit equivalence of S and T."
---

**Status, 2026-12-16.** Proved in `one-sided-rate-for-the-hyperfinite-factor-proof`. Statement and proof were written by an AI agent and read by another one, who found them correct; the changes proposed in that report are worked in. No human expert has checked them.

**In one sentence.** The matrix algebras that fill up the crossed product of an ergodic transformation `T` can always be chosen such that they come close to `u_T` and to a given projection at a speed that does not depend on `T`; what has no universal speed is only the way back, from the matrix algebras to `T`.

## Statement

Notation as in `no-rate-for-generators-of-the-hyperfinite-factor`: `M_T = L^∞(X) x_T Z`, `A_T = L^∞(X)`, the canonical unitary `u_T`, and `φ`-decay of the Fourier coefficients. All transformations are ergodic and preserve a probability measure on a standard space without atoms.

**Theorem 1.** *There are numbers `η(n) -> 0` such that for every ergodic `T` and every projection `p` in `A_T` there are matrix algebras `N_1 ⊂ N_2 ⊂ ...` in `M_T`, `N_n ≅ M_(2^n)(C)`, whose union is dense in `M_T`, with*

    dist_2(u_T, N_n)^2 <= η(n)     and     dist_2(p, N_n)^2 <= η(n)     for all n.

*Moreover the diagonal subalgebras of the `N_n` can be chosen increasing and dense in `A_T`.*

**Theorem 2.** *Let `S` be ergodic with discrete spectrum, for example an odometer or an irrational rotation. There is a nondecreasing unbounded `φ_S` such that for every ergodic `T` and every projection `p` in `A_T` there is an isomorphism `θ: M_T -> M_S` for which `θ(u_T)` and `θ(p)` have `φ_S`-decay in `M_S`, and `θ^(-1)(u_S)` lies in `A_T`.*

**The contrast.** Let `q` in `A_S` be such that `u_S` and `q` generate `M_S`. By `no-rate-for-generators-of-the-hyperfinite-factor`, for every `φ -> ∞` there is a `T` with a generating pair `u_T, p` such that no isomorphism matches all of `u_T, p, u_S, q` with `φ`-decay. So for these `S` the border is known exactly: `u_T, p, u_S` always at one rate that depends only on `S`, together with `q` at none that is fixed in advance for all `T`.

## Why it is true

Cut the orbits of `T` into words and group the words, stage by stage, into bundles that have the shape of a matrix algebra. A bundle must contain every kind of word in the right proportion. The difficulty is that it must also lie in one orbit, and the words may be distributed over the orbit in the worst way: `T` may show only one kind of word for a time that nothing known in advance can bound.

The solution is to group with hindsight. Take one very long word `w` in which the mixture is right. Cut it into pieces of length `2^d`. The pieces of `w` are balanced as a whole; the claim is that they can be split into small balanced groups. A balanced collection of pieces is a solution of finitely many linear equations in nonnegative integers, and by Dickson's lemma every solution is a sum of finitely many minimal ones. How large the minimal ones are depends on the alphabet and on `d`, but not on `w`, so not on `T`. That is the universal rate. At the last step `w` itself is one piece, so everything that was grouped lies in one orbit.

The rate that comes out is extremely slow, since minimal solutions are used again and again.

## What was known

- For each single `T` the statement without a rate is the theorem of Dye (1959) and Connes, Feldman and Weiss (1981).
- `one-way-dye-theorem` gives, for any two ergodic `S` and `T`, an orbit equivalence with one good cocycle, exactly below the logarithm. There `θ(p)` has degree 0 and `θ(u_T)` has decay, but nothing is known about `θ^(-1)(u_S)`.
- The search described in `no-rate-for-generators-of-the-hyperfinite-factor` found nothing on such rates. No separate search was made for this page.

## What is not claimed

- For `S` that do not have discrete spectrum nothing is said about `u_S`. It is open whether one rate works for `u_T` and `u_S` alone, for all pairs `S, T`; see `one-rate-for-two-unitaries-of-the-hyperfinite-factor`, with what was tried.
- The rate is not computed, and is certainly far from the best one.
- Only `u_T` and one projection (or a finite partition with a fixed number of sets) are treated. For arbitrary finite sets in the hyperfinite factor there is no such `η`: otherwise the factor of the free group on two generators, which embeds in an ultrapower of the hyperfinite factor, would be amenable.
