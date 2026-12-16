---
rg: 2
id: finite-targets-die-after-boundedly-many-relators-proof
kind: route
title: Random elements of a finite quotient, and when they generate it as a normal subgroup
target: finite-targets-die-after-boundedly-many-relators
requires:
  - dimension-of-a-target-bounds-its-last-map
---

**The measures for free groups.** Let `φ : F → E` be a map onto a finite group, and let `A` be the set of the `2M` letters. A random reduced word is a Markov chain on `E × A`: from `(g,a)` it goes to `(gφ(b), b)`, with `b` uniform among the `q` letters different from `a^-1`. Each state has exactly `q` predecessors, so the uniform distribution is stationary.

- *It is irreducible.* Given `(g,a)`, a target `(g',b)`, and a reduced word `w` with `gφ(w) = g'`; let `n = |E|`. Choose a letter `x` different from `a^-1` and from the inverse of the first letter of `w`. Then `x^n w` is reduced, has the same image, and may follow `a`. If its last letter is not `b^-1`, then `x^n w b^n` is reduced and ends in `b`. Otherwise choose a letter `y ≠ b, b^-1` and take `x^n w y^n b^n`. If `w` is empty, take `x ≠ a^-1, b^-1` and the word `x^n b^n`.
- *Its period is `1` or `2`.* Let `D` be the period, and let `c : E × A → Z/D` increase by `1` in each step. If `a' ≠ b^-1` and `a'' ≠ b^-1`, then `c(g,a') = c(gφ(b),b) - 1 = c(g,a'')`. Any two letters avoid some common `b^-1`, because `2M >= 4`. So `c(g,a)` depends on `g` only, and `c(gφ(b)) = c(g) + 1` for every letter `b`. With `b` and `b^-1` this gives `2 = 0` in `Z/D`.

If the period is `1`, the distribution of `φ(r)` for a random reduced word `r` of length `l` tends to the uniform one. If it is `2`, then `c` gives a map of `E` onto `Z/2` that sends every letter to `1`, and for even or odd `l` the distribution tends to the uniform one on the corresponding coset of its kernel. In both cases the mixture of the lengths `l` and `l+1` tends to the uniform distribution on `E`.

**Theorem 1.** Let `N_0` be the intersection of all normal subgroups `N` of `G` with `G/N` isomorphic to a member of `𝒮`. There are finitely many, so `E = G/N_0` is finite. It is a subdirect product of simple groups, hence a direct product `E = ∏_p (Z/p)^(n_p) × ∏_S S^(n_S)` over the members of `𝒮`: this is standard, and the maximal normal subgroups with nonabelian quotient are exactly the kernels of the projections to the nonabelian factors. The group `Q_(k,l)` has a quotient in `𝒮` exactly when
some maximal normal subgroup of `E` contains the images of all `k` elements. In the limit these images are independent and uniform in `E`. Their components in the factors `(Z/p)^(n_p)` and in the single nonabelian factors are independent. In `(Z/p)^n` the event is that `k` uniform vectors do not span; they span with probability `∏_(i=0)^(n-1) (1 - p^(i-k))`. In a nonabelian factor `S` the event is that all `k` components are trivial, with probability `|S|^-k`. ∎

**Theorem 2.** There are finitely many maps `G → H`. A nontrivial map survives exactly when some `N_i` contains all `k` elements. Let `E = G/∩N_i`. In the limit the elements are independent and uniform in `E`, and the probability that all of them lie in `∩_(i∈I) N_i` is `[G : ∩_(i∈I) N_i]^-k`. Inclusion and exclusion gives the formula. If `s >= 1`, the probability that all `k` elements lie in `N_1` is positive in the limit, so the limit is below `1`; each term with `I ≠ ∅` tends to `0` as `k → ∞`. ∎

**Theorem 3.** There are at most `|H|^M` maps `F → H`. By Lemma 1 on the route page of the prerequisite each nontrivial one kills `K` independent words with probability at most `(1-1/q)^K <= e^(-K/q)`. ∎
