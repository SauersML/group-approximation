---
rg: 2
id: multiple-averages-over-spheres-in-hyperbolic-groups
kind: claim
title: Multiple averages of commuting actions over the spheres of a hyperbolic group converge in L², and under weak mixing the limit is the product of the integrals
distinct_from:
  multiple-averages-converge-for-every-countable-group: that is about averages along random walks, for every countable group; this is about averages over the spheres of a word metric, and it is deduced from that theorem.
---
Let `Γ` be an infinite group with a finite symmetric generating set `S`, and let `S(n)` be the set of elements of word length `n`. Let `T_1, ..., T_k` be commuting measure-preserving actions of `Γ` on a probability space `(X, μ)`, let `f_1, ..., f_k` be bounded measurable functions, and let

    u(g) = T_1^g f_1 · T_1^g T_2^g f_2 · ... · T_1^g T_2^g ... T_k^g f_k,        g ∈ Γ,

with the conventions of the page `multiple-averages-converge-for-every-countable-group`.

**Theorem.** Let `Γ` be word hyperbolic.

(a) For every `h ∈ Γ` the averages `(1/N) Σ_{n=1}^N |S(n)|^{-1} Σ_{g ∈ S(n)} u(hg)` converge in `L²(X, μ)` for `N -> ∞`.

(b) Suppose that `T_{i+1}^g T_{i+2}^g ... T_j^g` is a weakly mixing action for all `0 <= i < j <= k`. Then the limit is the constant `∫f_1 dμ · ... · ∫f_k dμ`.

The proof of (a) uses only two properties of `(Γ, S)`: it is a Markov group, and `|S(n)| <= Cρ^n` with `ρ = lim |S(n)|^{1/n}`. It says nothing about Markov groups whose spheres have size about `n^j ρ^n` with `j >= 1`.

**The limit depends on the generating set.** Without weak mixing the limit need not be the function `F` that all random walks give, not even for `k = 1`. Let `Γ = F_2 × {1, z}` with `S = {a, a^{-1}, b, b^{-1}, z}`. Let `z` exchange the two points of `X = {1, -1}`, let `F_2` act trivially, and let `f(x) = x`. For `n >= 2` the sphere `S(n)` has `4·3^{n-1}` elements in `F_2` and `4·3^{n-2}` elements in `F_2 z`. So the average of `T^g f` over `S(n)` is `f/2`, and the limit in (a) is `f/2`. It is not invariant under `z`. The action is ergodic, so `F = ∫f dμ = 0`.

**Status.** Proved by hand on 2026-12-16, on the page `multiple-averages-over-spheres-in-hyperbolic-groups-proof`, from Theorems A and D of `multiple-averages-converge-for-every-countable-group`. One reader has checked every step; the review is in `research-reviews/`. No human expert has reviewed it.

**What was known.**
- `k = 1`: A. Bufetov, M. Khristoforov and A. Klimenko (arXiv:1101.5459) proved (a) for all Markov groups, also pointwise for bounded functions. M. Pollicott and R. Sharp gave a short proof for hyperbolic groups with the weights `ρ^{-n}`. Pointwise convergence in `L^p`, `p > 1`, is due to A. Bufetov and A. Klimenko (*Maximal inequality and ergodic theorems for Markov groups*, Proc. Steklov Inst. 277 (2012), 27-42); see also L. Bowen and A. Nevo (arXiv:1303.4109). K. Fujiwara and A. Nevo identified the limit for exponentially mixing actions. L. Bowen (arXiv:0712.4158, Theorem 1.1) found the limit for actions on finite spaces, for averages over the spheres and over a transversal of a certain subgroup of finite index.
- All `k`: A. M. Mesón and F. Vericat (*On the convergence of spherical multiergodic averages for Markov action groups*, Applied Sciences 17 (2015), 62-74) state convergence in `L²` for all finitely generated Markov groups as their Theorem 1.1. They use the method of M. Walsh. The proof here is another one, for a smaller class of groups.
- The method: the reduction from spheres to a random walk, by cutting at the returns to a vertex of the automaton, is due to I. Gekhtman, S. Taylor and G. Tiozzo (*Equidistribution of hyperbolic groups in homogeneous spaces*, arXiv:2209.06776). They used it for `k = 1` on homogeneous spaces, for every starting point, and identified the limit there; for the parts outside the maximal components they follow Pollicott and Sharp. That the loops at one vertex fill the group up to finite sets is called thickness there; it is also in the proof of Lemma 4.6 of S. Gouëzel, F. Mathéus and F. Maucourant (arXiv:1501.05082). What we add are the multiple averages.

We found no earlier place where the limit in (b) is identified for `k >= 2`. This is not a priority claim.
