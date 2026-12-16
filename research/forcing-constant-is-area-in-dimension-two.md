---
rg: 2
id: forcing-constant-is-area-in-dimension-two
kind: claim
title: "The best constant C in 'the error of permutations at w is at most C times their error at the relators' is mn for the loop [a^m,b^n] in Z^2 and grows exponentially in BS(1,m): a lower bound by cells of the filling, for two-dimensional groups with little second homology in finite covers"
distinct_from:
  sofic-radical-linear-action-criterion: "That says for which words w a finite constant exists. This computes the constant for words that are trivial in the group."
  hs-dehn-modulus-bounded-by-dehn-function: "That is the upper bound by the area, for unitary matrices. This is a lower bound by an area, for permutations, in dimension two."
  bs14-strict-hs-dehn-separation: "That bounds the error at w by the length of w times an unspecified function of the error at the relators. This is about the best factor in a linear bound, and shows that for the same groups it grows exponentially."
---

**Definition.** Let `X` be a finite set of letters, `F` the free group on `X` and `R` a finite subset of `F`. For permutations `s = (s_x)` of a finite set, one for each letter, let `d(u,s)` be the fraction of points moved by the word `u` evaluated at `s`. The *forcing constant* `A_R(w)` of a word `w` is the least `C` in `[0, infinity]` such that

`d(w,s) <= C * max over r in R of d(r,s)`

for all finite sets and all choices of permutations. If `A_R(w)` is finite, we say that `R` *forces* `w`.

**What is known.** By `sofic-radical-linear-action-criterion`, `R` forces `w` if and only if `w` becomes trivial in every sofic quotient of `G = <X | R>`. So a finitely presented group is not sofic if and only if some word that is not trivial in `G` is forced. If `w` is trivial in `G`, then `A_R(w) <= Area(w)`, the least number of conjugates of relators and their inverses with product `w`.

**Theorem.** Let `G = <X | R>` be a finite presentation whose presentation complex `K` is aspherical. Let `p` be a prime, and let `L_1, L_2, ...` be normal subgroups of finite index in `G` such that every `g != 1` lies in only finitely many of them and

`dim H_2(L_i; F_p) / [G : L_i] -> 0`.

Let `w` be a word that is trivial in `G`. The loop that `w` describes in the universal cover of `K`, starting at a fixed vertex, bounds exactly one cellular 2-chain with coefficients in `F_p`. For `r` in `R` let `a_r(w)` be the number of lifts of the cell of `r` that occur in this chain with a nonzero coefficient. Then

`max over r of a_r(w) <= A_R(w) <= Area(w)`.

**Examples.**
1. `Z^2 = <a,b | [a,b]>` and `w = [a^m,b^n]`: both bounds are `mn`, so `A(w) = mn`.
2. `BS(1,m) = <a,t | t a t^-1 = a^m>`, `m >= 2`, and `w_n = [t^n a t^-n, a]`, a word of length `4n + 4`: `A(w_n) = 2(m^n - 1)/(m - 1)`. So the forcing constant grows exponentially in the length.
3. The standard presentation of the fundamental group of a closed orientable surface of genus at least 1.

**What it does not say.** The lower bound counts cells of one relator, without multiplicity, and it can be far below the area. In `Z^2` take `w = [a,b]^k`. A power of a relator moves no more points than the relator, so `A(w) = 1`, while the area is `k`. In general `A_R(w)` is at most the least number of conjugates of *powers* of relators with product `w`. The condition on `H_2` is needed for this proof: it fails for `F_2 x F_2`, for example, whose finite covers have many 2-cycles.

**Meaning.** For the words in the examples, finite models are no better at filling a loop than the group itself. A finitely presented group is nonsofic exactly when finite models fill a loop that the group does not fill at all. In between there may be groups in which finite models fill the loops that are trivial in `G` at a much lower price than the group does. To make this precise, let `A(n)` be the largest `A_R(w)` for trivial words of length at most `n`. It is at most the Dehn function. In example 1 it grows like the Dehn function, in example 2 both are exponential. In dimension three and higher `A(n)` can grow more slowly than the Dehn function: it is linear for `L x Z`, with `L` an infinite, residually finite hyperbolic group with property (T), while the Dehn function is quadratic (`finite-models-fill-loops-below-the-dehn-function`). If every almost-action of `G` with error `e` at the relators is within `C e` of an action, then `A(n) <= C' n`.

**For unitary matrices** the same examples give a lower bound with a square root: for permutation matrices the square of the normalized Hilbert--Schmidt norm of `u - 1` is `2 d(u)`. So the modulus `F_G` of `hs-dehn-modulus-bounded-by-dehn-function` satisfies `F_G(|w|) >= sqrt(max a_r(w))`. In particular `F` is exponential for `BS(1,4)`.

**Sources.** No novelty is claimed for the method: shifting by a cochain on a finite cover is the standard link between permutation models and cocycles, see M. Chapman and A. Lubotzky, *Stability of homomorphisms, coverings and cocycles* I and II, https://arxiv.org/abs/2310.17474 and https://arxiv.org/abs/2311.06706. For abelian groups the rate of stability is studied by O. Becker and J. Mosheiff, https://arxiv.org/abs/1811.00578; H. Bradford, https://arxiv.org/abs/2604.14903, builds stable groups with arbitrarily poor stability. Searches on 2026-12-16 (web; topic words "Dehn function", "Hamming distance", "stability of presentations", "stability rate", "Baumslag-Solitar") found no statement of this theorem; only excerpts of these papers were read.
