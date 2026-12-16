---
rg: 2
id: reduced-norm-is-continuous-at-generic-groups-proof
kind: route
title: Moments are locally constant, so the top of the spectrum and the mass at zero are semicontinuous, and semicontinuous functions are continuous on a dense G_delta set
target: reduced-norm-is-continuous-at-generic-groups
requires:
  - strong-mf-closure-class-and-soficity
  - visible-quotient-permanence-table
  - kazhdan-hyperbolic-group-with-no-sofic-quotient
  - olshanskii-g-subgroup-quotient-theorem
  - kk-witness-counterexample-locus-is-marked-closed
---

## Theorem 1

Let `f` be a matrix over `C[F]` and `a = f^* f`. Let `mu_(f,G)` be the spectral measure of `a` on `l^2(G)` with respect to the normalized trace. It lives on a compact interval `[0, c]` with `c` independent of `G`. Its `k`-th moment is the trace of `a^k`, which depends only on which of the finitely many words in `a^k` are trivial in `G`. So the moments are locally constant in `G`, and `G -> mu_(f,G)` is
continuous for weak convergence of measures.

* *Norm.* The trace is faithful, so `||f||_G^2` is the maximum of the support. `||f||_G^2 > t` means `mu_(f,G)((t, c]) > 0`, which is an open condition. So the norm is lower semicontinuous.
* *Kernel.* `dim_G ker f` is, up to the size of the matrix, `mu_(f,G)({0})`. The set `{0}` is closed, so this is upper semicontinuous.

A bounded semicontinuous real function on a complete metrizable space is continuous at all points of a dense `G_delta` set. Take the intersection over the countably many matrices `f` over the given countable field, which we may assume contains `Q(i)`. This is a dense `G_delta` subset of `X`. At its points, 2 holds, and 1 holds for `f` over `Q(i)`. For general `f` use
`| ||f||_G - ||f'||_G | <= ` the sum of the absolute values of all coefficients of `f - f'`, which does not depend on `G`. If the norms of all polynomials in a self-adjoint `f` converge, the spectra converge in the Hausdorff metric.

## Theorem 2

Let `G` be in the dense `G_delta` set of Theorem 1. Choose `G_n` in `X` with `P` and `G_n -> G`. Then 1 and 2 hold, so `G` has `P`. For the examples: under 1 and `G_n -> G`, the map `f -> (f)_n` extends to a trace-preserving embedding of `C*_r(G)` into the ultraproduct of the `C*_r(G_n)` with the limit trace. An ultraproduct of ultraproducts of members of the family is again one, for the iterated ultrafilter. This gives the second example, and the first is the case of matrix algebras. In the third example the numbers `dim_(G_n) ker f` lie in the closed set `(1/L) Z` and converge to `dim_G ker f`.

## Theorem 3

*Small cancellation.* The exponents `100n + j`, `1 <= j <= 100`, are different for all pairs `(n, j)`. Let `p` be a common beginning of two different cyclic shifts of words `r_n^(+-1)`. If one shift is positive and the other negative, `p` is empty. If `p` contained a complete syllable `a b^k a`, then `k` would determine `n` and the place in the cyclic word `r_n`, and the two shifts would be equal. So `p` contains at most one letter `a^(+-1)`. If one of the shifts comes from `r_n`, the length of `p` is at most `2(100n + 100)`, while `r_n` has length `10000n + 5150`. So all the `r_n` together satisfy `C'(1/6)`, and none is a proper power. The groups `G_I` are torsion-free.

*Homeomorphism.* By Greendlinger's lemma a nonempty reduced word that is trivial in `G_I` contains more than half of a cyclic shift of some `r_n^(+-1)` with `n` in `I`. So whether a word of length `l` is trivial depends only on the `n` in `I` with `|r_n| < 2l`, and `I -> G_I` is continuous. If `n` is not in `I`, then `r_n` is not trivial in `G_I`, because for `m != n` a common subword of `r_n` and a cyclic shift of `r_m^(+-1)` contains no complete syllable, so it is shorter than half of `r_m`. So the map is injective, and a homeomorphism onto its image `X`, which has no isolated points.

*Seeds.* For finite `I` the group `G_I` is hyperbolic and acts properly and cocompactly on a CAT(0) cube complex (Wise, *Cubulating small cancellation groups*, GAFA 14 (2004)). So it is virtually special (Agol, *The virtual Haken conjecture*, Doc. Math. 18 (2013)), and strongly MF by Gao, Kunnawalkam Elayavalli, Manzoor and Patchell, https://arxiv.org/abs/2603.24502, Corollary 1.4. The finite sets are dense, so Theorems 1 and 2 give the first two statements for almost every `I`.

*Every `I`.* By Bodart and Osin, https://arxiv.org/abs/2404.17840, Theorem 4.9, every group `G` with a `C'(1/6)` presentation on finitely many generators satisfies `||h|| <= P(r) ||h||_2` for `h` in `C[G]` supported in the ball of radius `r`, with `P(r) = (10r + 1)^3`. Let `f` be a matrix over `C[F]` with `m` columns and entries supported on words of length at most `r`, let `a = f^* f`, and let `tau_G` be the normalized trace. The entries of `a^k` are supported on words of length at most `2kr`, so

    ||f||_G^(2k) = ||a^k||_G <= m^(3/2) P(2kr) tau_G(a^(2k))^(1/2).

Let `G_n -> G` with all `G_n` of this kind. For fixed `k` the traces are eventually constant, and `tau_G(a^(2k))^(1/2) <= ||f||_G^(2k)`. So `limsup ||f||_(G_n)^2 <= (m^(3/2) P(2kr))^(1/k) ||f||_G^2`. Let `k` tend to infinity and use semicontinuity: the norms converge. For any `I` apply this to `I` intersected with `{0, ..., n}`; these groups are strongly MF, so `G_I` is strongly MF as in Theorem 2. For a general `C'(1/6)` presentation on finitely many generators use the relators of length at most `n`. These finite presentations converge to `G`, because each consequence of the relators uses only finitely many of them. They define hyperbolic groups that act properly and cocompactly on CAT(0) cube complexes by the theorem of Wise, so they are strongly MF as in *Seeds*. Relators that are proper powers are allowed; https://arxiv.org/abs/1812.09588, Section 1, reads Wise's theorem in this way, since it counts the groups `<S | w^n>` with `n >= 6` among those covered. We have not seen the text of Wise's paper. For torsion-free `G`, in particular for all `G_I`, this point does not arise.

*Finite presentations.* If `I` is infinite and `G_I` is finitely presented, finitely many of the relators suffice. So `G_I = G_J` as marked groups with `J` finite, against injectivity.

## Theorem 4

`X` is torsion-free throughout, because "`w^m = 1` implies `w = 1`" is a closed condition. A torsion-free hyperbolic group that is not cyclic is non-elementary, and so is each of its subgroups that is not cyclic; for such a subgroup `Y` we have `E(Y) = 1`.

1. The set of `G` in `X` with no nontrivial sofic quotient is open: this means that the `d` generators lie in the sofic radical, and by row 5 of `visible-quotient-permanence-table` they then lie in the sofic radicals of all marked groups close to `G`. It is dense: let `G` be torsion-free hyperbolic and not cyclic, and let `Q` be the group of `kazhdan-hyperbolic-group-with-no-sofic-quotient`. Apply
`olshanskii-g-subgroup-quotient-theorem` to `G * Q` and its subgroups `G` and `Q`. It gives a torsion-free non-elementary hyperbolic quotient `G'` that is the image of `G` and of `Q`, and in which any given finite subset of `G` stays injective. Marked by the images of the generators of `G`, it is close to `G`, and as a quotient of `Q` it has no nontrivial sofic quotient.
2. Let `u, v` be words. The condition "`u` and `v` commute in `G`, or all generators lie in the subgroup generated by `u` and `v`" is open. It is dense by the same theorem: if `u, v` do not commute in the torsion-free hyperbolic group `G`, they generate a non-elementary subgroup, and there is a torsion-free non-elementary hyperbolic quotient close to `G` that is the image of this subgroup. Intersect over all pairs of words.
A nonabelian free subgroup would contain two elements that do not commute and generate a proper subgroup of it.
3. The embedding is Theorem 2. The statement on projections is Theorem A.5 of `kk-witness-counterexample-locus-is-marked-closed`.

4. In a torsion-free hyperbolic group centralizers of nontrivial elements are cyclic. So (i) if `b != 1` commutes with `a` and `c`, then `a` and `c` commute; (ii) if `a != 1` commutes with `g a g^(-1)`, then `g` commutes with `a`, because `g` normalizes the cyclic group `C(a)`, so `g^2` centralizes it, and (i) applies. These are closed conditions, so they hold in `X`. Let `G` satisfy 1 and 2. It is nontrivial and not sofic, so it is not amenable, and by 2 every amenable subgroup `A` is abelian. Suppose that all finite intersections of conjugates of `A` are infinite. For `g` in `G` there is `a != 1` in `A` with `g a g^(-1)` in `A`, so `g` commutes with `a` by (ii) and with `A` by (i). So `A` is central, and `G` is abelian by (i), a contradiction. By Breuillard, Kalantar, Kennedy and Ozawa, https://arxiv.org/abs/1410.2518, Theorem 6.2, `G` is `C*`-simple, and by the same paper it has a unique trace.

*Hyperlinear groups.* The set of marked hyperlinear groups is closed, so if all torsion-free hyperbolic groups are hyperlinear, all groups in `X` are. Let `H` be a torsion-free hyperbolic group that is not hyperlinear, and let `N` be the intersection of the kernels of its homomorphisms to hyperlinear groups. `N` is a nontrivial normal subgroup of a torsion-free non-elementary hyperbolic group, so it is not cyclic. The set of `G` in `X` without nontrivial hyperlinear quotient is open, by row 5 for hyperlinear groups. It is dense: apply the quotient theorem to `G * H` and its subgroups `G` and `N`. The common image `G'` is torsion-free hyperbolic and close to `G`. A homomorphism from `G'` to a hyperlinear group gives one from `H`, which kills `N`; so it is trivial on the image of `N`, which is `G'`. The last sentence of Theorem 4 is Theorem 2 with 1.

## Points of continuity in the whole space

Let `G` be amenable and `G_n -> G`. Let `B` be the norm ultraproduct of the `C*_r(G_n)` along any nonprincipal ultrafilter. The generators give a unitary representation of `G` in `B`. So the limit of `||f||_(G_n)` along the ultrafilter is at most the norm of `f` in `C*(G) = C*_r(G)`, and by semicontinuity it is at least that. So the norms converge.

Let `G` be nonamenable and a limit of amenable groups `G_n`, and let `f` be 1 plus the sum of the generators and their inverses. Then `||f||_(G_n) = 2d + 1` for all `n`, and `||f||_G < 2d + 1` by Kesten.

Let `S` be a finitely presented infinite simple nonamenable group with generators `s_1, ..., s_d`, for example Thompson's group `V`. Mark `S x Z`, `Z = <t>`, by `(s_1, t), (s_2, 1), ..., (s_d, 1)`. These generate: the subgroup `H` they generate maps onto `S` and onto `Z`, and `H cap S` is normal in `S`; if it were trivial, `H` would embed in `Z`. The group is finitely presented, so all marked groups close to it are quotients by normal subgroups `N` with `N cap S = 1`. Then `N` commutes with `S`, so `N <= Z`, and the quotient is `S x Z/k` with `k` large, or `S x Z`. `C*_r(S x Z)` consists of the continuous functions from the circle to `C*_r(S)`, and for `S x Z/k` the circle is replaced by the `k`-th roots of unity. So `||f||_(S x Z/k)` is the maximum of a fixed continuous function over the `k`-th roots of unity, and it converges to `||f||_(S x Z)`. QED
