---
rg: 2
id: group-containing-its-own-mitosis-excludes-mf-proof
kind: route
title: "Take the largest quiet family of matrices, make it quieter on the copy for free, double it with the switch, and move it back"
target: group-containing-its-own-mitosis-excludes-mf
requires:
  - own-mitosis-has-displacement-zero-on-the-copy
---

Sections 1 to 5 prove the theorem. Sections 6 and 7 are the addition.

## 1. Preparation

Let `S` be a finite symmetric set of generators of `A`. Suppose that `c^` doesn't tend to 1. As `c^2 = 1`, the spectrum of `c^` lies near 1 and -1; pass to a subsequence for which -1 occurs. The spectral projection of `c^` near -1 commutes with each `g^` up to `o(1)`, since `c` is central. Cut to it and correct to unitary matrices. So we may assume `c^ = -1`. Replace `y^` by a self-adjoint unitary matrix `Y` near it, and put `X = (x^ - Y x^ Y)/2`. Then `Y X = -X Y` and `||X|| <= 1` hold exactly, and `||X - x^|| -> 0`, since `y x = c x y`.

Let `n` be the size of the matrices, `H = M_n` with the Hilbert-Schmidt norm `|.|` (not normalized), and `F_g(u) = g^ u g^*`. Here `F_y` is conjugation by `Y`. For operators on `H` let `||.||` be the operator norm. Write `X` also for left multiplication by `X` on `H`. Then `F_y X = -X F_y` exactly.

*All these corrections are made now, before the number `e` is chosen.* The following errors tend to 0: `||F_(gk) - F_g F_k||` for each pair `g, k` in `G`; `||X - x^||` and `||Y - y^||`; the commutators of `X` and of `F_y` with `F_f` for `f` in `h(S)`; and `||F_t F_g F_t^-1 - F_(h(g))||` for `g` in `S`. They are countably many.

## 2. Quiet families

A *family* is a linear map `Z: K -> H` from a Hilbert space `K` with `||Z|| <= 1`. Its *size* is `|Z|^2`, the square of its Hilbert-Schmidt norm. For a finite subset `T` of `G` its *`T`-energy* is the sum of `|F_g Z - Z|^2` over `g` in `T`. For `e > 0` let `M(e)` be the supremum of `|Z|^2` over all families with `S`-energy at most `e^2 |Z|^2`.

**Here finite size is used:** `1 <= M(e) <= n^2`. The first holds because of the family that consists of the matrix `1/sqrt(n)`, the second since `|Z|^2 <= dim H`.

Let `e` tend to 0 so slowly along the sequence that every error named above is `o(e)`. For each `n` take a family `Z` with `S`-energy at most `e^2 |Z|^2` and `|Z|^2 >= 0.9 M(e)`.

## 3. Quieter on `L` for free

Put `b(g) = (F_g Z - Z) / (e |Z|)` for `g` in `A`. The bound on the `S`-energy says that the sum of `|b(s)|^2` over `s` in `S` is at most 1. So `|b(g)|` is at most the word length of `g`, plus `o(1)`. As `|TZ| <= ||T|| |Z|`,

    |b(gk) - b(g) - F_g b(k)|  <=  ||F_(gk) - F_g F_k|| / e  ->  0.

So in an ultraproduct of the spaces of Hilbert-Schmidt operators `K -> H` the `F_g` become a unitary representation of `A` and `b` a cocycle. Together they are an affine isometric action of `A`, and the orbit of `0` consists of the `b(g)`. By the lemma, with `B = A` and `T = h(S)`, there is a finite convex combination `w = sum m_i b(g_i)`, `g_i` in `A`, for which the sum of the squares of its displacements under `h(S)` is at most `1/5`.

Go back to matrices and put `Z' = sum m_i F_(g_i) Z`. The displacement of `w` under `f` corresponds to `(F_f Z' - Z') / (e|Z|)`. The `m_i` and `g_i` are finitely many and don't depend on `n`. So for almost all `n` in the sense of the ultrafilter (one large `n` would be enough)

- `||Z'|| <= 1`, as `Z'` is a convex combination of contractions;
- `|Z' - Z| <= C e |Z|`, where `C` doesn't depend on `n`;
- the `h(S)`-energy of `Z'` is at most `e^2 |Z|^2 / 4`.

## 4. Doubling

Let `P = (1 + F_y)/2`, a projection. As `y` lies in `A`, `|F_y Z' - Z'| = O(e)|Z|`, so `|P Z' - Z'| = O(e)|Z|`. Put

    Z'': K + K -> H,      Z''(k_1, k_2) = P Z' k_1 + X P Z' k_2.

`X P = (1 - P) X`, so the two parts have ranges at right angles, and `||Z''|| <= 1`. As `X` is `o(1)`-close to a unitary operator, `|Z''|^2 = (2 - o(1)) |Z|^2`.

Let `f` be in `h(S)`. `F_f` commutes with `P` and `X` up to `o(e)` in operator norm, so each of the two parts is moved by at most `|F_f Z' - Z'| + o(e)|Z|`. As `|F_f Z' - Z'| <= e|Z|`, the squares change by `o(e^2)|Z|^2`. So the `h(S)`-energy of `Z''` is at most `(1/2 + o(1)) e^2 |Z|^2`, and this is less than `e^2 |Z''|^2`.

## 5. Back

Put `W = F_t^-1 Z''`, a family of the same size. `F_t F_g F_t^-1` is `F_(h(g))` up to `o(e)`, so the `S`-energy of `W` is the `h(S)`-energy of `Z''` up to `o(e^2)|Z|^2`, and it is below `e^2 |W|^2`. Hence

    M(e)  >=  |W|^2  >=  (2 - o(1)) |Z|^2  >=  (1.8 - o(1)) M(e),

a contradiction, as `M(e) >= 1`. This proves the theorem.

## 6. Addition: `c` of any finite order, `y` of any order

Only sections 1 and 4 change. Now `c^` has eigenvalues near a root of unity `z != 1` all along a subsequence. Cut to them, so that `c^ = z`. Don't change `y^` and `x^`, and let `X` be left multiplication by `x^`, a unitary operator. From `y x = c x y` we get `F_y X - z X F_y -> 0`.

Choose continuous functions `p, q` from the unit circle to `[0,1]` with `p = 1` near 1, `p q = 0`, and `q(z w) = 1` whenever `p(w) != 0`: let `p` live on a short arc around 1, and let `q` be 1 on this arc turned by `z`. Put `P = p(F_y)` and `R = q(F_y)`. Then `P R = 0`, `P` and `R` commute with `F_f` up to `o(1)` for `f` in `h(S)`, and `R X P = X q(z F_y) p(F_y) + o(1) = X P + o(1)`. Put these errors on the list before `e` is chosen.

In section 4 take `Z''(k_1, k_2) = P Z' k_1 + R X P Z' k_2`. The ranges are at right angles as `P R = 0`. There is a number `C'` with `1 - p(w) <= C' |w - 1|` on the circle, so `|P Z' - Z'| = O(e)|Z|` as before. The rest is unchanged.

## 7. Addition: every such `A` lies in a group that isn't MF

Let `A` be nontrivial and finitely generated with `Hom(A, R) = 0`, containing its own mitosis.

*There is `y` in `s L s^-1` that isn't in `L`.* Otherwise `s L s^-1` lies in `L` and commutes with `L`. So `s L s^-1` is abelian, and so is `A`, which is isomorphic to it. Then `d l d^-1 = l` and `s l s^-1 = l`, so `l = l^2` for all `l` in `L`, and `A` is trivial.

This `y` commutes with `L`. So `L` is normal in `U = L<y>`, and `U/L` is a nontrivial cyclic group. Let `c` generate a cyclic group of order `q >= 2`, where `q` divides the order of `U/L` if this is finite. There is a homomorphism `j: U -> <c>` with `j(L) = 1` and `j(y) = c`. Take `A x <c>` and add two stable letters:

- `t` with `t a t^-1 = h(a)` for `a` in `A`, and `t c = c t`;
- `x` with `x^-1 u x = j(u) u` for `u` in `U`, and `x c = c x`.

The maps `A x <c> -> L x <c>` and `u -> j(u) u` on `U x <c>` are isomorphisms, so this is an HNN extension with two letters. It contains `A x <c>`, so `c != 1`, and `c` is central. From `x^-1 y x = c y` we get `y x = c x y`, and `x` commutes with `L`. The group is generated by `A`, `t` and `x`, as `c = y x y^-1 x^-1`. The associated subgroups are finitely generated, so `G` is finitely presented if `A` is. By section 6 `G` is not MF. QED
