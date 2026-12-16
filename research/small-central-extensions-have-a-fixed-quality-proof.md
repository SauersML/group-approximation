---
rg: 2
id: small-central-extensions-have-a-fixed-quality-proof
kind: route
title: Multiply an imitation of the quotient by the phase t f(e) and average over all t
target: small-central-extensions-have-a-fixed-quality
requires:
  - powers-amplify-the-error-of-matrix-imitation
---
*Preparation.* By definition `1 = f(z) = f(1) + 1`, so `f(1) = 0`. *The remark on the Gromov norm.* `f(ab) - f(a) - f(b)` depends only on the images of `a, b` in `E/<z>`, and it is, up to the sign, a real cocycle in the class of the extension. Conversely a cocycle in this class with bound `d` gives a function `f` with all properties but perhaps `f(1) = 0`; then `(f(e) - f(e^(-1)))/2` has all of them, with the same `d`. The smallest bound is attained, since bounded sets of cocycles are compact and the coboundaries are closed under pointwise limits.

*Finite von Neumann algebras instead of matrices.* As in the proof of `powers-amplify-the-error-of-matrix-imitation`, it is enough to find the unitary elements in algebras that embed in tracial ultraproducts of matrix algebras, for example in `L^infinity[-1/2, 1/2] (x) M_n` with the trace `int tr dt`: replace the interval by many equally spaced points.

**Part 1.** Let `H = E/<z>`, write `e'` for the image of `e` in `H`, and let `S` be a finite subset of `E` that contains 1. Let `S'` be its image. Let `eps > 0`, and let `v_h`, `h` in `S'`, be unitary matrices with `v_1 = 1` and errors at most `q(H) + eps`. For `e` in `S` let

`u_e(t) = e^(2 pi i t f(e)) v_(e')`, `t` in `[-1/2, 1/2]`.

So `u_1 = 1`. *Traces.* Let `y, w` be different elements of `S`. If `y'` and `w'` are different, then `|tau(u_y* u_w)| <= |tr(v_(y')* v_(w'))| <= q(H) + eps`. If `y' = w'`, then `w = y z^k` with `k` not 0, `f(w) - f(y) = k`, and `tau(u_y* u_w) = int e^(2 pi i t k) dt = 0`. *Products.* Let `y, w, yw` be in `S` and `D = f(yw) - f(y) - f(w)`. Then

`||u_y u_w - u_(yw)||_2 <= ||v_(y') v_(w') - v_(y'w')||_2 + (int |1 - e^(2 pi i t D)|^2 dt)^(1/2)`,

and the integral is

(1) `I(D) = 2 - 2 sin(pi D)/(pi D) <= (pi D)^2/3 <= (pi d)^2/3`.

**Part 2.** `z^m` is central of infinite order, and `f/m` is a height function for it: `(f/m)(e z^(mk)) = f(e)/m + k`. Its defect is `d/m`. Apply part 1.

**Part 3.** By part 2 `q(E) <= 1.82 d/m <= c`.

**Part 4.** *If `E` is hyperlinear, then `A` contains all `m`.* Let `u: E -> U(R)` be a homomorphism to the unitary group of a tracial ultraproduct of matrix algebras with `tau(u(e)) = 0` for `e` not 1. For `eps > 0` let `p` be the spectral projection of `u(z^m)` for the arc of the points of the circle at distance at most `eps` from 1. It commutes with all `u(e)`, and it is not 0, as the moments of `u(z^m)` are those of the uniform measure on the circle. If `e` is not in `<z^m>`, then `tau(u(e) p) = 0`, because `p` is a limit in 2-norm of linear combinations of the `u(z^(mk))`. So `e -> u(e)p` is a homomorphism to the unitary group of `pRp` (an ultraproduct of matrix algebras again, with the trace `tau/tau(p)`), with trace 0 for `e` outside `<z^m>`, and with `||u(z^m)p - p|| <= eps`. An ultraproduct for `eps -> 0` gives a homomorphism that is trivial on `<z^m>` and has trace 0 outside. So `E/<z^m>` is hyperlinear.

*Divisors.* If `m` is in `A` and `r` divides `m`, then `r` is in `A`. The same argument works with `E/<z^m>` for `E`, the central element `z^r` of finite order, and `p` the spectral projection for the eigenvalue 1, of trace `r/m`.

*Least common multiples.* If `a` and `b` are in `A` and `l` is their least common multiple, then the intersection of `<z^a>` and `<z^b>` is `<z^l>`, so `E/<z^l>` embeds in `E/<z^a> x E/<z^b>`, and `l` is in `A`.

*Infinitely many.* If `A` is infinite, then every finite subset of `E` is mapped injectively to `E/<z^m>` for some `m` in `A`, so `E` is hyperlinear. So if `E` is not hyperlinear and `A` is not empty, then `A` has a largest element `m_0`. All elements of `A` divide it, as their least common multiple with `m_0` is in `A`, and all divisors of `m_0` are in `A`.

**Part 5.** *The height function.* Let `Sp~` be the universal cover of `Sp(2n,R)` and `z` a generator of the kernel of `Sp~ -> Sp(2n,R)`, an infinite cyclic central subgroup. Let `l` be a Lagrangian subspace of `R^(2n)` and `mas` the Maslov index of three Lagrangian subspaces, an integer with `|mas| <= n`. Lion and Vergne (*The Weil representation, Maslov index and theta series*, 1980, part 1) construct a function `Phi: Sp~ -> Z` with

`Phi(ab) = Phi(a) + Phi(b) + mas(l, a l, ab l)` (up to the sign of `mas`),

and `Phi(z) = 4` for one of the two generators `z`. *The value 4.* Restrict to the block `SL(2,R)` that acts on the first coordinate plane, with `l` the sum of a line in this plane and a Lagrangian subspace of the rest. The inclusion is an isomorphism of fundamental groups, and `mas` is the index of the three lines in the plane, which is `1`, `-1` or `0` by their cyclic order. The path of rotations by the angle from 0 to `2 pi` goes twice around the circle of lines. Let `r_s` be the lift of the rotation by `s`, so that `r_(2 pi) = z` or its inverse. If `0 < s, s'` and `s + s' < pi`, then the three lines `l, r_s l, r_(s+s') l` are in cyclic order, so `Phi(r_(s+s')) = Phi(r_s) + Phi(r_(s'))` plus a constant sign `h`. So `Phi(r_s) + h` is additive for these `s`, with integer values, and it is 0, as `s` can be divided by any integer. So `Phi(r_s) = -h` for `0 < s < pi`. For `s = s' = pi/2` the first and the third line agree, so the index is 0, and `Phi(r_pi) = -2h`. As `r_pi` does not move the lines, `Phi(r_(2 pi)) = -4h`.

As `z` does not move `l`, and the index is 0 if two of the three subspaces agree, `Phi(a z^k) = Phi(a) + 4k`. So `f = Phi/4` is a height function on `Sp~`, and on every subgroup that contains `z`, with defect at most `n/4`.

*The quality.* Let `n = 2` and let `E` be the preimage of `Sp(4,Z)`. `E/<z^2>` is the preimage of `Sp(4,Z)` in the metaplectic double cover. Its elements are the pairs of a matrix with lower blocks `C, D` and a holomorphic square root of `det(C T + D)` on the Siegel upper half space. By the classical transformation formula (see the books on theta functions of Igusa and of Mumford) the function `theta(T) = sum_(x in Z^2) exp(pi i x^t T x)` satisfies `theta(g T)^2 = det(C T + D) theta(T)^2` for `g` in the congruence subgroup `Gamma(4)`. So `g -> (g, theta(g T)/theta(T))` embeds `Gamma(4)` in `E/<z^2>`, as a subgroup of finite index. As `Gamma(4)` is residually finite, so is `E/<z^2>`. Hence it is hyperlinear, `q(E/<z^2>) = 0`. As in part 2, `f/2` is a height function for `z^2`, with defect at most `d' = 1/4`. Part 2 gives `q(E) <= 0.4535`. A little more: replace the measure `dt` in the proof of part 1 (for `z^2` and `f/2`) by `(1 - c) dt` plus the mass `c` at the point `t = 0`. For different `y, w` with the same image in the quotient the trace is now `c`, for all others it is at most `eps`, as before. At `t = 0` there is no error from the phase. So the squares of the errors are at most `(1 - c) I(1/4)`, up to `eps`, with `I(1/4) = 2 - 8 * 2^(-1/2)/pi < 0.1994`. (`I(D)` increases with `|D|` for `|D| <= 1`.) For `c = 0.358` this is below `0.1281 < c^2 = 0.12816...`. So `q(E) <= 0.358`. QED
