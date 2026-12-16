---
rg: 2
id: copying-price-n-to-the-1-over-d-proof
kind: route
title: "Walk back one cube and let the ruler sequence cancel everything but one mark; conversely alternating groups force every action of slow growth to look at finitely many points"
target: copying-price-n-to-the-1-over-d
requires: [intrinsic-copying-price-of-a-group, copying-prices-multiply, proper-actions-make-every-copying-expensive]
---

**Notation.** `v(t)` is the exponent of 2 in a 2-adic integer `t != 0`; it is finite on `Omega`, and `Omega + 1 = Omega`. `Alt(6)` acts on the lanes. For a subset `P` of `Omega^d` and `pi` in `Alt(6)` let `pi_P` be the permutation `(x,l) -> (x, pi(l))` for `x` in `P`, and the identity for other `x`. We write `pi` for `pi_P` with `P = Omega^d`. Let `P_(i,j) = {x : v(x_i) = j mod 3}`. The generating set `S` of `A = A_d` consists of all `pi`, all `pi_(P_(i,j))`, and `m_i : (x,1) -> (x+e_i,1), (x,2) -> (x-e_i,2)`, other lanes fixed. In a product `ab` the factor `b` acts first. `|a|` is the word length for `S`. On `X` we use the probability measure `mu` given by Haar measure on `Z_2^d`, in which `Omega^d` has full measure. `A` preserves `mu`.

An element of `A` acts near every point of `X` as a translation of `x` together with a change of the lane, since `v` is locally constant on `Omega`. An element of length `l` moves each coordinate by at most `l`.

## 1. The group

**Moves.** Conjugate `m_i` with constant permutations: for lanes `a != b` the element `m_i^(ab)`, one step forward in lane `a` and one step back in lane `b`, has length at most 3. Let `M_i = m_i^(14) m_i^(25) m_i^(36)`, of length at most 9.

**Perfect.** `Alt(6)` is perfect, and `[pi_P, sigma_P] = [pi,sigma]_P`. So all `pi_P` in `A` with `P = P_(i,j)` are in the commutator subgroup. All `m_i^(ab)` are conjugate, and `m_i^(12) m_i^(23) = m_i^(13)`. So the image of `m_i` in the abelianization satisfies `2c = c`.

**Sets.** Let `B` be the family of all `P` with `pi_P` in `A` for all `pi`. It is closed under complements, since `pi_(P^c) = pi pi_P^(-1)`, under intersections, since `[pi_P, sigma_Q] = [pi,sigma]_(P n Q)` and the commutators generate `Alt(6)`, and under translations by `Z^d`: for `pi` on the lanes 1, 2, 3 we have `M_i pi_P M_i^(-1) = pi_(P+e_i)`, and the conjugates of such `pi` generate `Alt(6)`. (Here `n` between sets is the intersection.) The set of `x` with `x_i` odd is in `B`: it is the set of `x` with `v(x_i + 1) = 1` or `v(x_i + 3) = 1` mod 3. Indeed, if `x_i` is odd, one of the even numbers `x_i + 1`, `x_i + 3` is 2 mod 4, and if `x_i` is even, both are odd.

**Copies.** For `r` in `{0,1}^d` and `a` in `A` let `f_r(a)` be the permutation that acts on the points `(r + 2x, l)` as `a` acts on `(x,l)`, and as the identity elsewhere. `f_r` is an injective homomorphism to the permutations of `X`. *It maps `A` to `A`.* It suffices to look at the generators. Let `R = r + 2 Omega^d`; this set is in `B`.
- `f_r(pi) = pi_R`.
- `f_r(pi_(P_(i,j))) = pi_Q` with `Q = R n {x : v(x_i - r_i) = j+1 mod 3}`, which is in `B`.
- `f_r(m_i) = K rho K^(-1) rho` with `rho = ((1 2)(3 4))_R` and `K = (m_i^(16))^2`. For `x` in `R` the product sends `(x,1) -> (x,2) -> (x+2e_i,1)` and `(x,2) -> (x,1) -> (x-2e_i,2)`, and it fixes the lanes 3 to 6 and all `x` outside `R`.

For different `r` the images `f_r(A)` have disjoint supports, so they commute.

## 2. The upper bound

Let `q = 2^n`. By composing the maps of Section 1 we get for every `r` in `{0,...,q-1}^d` an injective homomorphism `f_r : A -> A`, where `f_r(a)` acts on the points `(r + qx, l)` as `a` acts on `(x,l)`. The images commute. Let `D(a)` be the product of the `f_r(a)` over all `r`. This is an inner copying map with `N = q^d` copies and `T = 1`. We compute `D` on `S`.
- `D(pi) = pi`.
- `D(m_i) = m_i^q`, since `r + q(x + e_i) = (r + qx) + q e_i`.
- *`D(pi_(P_(i,j)))` for `pi` on the lanes 1, 2, 3 of order 3.* Let `g = pi_P` with `P = P_(i,j+n)`. Then

        (g M_i)^q M_i^(-q) = prod_(t=0)^(q-1) M_i^t g M_i^(-t) = prod_t pi_(P + t e_i)

  maps `(x,l)` to `(x, pi^W(l))`, where `W` is the number of `t` in `{0,...,q-1}` with `v(x_i - t) = j+n` mod 3. Among the `q` consecutive numbers `x_i - t` there are exactly `2^(n-k-1)` with `v = k`, for each `k < n`, and exactly one is divisible by `q`. If `x_i = r_i + q y_i`, this one is `q y_i`, and `v(q y_i) = n + v(y_i)`. So `W = kappa + 1` if `v(y_i) = j` mod 3, and `W = kappa` otherwise, where `kappa` does not depend on `x`. Hence

        D(pi_(P_(i,j))) = pi^(-kappa) (g M_i)^q M_i^(-q),

  of length at most `1 + 10q + 9q`.

Every element of `Alt(6)` is a product of at most three 3-cycles, and each 3-cycle is conjugate by a constant permutation to one on the lanes 1, 2, 3. So `|D(s)| <= 3 (3 + 19q) <= 66 q` for all `s` in `S`, and `p_A(2^(nd)) <= 66 * 2^n`. For any `N` choose `n` with `2^((n-1)d) < N <= 2^(nd)`; for `N = 1` the identity costs 1. As `p_A` does not decrease, `p_A(N) <= 132 N^(1/d)`.

## 3. Alternating groups in A

For `n >= 0` let `V_n` be the set of the `6 * 2^(nd)` *atoms* `(r + 2^n Omega^d) x {l}`, `r` in `{0,...,2^n - 1}^d`. Let `G_n` be the group of all even permutations of `V_n`, acting on `X` by translations: if the atom of `(r,l)` goes to that of `(r',l')`, then `(r + 2^n x, l)` goes to `(r' + 2^n x, l')`. Every atom of `V_n` is a union of `2^d` atoms of `V_(n+1)`, its children, and `G_n` is contained in `G_(n+1)`. Let `G` be the union of the `G_n`.

**Lemma 1.** `G_n` is contained in `A`, and there is an integer `e`, depending only on `d`, such that every element of `G_n` has length at most `C 2^(en)`.

*Proof.* By Section 2, `pi_(r + 2^n Omega^d) = f_r(pi)`, and since `f_r` is a composition of `n` of the finitely many maps of Section 1, its length is at most `C_0^n`. These elements give the alternating group on the six atoms over `r`. If `r + e_i` is also in the range, the conjugate of `(1 2 3)_(r + 2^n Omega^d)` by `m_i^(16)` is the 3-cycle of the atoms `(r+e_i,1), (r,2), (r,3)`. The supports of all these 3-cycles form a connected system, so they generate the alternating group `G_n`. Let `M = |V_n|`. `G_n` acts transitively on the ordered triples of different atoms, of which there are less than `M^3`. So every 3-cycle is conjugate to one of the given ones, or its inverse, by a product of at most `M^3` of them. Every even permutation is a product of at most `M` 3-cycles. []

**Lemma 2 (Jordan, Liebeck; Dixon and Mortimer, Permutation Groups, Theorem 5.2A).** Let `M >= 10` and `1 <= k < M/2`, and, if `M` is even, `binom(M,k) <= binom(M,M/2)/2`. Let `H` be a subgroup of `Alt(M)` of index less than `binom(M,k)`. Then there is a set `Q` of less than `k` points such that `H` contains all even permutations that fix `Q` pointwise, and maps `Q` to itself.

## 4. Slow actions look at finitely many points

Let `f : A -> A` be any homomorphism. We consider the action of `A` on `X` through `f`, `a * z = f(a) z`. Let `B_l` be the ball of radius `l` in `A`.

**Lemma 3.** There is a number `c_0 > 0` that depends only on `A`, such that for almost every `z` in `X` that is not fixed by `f(A)`: `|B_l * z| >= c_0 l^d` for all large `l`. Large may depend on `f` and `z`.

*Proof.* Let `L` be the largest displacement of the `f(s)`, `s` in `S`. Then `|B_l * z| <= 6 (2Ll+1)^d` for all `z`. By Lemma 1 `|G_n * z| <= C_f 2^(edn) <= C_f |V_n|^e`, and this is less than `binom(|V_n|, e+1)` for large `n`; for large `n` the condition in Lemma 2 for `k = e+1` also holds. So by Lemma 2 there is for every `z` and all large `n` a set `Q_n = Q_n(z)` of at most `e` atoms such that the stabilizer `H` of `z` in `A` satisfies

    all even permutations of V_n that fix Q_n pointwise  are in  H n G_n,  and  H n G_n  maps Q_n to itself.        (1)

`Q_n` is determined by `H`: for `|V_n| > 2e + 2` it is the complement of the only orbit of `H n G_n` on `V_n` with more than `e` elements.

*Compatibility: `Q_n` is the set of parents of the elements of `Q_(n+1)`.* Let `n` be large. Suppose that `p` is in exactly one of the two sets. Choose atoms `p', p''` of `V_n` that are in neither of them. The 3-cycle `g = (p p' p'')` is in `G_n`. If `p` is in `Q_n` and not a parent, `g` acts on `V_(n+1)` as an even permutation that fixes `Q_(n+1)` pointwise, so it is in `H`; but it does not map `Q_n` to itself. If `p` is not in `Q_n`, but the parent of an element of `Q_(n+1)`, then `g` is in `H` by (1) for `n`; but it does not map `Q_(n+1)` to itself. Both are contradictions.

So the numbers `|Q_n|` do not decrease, and are at most `e`. Hence there is a set `Q(z)` of at most `e` points of `Z_2^d x {1,...,6}` such that for all large `n`, `Q_n(z)` is the set of atoms whose closures contain a point of `Q(z)`. (The closures of the atoms of `V_n` are disjoint and cover this space.) If `Q(z)` is empty, `z` is fixed by `G`. And `Q(g * z) = g Q(z)` for `g` in `G`.

*Almost always `Q(z)` lies in `X`.* The measure `nu(E) = int |Q(z) n E| d mu(z)` on `Z_2^d x {1,...,6}` is defined, since `Q_n(z)` depends measurably on `z`: it is determined by the answers to the countably many questions whether `g * z = z`, `g` in `G`. It is finite and invariant under `G`. So all atoms in `V_n` have the same measure, for each `n`, and `nu` is a multiple of the Haar measure. The points with an integer coordinate have measure 0. So `Q(z)` is contained in `X` for almost all `z`, and, since `A` is countable, for almost all `z` this holds for all points of the orbit `A * z`. Let `z` be such a point.

*Other elements of `A`.* For a point `y` of `X` let `G[y,n]` be the group of all elements of `G` that are supported in the atom of `V_n` that contains `y`. Then

    y is in Q(z)  if and only if  for every n the group G[y,n] is not contained in H.        (2)

If `y` is not in `Q(z)`, then for large `n` the atom of `y` is not in `Q_n`, no atom of `V_(n')`, `n' >= n`, inside it is in `Q_(n')`, and `G[y,n]` is contained in `H` by (1). If `y` is in `Q(z)`, take `n' > n` such that the atom of `y` in `V_n` contains more than `e + 2` atoms of `V_(n')`. A 3-cycle of the atom of `y` in `V_(n')` with two others inside that are not in `Q_(n')` does not map `Q_(n')` to itself.
Let `a` be in `A` and `y = (x,l)` in `X`. Near `y`, `a` is a translation by some `t` in `Z^d` with a change of the lane. Let `r(n)` be the residue of `x` mod `2^n`, with coordinates in `{0,...,2^n-1}`. Since no coordinate of `x` is an integer, all coordinates of `r(n)` and of `2^n - r(n)` tend to infinity. So for large `n` the coordinates of `r(n) + t` are also in `{0,...,2^n - 1}`, and `a` maps the atom of `y` in `V_n` onto the atom of `ay`, and each atom of `V_(n')`, `n' > n`, inside it, onto such an atom, by a translation without a carry. So `a G[y,n] a^(-1) = G[ay,n]` for large `n`. The stabilizer of `a * z` is `a H a^(-1)`. By (2),

    if y is in Q(z), then ay is in Q(a * z).        (3)

*The growth.* Suppose first that `z` is not fixed by `f(G)`. Then `Q(z)` contains a point `y` of `X`. By (3) each of the points `ay`, `a` in `B_l`, lies in one of the sets `Q(a * z)`, which have at most `e` elements. So `|B_l * z| >= |B_l y|/e`. If `y` is in the lane `l'`, products of powers of the elements `m_i^(l' b)` move `y` by every vector `t` with coordinates `t_i >= 0`, for at most `sum (t_i + 2)` letters. So `|B_l y| >= c_1 l^d` for `l >= 4d`, with `c_1 = c_1(d) > 0`.
In general let `z` be not fixed by `f(A)`. If some point `z' = b * z` of the orbit is not fixed by `f(G)`, then `|B_l * z| >= |B_(l-|b|) * z'|`, and the claim follows. Otherwise the kernel `K` of the action of `A` on the orbit of `z` contains `G`, and so `Alt(6) = G_0`. `K` is normal. So it contains `[pi_P, sigma] = [pi,sigma]_P` for the `P_(i,j)`, hence all `pi_(P_(i,j))`. All `m_i^(ab)` have the same image in `A/K`, and by `m_i^(12) m_i^(23) = m_i^(13)` it is trivial. So `K = A`, and `z` is fixed by `f(A)`, a contradiction. []

**Lemma 4.** Let `f, f' : A -> A` be homomorphisms whose images commute. Then almost every `z` in `X` is fixed by `f(A)` or by `f'(A)`.

*Proof.* Suppose not. Let `Q`, `Q'` be the sets of Lemma 3 for `f` and `f'`. Since the images commute, the stabilizer of a point `w` in the action through `f` is the same for all points `f'(b)w`, and so is `Q(w)`; similarly for `Q'`. By the last part of the proof of Lemma 3 there are a point `z` (almost every one in a set of positive measure) and `b, b'` in `A` such that `z' = f(b) f'(b') z` satisfies: `Q(z')` contains a point `y` of `X`, and `Q'(z')` a point `y'` of `X`. For `w = f(a) f'(a') z'` with `a, a'` in `B_l`, `ay` is in `Q(w)` and `a'y'` in `Q'(w)`. So there are at least `|B_l y| |B_l y'|/e^2 >= (c_1/e)^2 l^(2d)` such points `w`. But they all have distance at most `C l` from `z'` in each coordinate, so there are at most `C' l^d` of them. For large `l` this is a contradiction. []

## 5. The lower bound

Let `D(a) = f_1(a) ... f_N(a) T(a)` be an inner copying map with cost `c`. Let `Y_i` be the set of points of `X` that are not fixed by `f_i(A)`. By Lemma 4 the `Y_i` are disjoint up to null sets. So there is an `i` with `mu(Y_i) <= 1/N`. Since `f_i(A)` is not trivial and its elements are locally translations, `Y_i` contains a non-empty open set, and `mu(Y_i) > 0`.

By Lemma 4, for almost every `z = (x,l')` in `Y_i` the groups `f_k(A)`, `k != i`, and `T(A)` fix `z`, and so all points of `f_i(A) z`, since they commute with `f_i(A)`. So `D(a) z = f_i(a) z` for all `a` in `A`. The points `D(a)z`, `a` in `B_l`, lie in `Y_i`, and differ from `z` by at most `cl` in each coordinate. By Lemma 3, for large `l`

    c_0 l^d <= number of (t, l'') with |t_k| <= cl for all k and (x+t, l'') in Y_i.

By the ergodic theorem for the translations by `Z^d` on `Z_2^d`, for almost every `x` the right side is `(6 mu(Y_i) + o(1)) (2cl+1)^d`. Hence `c_0 <= 6 (2c)^d / N`, and `c >= c_2 N^(1/d)` with `c_2 > 0` depending only on `A`.

So `p_A(N) >= c_2 N^(1/d)` for all `N`. Another generating set changes only `c_2`. By `copying-prices-multiply`, `p_A(N)^k >= p_A(N^k) >= c_2 N^(k/d)` for all `k`, and so `p_A(N) >= N^(1/d)`. This proves part 1.

## 6. Parts 2 and 3

*`A_1` is amenable.* For `x` in `Omega` let `y_x` be the sequence `t -> v(x+t)` mod 3 on `Z`, and `Y` the closure of the set of these sequences. A finite piece of `y_x` is determined by `x` mod `2^n` for some `n`, except for at most one place `t`, where `x + t` is divisible by `2^n`; there the value is any of the three, and it is fixed by `x` mod `2^(n+3)` for suitable `x`. So every finite piece that occurs somewhere occurs in all `y_x` with bounded gaps, and the shift `T` on `Y` is minimal. `Y` is infinite, since `y_x` determines the parity of `x + t` for all `t` (Section 1), and in the same way all digits of `x`. So `x -> y_x` is injective, and `A_1` acts faithfully on `Y x {1,...,6}` by the same rules. Let `U(y,l) = (y,l+1)` for `l < 6` and `U(y,6) = (Ty,1)`. This is a minimal homeomorphism of a Cantor set, and every element of `A_1` is locally a power of `U`. So `A_1` is a subgroup of the topological full group of `U`, which is amenable (Juschenko and Monod, Ann. of Math. 178 (2013)).

*`d >= 3`.* `A_d` is finitely generated, not abelian and perfect. If it had the Haagerup property, or were amenable, then `sqrt(N) <= p(N) <= 132 N^(1/d)` for all `N` by `proper-actions-make-every-copying-expensive`, which is false for large `N`. If it had a proper affine isometric action on `L^p`, `2 <= p < d`, then `N^(1/p) <= 132 N^(1/d)`, which is also false for large `N`.

*Embeddings.* Let `d <= e`. The elements of `A_e` that are generated by the generators with `i <= d` do not move the other coordinates, and their action does not depend on them. So they form a group isomorphic to `A_d`. If `A_e` also embeds in `A_d`, then `p_(A_d)` and `p_(A_e)` are of the same order by part 1 of `intrinsic-copying-price-of-a-group`, and `d = e`. []

## 7. The groups are sofic

Let `n >= 1` and `W_n = (Z/2^n)^d x {1,...,6}`. For `z != 0` in `Z/2^n` let `v(z)` be the exponent of 2 in any integer that represents `z`; it is less than `n` and well defined. Define permutations of `W_n`: `phi(pi)` is `pi` on the lanes; `phi(pi_(P_(i,j)))` is `pi` on the lanes at those `z` with `z_i != 0` and `v(z_i) = j` mod 3, and the identity elsewhere; `phi(m_i)` moves lane 1 by `+e_i` and lane 2 by `-e_i`. This defines a homomorphism `phi = phi_n` from the free group on `S` to the symmetric group of `W_n`.

Let `w` be a word of length `l < 2^n`. Call a point `(x, a)` of `X` *good* if no `x_i + c` with an integer `|c| <= l` is divisible by `2^n`. The points that are not good have measure at most `d(2l+1)/2^n`, and whether a point is good depends only on its image in `W_n` under the reduction modulo `2^n`. Along the way of a good point under the letters of `w` no coordinate becomes divisible by `2^n`, so each letter or inverse letter acts on the reduction as it acts on the point. Hence `phi(w)` maps the reduction of a good point `(x, a)` to the reduction of `w(x, a)`.

If `w = 1` in `A_d`, then `phi_n(w)` fixes all points of `W_n` up to a share of at most `d(2l+1)/2^n`, which tends to 0. If `w != 1` in `A_d`, let `delta` be the measure of the set of points moved by `w`. This set is not empty, and it is open in `X`, since `w` acts near every point as a translation with a change of lane; so `delta > 0`. If `w` moves a good point `(x, a)` to `(x + c, b)`, then `(c, b) != (0, a)` and `|c_i| <= l < 2^n`, so `phi_n(w)` moves its reduction. So `phi_n(w)` moves at least the share `delta - d(2l+1)/2^n` of all points. (The measure `mu` is mapped to the uniform measure on `W_n`.) Now let the permutations act on all coordinates of the power `W_n^r`. If a word moves the share `s` of `W_n`, it moves the share `1 - (1-s)^r <= rs` of `W_n^r`. For finitely many words first choose `r` such that `(1 - delta/2)^r` is small for all those that are not 1 in `A_d`, then `n` so large that `r d(2l+1)/2^n` is small for all those that are 1. So `A_d` is sofic. []
