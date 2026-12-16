---
rg: 2
id: loch-ness-monster-group-maps-onto-every-finite-group-proof
kind: route
title: "Give every pattern a group element and multiply them in order; every product spoils at most six coordinates"
target: loch-ness-monster-group-maps-onto-every-finite-group
requires:
  - loch-ness-monster-group-has-index-two-subgroups
---

This continues the proof page `loch-ness-monster-group-has-index-two-subgroups-proof`, called [I2] here. We use its sections 1 to 3, not only its theorem. `L` is the surface of infinite genus with one end, `p` a point of `L`, `L* = L - {p}`, `H = Map(L*)`. `G` is a finite group with unit 1.

**Plan.** In [I2] each pattern in the `k`-th ring gives a bit, and the bits are added. Here each pattern carries an element of `G`, and the elements are multiplied in the order in which the patterns are met. This gives maps `Q^k : H -> G^k` such that `Q^k(ab)` and `Q^k(a) Q^k(b)` differ in at most 6 coordinates, and for each `g in G` an element supported in the `k`-th ring with value `(g, ..., g)`. An ultrafilter turns the `Q^k` into one homomorphism onto `G`.

## 1. What we take from [I2]

Fix `k`, the ring `B = B_k` and the group `Gamma` acting on `C(B)` as in [I2]. We use one quasi-line `A_0` and quasi-lines `A_(c,g)` for `1 <= c <= k`, `g in G`: these are `1 + k|G|` quasi-lines instead of `1 + k`. We choose the pseudo-Anosov elements `phi_0`, `phi_(c,g)` of `Map(B)` pairwise non-commensurable in `Gamma` as in [I2], and in addition such that

    E(phi_(c,g)) = < phi_(c,g) > x K,   K the largest finite normal subgroup of Gamma.     (1)

This is possible, as we show now. By Dahmani, Guirardel and Osin, [arXiv:1111.7048](https://arxiv.org/abs/1111.7048), Lemma 6.18, there are for each `n` elements `g_1, ..., g_n` of infinite order in `Gamma` such that the subgroups `E_i = <g_i> x K` form a hyperbolically embedded family. By Proposition 4.33 of that paper `E_i n x E_i x^-1` is finite for `x` outside `E_i`, and `E_i n x E_j x^-1` is finite for `i != j` and all `x`.

- *`g_i` is pseudo-Anosov.* Otherwise a power `g_i^m`, `m > 0`, fixes a curve `c` of `B` and commutes with the twist `T_c`. So `E_i n T_c E_i T_c^-1` is infinite, and `T_c` is in `E_i`. Since `B` has positive genus and two boundary circles, there is a curve `c'` disjoint from `c` and not isotopic to it. `T_(c')` commutes with `T_c`, so in the same way `T_(c')` is in `E_i`. But `T_c` and `T_(c')` generate a group `Z^2`, and `E_i` is virtually cyclic.
- *`E(g_i) = E_i`.* If `x g_i^m x^-1` is `g_i^m` or `g_i^-m` for some `m > 0`, then `E_i n x E_i x^-1` is infinite, so `x` is in `E_i`.
- *They are pairwise non-commensurable.* If `g_i^m = x g_j^l x^-1` with `m, l != 0`, then `E_i n x E_j x^-1` is infinite, so `i = j`.

The map `Map(B) -> Gamma` is surjective, so we can lift the `g_i` to elements of `Map(B)`. As in [I2], `A_i = E(phi_i) v`, and `AA` is the set of all `h A_i`, `h in H`. The orbits of the different `A_i` are disjoint. Sections 2 and 3 of [I2] hold for any finite number of quasi-lines. So there are sets `pi_W(X)` in `W`, equivariant under `H`, and a number `theta`, such that for pairwise different `W, X, Z in AA`, with `d_W(X,Z)` the diameter of `pi_W(X) u pi_W(Z)`:

- (S1) if `d_W(X,Z) > theta`, then `pi_Z(X) = pi_Z(W)`;
- (S2) `d_W(X,X) <= theta`;
- (S3) for given `X, Z` only finitely many `W` satisfy `d_W(X,Z) > theta`;
- (Lemma 3) for given `X, Y, Z` at most 6 elements `W`, different from `X, Y, Z`, are bad: `pi_W(X), pi_W(Y), pi_W(Z)` are pairwise different and one of the three distances is larger than `2 theta`.

## 2. The order

For `X != Z` in `AA` let `M(X,Z)` be the finite set of all `W`, different from `X` and `Z`, with `d_W(X,Z) > 2 theta`. For different `W, W'` in `M(X,Z)` write `W -> W'` (with respect to `(X,Z)`) if

    pi_W(W') = pi_W(Z)   and   pi_(W')(W) = pi_(W')(X).

In words: on the way from `X` to `Z` one meets `W` before `W'`.

**Lemma A.** *`->` is a total order on `M(X,Z)`. With respect to `(Z,X)` it is the reverse order.*

*Proof.* By section 3 of [I2] at least one of `W -> W'` and `W' -> W` holds. If both held, then `pi_W(X) = pi_W(W') = pi_W(Z)`, against (S2). Let `W -> W' -> W''`, and suppose that `W -> W''` is false. Then `W'' != W`, since not both of `W -> W'` and `W' -> W` hold; so `W'' -> W`. So `pi_W(W') = pi_W(Z)` and `pi_W(W'') = pi_W(X)`, and `d_W(W',W'') > theta`. By (S1) `pi_(W'')(W') = pi_(W'')(W)`. The left side is `pi_(W'')(X)`, because `W' -> W''`. The right side is `pi_(W'')(Z)`, because `W'' -> W`. This is against (S2). The last statement is clear from the definition. QED

The relation `W -> W'` depends only on the projections of `X` and `Z` to `W` and `W'`. And it is equivariant under `H`.

**Lemma B.** *Let `X, Y, Z in AA` be pairwise different, and `W, W' in M(X,Y)`, both different from `Z`. If `pi_W(Z) = pi_W(Y)` and `pi_(W')(Z) = pi_(W')(X)`, then `W -> W'` with respect to `(X,Y)`.*

*Proof.* `W != W'`, since otherwise `pi_W(X) = pi_W(Y)`. Suppose `W' -> W`, that is `pi_(W')(W) = pi_(W')(Y)` and `pi_W(W') = pi_W(X)`. Then `d_(W')(Z,W) = d_(W')(X,Y) > theta`, so `pi_W(Z) = pi_W(W') = pi_W(X)` by (S1). But `pi_W(Z) = pi_W(Y)`, against (S2). QED

In words: the places where only `X` is different from the two others come first, and those where only `Y` is different come last.

## 3. Patterns with values in `G`

**Choice of numbers.** For each `g in G` consider the chain `A_0, A_(1,g), A_(2,g), ..., A_(k,g), A_0`, and write `A_(0,g) = A_(k+1,g) = A_0`. Let `R >= 2 theta` be at least as large as all `d_W(U,U')`, where `U, U'` are neighbours in one of these chains and `W` is different from both; it exists by (S3). By (1) each element of `K` moves the points of `A_(c,g)` by a bounded amount, since it commutes with `phi_(c,g)`, and `A_(c,g)` is a finite union of orbits of `phi_(c,g)`. Let `C` be a common bound. Choose `m_(c,g) > 0` such that

    S_(c,g) = pi_(A_(c,g)) (A_(c-1,g)),   T_(c,g) = pi_(A_(c,g)) ( phi_(c,g)^(m_(c,g)) A_(c+1,g) )

satisfy

    l_(c,g) = diam( S_(c,g) u T_(c,g) ) > R + 2C.     (2)

**Lemma C.** *No `h in H` with `h A_(c,g) = A_(c,g)` exchanges `S_(c,g)` and `T_(c,g)`.*

*Proof.* Write `A = A_(c,g)`, `S`, `T`, `phi`. Such an `h` preserves `B` and induces an element of the stabilizer of `A` in `Gamma`, which is contained in `E(phi) = <phi> x K`. So `h` acts on `A` as `phi^s kappa` with `kappa in K`. Its square preserves the bounded set `S`, and the square is `phi^(2s) kappa^2`; so `s = 0`. So `h` moves each point of `A` by at most `C`, and `T = hS` lies in the `C`-neighbourhood of `S`. By (S2) `l_(c,g) <= theta + 2C`, against (2). QED

**The value of a pattern.** Let `W in H A_(c,g)`, and let `S, T` be subsets of `W`. Put

- `r_W(S,T) = g` if there is `h in H` with `W = h A_(c,g)`, `S = h S_(c,g)`, `T = h T_(c,g)`;
- `r_W(S,T) = g^-1` if there is `h in H` with `W = h A_(c,g)`, `S = h T_(c,g)`, `T = h S_(c,g)`;
- `r_W(S,T) = 1` otherwise.

By Lemma C the first two cases exclude each other. We have `r_W(T,S) = r_W(S,T)^-1` and `r_(hW)(hS,hT) = r_W(S,T)`. If one of the first two cases holds, then `diam(S u T) = l_(c,g) > R >= 2 theta`.

**The product.** For `X, Z in H A_0` and `1 <= c <= k` let

    P_c(X,Z) = product of r_W( pi_W(X), pi_W(Z) ) over all W in M(X,Z) that lie in one of the orbits H A_(c,g), g in G,

in the order of Lemma A, and `P_c(X,X) = 1`. Then `P_c(hX,hZ) = P_c(X,Z)` for `h in H`, and `P_c(Z,X) = P_c(X,Z)^-1`.

**Lemma D.** *Let `X, Y, Z in H A_0`. Then `P_c(X,Z) = P_c(X,Y) P_c(Y,Z)` for all `c` except at most 6.*

*Proof.* If two of `X, Y, Z` are equal, this holds for all `c`. Let them be pairwise different. By Lemma 3 of [I2] there are at most 6 bad `W`, and each lies in one orbit only. So for all `c` except at most 6 no bad `W` lies in an orbit `H A_(c,g)`. Let `c` be of this kind. Let `W` be in one of the orbits `H A_(c,g)`, and suppose that one of the three values `r_W(pi_W(X),pi_W(Y))`, `r_W(pi_W(Y),pi_W(Z))`, `r_W(pi_W(X),pi_W(Z))` is given by one of the first two cases. `W` is none of `X, Y, Z`, since the orbits are disjoint. One of the three distances is larger than `2 theta`, and `W` is not bad. So exactly two of the three projections are equal. Let `a` be the set of these `W` where `pi_W(X)` is the different one, `b` the set where it is `pi_W(Y)`, and `z` the set where it is `pi_W(Z)`.

- Elements of `a` have the same value for `(X,Y)` and `(X,Z)`, and value 1 for `(Y,Z)`.
- Elements of `z` have the same value for `(X,Z)` and `(Y,Z)`, and value 1 for `(X,Y)`.
- Elements of `b` have inverse values for `(X,Y)` and `(Y,Z)`, and value 1 for `(X,Z)`.

Two elements of `a` are in the same order with respect to `(X,Y)` and `(X,Z)`, since the order depends only on the projections. In the same way two elements of `z` are in the same order with respect to `(X,Z)` and `(Y,Z)`. Two elements of `b` are in the same order with respect to `(X,Y)` and `(Z,Y)`, so in reverse order with respect to `(Y,Z)`. By Lemma B, applied to the three pairs, `a` comes before `b` for `(X,Y)`, `b` before `z` for `(Y,Z)`, and `a` before `z` for `(X,Z)`. So with the ordered products `alpha` over `a` and `beta` over `b` for `(X,Y)`, and `zeta` over `z` for `(X,Z)`,

    P_c(X,Y) = alpha beta,   P_c(Y,Z) = beta^-1 zeta,   P_c(X,Z) = alpha zeta.   QED

Now let `Q(h) = ( P_1(A_0, hA_0), ..., P_k(A_0, hA_0) ) in G^k` for `h in H`. With `X = A_0`, `Y = aA_0`, `Z = abA_0` and `P_c(aA_0, abA_0) = P_c(A_0, bA_0)` Lemma D says: *`Q(ab)` and `Q(a)Q(b)` differ in at most 6 coordinates.*

**Lemma E.** *For `g in G` let `f = phi_(1,g)^(m_(1,g)) phi_(2,g)^(m_(2,g)) ... phi_(k,g)^(m_(k,g))`. Then `Q(f) = (g, g, ..., g)`.*

*Proof.* This is Lemma 5 of [I2] for the chain of `g`. With `u_j` the product of the first `j` factors, `X_j = u_j A_(j,g)` for `0 <= j <= k` and `X_(k+1) = f A_0`, it is shown there that for `1 <= j <= k`

    pi_(X_j)(A_0) = u_(j-1) S_(j,g),   pi_(X_j)(f A_0) = u_(j-1) T_(j,g).

The proof uses only (S1), (S2), `l_(j,g) > theta`, and that neighbours in the chain lie in different orbits. So `X_j` is in `M(A_0, fA_0)` and has the value `g`, in the coordinate `j`. Suppose that some `W` in an orbit `H A_(c,g')`, different from `X_1, ..., X_k`, has a value from one of the first two cases. Then `d_W(A_0, fA_0) = l_(c,g') > R`. But it is shown there that each `W` in `M(A_0, fA_0)`, different from all `X_j`, satisfies `d_W(X_0,X_(k+1)) = d_W(X_j,X_(j+1))` for some `0 <= j <= k`; and this is at most `R`, since `(X_j,X_(j+1)) = u_j (A_(j,g), A_(j+1,g))`. A contradiction. So in each coordinate there is exactly one factor, and it is `g`. QED

## 4. All rings together

For every `k >= 1` we have `Q^k : H -> G^k`, and for each `g in G` an element `f_k^g in Map(B_k)` with `Q^k(f_k^g) = (g, ..., g)`. Let `I` be the set of all pairs `(k,c)` with `1 <= c <= k`. The `Q^k` together are a map `Q : H -> G^I`.

Call a subset `J` of `I` small if for some number `m` it contains at most `m` pairs `(k,c)` for each `k`. Finite unions and subsets of small sets are small, and `I` is not small. So there is an ultrafilter `U` on `I` that contains no small set. Since `G` is finite, for each `w in G^I` there is exactly one element `lim w in G` with `{ i : w_i = lim w } in U`, and `lim : G^I -> G` is a homomorphism. If `w` and `w'` differ only on a small set, then `lim w = lim w'`. By Lemma D

    rho : H -> G,   rho(h) = lim Q(h)

is a homomorphism.

*`rho` is surjective.* The rings `B_k` are disjoint and leave every compact set, so the product `f^g` of all `f_k^g`, `k >= 1`, is a homeomorphism of `L*`. As in section 5 of [I2], `f^g = f_k^g e` with `e` the identity on `B_k`, so `e A_0 = A_0` for the quasi-line `A_0` of level `k`, and `Q^k(f^g) = Q^k(f_k^g) = (g, ..., g)`. So `rho(f^g) = g`.

*`rho` is trivial on compact support.* Suppose `h in H` is the identity outside a compact subset of `L` (which may contain `p`). For large `k` it is the identity on `B_k`, so `h A_0 = A_0` for the quasi-line `A_0` of level `k`, and `Q^k(h) = 1`. The pairs `(k,c)` with `k` below a bound are a finite set, so a small one. So `rho(h) = 1`.

*From `L*` to `L`.* The kernel of `H -> Map(L)` is `pi_1(L,p)`, acting by pushing `p` around loops (Birman). Such a push is the identity outside a compact subset of `L`, so `rho` is trivial on it. So `rho` induces a surjective homomorphism `Map(L) -> G`. It is trivial on all mapping classes with compact support. For `L` with one puncture, that is for `L*`, the homomorphism is `rho` itself. QED
