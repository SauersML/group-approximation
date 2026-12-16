---
rg: 2
id: irrational-clock-groups-are-not-sofic-proof
kind: route
title: Finite models give exact linear equations for the clocks; rational solutions unroll the clocks to long circles, which Kun's expander theorem forbids
target: irrational-clock-groups-are-not-sofic
requires: [kun-expander-decomposition-formalized]
---

**Conventions.** Groups act on the right in models, as in Bowen and Burton (BB), [arXiv:2106.09118v3](https://arxiv.org/abs/2106.09118). `K` is written additively. `Q = E/<z>`. For `q` in `Q` fix a lift `q^` in `E`, with `1^ = 1`, and let `c : Q x Q -> Z` be given by `q^ r^ = (qr)^ z^c(q,r)`. Every element of `E` is `q^ z^j` for exactly one pair `(q, j)`.

## 0. The group G

`D = <(z, k^-1)>` is central in `E x K`, and discrete, because it maps injectively to the discrete group `E`. So `G = (E x K)/D` is locally compact and second countable. `K` maps injectively to `G`, because `z` has infinite order. Its image is compact, open and central, and `G/K = Q`. We write `K` for the image. `G` is unimodular, because conjugation preserves the compact open subgroup `K`. We normalize Haar measure by `vol(K) = 1`. In `G` we have `z = k`, and every element is `q^ a` for exactly one pair `q` in `Q`, `a` in `K`.

*Theorem 2, part 2.* If `k` has order `m`, the kernel of `E -> G` is `<z^m>`, and the image meets `K` in the finite group `<k>`. So the image is discrete. It is cocompact, because `G = E K`. By BB, Theorem 3.9, a group with a sofic lattice is sofic.

## 1. From models to equations

Suppose that `G` is sofic. Let `F` be a finite subset of `Q` with `1` in `F`, and `eta > 0`.

**Lemma 1.** There are finite sets `V' < V`, `V` not empty, `|V'| >= (1 - eta)|V|`, injective maps `V' -> V`, `v -> v.q`, one for each `q` in `F`, and `b : F x V' -> K` such that
1. if `q, r, qr` are in `F` and `v`, `v.q` are in `V'`, then `(v.q).r = v.(qr)` and `b(q,v) + b(r, v.q) - b(qr, v) = c(q,r) k`;
2. `v.1 = v`, and `v.q != v` for `1 != q` in `F`.

*Proof.* Let `U` be the union of the cosets `q^ K`, `q` in `F ∪ FF`. It is open and compact. Let `M` be a `(U, eps)`-sofic approximation (BB, Definition 8), `P = M[U]`. There is one, because a sofic approximation of `G` has members for open sets that contain `U`, and `M[U']` lies in `M[U]` if `U` lies in `U'`. As always, `M` is not empty (otherwise every group would be sofic). So `0 < vol(M) < infinity`, `vol(P) >= (1 - eps) vol(M)`, and for `p` in `P`:
 (i) `p.g.h = p.gh` if `g, h, gh` are in `U`;
 (ii) `g -> p.g` is a homeomorphism from `U` to an open set, and it preserves volume (this is how the volume of `M` is defined, BB, Section 2.2.1).

*The set V.* For `p` in `P` the set `pK` is open of volume 1. If `p, p'` are in `P` and `p.a = p'.a'` with `a, a'` in `K`, then `p.(aa'') = p.a.a'' = p'.a'.a'' = p'.(a'a'')` for all `a''` in `K`, so `pK = p'K`. Let `V` be the set of all `pK`, `p` in `P`. These sets are disjoint, so `(1 - eps) vol(M) <= vol(P) <= |V| <= vol(M)`.

*The set V'.* Let `P'` be the set of all `p` in `P` with `p.q^` in `P` for all `q` in `F`. By BB, Lemmas 2.1 and 2.5, `p -> p.q^` is injective and preserves volume (`G` is unimodular). So `vol(P \ P') <= |F| eps vol(M)`. Let `V'` be the set of all `v` in `V` that meet `P'`. Then `|V'| >= vol(P') >= (1 - (|F|+1) eps) vol(M) >= (1 - (|F|+1)eps)|V|`. Take `eps` with `(|F|+1) eps <= eta`.

*The maps.* For each `v` in `V` choose a point `s(v)` in `P` with `s(v)K = v`, and let it be in `P'` if `v` is in `V'`. Let `v` be in `V'` and `q` in `F`. Then `s(v).q^` is in `P`, so it lies in exactly one `w` in `V`. Put `v.q = w`, and let `b(q,v)` be the element of `K` with `s(v).q^ = s(w).b(q,v)`; it is unique by (ii).

*Part 1.* Let `w = v.q` be in `V'`. By (i), used at `s(v)`,

    s(v).q^.r^ = s(v).(q^ r^) = s(v).((qr)^ + c(q,r)k) = s(v).(qr)^.(c(q,r)k) = s(v.qr).(b(qr,v) + c(q,r)k).

By (i), used at `s(w)`, and since `K` is central,

    s(v).q^.r^ = s(w).b(q,v).r^ = s(w).(b(q,v) r^) = s(w).(r^ b(q,v)) = s(w).r^.b(q,v) = s(w.r).(b(r,w) + b(q,v)).

All group elements that occur here, and their products, are in `U`. (In the last step of each line, (i) is used for `K` at the points `s(v.qr)` and `s(w.r)` of `P`.) Hence `v.qr = w.r`, and the two elements of `K` are equal by (ii).

*Part 2.* `s(v).1 = s(v)`, so `v.1 = v`. If `v.q = v` with `q != 1`, then `s(v).q^ = s(v).b(q,v)`, although `q^` and `b(q,v)` are different elements of `U`. This contradicts (ii).

*Injective.* Let `v.q = v'.q = w`, and put `a = b(q,v') - b(q,v)`. Then

    s(v').q^ = s(w).b(q,v') = s(w).b(q,v).a = s(v).q^.a = s(v).(q^ a) = s(v).(a q^) = s(v).a.q^,

by (i) at `s(w)` and at `s(v)`. By BB, Lemma 2.1, `s(v') = s(v).a`, so `v' = v`. QED

## 2. From K to the rational numbers

**Lemma 2.** Let `k` have infinite order in the abelian group `K`. Let `A` be an integer matrix and `C` an integer vector. If `A b = C k` has a solution `b` with entries in `K`, then `A beta = C` has a solution with rational entries.

*Proof.* If not, then by linear algebra over the rationals there is a rational row `u` with `uA = 0` and `uC != 0`. We may take `u` integral. Then `0 = (uA)b = (uC)k`, a contradiction. QED

The equations in part 1 of Lemma 1, one for each triple `(q, r, v)` as described there, are such a system with the unknowns `b(q,v)`. So if `k` has infinite order, there is

`beta : F x V' -> Q` (rational numbers) with `beta(q,v) + beta(r, v.q) - beta(qr, v) = c(q,r)` for the same triples.   (*)

The triple `(1, 1, v)` gives `beta(1, v) = 0`, since `c(1,1) = 0` and `v.1 = v`.

## 3. Unrolling the clocks

Let `k` have infinite order. Take `V, V', beta` as in (*). Let `m` be a common denominator of the numbers `beta(q,v)`, and `B` a bound for their absolute values. Let `N` be an even positive integer, `L = (1/m)Z/NZ` (a finite cyclic group), and `W = V x L`. For `q` in `F` and `j` in `Z` put

    (v, l) . q^ z^j = (v.q, l + beta(q,v) + j)      for v in V'.

This is injective on `V' x L`. Extend it to a permutation `sigma(q^ z^j)` of `W` by extending `v -> v.q` to a permutation of `V` and putting `beta = 0` outside `V'`. For `q = 1` take the identity of `V`. So `sigma(z)` is the translation `T_1`, where `T_j(v,l) = (v, l + j)`. All `sigma(e)` commute with all `T_j`.

- If `e = q^ z^i`, `e' = r^ z^j` with `q, r, qr` in `F`, then `ee' = (qr)^ z^(c(q,r)+i+j)`, and by (*) and Lemma 1 `(w.e).e' = w.(ee')` for all `w = (v,l)` with `v` and `v.q` in `V'`. These are all but at most `2 eta |W|` points.
- If `e = q^ z^j` is not 1, then `sigma(e)` has no fixed point in `V' x L`: for `q != 1` by Lemma 1, and for `q = 1` if `0 < |j| < N`.

So with `F` growing to `Q`, `eta -> 0`, and then `N -> infinity` fast, we get a sofic approximation of `E` on sets `W_n = V_n x L_n`. Choose `N_n` so large that `(B_n + 1)/N_n -> 0`.

## 4. The contradiction

Now let `E` have property (T). Then `E` is finitely generated. Let `S` be a finite generating set that contains `z`, and let `X_n` be the graph on `W_n` with an edge from `w` to `w.s` for each `w` and `s` in `S`, with labels `s`. We count loops and multiple edges and forget directions, so `X_n` is `2|S|`-regular. By Kun's theorem ([arXiv:1606.04471v5](https://arxiv.org/abs/1606.04471), Theorem 1) there are `gamma > 0` and graphs `X'_n` on `W_n` that differ from `X_n` in `o(|W_n|)` edges and are disjoint unions of graphs with Cheeger constant at least `gamma`. Let `W_n` be the union of the vertex sets `P` of these pieces. We write `dA` for the number of edges of `X_n` that leave `A`, and `mu(P)` for the number of edges in which `X_n` and `X'_n` differ and that have an end in `P`. Then

    dP <= mu(P),   and   gamma min(|A|, |P \ A|) <= dA + mu(P)   for A in P.      (**)

Let `H` be the set of all `(v,l)` such that `l` has a representative in `[0, N_n/2)`. Let `h(P)` be the number of edges of `X_n` between `H` and its complement that have an end in `P`. Write `s = q^ z^j` for `s` in `S`, and let `j_0` be the largest `|j|`. An edge from `(v,l)` with label `s` can only be of this kind if `l` is at distance at most `B_n + j_0` from `0` or `N_n/2`. So the sum of all `h(P)` is at most `2 |S| . (4(B_n + j_0) + 2)/N_n . |W_n| = o(|W_n|)`.

The sums of `mu(P)` and `h(P)` over all pieces are `o(|W_n|)`, and the sum of `|P|` is `|W_n|`. So for each `delta > 0` and large `n` there is a piece `P` with `mu(P) <= delta |P|` and `h(P) <= delta |P|`. Fix `delta` with `delta <= gamma/100` and `delta <= 1/100`. Such a piece leads to a contradiction, as follows.

*P goes around.* For an integer `j` let `u(j) = |P ∩ T_j P| / |P|`. The translations are automorphisms of `X_n`. So for `A = P ∩ T_j P` we have `dA <= dP + d(T_j P) = 2dP <= 2 mu(P)`, and by (**) `min(u(j), 1 - u(j)) <= 3 delta/gamma <= 3/100`. Moreover, at most `dP` points of `P` are moved out of `P` by `T_1 = sigma(z)`, since `z` is in `S`. So `T_j P` and `T_(j+1) P` differ in at most `2 delta |P|` points, and `|u(j+1) - u(j)| <= 2 delta <= 2/100`. Since `u(0) = 1`, it follows that `u(j) >= 97/100` for all `j`.

*P is cut in halves.* `H` contains exactly `N_n/2` of the `N_n` points `T_1 w, ..., T_(N_n) w`, for every `w` (`N_n` is even). So the average of `|T_j P ∩ H|` over `j = 1, ..., N_n` is `|P|/2`. Each of these numbers differs from `|P ∩ H|` by at most `|P \ T_j P| <= (3/100)|P|`. So `|P ∩ H|/|P|` is between `47/100` and `53/100`.

*But this cut is cheap.* `d(P ∩ H) <= dP + h(P) <= 2 delta |P|`. By (**), `(47/100) gamma |P| <= 3 delta |P| <= (3/100) gamma |P|`. This is a contradiction.

So `G` is not sofic if `k` has infinite order. This proves Theorem 2. QED

*Remark.* Only two properties of `E` were used in this section: `E` is finitely generated, and every sofic approximation of `E` is, after changing a vanishing share of the edges, a disjoint union of expanders with a common constant.

## 5. The example

Write `m(x,g,y,t)` for the matrix in the statement. Then `m(x,g,y,t) m(x',g',y',t') = m(x' + xg', gg', gy' + y, t' + xy' + t)`.

*Property (T).* Let `H_1` be the group of all `m(x,g,0,0)` and `H_2` the group of all `m(0,g,y,0)`. Both are isomorphic to `SL_3(Z) x| Z^3`, which has property (T) (Bekka, de la Harpe, Valette, *Kazhdan's property (T)*, Corollary 1.4.16 and Theorem 1.7.1: it is a lattice in `SL_3(R) x| R^3`). With `x = (t,0,0)` and `y = (1,0,0)^T` we have `m(x,1,0,0) m(0,1,y,0) = m(x,1,y,t)` and `m(0,1,y,0) m(x,1,0,0) = m(x,1,y,0)`, so `m(0,1,0,t)` is a product of four elements of `H_1 ∪ H_2`. Since `m(x,1,0,0) m(0,g,y,0) = m(xg,g,y,xy)`, every element of `E` is a product of at most 6 elements of `H_1 ∪ H_2`. By property (T) of `H_1` and `H_2` there are a finite set `S` and `eps > 0` such that a unit vector which each element of `S` moves by at most `eps` is moved by at most `1/7` by every element of `H_1 ∪ H_2`, in every unitary representation of `E`. Then every element of `E` moves it by at most `6/7`, so the closed convex hull of its orbit has an element of least norm, which is invariant and not 0. So `E` has property (T).

*G_theta.* This is `G` for `K = R/theta Z` and `k = 1 mod theta Z`: the map `(m(x,g,y,t), a) -> m(x,g,y, t + a)` is a homomorphism from `E x K` onto `G_theta` with kernel `<(z, k^-1)>`. The order of `k` is finite exactly if some positive integer is in `theta Z`, that is, if `theta` is rational. If the order is `m`, then `E/<z^m>` is the group of these matrices with `t` in `Z/m`. It is residually finite, by reduction modulo the multiples of `m`. So it is sofic, and part 2 of Theorem 2 applies.

*G_p.* This is `G` for `K = Z_p` and `k = 1`, which has infinite order.

Both are unimodular by Section 0, and the centre is exactly `K`: `Q` has trivial centre. This proves Theorem 1.

## 6. No discrete reason

`Q = SL_3(Z) x| (Z^3 + Z^3)` is isomorphic to a subgroup of `SL_4(Z) x SL_4(Z) < SL_8(Z)`, by the two blocks `(1 x; 0 g)` and `(g y; 0 1)`. So it and all its subgroups are residually finite.

- *Discrete subgroups.* Let `D < G_p` be discrete. Then `D ∩ Z_p` is finite, so it is trivial. So `D` embeds in `Q`.
- *Discrete quotients.* Let `N` be a compact open normal subgroup of an open subgroup `O`. Then `N ∩ Z_p = p^i Z_p` for some `i`. This is central, and `R = O/(N ∩ Z_p)` is a subgroup of `G_p/p^i Z_p = E/<z^(p^i)>`, so it is residually finite. `O/N` is the quotient of `R` by a finite normal subgroup `N_0`. If `r` is not in `N_0`, there is a normal subgroup of finite index in `R` that does not meet the finite set `r N_0`; so `r` survives in a finite quotient of `R/N_0`.
- *Inverse limit, dense subgroup.* `G_p` is the inverse limit of the groups `G_p/p^i Z_p`, because `Z_p` is compact. `Z` is dense in `Z_p`, so `E` is dense in `G_p`.
- *No lattice.* A lattice would be residually finite, hence sofic, and then `G_p` would be sofic by BB, Theorem 3.9. (Directly: a lattice `D` maps isomorphically to a subgroup of finite index in `Q`. This contains the images of some `m(x,1,0,0)`, `m(0,1,y,0)` with `xy != 0`. The commutator of their lifts in `D` is `m(0,1,0,xy)`, which lies in `D ∩ Z_p = 1`, a contradiction. The same argument works for `G_theta` with irrational `theta`: there `D ∩ K` is finite, and `xy` has infinite order in `K`.)
- *Matrices.* `G_p -> SL_5(Q_p)` is continuous and injective. `G_p -> SL_8(Z) x SL_5(Q_p)` is continuous and injective, and proper, because the preimage of a compact set lies in finitely many cosets of the compact group `Z_p` and is closed. So its image is closed.

## 7. Matrix models

Let `G` be `G_theta` or `G_p`. Since `K` is compact, open and central, the characters `chi` of `K` give central projections in the von Neumann algebra `L(G)` with sum 1, and the part of `chi` is the von Neumann algebra of `Q` twisted by the cocycle `chi(k)^c`. For a complex number `u` with `|u| = 1` let `tau_u` be the character of `E` with `tau_u(z^j) = u^j` and `tau_u(e) = 0` for `e` outside `<z>`. Its von Neumann algebra is the algebra of `Q` twisted by `u^c`. If `u` has finite order `m`, this algebra is a direct summand of `L(E/<z^m>)`, which embeds in `R^omega`, because `E/<z^m>` is residually finite. In general `tau_u` is the pointwise limit of `tau_(u_i)` with `u_i` of finite order, and the set of traces of a countable group whose von Neumann algebra embeds in `R^omega` is closed under pointwise limits. So all summands of `L(G)` embed in `R^omega`. QED

## 8. A remark on surface groups (sketch; not used)

Let `E` be a central extension by `Z` of the fundamental group `Q` of a closed surface of genus at least 2. Then `G` is sofic for all `K` and `k`: in a large finite cover of the surface remove one disc. The rest is homotopy equivalent to a graph, so the pulled back extension splits there, and this gives sets `V`, `V'` and a function `b` with values in `Z k` as in Lemma 1, from which one gets models `V x K` of `G`. So some condition on `E` is needed in Theorem 2.
