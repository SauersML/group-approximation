---
rg: 2
id: simple-nonhyperlinear-group-closes-big-groups-proof
kind: route
title: A simple nonhyperlinear subgroup dies and normally generates everything, for any such subgroup
target: simple-nonhyperlinear-group-closes-big-groups
requires: []
---

Let `H` be as in the statement: countable, infinite, simple, not hyperlinear. The proof is that of `big-groups-have-no-maps-to-hyperlinear-groups-proof`, where `H` is the unit group of the binary Leavitt algebra; no other property of that group was used there. It is written out here so that nothing depends on that group.

## 1. The principle

**Lemma 1.** *Let `Gamma` contain a copy of `H` whose normal closure is `Gamma`. Then every homomorphism `f` from `Gamma` to a locally hyperlinear group is trivial.*
The kernel of `f` restricted to `H` is `1` or `H`. If it is `1`, then `H` is isomorphic to the countable group `f(H)`, which is hyperlinear; contradiction. So `H` lies in the normal subgroup `ker f`, and `ker f = Gamma`.

## 2. The five groups

1. **`Sym(N)`.** `H` acts on itself by left translation, a free action on a countable infinite set. The normal subgroups of `Sym(N)` are `1`, the finitary alternating group, the finitary symmetric group and `Sym(N)` (Schreier and Ulam 1933; Baer 1934). A nontrivial element of `H` moves every point, so the normal
   closure of `H` is `Sym(N)`.

2. **`U(l^2)`.** Permutation matrices embed `Sym(N)` in `U(l^2)`. Let `f` be a homomorphism from `U(l^2)` to a locally hyperlinear group. By item 1, `f` is trivial on `Sym(N)`. Let `t` be the permutation matrix of an involution with infinitely many 2-cycles. Both eigenspaces of `t`, for `1` and `-1`, are infinite-dimensional. All
   self-adjoint unitaries with this property are conjugate in `U(l^2)`, so `f` kills all of them. A self-adjoint unitary `s` with a finite-dimensional eigenspace `F` (possibly `0`) for the eigenvalue `e` has an infinite-dimensional eigenspace `E` for `-e`. Split `E = E_1 + E_2` orthogonally with both parts infinite-dimensional, and let `r` be `-1` on
   `E_1` and `1` on `E_2 + F`. Then `r` has infinite-dimensional eigenspaces, and `sr` is `e` on `E_1 + F` and `-e` on `E_2`, so it has them too. So `f(s) = f(sr) f(r) = 1`. By Halmos and Kakutani (*Products of symmetries*, Bull. Amer. Math. Soc. 64 (1958), 77--78) every unitary on `l^2` is a product of four self-adjoint unitaries. So `f` is trivial.

3. **`Homeo(C)`.** `H` acts on the Cantor set `{0,1}^H` by translating coordinates, faithfully. `Homeo(C)` is simple (R. D. Anderson, *The algebraic simplicity of certain groups of homeomorphisms*, Amer. J. Math. 80 (1958), 955--963). So the normal closure of `H` is everything.

4. **`Aut([0,1], lambda)`.** `H` acts on `{0,1}^H` with the product of the uniform measures, a space isomorphic to `([0,1], lambda)`. For `h != 1` there are infinitely many `g_i` such that the pairs `{g_i, h^(-1) g_i}` are pairwise disjoint. A point fixed by `h` takes equal values on each pair, which has probability `0`. So the action is
   faithful modulo null sets. The group is simple (A. Fathi, *Le groupe des transformations de [0,1] qui preservent la mesure de Lebesgue est un groupe simple*, Israel J. Math. 29 (1978), 302--308).

5. **`U(M)`, `M = L(H)`.** The group `H` has only infinite conjugacy classes apart from `{1}`: a finite class of `h != 1` would give a centralizer of finite index, which contains a normal subgroup of finite index; as `H` is infinite and simple this is `H`, so `h` would be central, which is impossible in a nonabelian simple group. (`H` is nonabelian since abelian groups are amenable, hence hyperlinear.)
   So `M` is a II_1 factor, separable because `H` is countable, and `H` embeds in `U(M)`, meeting the scalars `T` trivially. Let `K` be the normal closure of `H` in `U(M)`. The group `U(M)/T` is simple (de la Harpe; see Dowerk and Thom, https://arxiv.org/abs/1506.08549, Corollary 7.7). So `K T = U(M)`. As `T` is central,
   `[U(M), U(M)] = [K, K]` is contained in `K`. It remains to see that `U(M)` is perfect. Identify `M` with `M_4(pMp)` for a projection `p` of trace `1/4`. The self-adjoint unitaries `s = diag(1,1,-1,-1)` and `y = diag(1,-1,1,-1)` satisfy `sy = diag(1,-1,-1,1) = x y x^(-1)` for a permutation matrix `x`. So `s = x y x^(-1) y^(-1)` is
   a commutator, and it has trace `0`. By Dowerk and Thom, Corollary 3.2, every element of `U(M)` is a product of conjugates of `s`. So `U(M)` is perfect and `K = U(M)`.

Lemma 1 applies in cases 1, 3, 4 and 5, and case 2 was shown directly. QED

*Any nonhyperlinear countable group `G` serves for cases 1 to 4.* It is infinite, and `f` is not injective on `G`, so `ker f` contains some `g != 1` of `G`. In case 1 such a `g` moves every point; in cases 3 and 4 the big group is simple. So `ker f` is everything. Case 2 follows from case 1, as above.

## 3. The listed targets are locally hyperlinear

- **`U(N)` with `(N, tau)` embeddable in a tracial ultraproduct of matrix algebras.** Let `K` be a countable subgroup. For `k` in `K` put `p(k) = diag(k, 1)` in `U(M_2(N))`. Its normalized trace is `(tau(k)+1)/2`, of absolute value less than `1` if `k != 1`, because `tau(k) = 1` forces `k = 1`. The homomorphism `k -> (p(k) (x) conj p(k))^{(x) m}`
  has trace `|(tau(k)+1)/2|^{2m}`, which tends to `0` as `m` grows, for every `k != 1`. The algebras used embed again in tracial ultraproducts of matrix algebras. So `K` has approximate homomorphisms to finite-dimensional unitary groups with trace near `0` off the identity: it is hyperlinear.
- **Metric ultraproducts of finite symmetric groups.** They embed in such unitary groups through permutation matrices.
- **Compact Hausdorff groups.** By Peter and Weyl a countable subgroup embeds in a countable product of groups `U(n_i)`. This is a subgroup of the unitary group of the `l^infinity` direct sum of the algebras `M_(n_i)`, which is finite with a faithful normal tracial state, given by positive weights of sum 1. For rational weights with finitely many summands this algebra embeds in a matrix algebra; the general case follows by approximating the weights, so it embeds in a tracial ultraproduct of matrix algebras.
- **Residually finite groups.** Their countable subgroups are residually finite, hence sofic, hence hyperlinear.
- **Groups of matrices of finite size over fields.** Finitely generated ones are residually finite (Malcev), and hyperlinearity of a countable group only depends on its finitely generated subgroups.
