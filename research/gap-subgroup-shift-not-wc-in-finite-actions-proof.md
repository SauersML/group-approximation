---
rg: 2
id: gap-subgroup-shift-not-wc-in-finite-actions-proof
kind: route
title: In a finite action almost H-invariant functions are close to H-invariant ones, and these are invariant under every element that finite quotients cannot separate from H
target: gap-subgroup-shift-not-wc-in-finite-actions
requires:
  - burton-juschenko-misses-locally-finite-by-integral
---

Let `m`, `S` and `k` be as in the definitions. A finite `Q`-set `V` carries the uniform probability, `L^2(V)` has the norm `|f|^2 = average of |f(v)|^2`, and `(q.f)(v) = f(q^(-1)v)`. The gap inequality does not depend on the normalization. If `H` has property (T), a finite Kazhdan set `S` of `H` and its constant give the uniform gap: apply the Kazhdan inequality to the orthogonal complement of the invariant vectors.

**Fact (*).** Every `H`-invariant function on a finite `Q`-set `V` is invariant under `m`. The kernel `K` of the action is a normal subgroup of finite index, so `m = hq` with `h` in `H` and `q` in `K`, and `m` acts on `V` as `h`.

## Item 1

Suppose `X` is weakly contained in finite actions. Let `P(x) = x(H)`, the coordinate at the coset `H`. Then `P(qx) = x(q^(-1)H)`. For `s` in `S`, `P(sx) = P(x)`. As `m^(-1)H != H`, the values `P(mx)` and `P(x)` are independent and fair, so they differ with probability `1/2`.

Let `F = S u {1, m}` and `eps > 0`, and take `V` and `p : V -> {0,1}` as in the definition. For uniform `v`, `p(sv) != p(v)` has probability at most `eps` for `s` in `S`, and `p(mv) != p(v)` has probability at least `1/2 - eps`. For `q` in `Q`, `|q.p - p|^2 = |q^(-1).p - p|^2` is the probability that `p(qv) != p(v)`. So `|s.p - p| <= eps^(1/2)` for `s` in `S`, and some `H`-invariant `f` has `|p - f| <= eps^(1/2)/k`. By (*), `m.f = f`, so `|m.p - p| <= 2 eps^(1/2)/k`. But `|m.p - p|^2 >= 1/2 - eps`. For small `eps` this is a contradiction.

If `Y` has `X` as a factor by `phi : Y -> X` and `Y` is weakly contained in finite actions, then so is `X`: use the partitions `P o phi`.

## Item 2

Let `a` be the generator of the copy of `Z/2` at the coset `H`. Then `a` commutes with `H`, and `m a m^(-1)` is the generator at `mH != H`, so `m a m^(-1) != a`. Suppose `W` is sofic, with a sofic approximation on finite sets `X_n`. Its restriction to `Q` is asymptotically multiplicative, so flexible stability gives finite sets `Y_n` containing `X_n`, `|Y_n|/|X_n| -> 1`, and actions of `Q` on `Y_n` that agree with it asymptotically. Extend the permutation of `a` by the identity to `a_n` in `Sym(Y_n)`, with permutation matrix `A_n`. `Q` acts by conjugation on the `Y_n x Y_n` matrices, which are the functions on the finite `Q`-set `Y_n x Y_n`. With the norm `|M|^2 = Tr(M^*M)/|Y_n|`, the square of the distance of two permutation matrices is twice the normalized Hamming distance.

Since `a` commutes with `S`, `max over s in S of |s.A_n - A_n|` tends to `0`. By the gap, `A_n` has distance tending to `0` from an `H`-invariant matrix `B_n`, and `m.B_n = B_n` by (*). So `|m.A_n - A_n|` tends to `0`: the permutations of `m a m^(-1)` and `a` agree on a proportion of points that tends to `1`. But distinct elements of `W` have permutations that differ on a proportion of points that tends to `1`. This is a contradiction.

## Item 3

`N = direct sum of Z/2 over Q/H` is countable, locally finite and abelian. Its dual group is `{0,1}^(Q/H)` with Haar measure, which is the fair product measure, and the dual action of `Q` permutes the coordinates as in the definition of `X`. So item 3 is part (b) of `burton-juschenko-misses-locally-finite-by-integral` for `N x| Q`.

## Item 4

Let `d >= 3` and `Q = SL(d,Z)`. By Aka, Gelander and Soifer, *Homogeneous number of free generators*, https://arxiv.org/abs/1205.1140, Theorem 1, `Q` contains a free subgroup `H` of finite rank that is dense in the profinite topology. `H != Q`, because `Q` is not free. Density says `HK = Q` for every normal subgroup `K` of finite index, so every `m` outside `H` shows that `H` is not closed.

Let `S` be a free basis of `H` with inverses. By the congruence subgroup theorem (Bass, Lazard and Serre; Mennicke) every finite `Q`-set `V` factors through `G_r = SL(d,Z/r)` for some `r`, and `H` is onto `G_r`. `H` is Zariski dense in `SL_d`, because it is onto `SL(d,Z/p)` for every prime `p`. By Bourgain and Varju, *Expansion in SL_d(Z/qZ), q arbitrary*, https://arxiv.org/abs/1006.3365, Theorem 1, the Cayley graphs of the groups `G_r` for the images of `S` are a family of expanders. By Cheeger's inequality there is `c > 0`, independent of `r`, with `sum over s in S of |sv - v|^2 >= c|v|^2` for every `v` in `l^2(G_r)` with sum zero. Every nontrivial irreducible representation of `G_r` occurs there, and both sides add over orthogonal sums, so the inequality holds for every vector orthogonal to the invariant vectors in every unitary representation of `G_r`. Hence, with `k = (c/|S|)^(1/2)`, every vector `v` has distance at most `(1/k) max over s in S of |sv - v|` from the `G_r`-invariant vectors. These are the `H`-invariant vectors, because `H` is onto `G_r`. This is the uniform gap. The same step is in `sl6z-has-nonsofic-doubles-and-mixing-actions-proof`.

## The remarks on the hypotheses

- **H closed.** Finitely many distinct cosets of `H` stay distinct in `Q/HK` for some normal `K` of finite index. So partitions of `X` that depend on finitely many coordinates have exact models in the finite `Q`-set `{0,1}^(Q/HK)`, and all others follow by approximation.
- **The gap in item 1.** Let `Q = Z[1/2]` and `H = Z`. Every subgroup of finite index `n` in `Q` is `nQ` with `n` odd, and `Z + nQ = Q`. So `H` is dense and proper, hence not closed. `Q` is amenable and residually finite, and all p.m.p. actions of such groups are weakly contained in finite actions (Gohla and Thom, https://arxiv.org/abs/2403.09582, Remark 3.16).
- **Stability in item 2.** Let `Q = Z[1/2]^3 x| SL(3,Z)` and `H = Z^3 x| SL(3,Z)`. A finite quotient of `Z[1/2]^3` has odd order `n`, and `Z^3 + n Z[1/2]^3 = Z[1/2]^3`. So `H` is dense in the profinite topology of `Q`, it is proper, and it has property (T), so item 1 applies. Let `Q_j = 2^(-j)Z^3 x| SL(3,Z)`, which contains `H` with index `8^j`. `W` is the increasing union of the groups `(Z/2)^(Q_j/H) x| Q_j`. Each is a split extension of a residually finite group by a finite group, hence residually finite. So `W` is sofic. ∎
