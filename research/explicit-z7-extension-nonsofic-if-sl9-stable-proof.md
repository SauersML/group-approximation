---
rg: 2
id: explicit-z7-extension-nonsofic-if-sl9-stable-proof
kind: route
title: Finite quotients of SL_9(Z[1/2]) cannot see the residue character at 2 of a division algebra lattice
target: explicit-z7-extension-nonsofic-if-sl9-stable
requires: []
---

`H` is the algebraic group `SL_1(D)` over the rationals, a form of `SL_3`, simply connected and absolutely almost simple. For a prime `q` let `O_q` be the completion of `O`.

## 1. Facts about `M`

**(a) `M` is in `Q`.** The determinant of left multiplication by `x` on `D` is `nrd(x)^3`.

**(b) `M` has property (T), is infinite and finitely generated.** `D` has odd degree, so it splits over the reals, and `H(R) = SL_3(R)`. `D_2` is a division algebra, so `H(Q_2)` is compact. `M = H(Z[1/2])` is a lattice in `H(R) x H(Q_2)` (Borel and Harish-Chandra). As the second factor is compact, `M` projects with finite kernel to a lattice in `SL_3(R)`. Lattices in `SL_3(R)` are infinite, and they have property (T) by Kazhdan, so are finitely generated. The same holds for `M`.

**(c) `chi` is onto.** Let `K_2` be the kernel of the reduction `H(Q_2) -> F_8^*`; note that all of `H(Q_2)` lies in `O_2^*`, because `O_2` consists of the elements of integral norm. `K_2` is open. The unramified cubic extension of `Q_2` embeds in `D_2`. It contains a 7th root of unity `w` that reduces to a generator of `F_8^*`, and `nrd(w) = w^(1+2+4) = 1`. So the reduction is onto. By strong approximation for `H` with respect to the real place
(Kneser, Platonov; `H(R)` is not compact), `H(Q)` is dense in the finite adelic points. The intersection of `H(Q)` with the open subgroup `H(Q_2) x prod_(q odd) H(O_q)` is `M`. So

> `M` is dense in `H(Q_2) x prod_(q odd) H(O_q)`.   (*)

In particular `chi` maps `M` onto `Z/7`. Let `M_0 = ker chi`, a subgroup of index 7. It has property (T).

**(d) `M` is separable in `Q`:** for `g` in `Q` outside `M` there is an odd `m` such that the image of `g` in `SL_9(Z/m)` is not in the image of `M`. An element `g` of `Q` is in `M` exactly when it commutes with right multiplication by the elements of a basis of `O` and the element `x = g(1)` of `O[1/2]` has `nrd(x) = 1`; indeed the first condition says that `g` is left multiplication by `x`. These are polynomial conditions on the entries of `g` with
coefficients in `Z[1/2]`. If `g` violates one of them, the value of that polynomial at `g` is a nonzero element of `Z[1/2]`, so it is nonzero modulo some odd `m`. The conditions hold modulo `m` for all elements of the image of `M`.

**(e) Finite quotients do not see `chi`:** if `K` is a normal subgroup of finite index in `Q`, then `M_0 K = M K`. By the congruence subgroup theorem (Bass, Milnor and Serre 1967, for `SL_n`, `n >= 3`, over rings of `S`-integers of number fields with a real place), `K` contains the kernel of `Q -> SL_9(Z/m)` for some odd `m`. Let `x` be in `M`. By (*) there is `y` in `M` with `y = 1` modulo `m O[1/2]` and `chi(y) = -chi(x)`. Then `xy` is in `M_0` and `y` is in `K`.

## 2. Items 1 and 2

The map `m j^i -> m j^(i + chi(m))` is an automorphism of `M x <j>`, because `chi` is a homomorphism. So `E` is the HNN extension of `Q x <j>` with stable letter `z` and both associated subgroups equal to `M x <j>`. The base embeds in `E`, so `j` has order 7. It commutes with `Q` and `z`, so it is central. `Q` is finitely presented as an `S`-arithmetic group (Borel and Serre) and `M` is finitely generated, so `E` is finitely presented: it is enough to impose the relations
for generators of `M`.

The quotient `E/<j>` is the HNN extension `< Q, z | z m z^(-1) = m, m in M >`. It is residually finite. Let `w = q_0 z^(e_1) q_1 ... z^(e_k) q_k` be a reduced nontrivial word, `e_i = 1` or `-1`, with `q_i` outside `M` whenever `e_i = -e_(i+1)`. If `k = 0`, use that `Q` is residually finite. If `k >= 1`, use (d) to choose an odd `m` such that for the reduction `p` modulo `m` all those `p(q_i)` are outside `p(M)`; one `m` serves for finitely many elements, by taking a common multiple. The word maps to a reduced word in
the HNN extension `< p(Q), z | z c z^(-1) = c, c in p(M) >`, so its image there is not trivial (Britton). That group is an HNN extension of a finite group, hence virtually free and residually finite. This proves item 1.

*Item 2.* Let `h : E -> F` be a homomorphism to a finite group and let `K` be the kernel of `h` on `Q`. Choose `m` in `M` with `chi(m) = 1`, and by (e) an `m_0` in `M_0` with `h(m_0) = h(m)`. As `z` commutes with `m_0`, `h(m) h(j) = h(z m z^(-1)) = h(z) h(m_0) h(z)^(-1) = h(m_0) = h(m)`. So `h(j) = 1`.

## 3. Item 3

Suppose `Q` is flexibly stable and `E` is sofic. Take a sofic approximation of `E` on finite sets `V_n`. Its restriction to `Q` is a sofic approximation of `Q`. So there are finite sets `W_n` containing `V_n` with `|W_n|/|V_n| -> 1` and actions of `Q` on `W_n` that agree with the approximation, for each fixed element of `Q`, outside `o(|W_n|)` points. Extend the permutations of `V_n` that approximate `z` and `j` to `W_n` by the identity, and call them `z_n, j_n`. For fixed relations of `E` in `Q, z, j`
the errors are still `o(|W_n|)`, and `j_n` moves all but `o(|W_n|)` points.

Let `Z_n` be the permutation matrix of `z_n`. On the space of `W_n x W_n` matrices with the norm `||X||^2 = |W_n|^(-1) Tr(X^* X)` the group `M_0` acts unitarily by conjugation, `m.X = m X m^(-1)`, through its action on `W_n`. For permutation matrices `||X - Y||^2` is twice the normalized Hamming distance. Let `S_0` be a finite generating set of `M_0` and `k > 0` a Kazhdan constant for it. As `z` commutes with `S_0` in `E`,
`d_n = max over s in S_0 of ||s.Z_n - Z_n||` tends to `0`. By property (T), `Z_n` has distance at most `d_n/k` from the space of `M_0`-invariant matrices. Hence

`||m_0.Z_n - Z_n|| <= 2 d_n / k`  for *all* `m_0` in `M_0`.

Fix `m` in `M` with `chi(m) = 1`. The kernel of the action of `Q` on the finite set `W_n` is a normal subgroup of finite index. By (e) there is `m_0` in `M_0`, depending on `n`, that acts on `W_n` as `m` does. So `||m.Z_n - Z_n|| <= 2 d_n/k`, which tends to `0`: the permutations `m z_n m^(-1)` and `z_n` agree outside `o(|W_n|)` points. But `z m z^(-1) = m j` in `E`, that is `m^(-1) z m = j z` as `j` is central, equivalently `m z m^(-1) = j^(-1) z`. So `j_n^(-1)` fixes all but
`o(|W_n|)` points. This contradicts the choice of the approximation. QED

## Remark

The proof uses flexible stability only for sofic approximations of `Q` that extend to `E`. The argument with `M_0` shows more: if `E` is sofic, the resulting sofic approximations of `Q` stay a definite distance away from all actions on finite sets.
