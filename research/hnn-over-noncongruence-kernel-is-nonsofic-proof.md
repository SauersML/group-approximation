---
rg: 2
id: hnn-over-noncongruence-kernel-is-nonsofic-proof
kind: route
title: In every finite action an element outside the kernel acts like an element of the kernel, and property (T) makes this uniform
target: hnn-over-noncongruence-kernel-is-nonsofic
requires:
  - thom-sl-and-sp-over-z-flexibly-p-stable
---

## 1. The criterion

**Structure of `E`.** The map `m a -> m chi(m) a` is an automorphism of the subgroup `M x A` of `Q x A`. So `E` is the HNN extension of `Q x A` with stable letter `z` and associated subgroups `M x A`. Hence `Q x A` embeds in `E`. The subgroup `A` commutes with `Q` and with `z`, so it is central.

**Nonsoficity.** Suppose `E` is sofic. Take a sofic approximation of `E` on finite sets `X_n`. Restricted to `Q` it is asymptotically multiplicative. By flexible stability there are finite sets `Y_n` containing `X_n`, `|Y_n|/|X_n| -> 1`, and actions of `Q` on `Y_n` that agree with it asymptotically. Extend the permutations of `X_n` that belong to `z` and to the elements of `A` by the identity. All fixed relations of `E` among elements of `Q`, `A` and `z` still hold outside
`o(|Y_n|)` points, and each `a != 1` in `A` still moves all but `o(|Y_n|)` points. Write `z_n` and `a_n` for these permutations, and let `Q` act on `Y_n` by the actions just found.

Let `Z_n` be the permutation matrix of `z_n`. The group `M_0` acts unitarily on the `Y_n x Y_n` matrices with norm `||X||^2 = |Y_n|^(-1) Tr(X^* X)` by `m.X = m X m^(-1)`. For permutation matrices `||X-Y||^2` is twice the normalized Hamming distance. Let `S_0` be a finite generating set of `M_0` and `k > 0` a Kazhdan constant: every vector `v` of a unitary representation of `M_0` has distance at most `(1/k) max over s in S_0 of ||s v - v||` from the invariant vectors. Since `z` commutes with
`M_0` in `E`, `d_n = max over s in S_0 of ||s.Z_n - Z_n||` tends to `0`. So

`||m_0.Z_n - Z_n|| <= 2 d_n/k` for all `m_0` in `M_0`.   (1)

Choose `m` in `M` with `a = chi(m) != 1`. Let `K_n` be the kernel of the action of `Q` on `Y_n`, a normal subgroup of finite index. By (D), `m = m_0 k_0` with `m_0` in `M_0` and `k_0` in `K_n`, both depending on `n`. So `m` and `m_0` act in the same way on `Y_n`, and by (1) `||m.Z_n - Z_n||` tends to `0`: the permutations `m z_n m^(-1)` and `z_n` agree outside `o(|Y_n|)` points. In `E` we have `z m z^(-1) = m a` with `a` central, so `m^(-1) z m = a z` and
`m z m^(-1) = a^(-1) z`. So the permutation of `a^(-1)` fixes all but `o(|Y_n|)` points. This contradicts `a != 1`.

**Residual finiteness of `E/A`.** It is the HNN extension `< Q, z | z m z^(-1) = m, m in M >`. Let `u = q_0 z^(e_1) q_1 ... z^(e_k) q_k`, `e_i = 1` or `-1`, be a reduced word, so `q_i` is outside `M` whenever `e_i = -e_(i+1)`, and `u = q_0 != 1` if `k = 0`. As `Q` is residually finite and `M` is closed in the profinite topology, there is a homomorphism `p` from `Q` to a finite group such that `p(q_0) != 1` if `k = 0`, and `p(q_i)` is outside `p(M)` for the finitely many `q_i` in question. The image of `u` in
`< p(Q), z | z c z^(-1) = c, c in p(M) >` is given by a reduced word, so it is not trivial (Britton's lemma). This HNN extension of a finite group is virtually free, hence residually finite.

## 2. The example

**Property (T).** `G = SL_3(O)` is a lattice in `SL_3(C)`, which has real rank 2. So `G` and its subgroups of finite index have property (T) (Kazhdan).

**The character.** Let `P` be the profinite completion of `G`, `R` its congruence completion, and `C` the kernel of the natural surjection `P -> R`. By Bass, Milnor and Serre, *Solution of the congruence subgroup problem for SL_n (n >= 3) and Sp_2n (n >= 2)*, Publ. Math. IHES 33 (1967), 59--137, `C` is isomorphic to `mu(F)`, since `F` is totally imaginary. (They state this for the completions of `SL_3(F)` in the arithmetic and the congruence topology. `G` is open in both, so the kernel is the same.) As `C` is finite, there is an open normal subgroup `U` of `P` with `U cap C = 1`. Both `U` and `C` are normal, so they commute, and `V = UC` is the
direct product of `U` and `C`, an open subgroup of `P`. Regard `G` as a subgroup of `P` and put

`M = G cap V`,  `chi : M -> V/U = C`,  `M_0 = ker chi = G cap U`.

As `G` is dense in `P` and `U`, `V` are open, `M` is dense in `V` and `M_0` is dense in `U`. So `chi` is onto `A = C`. The images of `U` and `V` in `R = P/C` are equal. Hence

`M_0` and `M` have the same closure in `R`, so they have the same image in `SL_3(O/kO)` for every `k >= 1`.   (2)

`V` contains `C`, so `V` is the inverse image of an open subgroup of `R`, and `M` is a congruence subgroup of `G`. `M_0` is not one: by (2) it would then be equal to `M`.

**Condition (D).** Let `K` be a normal subgroup of finite index in `Q = SL_6(Z)`. By the congruence subgroup theorem for `SL_6(Z)` (Bass, Lazard and Serre; Mennicke), `K` contains the kernel of `Q -> SL_6(Z/k)` for some `k`. Let `m` be in `M`. By (2) there is `m_0` in `M_0` with `m = m_0` modulo `kO`. Then `m_0^(-1) m` acts trivially on `O^3/k O^3 = (Z/k)^6`, so it is in `K`.

**`M` is closed in the profinite topology of `Q`.** Let `q` be in `Q` outside `M`. If `q` is not in `G`, then `q` does not commute with multiplication by some element of `O`, or it does and its determinant over `O` is not `1`. Extend this determinant to all integer 6x6 matrices by taking the determinant of the 3x3 matrix over `O` formed by the images of the standard basis vectors of `O^3`; its two coordinates are integer polynomials in the entries. So these are failures of polynomial equations with integer coefficients in the entries of `q`, which hold on `G`; so they persist modulo some `k`, and the image of `q` in `SL_6(Z/k)` is outside the image of `G`. If `q` is in `G`, let `k` be such that `M` contains all elements of `G` congruent to `1` modulo
`kO`. If `q` were congruent to some `m` in `M` modulo `k`, then `m^(-1) q` would be in `M`, and so would `q`.

**Conclusion.** `Q` is flexibly stable by Thom, https://arxiv.org/abs/2612.24298, Theorem A(i), recorded as `thom-sl-and-sp-over-z-flexibly-p-stable`. This is the only use of that claim; Section 1 does not need it. `M_0` has finite index in `G`, so it has property (T). By Section 1, `E` is nonsofic and `E/A` is residually finite. `Q` is finitely presented and `M` is finitely generated, so `E` is finitely presented: the relations for generators of `M` and of `A` suffice. QED
