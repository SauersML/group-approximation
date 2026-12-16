---
rg: 2
id: fp-groups-with-infinitely-many-primes-proof
kind: route
title: "Central roots of unity in a solvable group give idempotents, the Leavitt algebra kills the K-theory, and affine groups have no centre; equalities in a recursively presented group can be listed, and so can its factors"
target: fp-groups-with-infinitely-many-primes
requires:
  - leavitt-tensors-over-every-coefficient-algebra
  - spectrum-of-a-group
  - ara-cortinas-leavitt-tensor-k-theory-vanishes
  - crossed-product-rings-inherit-fjc-with-additive-coefficients
  - leavitt-center-is-coefficient-field
---

`F` is the algebraic closure of `F_2`, `F^x` its multiplicative group. `L` is the Leavitt algebra over `F_2`.

## 1. Theorem 1

Let `Q` and `D` be as in Theorem 1. `D` is a central subgroup, a torsion group without elements of order 2. Put `A = F_2[Q] ⊗ L`. This is also the group ring `L[Q]`.

**Finite subgroups.** Every finite subgroup of `Q` lies in `D`. So it is central, abelian and of odd order.

**K-theory.** *All `K_n(A)`, `n` in `Z`, are zero.* `Q` is solvable, so it satisfies the Farrell-Jones conjecture with coefficients in additive categories (C. Wegner, *The Farrell-Jones conjecture for virtually solvable groups*, J. Topology 8 (2015)). So `K_*(L[Q])` is the value of a `Q`-homology theory on the classifying space for virtually cyclic subgroups, and the value of this theory on an orbit `Q/V` is `K_*(L[V])` (part 2 of `crossed-product-rings-inherit-fjc-with-additive-coefficients`). It is enough to show that `K_*(L[V]) = 0` for every virtually cyclic `V`; then the theory is zero on every complex built from such orbits.

If `V` is finite, `F_2[V]` is a finite product of finite fields. Let `V` be infinite. It has a finite normal subgroup `E` such that `V/E` is infinite cyclic or infinite dihedral. The second case is impossible: a subgroup of order 2 of `V/E` would give a subgroup of even order `2|E|` in `V`. So `V/E` is infinite cyclic, and as `E` is central, `V ≅ E x Z`. So `F_2[V]` is a finite product of rings of Laurent polynomials in one variable over finite fields. In both cases `F_2[V]` is a commutative noetherian regular ring, and so are its polynomial rings; so it is regular supercoherent, and `K_*(L ⊗ F_2[V]) = 0` by Ara and Cortinas (`ara-cortinas-leavitt-tensor-k-theory-vanishes`, part 2).

**Finite presentation.** `F_2[Q]` is a finitely presented ring. So `G_Q = Aff(A)` is finitely presented by `leavitt-tensors-over-every-coefficient-algebra`, part 3.

**Centre and direct factors.** `A^5 ≅ A` as right modules, so `G_Q ≅ A^5 x| GL_5(A)`, and `GL_5(A) = E_5(A)` by part 1 of the same page. Section 4 of `spectrum-of-a-group-proof` treats `R^3 x| E_3(R)` for all rings `R`. It uses of the number 3 only that there are three different indices. So Lemmas 2 and 3 there hold with 5 in place of 3: the centre is trivial, and the direct factors correspond to the central idempotents `e` of `A`; the factor of `e` is `Aff(eA)`.

**Central idempotents.** The centre of a tensor product of algebras over a field is the tensor product of the centres, and the centre of `L` is `F_2`. So the centre of `A` is that of `F_2[Q]`.

*Every central idempotent `e` of `F_2[Q]` lies in `F_2[D]`.* The set of the group elements that occur in `e` is finite and invariant under conjugation. Let `H` be the group it generates. Its generators have finitely many conjugates, so the centre of `H` has finite index, and `[H,H]` is finite (Schur), so `[H,H] ⊂ D`. If `g` in `H` has a power in `D`, then `g` has finite order and is in `D`. So `H/(H ∩ D)` is a finitely generated torsion-free abelian group `Z^t`. As this quotient is finitely presented, `H ∩ D` is finitely generated as a normal subgroup of `H`; it is central, so it is a finitely generated torsion abelian group, so finite. So `F_2[H ∩ D]` is a product of finite fields `E_i`, with central idempotents of `F_2[H]`, and `F_2[H]` is the product of the rings `⊕ E_i u_g`, `g` in `Z^t`, where `u_g u_h` is a nonzero element of `E_i` times `u_{gh}`. Order the group `Z^t`. The product of the leading terms of two nonzero elements is not zero. So each of these rings has no zero divisors, and its only idempotents are 0 and 1. So `e` is in `F_2[H ∩ D]`.

**The space.** For a finite abelian group `E` of odd order, `F_2[E]` is a product of finite fields, and its primitive idempotents correspond to the ring homomorphisms `F_2[E] -> F` up to the automorphisms of `F`, so to the finite set `Hom(E, F^x)` modulo `χ ~ χ^2`. `D` is the union of its finite subgroups `E`. So the Stone space of the idempotents of `F_2[D]` is the inverse limit of these finite sets. `Hom(D, F^x)` is the inverse limit of the finite groups `Hom(E, F^x)`, and the maps between them are onto, because `F^x` is divisible. The closure `Γ` of the powers of 2 in the units of the profinite ring that acts on `Hom(D, F^x)` is a compact group. By compactness the inverse limit of the quotients is the quotient `Hom(D, F^x)/Γ`. This is Theorem 1.

## 2. Theorem 2

**The groups `Q_p`.** Let `p` be an odd prime and `Γ_p` the group of all upper triangular 4 by 4 matrices with diagonal `(1, p^i, p^j, 1)`, `i, j` in `Z`, and entries in `Z[1/p]`. It is a subgroup of finite index in a finitely presented group of Abels (who allows all units of `Z[1/p]` at the two middle places), so it is finitely presented: H. Abels, *An example of a finitely presented solvable group*, LMS Lecture Note Ser. 36 (1979), 205-211; Lemma 2 of `fp-group-isomorphic-to-its-direct-square-proof` is a complete proof for `p = 2`, with a longer last block, and it holds for every `p` when 2 is replaced by `p`. The matrices `x(c)` with ones on the diagonal and one more entry `c` in the upper right corner are central. Let `Q_p = Γ_p / x(Z)`, and let `C_p` be the image of `x(Z[1/p])`. So `Q_p` is finitely presented and solvable, and `C_p ≅ Z[1/p]/Z` is central.

*The elements of finite order in `Q_p` are those of `C_p`.* Let `g` in `Γ_p` have a power `g^n`, `n ≥ 1`, in `x(Z)`. Then the diagonal of `g` is `(1,1,1,1)`. The group of unitriangular matrices modulo the corner is torsion-free, so `g` is in `x(Z[1/p])`.

So all finite products `Q` of groups `Q_p`, repetitions allowed, satisfy the assumptions of Theorem 1, and `D` is the product of the groups `C_p`. As `F^x` contains exactly one group isomorphic to `C_p`, and the endomorphism ring of `C_p` is the ring `Z_p` of `p`-adic integers, `Hom(C_p, F^x) ≅ Z_p`.

**1 and 2.** Let `p_1, ..., p_r` be different odd primes, `Q = Q_{p_1} x ... x Q_{p_r}`. The spectrum is `Z_{p_1} x ... x Z_{p_r}` modulo the closure `Γ` of the powers of 2 in the product `U` of the unit groups of the `Z_{p_i}`.

*`Γ` has finite index in `U`.* `Γ` is a closed subgroup of the abelian profinite group `U`, so it is the product of its pro-`q` parts. The pro-`p_i` part of `U` is the product of `1 + p_i Z_{p_i} ≅ Z_{p_i}` and a finite group. As 2 has infinite order in the units of `Z_{p_i}`, the pro-`p_i` part of `Γ` has an infinite image in `1 + p_i Z_{p_i}`, and an infinite closed subgroup of `Z_{p_i}` has finite index. For the finitely many other `q` with a nontrivial part, the pro-`q` part of `U` is finite.

So for every set `J` of indices and all numbers `m_i ≥ 0`, `i` in `J`, the points `(z_i)` with `z_i` in `p_i^{m_i}` times a unit for `i` in `J`, and `z_i = 0` for the other `i`, form finitely many orbits, at least one. The space is countable and compact. A point with exactly `q` coordinates equal to 0 has Cantor-Bendixson rank `q`. Induction on `q`: the image of `Γ` in the units at the nonzero coordinates has finite index, so it is open. So a point near the given one can be moved by `Γ` such that it has the same nonzero coordinates there, and at the other coordinates it has 0 or a number with a large `m_i`. So all other points near it have fewer zeros, so rank less than `q` by induction, and if `q ≥ 1` there are points with `q - 1` zeros among them, as near as we like. So the rank is `q`. The only point with rank `r` is `(0, ..., 0)`. By Mazurkiewicz and Sierpinski a countable compact space with one point of the highest rank `r` is homeomorphic to `ω^r + 1`.

**3.** Let `Q = Q_3 x Q_3`. The spectrum is `Z_3^2` modulo `Γ`. Here `Γ` is the full unit group of `Z_3`, since 2 generates the units modulo 9 and so modulo every power of 3. The space is compact, metrizable and totally disconnected. It has no isolated point: near the class of `(a,b)` with `a ≠ 0` there are the classes of `(a, b + 3^m)`, and these are different from each other, as `(b + 3^m)/a` is different; in the same way if `b ≠ 0`; and `(3^m, 0)` tends to `(0,0)`. So it is the Cantor set. A prime direct factor would belong to an isolated point. The spectrum is uncountable, so Theorem A, item 6, of `spectrum-of-a-group` gives continuum many prime quotients.

**The first example.** Let `Q = Q_3`, `C = C_3`, and let `C_m` be the subgroup of order `3^m` of `C`. Put `ε_m = Σ_{c in C_m} c` in `F_2[C]`. As `3^m` is odd, `ε_m` is an idempotent, `ε_0 = 1`, and `ε_l ε_m = ε_m` for `l ≤ m`. So the `e_m = ε_m - ε_{m+1}`, `m ≥ 0`, are orthogonal idempotents, not zero, with `1 = e_0 + ... + e_{m-1} + ε_m`. By Part 1, `F_2[C_m]` has exactly `m + 1` primitive idempotents: the orbits of 2 on `Z/3^m`, one for each power of 3. So these are `e_0, ..., e_{m-1}, ε_m`. So the finite sums of the `e_m` and their complements are all idempotents of `F_2[C]`, and the spectrum is `{0, 1, 2, ...}` with one limit point.

*The primes at finite points.* The factor at `m` is `Aff(e_m F_2[Q] ⊗ L)`. Multiplication by `ε_m` is the map from `F_2[Q]` onto `F_2[Q/C_m]`, and it takes `e_m` to the element `1 - Σ_{c in C_{m+1}/C_m} c`, which is the `e_0` of `Q/C_m`. Conjugation by `diag(3^m, 1, 1, 1)` is an automorphism of `Γ_3` that takes `x(c)` to `x(3^m c)`. So it gives an isomorphism from `Q/C_m = Γ_3/x(3^{-m} Z)` to `Q`, which takes `C_{m+1}/C_m` to `C_1`. So `e_m F_2[Q] ≅ e_0 F_2[Q]` for all `m`, and all these primes are isomorphic to `S = Aff(e_0 F_2[Q] ⊗ L)`. `S` is a direct factor of `G_Q`, so it is finitely presented. By the case `m = 1`, `F_2[Q] = e_0 F_2[Q] x ε_1 F_2[Q] ≅ e_0 F_2[Q] x F_2[Q]`, so `G_Q ≅ S x G_Q`.

*The prime at infinity.* It is the quotient of `A^5 x| E_5(A)` by the union of the factors of the finite sums of the `e_m`. Let `I` be the ideal of `A` generated by all `e_m`. A matrix in `E_5(A)` that is 1 modulo `I` is 1 modulo a finite sum `e` of the `e_m`, so its component in `E_5((1-e)A)` is 1, and it is in `E_5(eA)`. So the quotient is `(A/I)^5 x| E_5(A/I)`. In `A/I` all `ε_m` are 1, and `c ε_m = ε_m` for `c` in `C_m`, so `A/I = F_2[Q/C] ⊗ L`. By item 5 of Theorem A this prime is not finitely presented, because the point is not isolated. So it is not isomorphic to `S`.

## 3. Theorem 3

**1.** Let `s_1, ..., s_k` generate `G`, and let the words that are 1 in `G` be listed by a machine. Consider all tuples `d = (a_1, ..., a_k; b_1, ..., b_k)` of words with `s_i = a_i b_i` and `[a_i, b_j] = 1` in `G` for all `i, j`. They can be listed, `d_0, d_1, ...` (with repetitions). By Fact 0 of `spectrum-of-a-group-proof` each `d` gives a decomposition `G = A_d x B_d`, with `A_d` generated by the `a_i` and `B_d` by the `b_i`, and every decomposition arises in this way. The projection to `A_d` takes a word `w(s)` to `w(a)`, the one to `B_d` takes it to `w(b)`. The projection to `A ∩ C` is the composition of those to `A` and to `C`. So for every Boolean expression `t` in finitely many of the `A_{d_n}` one can compute words for the images of the `s_i` under the projection to the factor `t`. This factor is trivial exactly if these `k` words are 1 in `G`, and this can be listed.

So `B(G)` is the quotient of the free Boolean algebra on `d_0, d_1, ...` by an ideal that can be listed. Its Stone space is the set of all 0-1-sequences at which every `t` of this ideal has the value 0. Every `t` that is listed excludes finitely many finite words. So this set is effectively closed.

**2.** Let `Y` be nonempty and effectively closed. In section 5 of `spectrum-of-a-group-proof` replace the letters 0, 1 by the signs 1, -1, and take the ring `R_Y = K[Γ]/J K[Γ]` for this `Y`. `J` is the set of the elements of `K[C]` that vanish on `Y`. It can be listed: an element of `K[C]` is a function on finite sign words of some length `l`, and by compactness it vanishes on `Y` exactly if all words of length `l` at which it is not zero are excluded, together with all their continuations, by finitely many of the listed words. The group `Γ` has a solvable word problem. So the equalities between elements of `R_Y` can be listed, and so can those in the group `R_Y^3 x| E_3(R_Y)` of vectors and matrices. This group is finitely generated, has trivial centre and spectrum `Y`. QED

**Counting.** There are continuum many countable Boolean algebras up to isomorphism (well known), so continuum many compact metrizable totally disconnected spaces. There are countably many machines.
