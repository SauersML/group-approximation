---
rg: 2
id: mf-with-traces-low-dimensional-amalgams-proof
kind: route
title: Kill the K-theoretic difference on the edge by adding the complex conjugate model, then make the two sides free over the edge inside its commutant
target: mf-with-traces-closed-under-low-dimensional-amalgams
requires: []
---

**Notation.** `Q` is the universal UHF algebra with trace `tr`, `w` a free ultrafilter on the integers, `Q_w` the norm ultrapower of `Q`, `J` the ideal of the `x` in `Q_w` with `tr_w(x^* x) = 0`, and `M = Q_w / J`. By Kirchberg and Rørdam, arXiv:1209.5311, Theorem 3.3, `M` is the tracial ultrapower `R^w` of the hyperfinite factor; it is
a II_1 factor.

A countable group `G` is MF with traces if and only if there is a homomorphism `pi : G -> U(Q_w)` with `tr_w(pi(g)) = 0` for all `g != 1`. (Matrix algebras embed unitally in `Q`, and unitaries of `Q` are norm limits of unitaries of matrix subalgebras.) Call such `pi` *regular*. The restriction of a regular homomorphism to a subgroup is regular.

Recall that projections in `Q`, and in matrices over `Q`, are equivalent if and only if they have the same trace. Hence `K_0(Q) = Q` (the rationals), and the class in `K_0(Q_w)` of a projection given by a sequence of projections `p_n` is determined by the sequence of the traces of the `p_n` along `w`. `K_0(Q_w)` is a rational vector space.

## Step 1. The class of a symmetrized model on the edge

Let `A` be a countable amenable group. Then `C*(A) = C*_r(A)` is nuclear and satisfies the UCT (Tu, *La conjecture de Baum--Connes pour les feuilletages moyennables*, K-Theory 17, 1999), and its canonical trace is faithful. A regular homomorphism `rho : A -> U(Q_w)` extends to a unital *-homomorphism `C*(A) -> Q_w`, also called `rho`, with `tr_w o rho` equal to the canonical trace.

*Complex conjugation.* Entrywise conjugation of matrices gives a conjugate-linear *-automorphism of `Q`, hence `j` of `Q_w`, with `tr_w(j(x))` the complex conjugate of `tr_w(x)`. It preserves traces of projections, so it is the identity on `K_0(Q_w)`. Let `c` be the conjugate-linear *-automorphism of `C*(A)` that fixes all group elements. For regular `pi` put
`pi'(g) = j(pi(g))`; this is again regular, and on `C*(A)` it is `j o pi o c`. So `K_0(pi') = K_0(pi) o K_0(c)`.

Let `pi^s = pi (+) pi'`, a homomorphism to the unitary group of `M_2(Q_w)`, which is isomorphic to `Q_w` because `Q` is isomorphic to `M_2(Q)`. With the normalized trace it is regular, and with the corresponding identification of `K_0`,

`K_0(pi^s) = (K_0(pi) + K_0(pi) o K_0(c)) / 2`.   (1)

*The action of `c` on `K_0`.* Let `A` be torsion-free. `A` satisfies the Baum--Connes conjecture (Higson and Kasparov, Invent. Math. 144, 2001), so the assembly map `K_0(BA) -> K_0(C*(A))` is an isomorphism, where `K_0(BA)` is the direct limit of the `K_0(X)` over finite subcomplexes `X` of `BA`. With the Chern character,

`K_0(C*(A)) (tensor) Q = (+)_(k >= 0) H_(2k)(A; Q)`,   (2)

and the class of the unit spans the summand `k = 0`. Claim: `c` acts on the summand `H_(2k)` as `(-1)^k`. The assembly map sends `x` in `K_0(X)` to the pairing of `x` with the class in `K^0(X; C*(A))` of the flat bundle with fibre `C*(A)` whose transition functions are group elements. (This is the description of the assembly map by the Mishchenko--Fomenko index.) That class is fixed by `c` together with complex conjugation on `C(X)`, so `c` sends the image of `x` to the image of the complex conjugate class `x'`. For
`e` in `K^0(X)`, the pairing is an index, so `<e', x'> = <e, x>`, where `e'` is the complex conjugate bundle. The Chern character of `e'` in degree `2k` is `(-1)^k` times that of `e`. The pairing of `K^0(X) (tensor) Q` with `K_0(X) (tensor) Q` is perfect and is given by the Chern characters. So the Chern character of `x'` in degree `2k` is `(-1)^k` times that of `x`. This is the claim.

*Conclusion.* Let `A` be in `𝒜`. By (2), `K_0(C*(A)) (tensor) Q` is the sum of the line of `[1]` and of a space on which `c = -1`. By (1), `K_0(pi^s)` sends `[1]` to `[1]` and kills that space, for every regular `pi`. `K_0(Q_w)` is torsion-free, so torsion is killed as well. So

**(E)** for `A` in `𝒜`, the homomorphism `K_0(pi^s) : K_0(C*(A)) -> K_0(Q_w)` is the same for all regular `pi : A -> U(Q_w)`.

## Step 2. Conjugacy on the edge

Let `A` be in `𝒜` and `pi_1, pi_2 : A -> U(Q_w)` regular. The maps `pi_1^s, pi_2^s : C*(A) -> Q_w` are unital and nuclear, have the same composition with the trace, and by (E) the same map on `K_0`. They are full, because the canonical trace is faithful and `Q_w` has strict comparison (as in the proof of Lemma 5.2 of arXiv:1807.07381). `C*(A)` is separable, unital, exact and satisfies the UCT; `Q` is simple, unital, `Q`-stable, has a unique trace and `K_1(Q) = 0`, and its quasitraces are traces. By Schafhauser, arXiv:1807.07381, Proposition 4.3 with `B = Q`, there
is a unitary `W` in `Q_w` with

`W pi_1^s(a) W^* = pi_2^s(a)` for all `a` in `A`.   (3)

## Step 3. A generic unitary in the commutant of the edge

Let `sigma : A -> U(Q_w)` be regular, `A` amenable, let `S` be a countable subset of `Q_w` that contains `sigma(A)`, and write `x -> [x]` for the map `Q_w -> M`. Let `B` be the von Neumann algebra generated by `[sigma(A)]` in `M`, and `P` the one generated by `[S]`. `B` is the group von Neumann algebra of `A`, which is amenable and separable. Let `E` be the trace-preserving conditional expectation of `M` onto `B`.

**(F)** There is a unitary `v` in `Q_w` that commutes with `sigma(A)` such that `E(x_0 [v]^(k_1) x_1 [v]^(k_2) ... [v]^(k_r) x_r) = 0` whenever `r >= 1`, all `k_i` are nonzero integers, `x_1, ..., x_(r-1)` are in `P` with `E(x_i) = 0`, and each of `x_0, x_r` is `1` or an element of `P` with `E = 0`.

*Proof.* Let `X` be the set of the `x` in `P` with `E(x) = 0`. By Popa, arXiv:1308.3982, Theorem 4.3 for `X` and the algebra `B' n M` (his class `Q_b`; by his 4.2, 4° the commutant of `B' n M` in `M` is `B`), there is a diffuse abelian von Neumann subalgebra `B_0` of `B' n M` that is free from `P` relative to `B` in this sense, with elements of `B_0` of trace `0` in place of the `[v]^(k_i)`. Choose a unitary `u` in `B_0` all of whose nonzero powers have trace `0`,
and a self-adjoint `h` in `B_0` with `u = exp(ih)`. The ideal `J` is a sigma-ideal of `Q_w` (Kirchberg and Rørdam, Proposition 4.6), so by their Proposition 4.5 (iii) the commutant of `sigma(A)` in `Q_w` maps onto `B' n M`. Lift `h` to a self-adjoint `h_1` that commutes with `sigma(A)`, and put `v = exp(i h_1)`. Then `[v] = u`.

## Step 4. Amalgams

Let `A` in `𝒜` be a common subgroup of `G_1` and `G_2`, and let `pi_i : G_i -> U(Q_w)` be regular. By Step 2 there is `W` with (3) for the restrictions to `A`. Put `s_1 = W pi_1^s W^*` and `s_2 = pi_2^s`. They are regular and agree on `A`. Apply (F) with `sigma = s_2|_A` and `S` the union of `s_1(G_1)` and `s_2(G_2)`. Then `s_1` and `v s_2 v^*` agree on `A`, so they define a homomorphism `s : G_1 *_A G_2 -> U(Q_w)`.

`s` is regular. An element `g` of `G_i` outside `A` satisfies `E([s_i(g)]) = 0`, since `tr_w(s_i(g) s_i(a)) = tr_w(s_i(ga)) = 0` for all `a` in `A`. An element of the amalgam other than `1` either lies in a factor, up to conjugation, and then its trace is `0` because `s_1` and `s_2` are regular; or it is an alternating product, of length at least 2, of elements of `G_1` and `G_2` outside `A`. In the second case its image
is an alternating product of elements `x` of `P` with `E(x) = 0` and of `v` and `v^*`, with at least one factor `v` or `v^*`. By (F) its trace is `0`. This proves 1.

## Step 5. HNN extensions

Let `A` in `𝒜` be a subgroup of `G`, `f : A -> G` injective, `pi : G -> U(Q_w)` regular, `s = pi^s`. The homomorphisms `s|_A` and `s o f` are the symmetrizations of the regular homomorphisms `pi|_A` and `pi o f` of `A`. By Step 2 there is a unitary `W` with `W s(a) W^* = s(f(a))` for all `a` in `A`. Apply (F) with `sigma = s|_A` and `S` the union of `s(G)` and `{W}`, and put `T = W v`. Then `T s(a) T^* = s(f(a))`, so `t -> T`
extends `s` to the HNN extension.

Let `g_0 t^(e_1) g_1 ... t^(e_r) g_r` be a reduced word, `r >= 1`: if `e_i = 1, e_(i+1) = -1`, then `g_i` is not in `A`; if `e_i = -1, e_(i+1) = 1`, then `g_i` is not in `f(A)`. Its image is `y_0 v^(e_1) y_1 v^(e_2) ... v^(e_r) y_r`, where `y_i` is `s(g_i)`, multiplied on the left by `W^*` if `e_i = -1` and on the right by `W` if `e_(i+1) = 1`. All `[y_i]` are in `P`.
In the first case `[y_i] = [s(g_i)]` has `E = 0`, as in Step 4. In the second case `y_i = W^* s(g_i) W`, and `tr_w(y_i s(a)) = tr_w(s(g_i) s(f(a))) = 0` for all `a` in `A`, so again `E([y_i]) = 0`. Write every other `[y_i]` as `E([y_i]) + ([y_i] - E([y_i]))` and expand. Elements of `B` commute with `[v]`, and multiplication by them preserves the kernel of `E` in `P`. Two neighbouring powers `v^(e_i)`, `v^(e_(i+1))` are
joined only if `E([y_i])` was chosen, and then `e_i = e_(i+1)`. So every term of the expansion is a product of an element of `B` and of a word as in (F) with at least one nonzero power of `[v]`. Its trace is `0`. Every element outside `G` has a reduced word with `r >= 1`, so the extended homomorphism is regular. This proves 2.

## Step 6. Edge groups of order 2 or 3

Let `A` be generated by `a` of order 2 or 3, and let `pi_1, pi_2` be regular homomorphisms of `G_1, G_2`. Replace them by `pi_i^s`. A homomorphism `rho` from `A` to `U(Q_w)` lifts to a sequence of homomorphisms from `A` to `U(Q)`, because finite-dimensional C*-algebras are semiprojective. Up to unitary equivalence it is determined by the sequence of the characters. For `pi_i^s` one can take the lift `rho_n (+) conj(rho_n)`, where `rho_n` lifts the restriction to `A` of the original `pi_i`. So the multiplicities of an irreducible representation and of its complex
conjugate are equal, so the character is determined by one number, the value `z_(i,n)` at `a`, which is rational and tends to `0` along `w`. We may assume `z_(1,n) <= z_(2,n)` for `w`-almost all `n`. Let `q_n = (z_(2,n) - z_(1,n))/(1 - z_(1,n))`. It is a rational number in `[0,1)` and tends to `0`. Choose projections `p_n` in `Q` of trace `1 - q_n` and isomorphisms of `Q` with `p_n Q p_n`, and let `pi_1^t` be the homomorphism of `G_1`
that is `pi_1^s` in the corner given by the `p_n` and trivial in the complementary corner. It is regular, because `q_n` tends to `0`. The value of its character at `a` is `(1 - q_n) z_(1,n) + q_n = z_(2,n)`. So the restrictions of `pi_1^t` and `pi_2^s` to `A` are unitarily equivalent in `Q_w`. Steps 3 and 4 apply without change and prove 3.

**Graphs of groups.** The fundamental group of a finite graph of groups is obtained from the vertex groups by finitely many amalgams and HNN extensions over the edge groups; for a countable graph take the union over finite connected subgraphs. The class is closed under unions of countable increasing chains.

**Examples in the class `𝒜`.** Torsion-free polycyclic groups of Hirsch length `h` have rational homological dimension `h`. `BS(1,n)` is torsion-free and solvable, and it has a presentation complex of dimension 2 that is a classifying space. The group `Z^4` has `H_4(Z^4; Q) = Q`.
