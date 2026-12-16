---
rg: 2
id: higman-embedding-by-free-products-and-free-kernels-proof
kind: route
title: "Kill the generators of the Aanderaa-Cohen tower one kind at a time; each kernel acts on a tree and is free"
target: higman-embedding-by-free-products-and-free-kernels
requires: []
---

All groups are countable. HNN extensions may have several stable letters `s_i`, with relations `s_i^-1 a s_i = phi_i(a)` for `a in A_i`, where `phi_i : A_i -> A_i'` is an isomorphism between subgroups of the base; `A_i, A_i'` are the *associated subgroups*. `<<M>>^G` is the normal closure of `M` in `G`. For a group `E` in a free product `X * E` the kernel of `X * E -> X`, `E -> 1`, is the free product of the groups `g^-1 E g`, `g in X`; we use this often.

## 0. Three lemmas on HNN extensions

Let `G` be an HNN extension with base `B`.

**Good subgroups** (Cohen; Britton's lemma). Let `B_0 <= B` with `phi_i(B_0 cap A_i) = B_0 cap A_i'` for all `i`; such a `B_0` is called *good*. Then the subgroup `G_0 = <B_0, s_i>` of `G` is the HNN extension of `B_0` along the restrictions of the `phi_i`, and `G_0 cap B = B_0`. The tree of `G_0` is a subtree of the tree of `G`.

**Lemma 1.** Let `M` be normal in `B`, with `phi_i(M cap A_i) = M cap A_i'` for all `i` (we say: `M` is *balanced*), and `N = <<M>>^G`.

- (a) `G/N` is the HNN extension of `B/M` along the induced isomorphisms, and `N cap B = M`.
- (b) If `M` meets all associated subgroups trivially, then `N` is a free product of conjugates of `M` in `G`.
- (c) If `M` is free, and `M cap A_i` and `M cap A_i'` are free factors of `M` for all `i`, then `N` is free.

*Proof.* (a) The induced maps `A_i M/M -> A_i' M/M` are well defined isomorphisms, since `M` is balanced. `G/N` has the presentation of the HNN extension of `B/M` along them, and `B/M` embeds in that. (b), (c) Let `X` be the Bass-Serre tree of `G`. The vertices of `N\X` are `N\G/B = (G/N)/(B/M)`, the edges are the `N\G/A_i = (G/N)/(A_i M/M)`; so `N\X` is the Bass-Serre tree of `G/N`. As `N\X` is a tree, there is a subtree `S` of `X` that maps isomorphically onto `N\X`, and `N` is the tree product of the stabilizers `N_v` (`v` a vertex of `S`) along the stabilizers `N_e` of the edges of `S` (Serre, *Trees*, I.4.5 and I.5.4). The stabilizer in `N` of the vertex `gB` is `g M g^-1`, and that of an edge at this vertex is `g b (M cap A) b^-1 g^-1` with `b in B` and `A` an associated subgroup. In case (b) the edge groups are trivial, and `N` is the free product of the `N_v`. In case (c) each edge group is a free factor of the groups of both its ends, because conjugation by `b` is an automorphism of `M`. List the vertices of `S` such that every initial part spans a subtree. If `N'` is the product over an initial part and `v` is the next vertex, joined by `e`, then `N_v = N_e * R` and `N' *_(N_e) N_v = N' * R` with `R` free. So `N` is a free product of free groups. QED

**Lemma 2.** Let `M` be as in Lemma 1(b), `N = <<M>>^G`, and `B_0 <= B` good. Suppose that `B_0 cap M` is a free factor of `M`, and that for every associated subgroup `A` the intersection of the images of `B_0` and of `A` in `B/M` is the image of `B_0 cap A`. Then `G_0 cap N` is a free factor of `N`, for `G_0 = <B_0, s_i>`.

*Proof.* `M_0 = B_0 cap M` is normal in `B_0` and meets the associated subgroups trivially. Let `N' = <<M_0>>^(G_0)`. By Lemma 1(a) for `G_0`, `G_0/N'` is the HNN extension of `B_0/M_0` along the images of the `B_0 cap A_i`. By the hypothesis on the intersections the image of `B_0` in `B/M` is good in `G/N`, so `G_0/N' -> G/N` is injective. Hence `N' = G_0 cap N`, and the tree of `G_0/N'` is a subtree of that of `G/N`. Choose a lift `S_0` of the smaller tree in the tree of `G_0`, and extend it to a lift `S` of the larger one. By Lemma 1(b) and its proof `N` is the free product of the `N_v`, `v in S`, and `N'` that of the `N'_v`, `v in S_0`. For `v = gB in S_0` we may take `g in G_0`; then `N_v = g M g^-1` and `N'_v = g M_0 g^-1` is a free factor of it. QED

**Lemma 3.** (a) If a normal subgroup `N` of `G` meets `B` trivially, then `N` is free. (b) Let `G = <B, s | s commutes with A>` with `A <= B`. Then `<<s>>^G`, the kernel of `G -> B`, `s -> 1`, is free with basis the elements `g^-1 s g`, one for each coset `Ag` in `B`.

*Proof.* (a) `N` acts freely on the tree. (b) `B` acts on the set of cosets `A\B`, so on the free group with this basis, and the semidirect product has the presentation of `G`. QED

## 1. Modular machines

A *modular machine* with modulus `m` is a finite set of rules `(a, b, c, R)` and `(a, b, c, L)` with `0 <= a, b < m`, `0 <= c < m^2`, at most one rule for each pair `(a, b)`. It acts on pairs of natural numbers: `(um + a, vm + b)` goes to `(u m^2 + c, v)` for a rule `R`, and to `(u, v m^2 + c)` for a rule `L`. We assume that there is no rule for `(0, 0)`, so the machine stops at `(0, 0)`. Let `H_0` be the set of pairs from which it reaches `(0, 0)`.

Let `n >= 1`, `m > 2n`, and let `I` be the set of all numbers `sum_(j=0..k) i_j m^j` with digits `1 <= i_j <= 2n`, and `0`. The number `alpha = sum i_j m^j` stands for the word `w_alpha = c_(i_k) ... c_(i_1) c_(i_0)`, and `0` for the empty word. So `I cap (i + mZ) = i + mI` and `w_(i + m alpha) = w_alpha c_i` for `1 <= i <= 2n`.

**Fact (Aanderaa and Cohen).** Let `Omega` be a recursively enumerable set of words in `c_1, ..., c_(2n)` that contains the empty word. There is a modular machine with a modulus `m > 2n`, without a rule for `(0,0)`, such that for all `alpha in I`: `(alpha, 0) in H_0` if and only if `w_alpha in Omega`.

*Proof, for convenience.* Take a Turing machine with blank symbol `0`, other symbols `1, ..., s` with `s >= 2n`, start state `q_0` and further states. It starts in `q_0` on the last letter of a word; it never comes back to `q_0`; it has no instruction for `q_0` and `0`; if the word is in `Omega` it finally empties the tape and only then enters a special state `q_f`, and otherwise it never enters `q_f`; it has no instruction for `q_f`. Give `q_0` the number `0` and the other states the numbers `s+1, ..., m-1`. If the machine is in state `q` and reads `a`, if the symbols to the left are `a_1, a_2, ...` and those to the right `b_1, b_2, ...`, both counted from the head, put `u = sum a_j m^(j-1)`, `v = sum b_j m^(j-1)`; this situation is coded by both pairs `(um + a, vm + q)` and `(um + q, vm + a)`. The instruction "write `a'`, enter `q'`, move right" becomes the rules `(a, q, a'm + q', R)` and `(q, a, a'm + q', R)`; "move left" gives the same with `L`. One checks that a rule leads from a code to a code of the next situation. Add `(0, q_f, 0, R)` and `(q_f, 0, 0, R)`, which lead from a code of the empty tape in state `q_f` to `(0,0)`. There is at most one rule for each pair: if one of the two numbers is larger than `s`, it is the state; if not, the state is `q_0` and the symbol is the other one, which is not `0`. The word `w_alpha`, not empty, in the start situation has the code `(alpha, 0)`. A code of a later situation is not `(0,0)`, since its state has a number larger than `s`. QED

**The group `K_M`.** Let `K = <x, y, t | xy = yx>` and `t(r,s) = y^-s x^-r t x^r y^s` for `(r,s) in Z^2`. The kernel `T` of `K -> Z^2`, `t -> 1`, is free on all `t(r,s)`. For `S` a subset of `Z^2` let `T_S` be generated by the `t(r,s)` with `(r,s) in S`; so `T_S cap T_(S') = T_(S cap S')`. For `a, b in Z` and `M, M' >= 1`, the map `t -> t(a,b)`, `x -> x^M`, `y -> y^(M')` is an isomorphism of `K` onto `<t(a,b), x^M, y^(M')> = T_S x| <x^M, y^(M')>`, `S = (a,b) + MZ x M'Z`, and takes `t(r,s)` to `t(a + Mr, b + M's)`.

Given a modular machine, let `K_M` be the HNN extension of `K` with one stable letter for each rule: for `(a,b,c,R)` a letter `r` with

    r^-1 t(a,b) r = t(c,0),   r^-1 x^m r = x^(m^2),   r^-1 y^m r = y,

and for `(a,b,c,L)` a letter `l` with `l^-1 t(a,b) l = t(0,c)`, `l^-1 x^m l = x`, `l^-1 y^m l = y^(m^2)`. These are isomorphisms between subgroups as above, and the first takes `t(um+a, vm+b)` to `t(um^2+c, v)` for all `u, v in Z`: the rule of the machine. Let `U` be the subgroup of `K_M` generated by `t` and all letters `r, l`.

**(1)** `U cap K = T_(H_0)`.

*Proof.* `T_(H_0)` is good: let `(a,b,c,R)` be a rule, `A = <t(a,b), x^m, y^m>`, `A' = <t(c,0), x^(m^2), y>`. Then `T_(H_0) cap A` is generated by the `t(e)` with `e in H_0`, `e` congruent to `(a,b)` modulo `m`; such an `e` is not `(0,0)`, the rule applies to it, and its successor is in `H_0`. Conversely, let `t(e') in A'` with `e' = (um^2 + c, v) in H_0`; then `u >= 0` as `c < m^2`, so `e = (um+a, vm+b)` is a pair of natural numbers with successor `e'`, and `e in H_0`. The same holds for rules `L`. So `<T_(H_0), r, l> cap K = T_(H_0)`. This group is `U`: it contains `t = t(0,0)`, and each `t(e)`, `e in H_0`, is obtained from `t` by conjugations with letters `r^-1, l^-1` along the run of the machine backwards. QED

## 2. The tower

Let `c_1, ..., c_n` generate `C`, and `c_(n+i) = c_i^-1`. Let `Omega` be the set of all words in `c_1, ..., c_(2n)` that are trivial in `C`; it is recursively enumerable. Take the machine of the Fact. Put `t_alpha = t(alpha, 0)` for `alpha in Z`, `I_0 = {alpha in I : (alpha, 0) in H_0}`; so `alpha in I_0` if and only if `alpha in I` and `w_alpha = 1` in `C`.

Let `F` be free on `b_1, ..., b_n`, `b_(n+i) = b_i^-1`, let `E = F * <d>` be free of rank `n+1`, and

    B_1 = K_M * (C x F) * <d>.

It contains `K_M * E`. For `alpha in I` let `w_alpha(b)` be the word `w_alpha` with `b_i` for `c_i`, and `t'_alpha = t_alpha w_alpha(b) d`. Let `P <= K` be generated by the `t_alpha`, `alpha in I`; they are a basis of it. Let `P' <= K_M * E` be generated by the `t'_alpha`. The homomorphism `B_1 -> K_M` that kills `C x F` and `d` takes `t'_alpha` to `t_alpha`. So

**(2)** the `t'_alpha` are a basis of `P'`, `t_alpha -> t'_alpha` defines an isomorphism `psi : P -> P'`, and `B_1 -> K_M` is on `P'` the inverse of `psi`.

Let `B_2` be the HNN extension of `B_1` with a stable letter `p` and `p^-1 g p = psi(g)`, `g in P`.

**(3)** *Let `X <= K_M` such that `X cap P` is generated by the `t_alpha` that it contains. Then `X * E` is good for `B_2`, with `(X * E) cap P = X cap P` and `(X * E) cap P' = psi(X cap P)`.*

*Proof.* `(X * E) cap K_M = X` gives the first equation. If `t_alpha in X`, then `t'_alpha in X * E`; so `psi(X cap P) <= X * E`. If `g in (X * E) cap P'`, then its image `h` in `K_M` is in `X cap P`, and `g = psi(h)`. QED

We use (3) for four subgroups: `K_M` itself, and

- `X_A = <t, x> = T_(Z x 0) x| <x>`, with `X_A cap P = P`;
- `X_i = <t_i, x^m> = T_((i + mZ) x 0) x| <x^m>` for `1 <= i <= 2n`; here `X_i cap P` is generated by the `t_(i + m alpha)`, `alpha in I`;
- `U`; by (1), `U cap P = T_(H_0) cap T_(I x 0)` is generated by the `t_alpha`, `alpha in I_0`.

Let `A = <X_A, E, p>`, `A_i = <X_i, E, p>` and `A_+ = <U, E, p>` in `B_2`. By (3) they are HNN extensions of `X_A * E`, `X_i * E`, `U * E`.

**(4)** *There is an isomorphism `psi_i : A -> A_i` with `t -> t_i`, `x -> x^m`, `d -> b_i d`, `b_j -> b_j`, `p -> p`.* On `X_A * E` these formulas give an isomorphism onto `X_i * E`, since `b_1, ..., b_n, b_i d` is a basis of `E`. It takes `t_alpha` to `t_(i + m alpha)` and `t'_alpha = t_alpha w_alpha(b) d` to `t_(i + m alpha) w_alpha(b) b_i d = t'_(i + m alpha)`. So it carries the associated subgroups to the associated subgroups and commutes with `psi`.

**(5)** *Let `A_- = <U, d, b_1 c_1, ..., b_n c_n, p>`. There is an isomorphism `psi_+ : A_+ -> A_-` with `b_j -> b_j c_j`, the identity on `U`, `d`, `p`.* In `C x F` the elements `b_j c_j` are free generators of a group `F_1`. Let `Y = U * F_1 * <d> <= B_1`. We show that `Y` is good. `Y cap K_M = U`, so `Y cap P` is generated by the `t_alpha`, `alpha in I_0`. For such `alpha` we have `w_alpha = 1` in `C`, so `w_alpha(b) = w_alpha(bc)`, where `bc` means that `b_j c_j` is put in; hence `t'_alpha = t_alpha w_alpha(bc) d in Y`. If `g in Y cap P'`, its image `h in K_M` is in `U cap P`, and `g = psi(h)`. So `Y` is good and `A_-` is the HNN extension of `Y`. The map `U * E -> Y` given by the formulas is an isomorphism, it fixes `t_alpha` and `t'_alpha = t_alpha w_alpha(b) d -> t_alpha w_alpha(bc) d = t'_alpha` for `alpha in I_0`. So it extends to `psi_+`.

Let `H` be the HNN extension of `B_2` with stable letters `a_1, ..., a_(2n)`, `k` and

    a_i^-1 g a_i = psi_i(g)  (g in A),      k^-1 g k = psi_+(g)  (g in A_+).

It contains `C`.

**`H` is finitely presented.** Generators: `x, y, t`, the letters `r, l`, `c_j, b_j` (`j <= n`), `d, p, a_i, k`. Relations: those of `K_M`; `c_i b_j = b_j c_i`; `p^-1 t p = t d`; the relations of `a_i` for the generators `t, x, d, b_j, p` of `A`; the relations of `k` for the generators `t, r, l, d, b_j, p` of `A_+`. They hold in `H`. We derive the others: `p^-1 t_alpha p = t'_alpha` for all `alpha in I`, and the relations of `C`. For `alpha = 0` the first is given. If it holds for `alpha`, conjugate with `a_i`: we get `p^-1 t_(i + m alpha) p = t_(i + m alpha) w_alpha(b) b_i d`, as in (4), which is the relation for `i + m alpha`. All elements of `I` are reached. If `w_alpha = 1` in `C`, then `alpha in I_0`, and `t_alpha` is in `K_M` a word in `t, r, l`; so `k` commutes with `t_alpha` and `p`, hence with `p^-1 t_alpha p = t_alpha w_alpha(b) d`. Conjugation with `k` turns this into `t_alpha w_alpha(bc) d = t_alpha w_alpha(b) w_alpha(c) d`. So `w_alpha(c) = 1`.

## 3. The normal closure of C

Let `M_C = <<C>>^(B_1)`, the kernel of `B_1 -> K_M * E` that kills `C`. It acts on the Bass-Serre tree of the free product `B_1 = K_M * (C x F) * <d>` with trivial edge stabilizers; the quotient is the tree of `K_M * F * <d>`; and it meets the conjugates of `K_M`, `C x F`, `<d>` in `1`, conjugates of `C`, and `1`. So `M_C` is a free product of conjugates of `C`. The map `B_1 -> K_M * E` is the identity on `K_M * E`, which contains `P` and `P'`. So `M_C` meets `P` and `P'` trivially. By Lemma 1, `<<C>>^(B_2)` is a free product of conjugates of `C`, and

    L_2 := B_2/<<C>> = <K_M * E, p | p^-1 g p = psi(g), g in P>.

By (3) with `X = K_M` the subgroup `<K_M, E, p>` of `B_2` maps isomorphically onto `L_2`. It contains `A`, `A_i` and `A_+`. So `<<C>>^(B_2)` meets these trivially. The composition of `psi_+` with `A_- -> L_2` is `A_+ -> L_2`, since `b_j c_j -> b_j`; this is injective, so `<<C>>^(B_2)` meets `A_-` trivially. By Lemma 1 again, `N_0 = <<C>>^H` is a free product of conjugates of `C`, and `L_3 := H/N_0` is the HNN extension of `L_2` with stable letters `a_i`, where `a_i^-1 g a_i = psi_i(g)` for `g in A`, and `k`, which commutes with `A_+`.

## 4. Five free kernels

We kill in `L_3`, one after the other, `b_j` and `d`; `p`; `k`; `t`; and what then remains. `N_1, ..., N_5` are the preimages in `H` of the kernels.

**First: `b_j` and `d`.** Let `M = <<E>>^(K_M * E)`, the free product of the `g^-1 E g`, `g in K_M`. It is free. It meets `P <= K_M` trivially, and `P'` too, by (2). By Lemma 1(b), `N = <<E>>^(L_2)` is a free product of conjugates of `M`, so it is free, and

    J_2 := L_2/N = <K_M, p | p commutes with P>.

*`N cap A`, `N cap A_i`, `N cap A_+` are free factors of `N`.* Let `X` be one of `X_A, X_i, U`. We use Lemma 2 with `B_0 = X * E`. `B_0 cap M` is the kernel of `X * E -> X`, the free product of the `g^-1 E g` with `g in X`, a free factor of `M`. The images of `B_0`, `P` and `P'` in `K_M` are `X`, `P` and `P`, and `X cap P` is the image of `B_0 cap P = X cap P` and of `B_0 cap P' = psi(X cap P)`, by (3).

*`N` is balanced*, that is, `psi_i(N cap A) = N cap A_i`; nothing is to be shown for `k`. For `X` as before let `X(p) = <X, p> <= J_2`. As `X` is good in `J_2` (the isomorphism is the identity on `P`), `X(p)` is the HNN extension of `X` by a letter `p` that commutes with `X cap P`. The isomorphism `X_A -> X_i`, `t -> t_i`, `x -> x^m`, takes `X_A cap P` onto `X_i cap P`. So it extends to an isomorphism `X_A(p) -> X_i(p)` with `p -> p`. The images of `A` and `A_i` in `J_2` are `X_A(p)` and `X_i(p)`, and the square with `psi_i` commutes, as one sees on generators. So `g in A` is in `N` if and only if `psi_i(g)` is.

By Lemma 1(c) the kernel of `L_3 -> J_3` is free, where `J_3` is the HNN extension of `J_2` with letters `a_i : X_A(p) -> X_i(p)` and `k`, which commutes with `U(p)`.

**Second: `p`.** Let `Q = <<p>>^(J_2)`. By Lemma 3(b), `J_2/Q = K_M` and `Q` is free on the `g^-1 p g`, one for each coset `Pg` in `K_M`. In the same way `Q cap X(p)`, the kernel of `X(p) -> X`, is free on the `g^-1 p g`, one for each coset of `X cap P` in `X`; different ones of these cosets lie in different cosets of `P`. So `Q cap X(p)` is a free factor of `Q`. `Q` is balanced, because `X_A(p) -> X_i(p)` lies over `X_A -> X_i`. By Lemma 1(c) the kernel of `J_3 -> J_4` is free, where `J_4` is the HNN extension of `K_M` with letters `a_i : X_A -> X_i` and `k`, which commutes with `U`.

**Third: `k`.** `J_4 = <K_M^+, k | k commutes with U>`, where `K_M^+` is the HNN extension of `K_M` with the letters `a_i` alone. By Lemma 3(b) the kernel of `J_4 -> K_M^+` is free.

**Fourth: `t`.** `K_M^+` is an HNN extension of `K`: the letters `r, l` as before, and `a_i : <t, x> -> <t_i, x^m>`. Each associated subgroup is `T_S x| Lambda` with a subset `S` of `Z^2` and a subgroup `Lambda` of `<x, y>`, and the isomorphisms take the `t(e)`, `e in S`, bijectively to the `t(e')`, `e' in S'`. So `T` is balanced, and meets the associated subgroups in free factors `T_S`. By Lemma 1(c) the kernel of `K_M^+ -> J_5` is free, where `J_5` is the HNN extension of `Z^2 = <x, y>` with letters

    r : x^m -> x^(m^2), y^m -> y;      l : x^m -> x, y^m -> y^(m^2);      a_i : x -> x^m.

**Fifth.** Let `x -> (1,0)`, `y -> (0,1)` in `Z[1/m]^2`, and let conjugation `g -> s^-1 g s` be the diagonal matrix with entries `m, 1/m` for `s = r`; `1/m, m` for `s = l`; `m, 1` for `s = a_i`. This defines a homomorphism of `J_5` onto `Z[1/m]^2 x| Z^2`, where `Z^2` is the group of all diagonal matrices with entries `m^a, m^b`: the matrices for `r` and `a_i` generate it, and there is at least one letter `r` (the rules for `q_f`) and one `a_i`, as `n >= 1`. The homomorphism is injective on the base `<x, y>`. So its kernel is free, by Lemma 3(a). This proves the theorem. QED

**Remark.** `H/N_0` depends only on the machine and on `n`. All kernels are kernels of homomorphisms defined on `H`, so the `N_i` are normal in `H`.
