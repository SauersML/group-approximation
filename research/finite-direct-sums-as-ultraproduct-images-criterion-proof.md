---
rg: 2
id: finite-direct-sums-as-ultraproduct-images-criterion-proof
kind: route
title: "Laws of the single summands leave marks if there is no common law; if there is one, relation modules of ultrapowers are flat and lim^1 vanishes"
target: finite-direct-sums-as-ultraproduct-images-criterion
requires: [direct-sums-of-finite-groups-as-ultraproduct-images]
---

Notation: `[g,h] = g h g^-1 h^-1`. "Almost all" means all but finitely many. An *image* is a homomorphic image of a nonprincipal ultraproduct of a countable family of groups. The derived length of a solvable group `A` is the least `t` with `A^(t) = 1`. All modules are left modules.

**Theorem.** Let `(A_j)`, `j in J`, be a countable family of finite groups. The direct sum of the `A_j` is an image if and only if there is a finite set `E` in `J` such that the groups `A_j`, `j not in E`, are nilpotent, their exponents are bounded, and their derived lengths are bounded.

If the condition holds, then the direct sum is an image of an ultrapower of a group, for every nonprincipal ultrafilter on the natural numbers. "Only if" holds for uncountable `J` too.

## 1. Only if

The next lemma is known for one unknown at each step: groups with this property are called *Higman-complete* (Herfort and Hojka; for ultraproducts see Corson, [arXiv:2503.09228](https://arxiv.org/abs/2503.09228)). The proof is the same.

**Lemma 1.** Let `G` be an image, let `k_0, k_1, ...` be natural numbers, and for every `n` let `W_n : G^(k_(n+1)) -> G^(k_n)` be given by `k_n` words in `k_(n+1)` unknowns with coefficients in `G`. Then there are `h_n in G^(k_n)` with `h_n = W_n(h_(n+1))` for all `n >= 0`.

*Proof.* Let `f : P -> G` be onto, `P` the ultraproduct of groups `G_i`, `i in N`, with respect to `U`. Choose preimages in `P` of all coefficients, and sequences that represent them. This gives maps `W_(n,i) : G_i^(k_(n+1)) -> G_i^(k_n)`. For each `i` put `y_n(i) = 1` for `n > i`, and `y_n(i) = W_(n,i)(y_(n+1)(i))` for `n <= i`, going down from `n = i`. Let `y_n` be the class of `(y_n(i))_i` in `P^(k_n)`. Then `y_n` is `W_n`, with the coefficients replaced by the preimages, at `y_(n+1)`, because this holds for all `i >= n`. Take `h_n = f(y_n)`. QED

Let `L` be a set of words (elements of free groups) with this property: if `u` and `w` are in `L`, and `u` has the letters `x_1, ..., x_k`, then the word `u(w(X_1), ..., w(X_k))` is in `L`, where `X_1, ..., X_k` are tuples of letters without common letters. We write `u*w` for this word. Three examples:

- all nontrivial words: `w(X_1), ..., w(X_k)` are nontrivial elements of different free factors, so they are free generators of the group that they generate, and `u*w` is not trivial;
- the powers `x^m`, `m >= 1`: here `x^m * x^n = x^(mn)`;
- the words `d_0 = x`, `d_(t+1) = [d_t(X), d_t(X')]`: here `d_s * d_t = d_(s+t)`, and `d_t` is a law in `A` exactly if `A^(t) = 1`.

**Theorem 2.** Let `(A_j)`, `j in J`, be a family of groups, not necessarily finite. Suppose that each `A_j` satisfies a law from `L`, but no word of `L` is a law in almost all `A_j`. Then the direct sum of the `A_j` is not an image.

*Proof.* Let `v_0 = x`. We choose different indices `j_0, j_1, ...` and words `u_0, u_1, ...` in `L` in this order: `j_0, u_0, j_1, u_1, ...`. Put `v_n = u_0 * u_1 * ... * u_(n-1)`, and let `k_n` be the number of its letters. (The operation `*` is associative up to names of letters.) Choose `j_n` different from the earlier ones such that `v_n` is not a law in `A_(j_n)`. This is possible for `n >= 1` by assumption, and for `n = 0` because infinitely many `A_j` are not trivial. Choose a tuple `B_n` of `k_n` elements of `A_(j_n)` with `v_n(B_n) != 1`. Then choose `u_n in L` that is a law in `A_(j_n)`.

The letters of `v_(n+1) = v_n * u_n` come in `k_n` blocks, one for each letter of `v_n`. For `h in G^(k_(n+1))` let `u_n(h)` be the tuple of the `k_n` values of `u_n` at the blocks of `h`. So `v_(n+1)(h) = v_n(u_n(h))`. Regard `A_j` as a subgroup of the direct sum `G`, and put

    W_n(h) = B_n u_n(h)      (product in each of the k_n places).

Suppose that `G` is an image, and let `(h_n)` be as in Lemma 1. Look at the coordinate `j_n`. There `u_n` is a law, so `h_n = B_n` there. For `m < n` the elements of `B_m` lie in `A_(j_m)`, so they are 1 in the coordinate `j_n`, and `h_m = u_m(h_(m+1))` there. So in the coordinate `j_n`

    h_0 = u_0(h_1) = (u_0 * u_1)(h_2) = ... = v_n(h_n) = v_n(B_n) != 1.

This holds for all `n`, but `h_0` is an element of a direct sum, a contradiction. QED

*Proof of "only if".* Let the direct sum `G` of the finite groups `A_j` be an image. By Theorem A in `direct-sums-of-finite-groups-as-ultraproduct-images-proof` almost all `A_j` are nilpotent. The direct sum over these `j` is a quotient of `G`, so it is an image too. Apply Theorem 2 to it, once with the powers `x^m` and once with the words `d_t`. Every finite nilpotent group satisfies a law of both kinds. So some `x^m` is a law in almost all `A_j`, and some `d_t` is a law in almost all `A_j`. (The part about exponents is a corollary in Section 3 of Corson's paper.) QED

## 2. If: reduction to one prime

Let `U` be a nonprincipal ultrafilter on the natural numbers. We write `*M` for the ultrapower of `M`. Suppose that the condition of the theorem holds. Then `G` is the direct product of the finite group that belongs to `E`, and of finitely many groups `G_p`, one for each prime `p` that divides the common exponent; `G_p` is the direct sum of the Sylow `p`-subgroups of the `A_j`, `j not in E`. A finite group `C` is equal to `*C`. If two groups are images of `*M_1` and `*M_2`, then their direct product is an image of `*M_1 x *M_2 = *(M_1 x M_2)`. So it is enough to prove the following (if there are only finitely many `A_j`, add trivial groups):

**Theorem 3.** Let `(N_i)`, `i in N`, be finite `p`-groups with bounded exponents and bounded derived lengths. Let `F` be the free group on a countable infinite set `X`. Then the direct sum of the `N_i` is an image of `*F`.

For a group `K` let `Phi(K) = [K,K] K^p` be the subgroup generated by all commutators and all `p`-th powers. Put `K_(0) = K`, `K_(k+1) = Phi(K_(k))`. These are characteristic subgroups, and homomorphisms take `K_(k)` into `K'_(k)`. If `K` has derived length `t` and exponent `p^e`, then `K_(te) = 1`: the quotient `K/[K,K]` is abelian of exponent dividing `p^e`, so `K_(e)` lies in `[K,K]`, and one goes on with `[K,K]`. So there is an `s >= 1` with `(N_i)_(s) = 1` for all `i`.

Let `F_k = F/F_(k)` and `H_k = *(F_k) = *F / *(F_(k))`. `F_k` and `H_k` have a series of length `k` with elementary abelian factors (for `H_k` these are the ultrapowers of the factors for `F_k`). So they are solvable of finite exponent, and so locally finite; they are locally finite `p`-groups.

Let `G` be the direct sum of the `N_i`, and `G^k` the direct sum of the groups `N_i/(N_i)_(k)`. So `G^s = G`.

`H_1 = *(F/Phi(F))` is a vector space over the field `k_p` with `p` elements, and its dimension is infinite. Choose a set `Y` in `*F` whose elements have different images in `H_1`, and whose images form a basis of `H_1`. Choose disjoint finite subsets `T_i` of `Y`, `i in N`, and maps of `T_i` onto generating sets of `N_i`. Together they give a map `n : Y -> G`, with `n(y) = 1` if `y` is in none of the `T_i`. The elements `n(y)` generate `G`.

**Claim.** For `k = 1, ..., s` there is a homomorphism `f_k : H_k -> G^k` that takes the image of `y` to the image of `n(y)`, for all `y in Y`.

For `k = s` the map `f_s : H_s -> G` is onto, because the `n(y)` generate `G`. So the claim proves Theorem 3. For `k = 1` it is clear: `G^1` is a vector space over `k_p`, and `Y` gives a basis of `H_1`. Now let `1 <= k < s`, and let `f_k` be given. Sections 3 to 5 construct `f_(k+1)`.

## 3. Modules: what is flat

Fix `k` with `1 <= k < s`, and put `H = H_k`, `A = k_p[H]`. This is the ordinary group algebra, with finite sums. For a group `K` let `I(K)` be the augmentation ideal of `k_p[K]`.

**(3.1)** *Let `K` be a group and `R` a normal subgroup. Put `D = k_p[K/R] ⊗ I(K)`, tensor product over `k_p[K]`, and `d(g) = 1 ⊗ (g - 1)` for `g in K`. Then `d(gh) = d(g) + g d(h)`, and the sequence*

    0 -> R/Phi(R) -> D -> I(K/R) -> 0,     r -> d(r),   d(g) -> g - 1

*is exact. The map `g -> (d(g), gR)` induces an isomorphism from `K/Phi(R)` to the group of all pairs `(w,h)` in `D x| (K/R)` where `w` is mapped to `h - 1`.*

This is well known (Magnus, Fox). Tensor `0 -> I(K) -> k_p[K] -> k_p -> 0` with `k_p[K/R]`. The first Tor group of `k_p[K/R]` and `k_p` over `k_p[K]` is `H_1(R; k_p) = R/Phi(R)`, and the first Tor group of `k_p[K/R]` and `k_p[K]` is 0. This gives the exact sequence. The kernel of the map to pairs is the set of all `r in R` with `d(r) = 0`, so it is `Phi(R)`. The pairs that belong to a given `h` form a coset of the image of `R/Phi(R)`, so all of them occur.

*For the free group.* Take `K = F`, `R = F_(k)`. Let `W` be the module `D`. It is free over `k_p[F_k]` with basis `d(x)`, `x in X`. The kernel of `W -> I(F_k)` is `F_(k)/F_(k+1)`. Now take ultrapowers. `*W` is a module over `*(k_p[F_k])`, and this ring contains `A`: a finite sum of different elements of `H_k = *(F_k)` with coefficients in `k_p` is represented by such sums. So `*W` is an `A`-module. The map `*W -> *I(F_k)` is onto, `H_(k+1)` is the group of all pairs `(w,h)` with `w in *W`, `h in H`, and `w` mapped to `h - 1`. (This is (3.1) for almost all places of the ultrapower.) Let

    W_0 = all elements of *W that are mapped into I(H), a subset of *I(F_k).

So `H_(k+1)` is the group of all pairs `(w,h)`, `w in W_0`, `h in H`, with `w -> h - 1`. For `y in *F` let `d(y) in *W` be the class of `(d(y(n)))_n`. It lies in `W_0`.

**(3.2)** *An `A`-module `Q` is flat if it is projective over `k_p[B]` for every finite subgroup `B` of `H`.* For `H` is locally finite, so `A` is the directed union of the `k_p[B]`, and `Q = A ⊗_A Q` is the direct limit of the modules `A ⊗_(k_p[B]) Q`. These are projective, and direct limits of projective modules are flat.

**(3.3)** *`*(k_p[F_k])`, `*W`, and all modules `*C` for a sequence `C(n)` of free `k_p[F_k]`-modules (ultraproduct), are free over `k_p[B]` for every finite subgroup `B` of `H`. So they are flat over `A`.* Let `B = {b_1, ..., b_m}` with `b_j` the class of `(b_j(n))`. For almost all `n` the set `B(n) = {b_1(n), ..., b_m(n)}` is a subgroup of `F_k` with the multiplication table of `B`. The module `C(n)` is free over `k_p[B(n)]`, so it is `k_p[B] ⊗ C'(n)` for a vector space `C'(n)`. Since `k_p[B]` is finite, the ultraproduct is `k_p[B] ⊗ *C'`.

**(3.4)** *`*(k_p[F_k])/A` is flat over `A`.* Both `A` and `*(k_p[F_k])` are free over `k_p[B]`. The algebra `k_p[B]` of a finite group is Noetherian and injective as a module over itself, so all free modules over it are injective. So the submodule `A` is a direct summand over `k_p[B]`, and the quotient is projective over `k_p[B]`. Use (3.2).

**(3.5)** *`W_0` is flat over `A`.* The quotient `*W/W_0` is `*I(F_k)/I(H)`. This is `*(k_p[F_k])/A`, because `I(H)` is the intersection of `A` and `*I(F_k)`, and `A + *I(F_k)` is everything. So `*W` and `*W/W_0` are flat, and so is `W_0`.

**(3.6)** *The elements `d(y)`, `y in Y`, form a basis of a free `A`-submodule `A^(Y)` of `W_0`, and `W_0/A^(Y)` is flat.*

*Proof.* First let `g_1, ..., g_m in F` be elements whose images in `F/Phi(F)` are linearly independent. Then `d(g_1), ..., d(g_m)` are part of a basis of the free `k_p[F_k]`-module `W`. To see this, take a finite set `X_0` in `X` such that all `g_j` lie in the free group `F(X_0)`, and complete them by elements of `X_0` to `g_1, ..., g_r`, `r = |X_0|`, whose images form a basis of `F(X_0)/Phi(F(X_0))`. (`F(X_0)` is a retract of `F`, so `F(X_0)/Phi(F(X_0))` is contained in `F/Phi(F)`.) The image `Q_0` of `F(X_0)` in `F_k` is a finite `p`-group. Let `C` be the free `k_p[Q_0]`-module with basis `d(x)`, `x in X_0`, inside `W`. It contains the `d(g_j)`. By `d(gh) = d(g) + g d(h)`, modulo `I(Q_0) C` the element `d(g_j)` is the sum of the `d(x)` with the exponent sums of `x` in `g_j` as coefficients. So `d(g_1), ..., d(g_r)` generate `C` modulo `I(Q_0) C`. The ideal `I(Q_0)` is nilpotent, so they generate `C`. As `C` is finite and free of rank `r`, they form a basis of `C`. Together with the `d(x)`, `x` not in `X_0`, they form a basis of `W`.

Now let `y_1, ..., y_m` be different elements of `Y`. Their images in `H_1` are linearly independent. So for almost all `n` the images of `y_1(n), ..., y_m(n)` in `F/Phi(F)` are linearly independent, because there are only finitely many possible linear relations with coefficients in `k_p`. By the first step

    *W = *(k_p[F_k]) d(y_1) + ... + *(k_p[F_k]) d(y_m) + C     (direct sum, free summands),

where `C` is an ultraproduct of free modules. So `d(y_1), ..., d(y_m)` are linearly independent over `A`, and `*W/(A d(y_1) + ... + A d(y_m))` is the direct sum of `m` copies of `*(k_p[F_k])/A` and of `C`. This is flat by (3.3) and (3.4). `*W/A^(Y)` is the direct limit of these modules over all finite subsets of `Y`. So it is flat. `W_0/A^(Y)` is the kernel of the map from `*W/A^(Y)` onto the flat module `*W/W_0`. So it is flat. QED

## 4. Modules: extensions split

Let `M_i = (N_i)_(k)/(N_i)_(k+1)`, a finite elementary abelian group, and let `N` be the direct sum of the `M_i`. It is the kernel of `G^(k+1) -> G^k`. By conjugation it is a module for `G^k`, and by `f_k` it is a module for `H`. The factor `N_i/(N_i)_(k)` of `G^k` acts trivially on `M_j` for `j != i`.

**Lemma 4.** `Ext^1_A(Q,N) = 0` for every flat `A`-module `Q`.

*Proof.* *Step 1: a countable ring.* Let `A' = k_p[G^k]`, a countable ring, and `Q' = A' ⊗_A Q`, where `A` acts on `A'` by `f_k`. If `P -> Q` is a projective resolution, then `A' ⊗_A P` is a projective resolution of `Q'`, because `Q` is flat. Also `Hom_A(P,N) = Hom_(A')(A' ⊗_A P, N)`. So `Ext^1_A(Q,N) = Ext^1_(A')(Q',N)`, and `Q'` is flat over `A'`.

*Step 2: countable modules.* Over a countable ring every countable subset of a module lies in a countable pure submodule, and if `Q''` is a pure submodule of a flat module `Q'`, then `Q''` and `Q'/Q''` are flat. So `Q'` is the union of a continuous well-ordered chain of pure submodules that starts with 0, and in which all successive quotients are countable and flat: if `Q_a` is in the chain, take a countable pure submodule of the flat module `Q'/Q_a`; its preimage is pure in `Q'`, and unions of chains of pure submodules are pure. By Eklof's lemma it is enough to show that `Ext^1_(A')(Q',N) = 0` for countable flat `Q'`.

*Step 3: a tower.* A countable flat module over a countable ring is the direct limit of a sequence `L_0 -> L_1 -> L_2 -> ...` of finitely generated free modules (Lazard; such a module is countably presented, and every map from a finitely presented module to it factors through a finitely generated free module). Let `L_n` have rank `r_n`. The sequence `0 -> (sum of the L_n) -> (sum of the L_n) -> Q' -> 0` is exact, so `Ext^1_(A')(Q',N)` is the group `lim^1` of the tower

    N^(r_0) <- N^(r_1) <- N^(r_2) <- ...,

where the map from `N^(r_(n+1))` to `N^(r_n)` is given by an `r_n x r_(n+1)` matrix `R_n` over `A'`. `lim^1` is 0 if the tower has the property of Mittag-Leffler: for every `n` there is an `l >= n` such that `N^(r_l)` and `N^(r_m)` have the same image in `N^(r_n)`, for all `m >= l`. We show this.

*Step 4: the images are stable.* Fix `n`. For `m >= n` let `R_(n,m) = R_n R_(n+1) ... R_(m-1)`, and let `e(R_(n,m))` be the matrix over `k_p` that one gets by the augmentation `A' -> k_p`. The images of the matrices `e(R_(n,m)) = e(R_n) ... e(R_(m-1))` in `(k_p)^(r_n)` decrease with `m`. Let `l` be so large that they are all equal to one space `E` for `m >= l`. The entries of the finitely many matrices `R_n, ..., R_(l-1)` contain only finitely many elements of the direct sum `G^k`. So there is a number `q` such that for `i > q` all these elements act trivially on `M_i`, and `R_(n,l)` acts on `M_i` as the matrix `e(R_(n,l))`.

Let `i > q` and `m >= l`. `N^(r_l)` has the image `E ⊗ M_i` in the coordinate `i`, that is in `(k_p)^(r_n) ⊗ M_i = M_i^(r_n)`. The image of `N^(r_m)` in the coordinate `i` is contained in it. It is all of it: choose a matrix `Z` over `k_p`, a linear map from `E` to `(k_p)^(r_m)`, such that `e(R_(n,m)) Z` is the identity on `E`. The map `R_(n,m) Z` takes `E ⊗ M_i` to itself. So it does not change if we compose it with `pi`, where `pi` is a linear projection of `(k_p)^(r_n)` onto `E`. With respect to a basis of `E` the map `pi R_(n,m) Z` is a square matrix over `k_p[N_i/(N_i)_(k)]` whose augmentation is the identity matrix. So it is the identity plus a matrix with entries in the augmentation ideal of a finite `p`-group. This ideal is nilpotent, so the map is bijective on `E ⊗ M_i`.

So for `i > q` the images in the coordinate `i` are the same for all `m >= l`. In the finitely many coordinates `i <= q` the images are subgroups of the finite groups `M_i^(r_n)`, and they decrease with `m`. So they are stable from some `m` on. Since `N^(r_m)` is the direct sum of the `M_i^(r_m)`, and the matrices act in each coordinate separately, the images of the `N^(r_m)` in `N^(r_n)` are stable from some `m` on. QED

## 5. The next step

Let `Gamma` be the group of all pairs `(h,g)`, `h in H`, `g in G^(k+1)`, such that `f_k(h)` is the image of `g` in `G^k`. The projection to `H` is onto and has the kernel `N`, and `Phi(N) = 1`. By (3.1) for `K = Gamma`, `R = N` there is an exact sequence of `A`-modules

    0 -> N -> D -> I(H) -> 0,

and `Gamma` is the group of all pairs `(w,h)`, `w in D`, `h in H`, with `w -> h - 1`. For `y in Y` let `h_y` be the image of `y` in `H`. By assumption `f_k(h_y)` is the image of `n(y)` in `G^k`. So the pair of `h_y` and of the image of `n(y)` in `G^(k+1)` is an element of `Gamma`. Let `(w_y, h_y)` be the corresponding pair.

*There is an `A`-linear map `t : W_0 -> D` over `I(H)` with `t(d(y)) = w_y` for all `y in Y`.* "Over `I(H)`" means that `t(w)` and `w` have the same image in `I(H)`. First, there is an `A`-linear map `t_1 : W_0 -> D` over `I(H)`: this is a splitting of the extension of `W_0` by `N` that one gets by pulling back `D` along `W_0 -> I(H)`, and `Ext^1_A(W_0,N) = 0` by (3.5) and Lemma 4. Then `d(y) -> w_y - t_1(d(y))` defines an `A`-linear map from `A^(Y)` to `N`. It extends to `W_0`, because `Ext^1_A(W_0/A^(Y), N) = 0` by (3.6) and Lemma 4. Add this extension to `t_1`.

Now `(w,h) -> (t(w),h)` is a homomorphism from the group of pairs `H_(k+1)` to the group of pairs `Gamma`, because `t` is `A`-linear. It takes the image of `y`, which is the pair `(d(y), h_y)`, to `(w_y, h_y)`. Compose it with the projection from `Gamma` to `G^(k+1)`. This is `f_(k+1)`: it takes the image of `y` to the image of `n(y)`. This proves the claim, Theorem 3, and the theorem. QED

## 6. An example that is not nilpotent-by-finite

Let `B_n` be elementary abelian of order `p^n`, and `N_n = k_p[B_n] x| B_n`, the wreath product of a group of order `p` with `B_n`. It is metabelian, and its exponent divides `p^2`. By the theorem the direct sum `G` of all `N_n` is an image. It is countable. Suppose that it had a nilpotent subgroup `S` of finite index `q`, and let `c` be the class of `S`. For each `n` the subgroup `S_n = S ∩ N_n` has index at most `q` in `N_n`. So its image `B'` in `B_n` has index at most `q`, and `V = S ∩ k_p[B_n]` has index at most `q` in `k_p[B_n]`. For large `n` there are independent elements `b_1, ..., b_c` in `B'`, and a complement `B''` of the group generated by them in `B'`. Taking commutators with elements of `S_n` over `b_1, ..., b_c` shows that `z = (1-b_1) ... (1-b_c)` kills `V`. But multiplication with `z` on `k_p[B_n]` has rank at least `|B''|`, because the elements `z b''`, `b'' in B''`, are linearly independent. So `|B''|` is at most the dimension of `k_p[B_n]/V`, and this is at most `log_p q`. For large `n` this is false.
