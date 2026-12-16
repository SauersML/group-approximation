---
rg: 2
id: rf-group-with-non-mf-finite-central-extension-proof
kind: route
title: "The projection onto a commutant is one vector, and a Kazhdan group cannot move it if a smaller conjugate does not"
target: rf-group-with-non-mf-finite-central-extension
requires:
  - elek-szabo-sofic-permanence
---

External inputs. (i) `EL_3(R)` has property (T) for every finitely generated commutative ring `R` (M. Ershov and A. Jaikin-Zapirain, *Property (T) for noncommutative universal lattices*, Invent. Math. 179 (2010)). (ii) `SL_3(Z)` has property (T), the pair `(Z^3 x| SL_3(Z), Z^3)` has relative property (T), and (T) passes to subgroups of finite index. (iii) A fundamental group of a finite graph of finite groups is virtually free, so it is residually finite. (iv) Increasing unions of sofic groups are sofic, and so are extensions of sofic groups by amenable quotients (G. Elek and E. Szabo, https://arxiv.org/abs/math/0305352, Theorem 1).

## 1. Proof of Theorem A

Put `T = t P t^(-1)`. Let `theta : G -> U(Q_0)` be a homomorphism to the unitary group of a norm corona `Q_0` of matrix algebras `M_(d_n)`, and suppose that `theta(c)` is not `1`. As `c` is central, `f = (1 - theta(c))/2` is a nonzero projection that commutes with `theta(G)`. We lift it to projections `f_n`, keep only the infinitely many `n` with `f_n` not `0`, and pass to the corners `f_n M_(d_n) f_n`. So we may assume that `theta(c) = -1`. Let `u_n(g)` be unitary lifts of `theta(g)`.

**First level.** Let `HS_n` be `M_(d_n)` with the inner product `<X,Y> = tr(Y^* X)`, and `pi_n(g) X = u_n(g) X u_n(g)^*`. Then `||pi_n(g) pi_n(h) - pi_n(gh)|| <= 2 ||u_n(g) u_n(h) - u_n(gh)|| -> 0`. So the `pi_n` define a unital `*`-homomorphism `pi : C^*(G) -> R_1` to the norm corona `R_1` of the algebras `B(HS_n)`. Let `p_S` in `C^*(S)`, regarded in `C^*(G)`, be the Kazhdan projection: in every unitary representation it acts as the projection onto the vectors fixed by `S`. For `g` in `G` the element `g p_S g^(-1)` is the Kazhdan projection of `g S g^(-1)`. Put `q = pi(p_S)`.

- `q` is not `0`: the unit vectors `1/sqrt(d_n)` in `HS_n` are fixed by all `pi_n(g)`. So a limit of their vector states along an ultrafilter is a state on `R_1` that is `1` at `q`. This holds for every non-principal ultrafilter. So if `e_n` are projections in `B(HS_n)` that lift `q`, then `e_n` is not `0` for all large `n`. Let `r_n` be the rank of `e_n`.
- `q` commutes with `pi(w)` for `w` in `T`, because `w S w^(-1) = S`.

**Second level.** Let `K_n` be the space of all linear maps of `HS_n` with the Hilbert-Schmidt inner product, and `Pi_n(g) X = pi_n(g) X pi_n(g)^*`. As before the `Pi_n` define a unital `*`-homomorphism `Pi : C^*(G) -> R_2` to the norm corona `R_2` of the algebras `B(K_n)`.

*The Kazhdan projections of `P` and `T` have the same image.* Let `p_P` and `p_T` be these projections in `C^*(G)`. Then `p_P <= p_T` and `p_T = t p_P t^(-1)`. Let `y = Pi(p_P) Pi(t)^* + (1 - Pi(p_T))`. As `Pi(p_P) Pi(t)^* = Pi(t)^* Pi(p_T)` and `p_P (1 - p_T) = 0`, we have `y^* y = 1` and `y y^* = Pi(p_P) + 1 - Pi(p_T)`. In a norm corona of matrix algebras every isometry is unitary, since `y_n^* y_n` and `y_n y_n^*` have the same eigenvalues. So `Pi(p_P) = Pi(p_T)`.

*The vector.* Let `eta_n = e_n / sqrt(r_n)`, a unit vector in `K_n`. For `w` in `T` the map `pi_n(w) e_n pi_n(w)^* - e_n` has rank at most `2 r_n`, and its operator norm tends to `0`. So its Hilbert-Schmidt norm is at most `sqrt(2 r_n)` times a number that tends to `0`, and `||Pi_n(w) eta_n - eta_n|| -> 0`. Let `omega` be a non-principal ultrafilter and `phi([(X_n)]) = lim_(n -> omega) <X_n eta_n, eta_n>`, a state on `R_2`. Then `phi(Pi(w)) = 1` for `w` in `T`. In the GNS representation of the state `phi Pi` of `C^*(G)` the cyclic unit vector is fixed by `T`, so `phi(Pi(p_T)) = 1`. So `phi(Pi(p_P)) = 1`, the vector is fixed by `P`, and `phi(Pi(p)) = 1` for the given `p` in `P`. Put `e'_n = pi_n(p) e_n pi_n(p)^*`. This is a projection of rank `r_n`, and we have shown that `tr(e'_n e_n)/r_n -> 1` along `omega`. So

(1) `||e'_n - e_n||_HS / sqrt(r_n) -> 0` along `omega`.

**The element `b`.** Let `L_n` be the unitary map `X -> u_n(b) X` of `HS_n`. For every `g` in `G` the map `pi_n(g) L_n pi_n(g)^*` is the multiplication from the left by `u_n(g) u_n(b) u_n(g)^*`. Let `l` in `R_1` be the class of `(L_n)`.

- Every `s` in `S` commutes with `b`. So `l` commutes with `pi(S)`, hence with `q`. So `||L_n e_n - e_n L_n|| -> 0`, and `tr(e_n L_n e_n L_n^*)/r_n -> 1`.
- `s' b s'^(-1) = c b`, and `theta(c) = -1`. So `pi(s') l pi(s')^* = -l`. The projection `q' = pi(p) q pi(p)^*` is the image of the Kazhdan projection of `p S p^(-1)`, which contains `s'`. So `q' pi(s') = q' = pi(s')^* q'`, and `q' l q' = q' pi(s') l pi(s')^* q' = - q' l q'`. So `q' l q' = 0`. As `e'_n` lifts `q'`, we get `||e'_n L_n e'_n|| -> 0` and `tr(e'_n L_n e'_n L_n^*)/r_n = ||e'_n L_n e'_n||_HS^2 / r_n -> 0`.

By (1) the two traces, divided by `r_n`, have the same limit along `omega`: replacing one factor `e_n` by `e'_n` changes the trace by at most `||e'_n - e_n||_HS sqrt(r_n)`. So `1 = 0`, a contradiction. So `theta(c) = 1`. QED

## 2. The ring, the module and the group `V`

`A` is the ring of finite sums `sum a_r x^r` with `a_r` in `Z` and `r >= 0` in `Z[1/2]`, `sigma(x^r) = x^(2r)`, and `V = EL_3(A) x| <t>` with `t e_ij(a) t^(-1) = e_ij(sigma(a))`. Every `x^(1/2^k)` is a conjugate under powers of `t`, so `V` is generated by `t` and the finitely generated group `P = EL_3(Z[x])`. `P` has property (T), and `T = t P t^(-1) = EL_3(Z[x^2]) <= P`.

*`V` is residually finite.* For `m >= 1` and odd `n` let `A_(m,n)` be the group ring of `Z/n` over `Z/m`. As 2 is invertible modulo `n`, there is a ring homomorphism `A -> A_(m,n)`, `x^r -> r mod n`, and `sigma` induces the automorphism that is multiplication by 2 on `Z/n`. So `V` maps to the finite group `EL_3(A_(m,n)) x| <t>/<t^N>` for suitable `N`, which we may take as large as we like. A nonzero element of `A` has a nonzero image for suitable `m` and `n`, because finitely many different `r` are different modulo a large odd `n`. So the elements of `EL_3(A)` other than `1` are separated from `1`, and the elements outside `EL_3(A)` are separated by the map to `<t>/<t^N>`.

*The ring `B`.* Let `B` be the union of the rings `Z[2^(1/2^k)]`, `k >= 0`, in the real numbers. As `X^(2^k) - 2` is irreducible (Eisenstein), `B` is a free abelian group with basis `2^s`, `s` in `Z[1/2]`, `0 <= s < 1`. There is a surjective homomorphism `A -> B`, `x^r -> 2^(r/2)`. So `x` acts on `B` as the square root of 2 and `x^2` as 2. Let `lambda : B -> Z/2` be the coefficient of `2^(1/2)` modulo 2. It is additive, `lambda(Z) = 0` and `lambda(2^(1/2)) = 1`.

*The module `W`.* Let `W` be the direct sum of copies `t^k B`, `k` in `Z`, of `B`, where `t` maps `t^k beta` to `t^(k+1) beta` and `a` in `A` acts by `a (t^k beta) = t^k (sigma^(-k)(a) beta)`. Then `t (a w) = sigma(a) (t w)`. So `V` acts on `W^3`: `EL_3(A)` by matrices and `t` in every coordinate. We regard `B` as `t^0 B` in `W`.

*Finite quotients of `W`.* Let `q` be a prime with `q = 7` modulo 8; there are infinitely many. Then 2 is a square modulo `q`, and the group `O_q` of the nonzero squares modulo `q` has the odd order `(q-1)/2`. So 2 has exactly one `2^k`-th root in `O_q` for every `k`, and these are compatible. This gives a ring homomorphism `psi_q : B -> F_q`. If `beta` in `Z[2^(1/2^k)]` is not `0`, its norm is a nonzero integer, and `psi_q(beta)` is not `0` for all `q` that do not divide it. Squaring is an automorphism of `O_q`, of some order `m_q`. For a multiple `n` of `m_q` let `W_(q,n)` be the direct sum of the `t^k F_q`, `k` in `Z/n`, where `t` shifts and `x^r` acts on `t^k F_q` as `psi_q(2^(2^(-k) r/2))`. This depends only on `k` modulo `n`, because it is obtained from `psi_q(2^(r/2))` in `O_q` by applying the inverse of the squaring automorphism `k` times. So the map `W -> W_(q,n)`, `sum t^k beta_k -> sum t^(k mod n) psi_q(beta_k)`, commutes with `A` and with `t`. The group `W_(q,n)` is finite.

## 3. The groups `H`, `S` and `Q`

Let `Gamma` be the group of the matrices in `SL_3(Z)` whose first row is `(1,0,0)` modulo 2. Let `V` act on `W^3 tensor Z^3` through the first factor and `Gamma` through the second, and

`H = (W^3 tensor Z^3) x| (V x Gamma)`.

Let `M = Z^3` in `B^3`, in `W^3`, and

`S = (M tensor Z^3) x| Gamma`,   `S_B = (B^3 tensor Z^3) x| Gamma`,   `S <= S_B <= H`.

- *`H` is finitely generated*, by `V`, `Gamma` and the nine elements `e_i tensor f_j`, where `e_i` and `f_j` are the standard bases: `B = A 1`, `W` is generated by the `t^k B`, and `EL_3(A)` permutes the coordinates up to signs.
- *`S` has property (T).* `S` has finite index in `N x| SL_3(Z)`, `N = (Z^3)^3`. Let a unitary representation of this group have almost invariant unit vectors. The space of the vectors fixed by `N` is invariant, because `N` is normal, and so is its orthogonal complement. One of the two has almost invariant unit vectors. Suppose it is the complement. By relative property (T), used for each of the three factors `Z^3`, it contains a unit vector that each factor moves by at most `1/10`. So `N` moves it by at most `3/10`, and the complement contains a nonzero vector fixed by `N`, which is impossible. So it is the space of the vectors fixed by `N`. There `SL_3(Z)` acts, and it has property (T), so there is a nonzero fixed vector.
- *`T` normalizes `S`.* `T = EL_3(Z[x^2])` acts on `B^3` through `x^2 -> 2`, by integer matrices of determinant 1. So it maps `M` onto itself, and it commutes with `Gamma`.
- *`P` normalizes `S_B`*, since `B` is an `A`-module.

*The homomorphism `chi`.* Let `chi : S_B -> Z/2` be given on `B^3 tensor Z^3` by `(beta_1, beta_2, beta_3) tensor (v_1, v_2, v_3) -> lambda(beta_1) v_1`, and by `0` on `Gamma`. For `g` in `Gamma` the first coordinate of `g v` is `v_1` modulo 2. So `chi` is well defined. It is `0` on `S`, because `lambda(Z) = 0`. Let `p = e_12(x)` in `P` and `s' = p (e_2 tensor f_1) p^(-1) = (2^(1/2) e_1 + e_2) tensor f_1`. Then `s'` is in `p S p^(-1)` and `chi(s') = 1`.

*`H` is residually finite, and `S_B` is closed in its profinite topology.* `V` and `Gamma` are residually finite. For every finite quotient `W_(q,n)` the group `H` maps to the finite group `(W_(q,n)^3 tensor Z^3) x| F`, where `F` is the image of `V x Gamma` in the automorphisms of the first factor. By Section 2 these maps separate the elements of `W^3 tensor Z^3` from `1`. So `H` is residually finite. Let `h` in `H` be outside `S_B`. If its component in `V` is not `1`, a finite quotient of `V` separates it from `S_B`. Otherwise `h = (w, g)` with `g` in `Gamma` and `w` in `W^3 tensor Z^3 = W^9` outside `B^9`. So some coordinate of `w` has a component `t^k beta` with `k` and `beta` not `0`. Choose `q` with `psi_q(beta)` not `0`, and `n` so large that the finitely many `k'` that occur in `w` are different from each other and, if they are not `0`, from `0` modulo `n`. In the quotient given by `W_(q,n)` the image of `S_B` has its first component in `(t^0 F_q)^9`, and that of `h` has not.

*The group `Q`.* Let `Q = H *_(S_B) (S_B x <b>)` with `b^2 = 1`. It is finitely generated. It is the semidirect product of `H` with the free product of groups of order two `<b_y>`, `y` in `Y = H/S_B`.

*`Q` is residually finite.* Let `H -> F` be a finite quotient, and `F_B` the image of `S_B`. Then `Q` maps to `F *_(F_B) (F_B x <b>)`, a virtually free group, which is residually finite. Let `n h` be an element of `Q` other than `1`, with `n` in the free product and `h` in `H`. If `h` is not `1`, choose `F` such that `h` is not `1` in `F`. If `h = 1`, then `n` is a nontrivial reduced word in finitely many `b_y`. As `S_B` is closed, we can choose `F` such that these finitely many `y` are different in `F/F_B`. In both cases the image of `n h` is not `1`.

## 4. The group `G`

Let `<c>` be a group of order two. The map `s -> s c^(chi(s))`, `c -> c` is an automorphism of `S_B x <c>` of order 2. Let `D = (S_B x <c>) x| <b>` with this action of `b`, and

`G = (H x <c>) *_(S_B x <c>) D`.

So `G` is generated by `H`, `b` and `c`, with the relations of `H`, `b^2 = c^2 = 1`, `c` central, and `b s b^(-1) = s c^(chi(s))` for `s` in `S_B`. The element `c` is central in both factors, so it is central in `G`, and it has order 2. The quotient `G/<c>` is `Q`.

*The hypotheses of Theorem A.* `P` and `S` are subgroups of `H <= G` with property (T), `T = t P t^(-1) <= P` normalizes `S`, and `b` commutes with `S`, because `chi` is `0` there. For `s'` in `p S p^(-1)` as in Section 3 we have `b s' b^(-1) = s' c`, so `s' b s'^(-1) = b c`. So `G` is not MF.

*`G` is sofic.* Let `K` be the kernel of the homomorphism `G -> Z` that maps `t` to `1` and `EL_3(A)`, `W^3 tensor Z^3`, `Gamma`, `b`, `c` to `0`. Let `H_0` be its intersection with `H`, `b_j = t^j b t^(-j)`, and `S_j = t^j S_B t^(-j) = ((t^j B)^3 tensor Z^3) x| Gamma`. The action of `K` on the Bass-Serre tree of `G` shows that `K` is the amalgam of `H_0 x <c>` with the groups `D_j = t^j D t^(-j)`, `j` in `Z`, over the `S_j x <c>`.

For `k >= 1` let `A_k = Z[x^(1/2^k)]`, `B_k = Z[2^(1/2^(2k+1))]`, and let `W_k` be the direct sum of the `t^j B_k`, `|j| <= k`. The element `x^(1/2^k)` acts on `t^j B` as `2` to the power `2^(-k-j-1)`, and `-k-j-1 >= -2k-1`. So `W_k` is an `A_k`-module, and it is a finitely generated free abelian group. Let `H_k = (W_k^3 tensor Z^3) x| (EL_3(A_k) x Gamma)`. The `H_k` increase, and their union is `H_0`. For `|j| <= k` let `S_(k,j) = S_j` intersected with `H_k`, which is `((t^j B_k)^3 tensor Z^3) x| Gamma`. Let `K_k` be the subgroup of `K` generated by `H_k`, `c` and the `b_j`, `|j| <= k`. It is the amalgam of `H_k x <c>` with the groups generated by `S_(k,j)`, `c`, `b_j`, over the `S_(k,j) x <c>`, because `H_k x <c>` and each of these groups meet `S_j x <c>` in `S_(k,j) x <c>`. The union of the `K_k` is `K`.

`K_k` is residually finite:

- *`K_k/<c>`* is the amalgam of `H_k` with the `S_(k,j) x <b_j>` over the `S_(k,j)`. `H_k` is residually finite, and `S_(k,j)` is closed in `H_k`, because `S_j`, a conjugate of `S_B`, is closed in `H`. So `K_k/<c>` is residually finite, by the argument for `Q`.
- *A map that does not kill `c`.* The group `E = (W_k/2W_k)^3 tensor (Z/2)^3` is finite. Let `F = E x| F_0`, where `F_0` is the image of `EL_3(A_k) x Gamma` in the automorphisms of `E`. This is a finite quotient of `H_k`. The homomorphism `chi_j(s) = chi(t^(-j) s t^j)` on `S_(k,j)` depends only on the image of `s` in `F`. So we can form the amalgam of `F x <c>` with the finite groups generated by the image of `S_(k,j)`, `c` and `b_j`, with `b_j` acting through `chi_j`. `K_k` maps to it, and `c` does not go to `1`. The amalgam is virtually free, so it is residually finite.

An element of `K_k` other than `1` is either not in `<c>`, and then the first point separates it from `1`, or it is `c`, and then the second point does. So `K_k` is residually finite, `K` is sofic, and `G` is sofic, because `G/K` is infinite cyclic. QED

## 5. Proof of Lemma C

Let `C` be the finite central kernel and `Q = G/C` residually finite. Let `b` commute with `T = t P t^(-1)`. For `n >= 0` let `P_n = t^(-n) P t^n`; then `T <= P <= P_n`. In a finite quotient of `Q` the images of `T` and of `P_n` have the same number of elements, since they are conjugate, so they are equal. So in every finite quotient of `Q` the images of `b` and of `P_n` commute, and hence they commute in `Q`. So for `p` in `P` the commutator `phi_n(p) = [b, t^(-n) p t^n]` is in `C`, and `phi_n : P -> C` is a homomorphism, since `C` is central. Let `tau : P -> P`, `tau(p) = t p t^(-1)`. Then `phi_n(tau(p)) = [b, t^(-(n-1)) p t^(n-1)]`, which is `phi_(n-1)(p)` for `n >= 1` and `1` for `n = 0`.

Suppose that `phi_0` is not trivial. Then composing `phi_n` with `tau` `n` times gives `phi_0`, which is not trivial, and composing it `n+1` times gives the trivial homomorphism. So the `phi_n`, `n >= 0`, are pairwise different. But `P` is finitely generated and `C` is finite, so there are only finitely many homomorphisms from `P` to `C`. So `phi_0` is trivial, and `b` commutes with `P`. QED

*Remark.* Lemma C does not contradict Theorem B. In the group `G` of Section 4 the element `b` does not commute with `T`, not even modulo `c`. It commutes with `S`, and `T` normalizes `S`.

## 6. A test: central quotients of residually finite groups

Let `G = R/Z_0` with `R` residually finite and `Z_0` central in `R`, and let `P`, `S`, `t`, `b`, `p`, `s'`, `c` in `G` be as in Theorem A. We show directly that `c = 1`.

Let `P~`, `T~`, `S~` be the full preimages of `P`, `T`, `S` in `R`, and `t~`, `b~`, `p~`, `s'~` preimages of the elements. For `s` in `S~` the commutator `[b~, s]` is in `Z_0`, because `b` commutes with `S`. As `Z_0` is central, this is a homomorphism `S~ -> Z_0` that is trivial on `Z_0`. So it is a homomorphism from `S` to an abelian group, and its image `F` is finite, because `S` has property (T).

In a finite quotient of `R` the images of `P~` and of `T~ = t~ P~ t~^(-1) <= P~` have the same number of elements, so they are equal. `T~` normalizes `S~`. So `P~` normalizes the image of `S~`, and the image of `s'~`, which is in the image of `p~ S~ p~^(-1)`, is in the image of `S~`. So the image of `[b~, s'~]` is in the image of `F`. This holds in every finite quotient, `F` is finite and `R` is residually finite, so `[b~, s'~]` is in `F`, and so in `Z_0`. So `b` commutes with `s'`, and `c = 1`. QED
