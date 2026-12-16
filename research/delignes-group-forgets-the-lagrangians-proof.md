---
rg: 2
id: delignes-group-forgets-the-lagrangians-proof
kind: route
title: "From above: finite floors over the rational Lagrangian subspaces of bounded height. From below: a limit of machines is a stationary action, and rigidity gives it a flag space as a factor"
target: delignes-group-forgets-the-entropy-of-the-lagrangians
requires: [finite-machines-follow-every-group-but-must-forget, forgetting-is-the-exponent-of-a-random-traveller, thom-deligne-extensions-nonsofic-in-genus-at-least-5]
---
Notation as in the claim. `G = Sp(2g,R)`, `Gamma = Sp(2g,Z)`, `C` is the kernel of `E_g -> Gamma`, an infinite cyclic central subgroup, `Z^(2g)` is the lattice on which `Gamma` acts. Groups act from the left. Logarithms are natural, `H_2(p) = -p log p - (1-p) log(1-p)`.

## 0. The forgetting rate if there are infinitely many letters

Let `L` be a countable group and `mu` a probability on `L` whose support `S` generates `L` as a semigroup. A *machine* is a finite set `X` with a map `f_s : X -> X` for each `s` in `S`. Letters come independently with the law `mu`. The chain `x -> f_s x` on `X` has a stationary law `pi`, so `pi = sum mu(s) f_s pi`. For a word `u = s_1 ... s_k` let `f_u = f_(s_k) ... f_(s_1)` and `[u] = s_k ... s_1`. Let `W` be a finite set of words that contains the empty word. A state `x` is *fooled by `W`* if for `u, v` in `W`: `f_u x = f_v x` exactly if `[u] = [v]`. The machine *follows `L` at level `(W,b)`* if the states fooled by `W` have `pi`-weight at least `1 - b`. Its forgetting is

    E = sum_s mu(s) H(x | f_s x) = sum_s mu(s) KL(f_s pi || pi).

(The second equation: as on the page `finite-machines-follow-every-group-but-must-forget-proof`, section 0. Here `H(x | f_s x) = H(pi) - H(f_s pi)`, and `H(pi)` is finite because `X` is finite; `sum mu(s) f_s pi = pi`.) `F(L,mu)` is the supremum over all `(W,b)` of the infimum of `E` over the machines that follow at level `(W,b)`. If `S` is finite, this is the number of that page.

## 1. From above: floors over a set of cosets

**Lemma 1.** *Let `H` be a sofic subgroup of `L`, `o` the point `H` of `L/H`, and `P` a finite subset of `L/H` with `o` in `P`. Suppose that the walk `o, s_1 o, s_2 s_1 o, ...` stays in `P` for the first `n` steps with probability at least `1 - e`, and put `p = 1/((1-e)(n+1))`. For each `(W,b)`: if `n` is large enough, depending on `W`, `b` and `e` only, there is a machine that follows `L` at level `(W,b)` with `E <= H_2(p) + p log|P|`.*

*Proof.* On `P` let `f_s q = s q` if `s q` is in `P`, and `f_s q = o` if not; in the second case we say that the walk *jumps*. Let `pi` be a stationary law and `p'` the probability that the next move is a jump. As in section 1 of `forgetting-is-the-exponent-of-a-random-traveller-proof`, `p' <= p`: after a jump the walk is at `o`, and with probability at least `1 - e` it does not jump in the next `n` moves; so the `n + 1` disjoint events "a jump at the `i`-th move and none later", `1 <= i <= n + 1`, have probability at least `(1-e)p'` each.

*Floors.* For `q` in `L/H` choose `t(q)` in `L` with `t(q) H = q`, and let `c(g,q) = t(gq)^(-1) g t(q)`, an element of `H`; then `c(gh,q) = c(g,hq) c(h,q)`. Let `Z` be a finite set and `sigma` a map from `H` to the permutations of `Z`. The machine is `P x Z` with

    f_s(q,z) = (s q, sigma(c(s,q)) z)   if s q is in P,         f_s(q,z) = (o, z)   if not.

Each floor `{q} x Z` is carried one-to-one to a floor, so `pi x uniform` is stationary.

*Forgetting.* If the new state `(q',z')`, the letter `s` and `q` are known, then `z` is known. So `E <= H(q | q', s)`. If we are told whether there was a jump, then `q = s^(-1) q'` without a jump, and `q` is one of `|P|` points with a jump. So `E <= H_2(p') + p' log|P|`. This increases with `p'` for `p' <= 1/2`.

*Following.* Let `m` be the largest length of a word in `W`, and `a > 0` the smallest probability `mu(s_1) ... mu(s_k)` of a word in `W`. If some word in `W` leads from `q` to a jump, then the walk jumps within `m` moves from `q` with probability at least `a`. So such `q` have weight at most `m p'/a`, which is below `b/2` if `n` is large. For the other `q` only finitely many elements `c(s,q')` and `c([u],q)` occur. As `H` is sofic, we can choose `Z` and `sigma` such that for all but the share `b/2` of the `z`, for all these `q` and all `u` in `W`, the second entry of `f_u(q,z)` is `sigma(c([u],q)) z`, and different elements among the `c([u],q)`, `u` in `W`, carry `z` to different places. For such `(q,z)`, `f_u(q,z) = ([u]q, sigma(c([u],q)) z)`. If `[u] = [v]`, this is the same state for `u` and `v`. If not, then `[u]q` and `[v]q` differ, or they are equal and `c([u],q)`, `c([v],q)` differ. So `(q,z)` is fooled by `W`. QED

**The subgroup.** Let `Q` be the stabilizer in `G` of the Lagrangian subspace `V_0` spanned by the first `g` basis vectors, and `H` the inverse image in `E_g` of `Q ∩ Gamma`.

**Lemma 2.** *`H` is residually finite, so it is sofic.*

*Proof.* `K = U(g)` is a maximal compact subgroup of `G`, and `G` retracts to it. The universal cover of `U(g)` is the group of the pairs `(u,t)`, `u` in `U(g)`, `t` real, `det u = e^(2 pi i t)`, because `SU(g)` is simply connected; the central subgroup `C` corresponds to `t` in `Z`. `Q` retracts to `Q ∩ K = O(g)`, the real matrices in `U(g)`. Over `O(g)` the pairs are the `(A,t)` with `2t` in `Z` and `det A = (-1)^(2t)`. So the inverse image `Q~` of `Q` has as many components as there are numbers `2t`, its identity component maps isomorphically to that of `Q`, and its group of components is infinite cyclic, given by `2t`. So `Q~ -> Q x Z`, `x -> (image of x, 2t(x))`, is an injective homomorphism. It maps `H` into `(Q ∩ Gamma) x Z`, which is residually finite. QED

**Heights.** The points of `E_g/H` are the rational Lagrangian subspaces `V = s V_0`, `s` in `Gamma`. The *height* `ht(V)` is the covolume of the lattice `V ∩ Z^(2g)` in `V`. For `s` in `Gamma` and `V = s V_0`, `V ∩ Z^(2g) = s(V_0 ∩ Z^(2g))`, so `ht(s V_0) = |s v|`, where `v = e_1 ∧ ... ∧ e_g` and `Gamma` acts on the exterior power.

**Lemma 3.** *There is a constant `B` such that for `T >= 1` at most `B T^(g+1)` of the subspaces `s V_0`, `s` in `Gamma`, have height at most `T`.*

*Proof.* Let `Q_1` be the stabilizer of `{v,-v}` in `G`: the block matrices `(A, *; 0, A^(-T))` with `det A = 1` or `-1`. It is unimodular, and `Gamma_1 = Q_1 ∩ Gamma` is a lattice in it, since `SL_g(Z)` is a lattice in `SL_g(R)`. Let `D_T` be the set of all `±x`, `x` in `G v`, with `|x| <= T`. As `Q = Q_1 A`, where `A` is the group of the matrices `a_r` that multiply `V_0` by `r^(1/g)` and the dual space by `r^(-1/g)`, and as `a_r` changes the Haar measure of `Q_1` by the factor `r^(g+1)` (it acts on the symmetric `g x g` matrices by `r^(2/g)`, in dimension `g(g+1)/2`), the invariant measure on `G/Q_1` is `r^(g+1) dr/r` times the invariant measure on `K/(K ∩ Q_1)`. So the measure of `D_T` is a constant times `T^(g+1)`. Unfolding gives

    the integral over G/Gamma of  #( y Gamma{v,-v} ∩ D_T ) dy   =   vol(Q_1/Gamma_1) vol(D_T).

Let `U` be a neighbourhood of 1 in `G` that is mapped one-to-one to `G/Gamma`, with `|y x| <= 2|x|` for `y` in `U` and `x` in the exterior power. For `y` in `U` the number under the integral, for `D_(2T)`, is at least the number `N(T)` of the `s V_0` with height at most `T`. So `vol(U) N(T) <= const (2T)^(g+1)`. QED

**Part 1 of the theorem.** Let `mu` have a finite first moment, and `l = l_1 + ... + l_g`. The norm of the `g`-th exterior power of `s_n ... s_1` grows like `e^(l n)`, almost surely. Let `a > 0` and `e > 0`. For large `n`, with probability at least `1 - e`, `ht(s_i ... s_1 V_0) <= e^((l+a) n)` for all `i <= n`. Let `P` be the set of the points of `E_g/H` of height at most `e^((l+a)n)`. By Lemma 3 `log|P| <= (g+1)(l+a) n + log B`. By Lemma 1 and Lemma 2 there are, for each level `(W,b)`, machines with `E` at most `H_2(p) + p log|P|`, `p = 1/((1-e)(n+1))`, and this tends to `(g+1)(l+a)/(1-e)` for `n -> infinity`. Let `a` and `e` tend to 0. QED

## 2. A limit of machines, once more

Let `L` be a countable group, `mu` a probability whose support `S` generates `L` as a semigroup, with `F = F(L,mu)` finite.

**Proposition 4.** *If `L` is not sofic, then `F` is at least the infimum of the Furstenberg entropies of the ergodic `mu`-stationary actions of `L` on standard probability spaces that do not preserve the measure.*

The *Furstenberg entropy* of a `mu`-stationary action on `(Y,nu)` is `sum mu(s) KL(s nu || nu)`.

*Proof.* Choose finite sets of words `W_1`, `W_2`, ... that increase to the set of all words, and machines `(X_k, f_s, pi_k)` that follow `L` at level `(W_k, 1/k)` with forgetting `E_k -> F`. We use section 3 of `forgetting-is-the-exponent-of-a-random-traveller-proof`. The changes for an infinite support are these. For each letter `s` choose a word `s*` with `[s*] = s^(-1)`, and let `m(s) > 0` be the product of the numbers `mu(t)` over the letters `t` of `s*`. For each fixed `s` and all large `k` we have on the states that are fooled by `{1, s s*}` (the word `s`, then the word `s*`)

    pi_k(f_s x) >= mu(s) pi_k(x),        pi_k(x) >= m(s) pi_k(f_s x),

so `q_k(s,x) = log( pi_k(x)/pi_k(f_s x) )` lies between two numbers that depend on `s` only; put `q_k(s,x) = 0` for the other `x`. For each `s` the number `KL(f_s pi_k || pi_k)` is the mean over `x` of `t_k(s,x) = log( (f_s pi_k)(f_s x)/pi_k(f_s x) )`, and the argument of (3.2) there, for one letter, gives

    liminf ( KL(f_s pi_k || pi_k) - mean of q_k(s,.) ) >= 0.

Let `X` be the ultraproduct with the Loeb probability `P`, and `q(s,x)` the limit of the `q_k(s,x_k)`. As in (3.3) and (3.5) there, `L` acts on a subset of measure 1 of `X`, freely, the measure class is preserved, `P` is stationary, and `KL(sP || P)` is the mean of `q(s,.)`, because `q(s,x)` is the logarithm of the density of `sP` with respect to `P` at the point `s x`. (For the stationarity: `sum mu(s) f_s pi_k = pi_k`, and the tails of the sum are small uniformly in `k`.) Summing over finitely many letters first, and using that all terms are at least 0,

    (1)   F'  :=  sum_s mu(s) KL(sP || P)  <=  lim E_k  =  F.

*A standard space.* Let `B` be a countably generated sigma-algebra of measurable sets of `X` that is invariant under `L` and for which all functions `q(s,.)` are measurable. It gives a standard space `(Y,nu)` with an action of `L` and an equivariant map `X -> Y`. The densities are the same, so `nu` is stationary with entropy `F'`. The density of `s nu` with respect to `nu` is also the density on almost every ergodic component. So almost every component is stationary, and `F'` is the mean of the entropies of the components.

Let `Y_0` be the union of the components on which the measure is preserved. If `nu(Y_0) = 0`, then `F' ` is at least the infimum in the proposition, and with (1) we are done.

*Suppose `nu(Y_0) > 0`. We show that `L` is sofic.* Let `X_0` be the inverse image of `Y_0` in `X`. It is invariant, `P(X_0) > 0`, and `q(s,x) = 0` for all `s` and almost all `x` in `X_0`. Let `W` be a finite set of words with the empty word in it and `b` in `(0,1)`. Choose an internal set, made from sets `C_k` in `X_k`, that agrees with `X_0` up to measure 0. For almost all `x` in `X_0` and all `u` in `W`, `f_u x` is in `X_0`, and the limit of `log( pi_k(x_k)/pi_k(f_u x_k) )` is 0. So for a suitable `k` the set `C'` of the `x` in `C = C_k` with the following three properties has weight at least `(1-b) pi_k(C)`, and `pi_k(C) > 0`:

- `x` is fooled by all pairs of words `u v` (first `u`, then `v`) with `u, v` in `W ∪ {s* : s a letter of W} ∪ {s : s a letter of W}`, and so are the `f_u x`, `u` in `W`;
- `f_u x` is in `C` for `u` in `W`;
- `|log( pi_k(x)/pi_k(f_u x) )| <= b/|W|` for `u` in `W`.

We may enlarge `W` first such that it contains each beginning of each of its words. For `r` in `[0,1)` and a whole number `j` let `C_(r,j)` be the set of the `x` in `C` with `r + j <= log(1/pi_k(x)) < r + j + 1`. If `r` is chosen at random, the probability that `x` and `f_u x` lie in different sets is at most `b/|W|`, for `x` in `C'`. So for some `r` the weight of the `x` in `C` that are not in `C'`, or for which some `f_u x` is in another set than `x`, is at most `2b pi_k(C)`. So for some `j` the set `Y' = C_(r,j)` is not empty, and these `x` have at most the share `2b` of its weight. In `Y'` the weights differ by a factor of at most `e`, so they are at most the share `2be` of the points of `Y'`. On `Y'` let `g_s` be the partial map `x -> f_s x` for those `x` that are fooled by `{1, s s*}` and for which `f_s x` is in `Y'`. It is one-to-one, since `f_(s*) f_s x = x`. Complete it to a permutation. Then for all but the share `2be` of the `x` in `Y'`, the permutations carry `x` along each word `u` of `W` to `f_u x`, and `f_u x = f_v x` exactly if `[u] = [v]`. As `W` and `b` were arbitrary and each element of `L` is `[u]` for some word, `L` is sofic. QED

## 3. From below: Deligne's group

**Lemma 5.** *Let `mu` be a probability on `E_g` whose support generates `E_g` as a semigroup, and `(Y,nu)` a `mu`-stationary action. Then the central subgroup `C` preserves `nu`.*

*Proof.* This is well known. Let `A` be a measurable set and `f(x) = nu(x^(-1) A)` for `x` in `E_g`. As `nu = sum mu(s) s nu`, we have `f(x) = sum mu(s) f(x s)`. So for each `x`, `f(x s_1 ... s_n)` is a bounded martingale, and `E|f(x s_1 ... s_(n+k)) - f(x s_1 ... s_n)|^2 -> 0` for each `k`. Let `z` be in `C`. It is a product of some number `k` of elements of the support. So `E|f(x s_1 ... s_n z) - f(x s_1 ... s_n)|^2 -> 0`. As `z` is central, `d(x) = f(x z) - f(x)` also satisfies `d(x) = sum mu(s) d(x s)`. So `d(x) = E d(x s_1 ... s_n) -> 0`. So `f(z) = f(1)`: `nu(z^(-1)A) = nu(A)`. QED

**Part 2 of the theorem.** Let `mu` be a Furstenberg measure on `E_g`, `g >= 5`, and `mu_0` its image on `Gamma`. `E_g` is not sofic. By Proposition 4 it is enough to show: *an ergodic `mu`-stationary action of `E_g` on `(Y,nu)` that does not preserve `nu` has entropy at least `min h_k`.* (`F` is finite by part 1.)

Let `M` be the algebra of the bounded measurable functions on `Y` that are invariant under `C`. `Gamma` acts on it, ergodically, and `nu` is `mu_0`-stationary on it. *`nu` is not invariant on `M`.* Otherwise let `f` be a bounded function on `Y`, and `f^` the limit of the means of `f` over the powers of a generator of `C`; the limit exists almost everywhere, since `C` preserves `nu`. `f^` is in `M`, `f` and `f^` have the same integral, and `(x f)^ = x f^` for `x` in `E_g`, since `C` is central and `x` preserves null sets. So the integrals of `x f` and `f` are equal, for all `f`, and `nu` would be invariant.

By Theorem B of Boutonnet and Houdayer (arXiv:1908.07812; `G` is simple with finite centre and real rank `g >= 2`, `Gamma` is a lattice, and `mu_0` is a Furstenberg measure in their sense) there is a proper parabolic subgroup `Q'` of `G` such that `(Y,nu)` has `(G/Q', nu')` as a factor, where `nu'` is the image of the `K`-invariant measure on `G/P`. `Q'` lies in a maximal parabolic subgroup, the stabilizer of an isotropic subspace of some dimension `k`. So `(Y,nu)` has as a factor the space `Gr_k` of isotropic `k`-dimensional subspaces with its `K`-invariant probability `nu_k`. Relative entropy does not increase if one passes to a factor. So the entropy of `(Y,nu)` is at least that of `(Gr_k, nu_k)`. By the next lemma this is `h_k`. QED

**Lemma 6.** *For a probability `mu_0` on `Gamma` with finite first moment for which `nu_k` is stationary, the Furstenberg entropy of `(Gr_k, nu_k)` is `h_k = (2g+1-k)(l_1 + ... + l_k)`.*

*Proof.* The tangent space of `Gr_k` at `V` is an extension of the symmetric bilinear forms on `V` by the linear maps from `V` to `V^⊥/V`, where `V^⊥` is the orthogonal space for the symplectic form. For `s` in `G` with `s V = V`, the action on `V^⊥/V` has determinant 1. So the determinant of `s` on the tangent space is `det(s|V)^(-(2g-2k)) det(s|V)^(-(k+1)) = det(s|V)^(-(2g+1-k))`. For general `s` it follows, with the help of `K`, that the density of `s^(-1) nu_k` with respect to `nu_k` at `V` is `J(s,V)^(-(2g+1-k))`, where `J(s,V)` is the factor by which `s` changes the `k`-dimensional volume on `V`. So the density of `s nu_k` with respect to `nu_k` at `s V` is `J(s,V)^(2g+1-k)`, and

    KL(s nu_k || nu_k) = (2g+1-k) times the integral of log J(s,V) over nu_k.

Let `V` have the law `nu_k` and let `s_1, s_2, ...` be independent with the law `mu_0`. The numbers `log J(s_(i+1), s_i ... s_1 V)` form a stationary sequence, and the sum of the first `n` is `log J(s_n ... s_1, V)`. So the mean of `log J(s,V)` is the mean of `(1/n) log J(s_n ... s_1, V)`. For a fixed sequence of letters with the usual behaviour (Oseledets) this tends to `l_1 + ... + l_k` for all `V` outside a proper algebraic subset, which has measure 0 for `nu_k`. (Work in the span of the vectors `x v_k`, `x` in `G`, `v_k = e_1 ∧ ... ∧ e_k`, in the exterior power. It is invariant and contains `v_k`, so the top exponent on it is `l_1 + ... + l_k`, and the vectors with a smaller exponent form a proper subspace, which does not contain all `x v_k`.) And `|(1/n) log J(s_n ... s_1, V)|` is at most `k (1/n) sum_i log|s_i|`, because the norms of `s` and `s^(-1)` agree for `s` in `Sp(2g,R)` in a suitable norm. These bounds converge in `L^1`. So the means converge to `l_1 + ... + l_k` as well. QED

## 4. Furstenberg measures in which the first exponent dominates

**Lemma 7.** *There are Furstenberg measures `mu` on `E_g` for which `h_g` is the smallest of the numbers `h_k`, and `h_g/h` is as close to `(g+1)/(2g)` as one likes.*

*Proof.* We use Furstenberg's method. `K = U(g)`.

*A walk on `G`.* Let `m_1` be a probability on `G` that is invariant under `K` from both sides, with a continuous density that is positive in a neighbourhood of `K`, and with compact support. Let `a_t` be the diagonal matrix with `e^t` at the first place, `e^(-t)` at the place dual to it, and 1 else. Let `m = (1/2) m_1 + (1/2) (m_1 * delta_t * m_1)`, where `delta_t` is the uniform probability on `K a_t K`. Let `L_k(m)` be the sum of the first `k` Lyapunov exponents of the walk with steps `m`. As `m` is invariant under `K`, `L_k(m)` is the mean of `log |x v_k|` for `x` with the law `m`, where `v_k = e_1 ∧ ... ∧ e_k`. For each `k` with `1 <= k <= g` the largest eigenvalue of `a_t` on the `k`-th exterior power is `e^t`. The directions of the vectors `x v_k`, `x` in `G`, are those of the `y v_k`, `y` in `K`, by the Iwasawa decomposition. If `w = y v_k` with `y` in `K`, then `|a_t w|` lies between `e^t |w'|` and `e^t`, where `w'` is the component of `w` in the eigenspace for `e^t`. The function `log|w'|` is integrable over `K`, as the logarithm of a nonzero polynomial function. So

    (2)   L_k(m) = t/2 + O(1)      for k = 1, ..., g,  where O(1) does not depend on t.

*Recurrence.* Consider the walk `x_n = x_0 y_1 ... y_n` with steps `y_i` of law `m`, and its image in `Gamma\\G`. By Eskin and Margulis (*Recurrence properties of random walks on finite volume homogeneous manifolds*, 2004; see also Benoist and Quint; the hypotheses are that the steps have exponential moments and that their support generates a Zariski dense subgroup, and here the steps are bounded and have a density near `K`) there is a function `u >= 1` on `Gamma\\G`, bounded on compact sets, with compact sets `{u <= c}`, whose mean over the next position of the walk is at most `u/2 + b`, after replacing `m` by a power, which multiplies all `L_k(m)` by the same number. Then the mean of `u` after `N` steps is at most `u/2 + 2b` for every `N >= 1`. So there is a compact set `D` in `G`, over a level set `{u <= c}` with `c` large compared with `b`, such that for each power of `m` the times between visits to `Gamma D` have exponential tails, uniformly for starting points in a compact set modulo `Gamma`. We may take `D` such that it contains a neighbourhood of `K`. Replace `m` once more by a power such that, for some `r > 0`, the law of `d y`, `y` with the law `m`, is at least `2r m_1` for each `d` in `D`. (The powers of `m` have positive continuous densities on larger and larger compact sets, since `G` is connected.)

*The measure on `Gamma`.* Start with `x_0` of law `m_1`. Whenever `x_n` is in `Gamma D`, choose at random one of the finitely many `s` in `Gamma` with `x_n` in `s D`. The next position has the law `r (s m_1) + (1-r) (rest)`. So we may toss a coin: with probability `r` we stop, note `s`, and the next position has the law `s m_1`; else we go on with the rest. Let `mu_0` be the law of the noted element `s`, and `tau` the number of steps until then.

- *`nu_P` is stationary.* Let `nu_P` be the `K`-invariant probability on `G/P`. The walk `x_n` converges to a random point of `G/P`. If it starts with law `m_1`, this point has the law `m_1 * nu_P = nu_P`. If one looks at the moment after the stop, it has the law `sum mu_0(s) s (m_1 * nu_P) = mu_0 * nu_P`.
- *Moments.* After a toss that does not stop the walk, the walk is still in a fixed compact set modulo `Gamma`. So `tau` has an exponential tail, and all steps are bounded. So `log|s| <= const (tau + 1)` has exponential moments. In particular the first moment is finite, and so is the entropy, since the number of `s` in `Gamma` with `|s| <= T` is bounded by a power of `T`.
- *Support.* The walk reaches every open set with positive probability, since `G` is connected and the steps have a positive density near `K`. The law of `x_n y` is at least `2r (s m_1)`, so the "rest" is at least half of it. So each open set that the walk reaches with positive probability it also reaches without having stopped before. So each `s` in `Gamma` has `mu_0(s) > 0`.
- *Boundary.* By a theorem of Kaimanovich (*The Poisson formula for groups with hyperbolic properties*, Ann. of Math. 152 (2000); for lattices also Ledrappier 1985) the Poisson boundary of a probability on a Zariski dense discrete subgroup of `G` with finite first moment and finite entropy is `G/P` with the unique stationary measure, here `nu_P`.
- *Exponents.* After the stop the walk starts anew from `s x'`, where `x'` has the law `m_1`. So with independent `s_1, s_2, ...` of law `mu_0` the product `s_1 ... s_n` is the position of the walk at the time `tau_1 + ... + tau_n`, up to a factor in a compact set. So the exponents of `mu_0` are those of `m`, multiplied by the mean of `tau`.

So `mu_0` is a Furstenberg measure on `Gamma`. By (2) the numbers `l_1 + ... + l_k`, `k = 1, ..., g`, have quotients that tend to 1 if `t` grows. So for large `t` the number `h_k/l_1` is close to `2g + 1 - k`, and `h_g` is the smallest. The entropy of the walk is the Furstenberg entropy of the Poisson boundary `G/P`, by Kaimanovich and Vershik. As in Lemma 6 it is `sum over i of (2g + 2 - 2i) l_i`, and `h/l_1` is close to `2g`.

*To `E_g`.* Choose for each `s` in `Gamma` an element `s'` of `E_g` over it, with `1' = 1`, and let `mu` give the weight `mu_0(s)/3` to each of `s'`, `s'c` and `s'c^(-1)`, where `c` generates `C`. Its image is `mu_0`. The support generates `E_g` as a semigroup: it contains `c`, `c^(-1)` and all `s'`. The Poisson boundary of `mu` is that of `mu_0`, since bounded harmonic functions on `E_g` do not change under `C` (proof of Lemma 5). Its entropy is that of `mu_0` plus `log 3`. So `mu` is a Furstenberg measure with finite entropy, and its walk has the entropy `h` just computed. QED

Parts 1 and 2 with Lemma 7 give part 3. QED

## 5. The other isotropic subspaces, from above

Let `1 <= k <= g` and suppose that `E_(g-k)` is sofic; `E_0` is `Z`, and `E_1` is the braid group on three strands, which is residually finite. *Then `F(E_g,mu) <= h_k` for every `mu` with finite first moment.*

*Proof.* Let `Q_k` be the stabilizer of the span `V_k` of the first `k` basis vectors, and `H_k` the inverse image in `E_g` of `Q_k ∩ Gamma`. *`H_k` is sofic.* We have `Q_k ∩ Gamma = U ⋊ (GL_k(Z) x Sp(2g-2k,Z))` with `U` unipotent. The real unipotent radical of `Q_k` is simply connected and lifts uniquely to the universal cover of `G`. So its lift is normalized by the inverse image of `Q_k`. Restrict it to `U`: `U` lifts to a subgroup of `E_g` that is normalized by `H_k`. So `H_k` maps to `H_k/U` and to `Q_k ∩ Gamma`, and the intersection of the two kernels `U` and `C` is trivial. So `H_k` is a subgroup of `(H_k/U) x (Q_k ∩ Gamma)`. The second factor is residually finite. The first is the inverse image of `GL_k(Z) x Sp(2g-2k,Z)`. The inverse image of `SL_k(Z) x Sp(2g-2k,Z)` has index 2 in it, and is `SL_k(Z) x E_(g-k)`, because `SL_k(R)` lifts to the universal cover of `G` (proof of Lemma 2) and commutes there with the inverse image of `Sp(2g-2k,R)`, which is its universal cover. This group is sofic, and soficity passes to groups that contain a sofic group with finite index.

*Heights.* As in Lemma 3 there are at most `B T^(2g+1-k)` subspaces `s V_k`, `s` in `Gamma`, of height at most `T`: now `a_r` multiplies `V_k` by `r^(1/k)`, and changes the Haar measure of the stabilizer of `±v_k` by the factor `r^(2g+1-k)`. The rest is as in part 1. QED

## 6. Walks with finite support for which part 2 fails

*There are probabilities `mu_N` on `E_g` with finite support, which generates `E_g` as a semigroup, such that `F(E_g,mu_N)` is bounded and `min h_k -> infinity` for `N -> infinity`.*

*Proof.* Let `c` lie over the matrix `A` that is `(2,1;1,1)` on the plane of `e_1` and its dual vector `f_1`, and 1 on the orthogonal complement. Let `u_+`, `u_-` be its unit eigenvectors in this plane and `q > 1` its larger eigenvalue. Let `mu'` have a finite support that generates `E_g` as a semigroup, and

    mu_N = (1/2) mu' + (1/4) (delta_(c^N) + delta_(c^(-N))).

The entropies `H(mu_N)` are bounded, and `F <= h <= H(mu_N)` by part 1 of `finite-machines-follow-every-group-but-must-forget`.

Let `nu` be a `mu_N`-stationary probability on the lines of `R^(2g)`. The mean of `log |s v|/|v|`, for `s` with the law `mu_N` and `v` on a line with the law `nu`, is at most `l_1`. As `A` is symmetric, `|A^N v| |A^(-N) v| >= <A^N v, A^(-N) v> = 1` for unit vectors `v`. If the `u_+` coordinate of `v` and the rest of `v` both have length at least `d`, then `|A^N v| >= d q^N` and `|A^(-N) v| >= d`, so the product is at least `d^2 q^N`.

The support of `mu'` generates a Zariski dense semigroup. So each `v` is moved by some word in this support to a vector that is neither in the hyperplane `u_+ coordinate = 0` nor on the line of `u_+`. By compactness finitely many words and one `d > 0` suffice for all `v`. As `nu >= 2^(-j) mu'^(*j) * nu` for each `j`, the lines of the vectors for which both lengths are at least `d` (for the unit vector) have `nu`-mass at least `a > 0`, and `a` and `d` do not depend on `N`. So

    l_1  >=  (a/4) (N log q + 2 log d) - const,

which tends to infinity. And `h_k >= (g+1) l_1` for every `k`. QED
