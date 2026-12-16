---
rg: 2
id: finite-machines-follow-every-group-but-must-forget-proof
kind: route
title: "Walk in a ball of a quotient and start again at its edge, with floors for the sofic kernel; and turn a machine that forgets little into permutations"
target: finite-machines-follow-every-group-but-must-forget
requires: [sofic-kernel-amenable-quotient-permanence, finite-worlds-fool-nearly-all-or-exponentially-few]
---
Notation as in the claim. `H` is entropy, `KL` relative entropy, `f pi` the image of `pi` under `f`.

## 0. The formulas for E

The next letter is independent of the state, so `H(x, s) = H(pi) + H(mu)`. The pair `(x, s)` determines `x' = f_s x`. So `E = H(x | x', s) = H(x, s) - H(x', s) = H(pi) + H(mu) - H(x', s)`. As `pi` is stationary, `H(x') = H(pi)`. So `E = I(x' ; s) <= H(mu)`. Also `H(x | f_s x) = H(pi) - H(f_s pi)`, and since `pi = sum mu(s) f_s pi`,

    (1)   E = sum_s mu(s) H(x | f_s x) = H(pi) - sum_s mu(s) H(f_s pi) = sum_s mu(s) KL(f_s pi || pi).

All terms are at least 0. So for each letter `H(x | f_s x) <= E/mu_0` and `KL(f_s pi || pi) <= E/mu_0`.
`E = 0` means that each `f_s` is one-to-one on the finite set `{pi > 0}`, which it carries into itself.

## 1. Forgetting is enough

Let `N` be a sofic normal subgroup and `Q = G/N`. If `Q` is amenable, `G` is sofic (Elek and Szabo; page `sofic-kernel-amenable-quotient-permanence`). Then for each `n` there is a finite set with permutations in which all but the share `1/n` is fooled up to radius `n`. The uniform law is stationary, `E = 0`, and `F(G,mu) = 0`.

Now let `Q` be not amenable. Write `x_t` for the random walk `[s_t] ... [s_1] N` in `Q`, `|q|` for the length of `q` in `Q` by the letters and their inverses, `B_R` for the ball `|q| <= R`, and `h = h(Q,mu)`.

**The walk leaves fast.** Let `P = sum mu(s) lambda([s])` on `l^2(Q)`. *Its spectral radius is below 1.* Otherwise there are a number `z` with `|z| = 1` and unit vectors `xi` with `P xi - z xi -> 0`, since a point on the boundary of the spectrum has approximate eigenvectors. An average of vectors of length 1 is nearly of length 1 only if they nearly agree. So `lambda([s]) xi - z xi -> 0` for each letter. So the functions `|xi|` are nearly fixed by all letters, and `Q` is amenable. (This goes back to Kesten and Day.) So there are `c` and `k < 1` with `||P^t|| <= c k^t` for all `t`, and

    (2)   Prob(x_t = q) <= c k^t  for each q,       Prob(x_t in B_m) <= c k^t |B_m|^(1/2),       |B_m| <= (2|Sigma| + 1)^m.

**Three limits.** `|x_t|/t` converges almost surely to a number `l`, and `-(1/t) log mu_t(x_t)`, where `mu_t` is the law of `x_t`, converges almost surely to `h`. Both follow from Kingman's subadditive theorem, since `|x_(t+m)| <= |x_t| + |[s_(t+m)] ... [s_(t+1)] N|` and `mu_(t+m)(x_(t+m)) >= mu_t(x_t) mu_m([s_(t+m)] ... [s_(t+1)] N)`. By (2) with `m = bt` for a small `b > 0` the sum of `Prob(|x_t| <= bt)` is finite; so `l > 0`.
Let `tau = tau_R` be the first time with `x_tau` outside `B_R`, and `T_R` its mean. Then `tau_R/R -> 1/l` almost surely. Let `t_0` be the first whole number above `3R/l`, and `e_R = Prob(|x_(t_0)| <= 2R)`. So `e_R -> 0`. From any place in `B_R` an increment of length above `2R` leads out of the ball. The increments over disjoint stretches of `t_0` letters are independent and have the law of `x_(t_0)`. So `Prob(tau_R > j t_0) <= e_R^j` for all `j`. (This argument is the reader's.) So `tau_R/R` is bounded in `L^2` for large `R`, and

    (3)   T_R / R -> 1/l,       so   T_(R-n) / T_R -> 1  for each fixed n.

**The machine for N = 1.** Take `X = B_R` and `f_s(q) = [s] q` if this is in `B_R`, else `f_s(q) = 1`. So the walk starts again at 1 each time it would leave the ball. Start at 1. The time falls into independent rounds of mean length `T_R`. Let `pi(q)` be the mean number of moments per round at `q`, divided by `T_R`. This is a stationary law. Before a round leaves `B_(R-n)` it stays in `B_(R-n)`, so `pi(B_(R-n)) >= T_(R-n)/T_R`. For `q` in `B_(R-n)` and words `u` of at most `n` letters `f_u q = [u] q`; so `q` is fooled up to radius `n`. By (3) the machine has level `n` for all large `R`.

**With floors.** For each `q` in `Q` choose `t(q)` in `G` over `q`, and let `c(g,q) = t(gq)^(-1) g t(q)`, an element of `N`. So `c(gg',q) = c(g,g'q) c(g',q)`. Let `Z` be a finite set and `sigma` a map from `N` to the permutations of `Z`. Take `X = B_R x Z` and

    f_s(q, z) = ([s]q, sigma(c([s],q)) z)  if [s]q is in B_R,       else (1, z).

If `pi` is the law above, then `pi x uniform` is stationary, because each floor is carried to a floor one-to-one. For `q` in `B_(R-n)` and a word `u = s_1 ... s_k` with `k <= n`, `f_u(q,z) = (uq, sigma(c([s_k], q_(k-1))) ... sigma(c([s_1], q_0)) z)` with `q_0 = q`, `q_i = [s_i] q_(i-1)`. Only finitely many elements of `N` occur here, for fixed `R` and `n`. As `N` is sofic, we can choose `Z` and `sigma` such that for all these `q` and `u`, and for all but the share `1/(2n)` of the `z`, the second entry is `sigma(c([u],q)) z`, and such that different elements of `N` among the `c([u],q)` send `z` to different places. The empty word is included, so `sigma(1) z = z`. Take such a `z`, and words `u`, `v`. If `[u] = [v]`, the two results agree. If `[u]` and `[v]` differ, then either `uq` and `vq` differ, or they are the same point `q'` and `c([u],q) = t(q')^(-1) [u] t(q)` differs from `c([v],q)`; so the two results differ. So for large `R` the machine follows `G` at level `n`.

**What it forgets.** Let `(q,z)` have the stationary law, `s` be the next letter and `(q',z')` the new state. If `q` is known too, then `z` is known. So `E = H(q | q', z', s) <= H(q | q', s)`. If `q'` is not 1, then `q = [s]^(-1) q'`. If `q' = 1`, let `J = 1` if the walk was sent back from the edge, and `J = 0` else; in the second case `q = [s]^(-1) N`. So

    (4)   E <= Prob(q' = 1) log 2 + Prob(J = 1) H(q | s, J = 1) <= pi(1) log 2 + H(y)/T_R,

where `y = x_(tau-1)` is the last place of a round before it is sent back: this happens once per round, so `Prob(J = 1) = 1/T_R`, and given `J = 1` the place `q` has the law of `y`. By (2) the walk is at 1 at most `c/(1-k)` times per round in the mean. So `pi(1) <= c/((1-k) T_R) -> 0`.

*The entropy of y.* Let `e > 0`, `t_1 = (1/l + e) R`, and let `U` be the set of all `q` in `B_R` with `mu_t(q) >= e^(-(h+e)t)` for some `t <= t_1`. For each `t` there are at most `e^((h+e)t)` such `q`, so `|U| <= (t_1 + 1) e^((h+e) t_1)`. As `R` grows, `tau - 1` goes to infinity and `(tau-1)/R -> 1/l`. So by the second limit the probability that `y` is in `U` tends to 1. So

    H(y) <= log 2 + log|U| + Prob(y not in U) log|B_R| <= (h+e)(1/l + e) R + o(R).

With (3) and (4), `limsup E <= (h+e)(1 + e l)`. This holds for each `e > 0`. So for each `n` there are machines of level `n` with `E` as close to `h` as we like, or below: `F_n(G,mu) <= h(Q,mu)`. The case `N = 1` gives the first sentence of part 1. QED

*Remark.* After the three limits only `l > 0` was used (then the walk is transient, and its mean number of visits to 1 is finite). So the machine works, with the bound `h`, for every walk with positive speed, also in an amenable group.

## 2. Forgetting is needed

Let a machine with stationary law `pi` be given in which the states that are fooled up to radius `r` have `pi`-measure `p`. We build permutations.

**One letter.** For each `y` in `f_s(X)` choose a state `x_y` with `f_s x_y = y` for which `pi` is largest. Let `Y_s` be the set of these. Given `f_s x = y`, the state `x_y` has the largest conditional probability. An entropy is at least 1 minus the largest probability, since `-sum p_i log p_i >= -log max p_i >= 1 - max p_i`. So

    (5)   pi(X \ Y_s) <= H(x | f_s x) <= E/mu_0,

and `f_s` is one-to-one on `Y_s`. For `x` in `Y_s` we have `pi(x) <= (f_s pi)(f_s x)`. So by Pinsker's inequality

    (6)   sum over x in Y_s of max(0, pi(x) - pi(f_s x)) <= sum_y max(0, (f_s pi)(y) - pi(y)) = (1/2)|f_s pi - pi|_1 <= (KL(f_s pi || pi)/2)^(1/2) <= (E/(2 mu_0))^(1/2).

Let `d = E/mu_0 + (E/(2 mu_0))^(1/2)`.

**All states equally heavy.** Take a large number `M` and replace each state `x` by `floor(M pi(x))` points `(x,1), (x,2), ...`. We get a set `Z` with `M - |X| <= |Z| <= M`. Send `(x,i)` with `x` in `Y_s` to `(f_s x, i)`, if this is a point of `Z`. This is one-to-one. By (5) and (6) it is defined for all but at most `M d + |X|` points. As many points still need a goal as there are points that are not reached; join them in any way. So we have a permutation `g_s` of `Z` with `g_s(x,i) = (f_s x, i)` for all but at most `M d + |X|` points.

**Who is fooled.** Let `(x,i)` be a point such that `x` is fooled up to radius `r` in the machine, and such that for each word `u` of fewer than `r` letters and each letter `s` the point `g_u(x,i)` is not an exception for `s`. Then `g_u(x,i) = (f_u x, i)` for all words of at most `r` letters, by induction. So `(x,i)` is fooled up to radius `r` in `Z`. At most `M(1-p)` points lie over states that are not fooled. For each pair `(u,s)` at most `M d + |X|` points fail, since `g_u` is a permutation, and there are `K_r` pairs. So the share of points in `Z` that are not fooled up to radius `r` is at most

    ( M (1-p) + K_r (M d + |X|) ) / (M - |X|).

For `M -> infinity` this tends to `1 - p + K_r d`. So `a(r) >= p - K_r d`, and this is the inequality of part 2.

**The last sentence.** If `G` is sofic, permutations with the uniform law give `F = 0`. Now let `F(G,mu) = 0` and fix `r`. For each `n >= r` there are machines of level `n` with `E` as small as we like, so with `p >= 1 - 1/n` and `d` as small as we like. So `a(r) >= 1 - 1/n` for all `n >= r`, and `a(r) = 1`. So `G` is sofic. (For then there are, for each `r`, permutations `g_s` of a finite set such that all but a small share of the points is fooled up to radius `r`. In the limit the map `[u] -> g_u` is a one-to-one homomorphism from `G` into a metric ultraproduct of finite symmetric groups.) QED

**About a(r).** On the page `finite-worlds-fool-nearly-all-or-exponentially-few` steps backwards are allowed too; call the share there `a'(r)`. So `a'(r) <= a(r)`. In the other direction, each `[s]^(-1)` is a product of letters, `[s]^(-1) = [w_s]`. Let `L >= 1` be the largest length of the words `w_s`. *Then `a((L+1) r) <= a'(r)`.* For let `x` be fooled up to radius `(L+1) r` by words in the letters, in a set with permutations `g_s`. Replace the steps backwards of a walk of at most `r` steps from `x` one after the other. If the walk has come to `y = g_u x` and the next step is `g_s^(-1)`, then `[u w_s s] = [u]` and the word `u w_s s` has at most `L(r-1) + L + 1 <= (L+1) r` letters. So `g_s g_(w_s) y = y`, that is, `g_s^(-1) y = g_(w_s) y`. So the walk is the walk of a word of at most `L r` letters that stands for the same element of `G`. So two such walks end at the same place exactly if their elements agree. Hence `a` and `a'` are 1 for all `r` for the same groups, and if `a'(r) -> 0`, then `a(r) -> 0`. QED
