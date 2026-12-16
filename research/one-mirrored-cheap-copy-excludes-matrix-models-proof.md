---
rg: 2
id: one-mirrored-cheap-copy-excludes-matrix-models-proof
kind: route
title: "Iterate the copying map to make the cost negligible, smooth, and leave one room out"
target: one-mirrored-cheap-copy-excludes-matrix-models
requires: [leaving-one-room-out-forces-commuting, total-collapse-holds-for-every-matrix-ideal, cheap-symmetric-copies-kill-matrix-models, copying-prices-multiply]
---

Conventions on lists are those of `leaving-one-room-out-forces-commuting`. A list is *bounded* if `sum x_i* x_i <= 1` and `sum x_i x_i* <= 1`. Products and mixtures of bounded lists are bounded, bounded lists with the same index set form a convex set, and multiplying by a bounded list does not increase the norm.

## 1. One copying map gives all

Let a copying map as in (3) be given, with `N` copies and cost at most `c`. Since `A` is not abelian, `c >= 1`, so `N >= 2` (see `copying-prices-multiply`: a copying map of cost 0 exists only for abelian `A`). By part 3 of that claim and its proof, `D(D(a))` is again a product of `N^2` copies, for the elements `g_i g_j`, and a homomorphism `T'(a)`; the `N^2 + 1` subgroups commute; and the cost is at most `c^2`. For the reader's convenience:

    D(D(a)) = prod_{i,j} (g_i g_j) a (g_i g_j)^{-1} . T'(a),   T'(a) = prod_i g_i T(a) g_i^{-1} . T(D(a)).

*The form is preserved.* Since `A_i` and `w_i` are in `A`, `u^{-1} A u` is in `A`. More generally let two copying maps of the form (3) have zooms `u^a` and `u^b`, with places `(u^a w)^{-1}` and `(u^b w')^{-1}`. The product of these places is `(u^b w' u^a w)^{-1}`, and `u^b w' u^a w = u^{a+b} (u^{-a} w' u^a) w`, where `(u^{-a} w' u^a) w` is in `A`. And `m u^{a+b} m = u^{-(a+b)}`.

So the `l`-fold composition of `D` is a copying map of the form (3), with zoom `u^l`, `N^l` copies and cost at most `c^l = (c/sqrt(N))^l sqrt(N^l)`. Since `c < sqrt(N)`:

**(1.1)** *For every `e > 0` there is a copying map of the form (3) with some number `N` of copies and cost at most `e sqrt(N)`.*

## 2. Setup

Let `f` be a homomorphism from `G` to the unitary group of the ultraproduct of `M_{d_k}` along an ultrafilter that is not trivial on `[A,A]`. Then there are `h, b` in `S` with `f(h)f(b) != f(b)f(h)`. Lift every `f(g)` to unitaries. `o(1)` is a quantity that tends to 0 along the ultrafilter. Fix `e_0 > 0` such that for almost all `k` the lifts satisfy `|hb - bh| >= e_0` and `|h'b' - b'h'| >= e_0`, where `h' = mhm`, `b' = mbm`. Let `n` and `r` be the numbers of the lemma for `e_0`.

Words act on lists by conjugation with the product of the lifts. If two words are equal in `G`, their unitaries `x, y` satisfy `|x - y| = o(1)`, and `|xZx* - yZy*| <= 2|x - y|` for every bounded list `Z`, however long. So finitely many identities in the group ring of `G` hold on bounded lists up to `o(1)`, uniformly in the list. We use finitely many, all fixed before `k`.

Put `E(Z)^2 = sum_{s in S} |sZ - Z|^2`, and define `E'(Z)` with `mSm`. For a fixed element `a` of `A`, `|aZ - Z| <= c_a E(Z) + o(1)` on bounded lists. Every statement has a mirror image, in which `A, A'`, and `u, u^{-1}`, and `w_i, m w_i m`, and `T(a), m T(mam) m` are exchanged. The hypotheses are symmetric.

## 3. Smoothing

**Lemma.** For every `q > 0` there are `u` in `G` with `u^{-1}Au` in `A` and `mum = u^{-1}`, a finite convex combination `L` of elements of `G`, and a constant `C`, such that on bounded lists

    E(LZ) <= q E(Z) + o(1),     |LZ - uZ| <= C E(Z) + o(1),

and the mirror image holds with the same `u`, for an operator `L'` with `u^{-1}` in place of `u`.

*Proof.* In this proof `k` is a common exponent of the elements of `S`; elsewhere it is the index of the models. Take a copying map from (1.1) for a small `e`. Write `s_i = g_i s g_i^{-1}`, `t_s = T(s)`, and `B_s = D(s)`, represented by its short word. The orders of `s_i` and `t_s` divide `k`. Fix a bounded list `Z`, let `E = E(Z)` and `z_{is} = s_i Z - Z`.

Let `P_{i,s}` be the product of the averages over the powers of the elements `s_j`, `j != i`, and of `t_s`, where the average for `y` is `(1/k)(1 + y + ... + y^{k-1})`. Let `Y_i` be the average for `s_i`. The average for `y` times `y` is itself. So in the group ring

    (3.1)   (1 - Y_i) P_{i,s} (B_s - 1) = P_{i,s} (1 - Y_i)(s_i - 1) = P_{i,s} (s_i - 1).

For a unitary operator `V` on a Hilbert space the `k` vectors `x_c = (1/k) sum_l exp(-2 pi i c l/k) V^l x` satisfy `sum_c |x_c|^2 = |x|^2` and `sum_c x_c = x`. Apply this successively with `V` the action of `s_1, ..., s_N, t_s` to `x = (B_s - 1)Z`. The squared norms of the results have sum `|x|^2`. The left side of (3.1), applied to `Z`, is up to `o(1)` the sum of the `k - 1` results with component 0 for all elements except `s_i` and a component different from 0 for `s_i`. For different `i` these are different results. So

    sum_{i,s} |P_{i,s} z_{is}|^2 <= (k-1) sum_s |(B_s - 1)Z|^2 + o(1) <= k |S| e^2 N E^2 + o(1).

*One average for all s.* Let `Q_i = |S|^{-1} sum_s P_{i,s}` and `V_i = p^{-1} sum_{l<p} Q_i^l`, contractions on lists. For a unit vector `y` and `w = V_i* y` we have `|(1 - Q_i*)w| <= 2/p`, so `|S|^{-1} sum_s |w - P_{i,s}* w|^2 <= 2 Re<w,(1 - Q_i*)w> <= 4/p`. So `V_i(1 - P_{i,s})` has norm at most `2 sqrt(|S|/p)`. Since `(sum |z_{is}|^2)^{1/2} <= C_1 E + o(1)` with `C_1` depending on the elements `s_i` only,

    ( sum_{i,s} |V_i z_{is}|^2 )^{1/2} <= ( sqrt(k|S|) e sqrt(N) + C_2/sqrt(p) ) E + o(1).

Put `L = N^{-1} sum_i u w_i V_i`. Since `V_i` involves only elements of `A_j`, `j != i`, and of `T(A)`, it commutes with `s_i` for every `s`. And `s u w_i = u w_i s_i`. So `(s - 1)LZ = N^{-1} sum_i u w_i V_i z_{is} + o(1)`, and by Cauchy-Schwarz

    E(LZ) <= N^{-1/2} ( sum_{i,s} |V_i z_{is}|^2 )^{1/2} + o(1) <= ( sqrt(k|S|) e + C_2/sqrt(Np) ) E + o(1).

Choose `e`, then the copying map, then `p`. For the second inequality, `u w_i V_i - u = u(w_i V_i - 1)`, and `w_i V_i` is a convex combination of fixed elements of `A`. The mirror image uses the elements `m s_i m`, `m t_s m`, `m w_i m`. QED

## 4. Rooms

From here the proof is that of Section 3 of the route of `cheap-symmetric-copies-kill-matrix-models`, with `A'` in place of `D`, `E'` in place of `E_D`, `L, L'` in place of `L_A, L_D`, and with hypothesis (2) in place of the paragraph "Many rooms". That section uses exactly the following facts.
- `g^{-1} A g` is in `A'` for `g = q_i^{-1} q_j`, `i != j`. This is (2). Consequently `g^{-1} A' g` is in `A` for `g = (q_i m)^{-1}(q_j m)`, by conjugation with `m`.
- `u^{-1} A u` is in `A`, and `u A' u^{-1}` is in `A'`. The second is the mirror image of the first.
- `A` and `A'` commute, so the list `(b', b'*)/sqrt 2` has energy `E = o(1)`.
- The two lemmas: `leaving-one-room-out-forces-commuting` and Section 3 above, for both orientations.
- The constant in `E'(gZ) <= C_n E(Z) + o(1)`, for `g = (q_i m)^{-1} q_j m`, depends on the chosen `q_j` only. It is fixed before `q` and `u`.

It shows that for one of the two sides `|h'b' - b'h'| < e_0` or `|hb - bh| < e_0` for almost all `k`, which contradicts the choice of `e_0`. This proves the first part of the theorem. The second part follows from `total-collapse-holds-for-every-matrix-ideal`: the kernel of every homomorphism to the unitary group of a tracial matrix ultraproduct contains the normal closure of `[A,A]`, so `G` has no nontrivial hyperlinear quotient.

**Rooms are automatic.** Under the assumptions of that paragraph let `n` be given. The iterated copying maps of Section 1 have more than `n` copies. The sets `g_i g_j R` are pairwise disjoint: `g_j R` is in `R`, so for different `i` they lie in different `g_i R`, and for the same `i` they are images of the disjoint sets `g_j R`. The same holds for longer products. Take `n + 1` of these elements as `q_0, ..., q_n`. For `g = q_i^{-1} q_j` the set `g^{-1}R = q_j^{-1} q_i R` is disjoint from `R`. So the elements of `g^{-1} A g` fix all points of `R`, and `A'` consists of all such elements.

## 5. Example: 2V

Section 5 of the route of `cheap-symmetric-copies-kill-matrix-models` gives (1) and (3), with `T = 1`, `N = 2^k` copies on disjoint bricks in `R`, and `c = O(k)`. Take `k` with `c^2 < 2^k`. Then (2) holds because rooms are automatic.

## 6. Example: shuffles

Let `W` be the set of sequences of numbers in `{0,1,2,...}` that are 0 from some point on. The set on which the group acts is `X = aW + dW`, two disjoint copies of `W`; its points are written `at` and `dt`. A *program* is a permutation `b` of `X` that fixes `dW` pointwise. For a set `P` of numbers let `b_P` be the program that sends `ait` to `ait'` if `i` is in `P` and `b(at) = at'`, and fixes `ait` for `i` not in `P`. Write `b_i` for `P = {i}` and `b_*` for the set of all numbers. Then `b -> b_P` is a homomorphism, and `b_P` commutes with `b'_Q` if `P` and `Q` are disjoint. Let `W_i` be the program that exchanges the first letters `0` and `i`.

*A finitely generated group of programs.* There is a finite set `S` of programs with `s^2 = 1` such that the group `A` generated by `S` contains `s_0` and `s_*` for all `s` in `S`, and all `W_i`. *Proof.* Let `i*j = 2^i(2j+1) - 1`, a bijection from pairs of numbers to numbers, and let `M` be the program `aijt -> a(i*j)t`. Then `(b_Q)_P = M^{-1} b_{P*Q} M` with `P*Q = {p*q}`. For `P` equal to `{0}` or the set of all numbers, and `Q` equal to `{0}`, the set `2N` of even numbers or the set of all numbers, `P*Q` is `{0}`, the set of all numbers, or an infinite set with infinite complement.
In the last case it is `f(2N)` for a permutation `f` of the numbers, and `b_{f(2N)} = f b_{2N} f^{-1}`, where `f` also denotes the program `ait -> af(i)t`. Consider the finite list: `M`, the finitely many `f` just used, the exchange of the first letters 0 and 1, and the program that moves the first letter one step along the line `..., 5, 3, 1, 0, 2, 4, ...`. The last two generate all exchanges of neighbours on this line, hence all `W_i`. Every permutation of a set is a product of two permutations with square 1.
So a finite set `S_0` of programs with square 1 generates a group that contains the list. Let `S = S_0` together with all `s_0, s_{2N}, s_*` for `s` in `S_0`. For `s` in `S_0` all three are in `A`. For `s = r_Q` with `r` in `S_0`, `s_0 = M^{-1} r_{{0}*Q} M` and `s_* = M^{-1} r_{*Q} M`, which are in `A` by the list. QED

It follows that `b_0`, `b_*` and `b_i = W_i b_0 W_i` are in `A` for every `b` in `A`.

*The group.* Let `m` exchange `at` and `dt`. Let `u` send `a0t -> at`, `dt -> d0t`, `akt -> dkt` for `k >= 1`. Let `p_j` send `dt -> djt`, `a0kt -> dkt` for `k != j`, `a0jt -> a0t`, and fix `akt` for `k >= 1`. Let `G` be the group generated by `S`, `m`, `u` and all `p_j`, `j >= 0`.

*(1).* `A` acts on `aW` only and `A' = mAm` on `dW` only. `W_1` and `W_2` do not commute.

*(2).* Let `i != j`. Then `p_j^{-1} p_i` sends `dt -> dit -> a0it`. So for `b` in `A`, `(p_i^{-1}p_j)^{-1} (mbm) (p_i^{-1}p_j) = (b_i)_0`, which is in `A`. Put `q_j = p_j m`. For `g = q_i^{-1} q_j = m p_i^{-1} p_j m` this gives `g^{-1} b g = m (b_i)_0 m`, which is in `A'`.

*(3).* `m u m` sends `d0t -> dt`, `at -> a0t`, `dkt -> akt`, so it is `u^{-1}`. The map `u^{-1}` sends `at` to `a0t`, so `u^{-1} b u = b_0` for programs `b`. Let `N >= 1` and `w_i = W_i` for `i = 0, ..., N-1` (with `W_0 = 1`). Then `g_i b g_i^{-1} = W_i b_0 W_i = b_i`. Let `P = {N, N+1, ...}` and `T(b) = b_P`. This is in `A`, because `b_P = b_* (b_0 ... b_{N-1})^{-1}`. The subgroups commute. And `D(s) = s_*`. Its length in `S` is bounded by a number `c` that does not depend on `N`. Choose `N > c^2`.

*`G` is finitely generated.* For `j >= 1`, `p_j = (m W_j m) p_0 (W_j)_0`: this sends `dt -> d0t -> djt`, `a0jt -> a00t -> a0t`, `a00t -> a0jt -> djt -> d0t`, and `a0kt -> dkt` for `k` different from `0` and `j`. Since `W_j` and `(W_j)_0` are in `A`, `G` is generated by `S`, `m`, `u` and `p_0`.

So `G` is a finitely generated group of permutations of a countable set that is not hyperlinear. (The formula for `p_j` is due to the referee.) QED
