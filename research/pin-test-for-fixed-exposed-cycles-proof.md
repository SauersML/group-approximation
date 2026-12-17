---
rg: 2
id: pin-test-for-fixed-exposed-cycles-proof
kind: route
title: "Without loops a path is a walk with fresh coin tosses, and changing one crossing moves the smallest mean one way and all others the other way"
target: pin-test-for-fixed-exposed-cycles
requires: []
---

Notation as in the claim. Crossing `k` has in-ports `p_k, p'_k` and out-ports `q_k, q'_k`. In state 0 (straight) it joins `p_k` to `q_k` and `p'_k` to `q'_k`, in state 1 (crossed) `p_k` to `q'_k` and `p'_k` to `q_k`. The states `v_k` are independent with `P(v_k = 1) = u_k`. The wires are a bijection `w` from sources and out-ports to in-ports and sinks.

## Lemma 1 (fresh tosses)

Let `A` be the set of in-ports. For given states `v` let `V_v(x,y) = 1` if the crossing joins `x` to an out-port that is wired to `y` in `A`, and `R_v(x,j)` the same for a sink `j`. Let `S(i,y) = 1` and `S_0(i,j) = 1` if the source `i` is wired to `y` in `A`, or to `j`. All other entries are 0. Let `V` and `R` be the means of `V_v` and `R_v`. *Then `P(G) = det(I - V)`, `I - V` is invertible, `(I-V)^(-1) = Σ V^n ≥ 0`, and*

    P(σ(i) = j | G) = (S_0 + S (I-V)^(-1) R)(i,j).

*Proof.* `V_v` has entries 0 and 1, with at most one 1 in each row and column. So `det(I - V_v)` is 1 if there is no closed loop and 0 otherwise. Let `M_v` be `I - V_v` with the extra column `-R_v(·,j)` and the extra row `(S(i,·), S_0(i,j))`. On `G`,

    det M_v = det(I - V_v) · (S_0 + S (I - V_v)^(-1) R_v)(i,j) = 1{σ(i) = j}.

If there is a closed loop, the rows of `M_v` that belong to it add up to 0, so `det M_v = 0`. Hence `det M_v = 1_G 1{σ(i) = j}`.

Now take the mean over one crossing `k`, with `u = u_k`. Let `e, e'` be the unit row vectors of `p_k, p'_k`, and `r, r'` those of `w(q_k)` and `w(q'_k)`, in `A` or in the column `j`, and 0 if neither. The two rows of `k` are `e - r, e' - r'` in state 0 and `e - r', e' - r` in state 1. As a function of these two rows the determinant is bilinear and alternating. Write `[·,·]` for its value. The mean is

    [e,e'] - [e, (1-u) r' + u r] - [(1-u) r + u r', e'] + (1-2u) [r,r'].

The averaged rows give the same, because `[(1-u) r + u r', u r + (1-u) r'] = ((1-u)^2 - u^2) [r,r'] = (1-2u) [r,r']`. The crossings are independent and own different rows. So the mean of the determinant is the determinant of the mean, for `I - V_v` and for `M_v`. This gives `P(G) = det(I - V)` and the formula. Finally `V ≥ 0` has row sums at most 1. Its spectral radius is an eigenvalue, at most 1, and not 1, because `det(I - V) ≠ 0`. So the series converges. QED

## Lemma 2 (flows)

Let `φ_i(x) = (S (I-V)^(-1))(i,x) ≥ 0`. *Then `Σ_{i in I} φ_i(x) = 1` for every in-port `x`. If the source `i` is wired to `x`, then `φ_i(x) = 1` and `φ_l(x) = 0` for `l ≠ i`.*

*Proof.* Every in-port is fed by exactly one wire. If it comes from a source, the column `x` of `S` contains one 1 and the column `x` of `V` is 0. If it comes from an out-port of `k`, the column `x` of `S` is 0 and the column `x` of `V` has the entries `1 - u_k` and `u_k`. So `1^T S = 1^T (I - V)`, and `1^T S (I-V)^(-1) = 1^T`. If `i` is wired to `x`, then `φ_i(x) ≥ 1`, so equality holds and the others vanish. QED

## Lemma 3 (changing one crossing)

Fix `k` and suppose that `P(G | v_k = 0)` and `P(G | v_k = 1)` are positive. Let `y_i(v) = E[h(σ(i)) | G, v_k = v]`, and let `φ^0` be the flows of the network with `u_k` replaced by 0. *Then there is a real number `g`, the same for all `i`, with*

    y_i(1) - y_i(0) = (φ^0_i(p_k) - φ^0_i(p'_k)) g.

*Proof.* By Lemma 1, for `u_k = u` in `{0,1}` we have `y_i(u) = (S_0 h + S f_u)(i)`, where `f_u = V_u f_u + R_u h`. Changing `u_k` from 0 to 1 adds `(ε - ε')(r' - r)` to the matrix `(V, R)`, with the unit columns `ε, ε'` of `p_k, p'_k`. Let `F = f_1` on `A` and `F = h` on `J`, and `g = F(w(q'_k)) - F(w(q_k))`. Then `f_1 - f_0 = V_0 (f_1 - f_0) + (ε - ε') g`, so `f_1 - f_0 = (I - V_0)^(-1) (ε - ε') g`. Apply `S`. QED

## Proof of the theorem

Induction on the number of crossings, then on `|T|`. Without crossings, and for `|T| ≤ 1`, there is nothing to prove. Put `y_i = E[h(σ(i)) | G]`. Let `h ≥ 0`. If `y_i = 0` for some `i` in `T`, both sides are 0. So let all `y_i > 0`, and let `1` in `T` be a source with the smallest `y_i`, `i` in `T`.

If `1` is wired to a sink, `h(σ(1))` is constant. Take it out and use the induction for `T` without `1`.

Otherwise `1` is wired to an in-port of a crossing `k`. By renaming let it be `p_k`. Put `α_v = P(v_k = v | G)`. Given `v_k = v` and `G`, we have the law of the network in which `k` is replaced by two wires. If one of the `α_v` is 0, we are done by induction. Otherwise induction gives

    E[ ∏_{i in T} h(σ(i)) | G ]  ≤  Σ_v α_v ∏_{i in T} y_i(v).

By Lemmas 2 and 3, `y_1(1) - y_1(0) = c g` with `c = 1 - φ^0_1(p'_k) ≥ 0`. For `i ≠ 1`, `y_i(1) - y_i(0) = -c_i g` with `c_i = φ^0_i(p'_k) ≥ 0`, and the sum of the `c_i` over `i` in `T`, `i ≠ 1`, is at most `c`. **So the smallest mean moves one way, and all the others the other way, together by no more.**

Exchange the names of the two states if `g < 0`. Let `ξ` be `α_0` for `v = 1` and `-α_1` for `v = 0`. It has mean 0 under `α`, and

    y_1(v)/y_1 = 1 + a ξ,   y_i(v)/y_i = 1 - a_i ξ,   a = c g/y_1,   a_i = c_i g/y_i.

Since `y_1` is the smallest, `A := Σ a_i ≤ (Σ c_i) g/y_1 ≤ a`. All these factors are at least 0.

*Claim:* `(1 + aξ) ∏ (1 - a_i ξ) ≤ 1 + (a - A) ξ`. The left side is at most `(1 + aξ) e^(-Aξ)`. The number `1 + (a-A)ξ` is at least 0. This is clear for `ξ ≥ 0`, and for `ξ < 0` it equals `(1 + aξ) - Aξ`. Hence

    (1 + (a-A)ξ) e^(Aξ)  ≥  (1 + (a-A)ξ)(1 + Aξ)  =  1 + aξ + A(a-A) ξ^2  ≥  1 + aξ.

The mean of the claim over `α` says `Σ_v α_v ∏ y_i(v) ≤ ∏ y_i`. This proves the theorem for `h ≥ 0`.

For `|T| = 2` and real `h` use directly `Σ_v α_v y_1(v) y_2(v) = y_1 y_2 - α_0 α_1 c c_2 g^2`. Here it does not matter which of the two sources is called `1`. QED

## Proof of the corollary

Cut the lines at the points of `P`. The pieces that begin and end there run from sources to sinks, the possible swaps are the crossings, and the cycles without a point of `P` are the closed loops. Given `a`, every crossing that `a` touches is in a known state. The other crossings are independent, conditioned on making no further closed loop, and the weight `θ^(number of loops)` is constant. Remove `a` from the network and use the theorem with `h = 1_T`. The map `σ` is one to one, so `σ(T) = T` means that `σ(i)` is in `T` for all `i` in `T`. QED
