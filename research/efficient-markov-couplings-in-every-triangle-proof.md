---
rg: 2
id: efficient-markov-couplings-in-every-triangle-proof
kind: route
title: "Let the two points move independently until they are in order, then keep the order by a rule that depends on the pair alone"
target: efficient-markov-couplings-in-every-triangle
requires: [efficient-couplings-in-every-triangle-from-all-points]
---

**Theorem.** Let `D` be a triangle and `m` the smallest positive eigenvalue of `-Δ/2` on `D` with Neumann boundary conditions. There are a constant `C` and a co-adapted coupling `(X, Y)` of reflected Brownian motions in `D`, given for all starting pairs, such that `(X, Y)` is a time-homogeneous strong Markov process and `P(τ > t) ≤ C exp(-mt)` for all `t ≥ 0` and all starting pairs. Here `τ` is the first time with `X = Y`.

**Idea.** There is a closed set `K` of ordered pairs in which one can stay until the meeting. Outside `K` and its mirror image `K'` (the two points exchanged) let the points move independently. The region outside falls into two parts that are exchanged when the points are exchanged. This alone forces independent motions to leave it faster than `exp(-mt)` (Section 2; the argument is Shmalo's, for another order). Inside `K` a selection makes the coupling a Markov process without spoiling the rate (Sections 3 and 4).

## 1. What is used from the earlier proof

[P] is `efficient-couplings-in-every-triangle-proof`, with its notation: `γ` at `R` is a largest angle; `N`, `P` are the other corners; for `x ≠ y`, `ζ_c` has the sign of `|x-c| - |y-c|`, so `ζ_c < 0` means that `c` is closer to `x`. Section 1 of [P] defines the closed set `K`, which contains the diagonal. `F` is the foot of the altitude from `P`. Let `w = (x,y)`, `K' = {(x,y) : (y,x) ∈ K}` and `U = (D × D) \ (K ∪ K')`.

- **(0)** `ζ_N, ζ_P, ζ_R` are not all `≤ 0` and not all `≥ 0`.
- **(P1)** On `K`, `ζ_P ≤ 0 ≤ ζ_N`. Every pair with `ζ_P ≤ 0 ≤ ζ_N` and `ζ_R = 0` is in `K`. (For `γ < 90°` this is the set `K_R`.)
- **(P2)** From every pair in `K` there is a co-adapted coupling, called *the old coupling*, that stays in `K`; the points stay together after `τ`; and `P(τ > t) ≤ C exp(-mt)` with one constant for all starts in `K` and all modes that are possible there (Sections 3, 4 and 7 of [P]; Section 7 states it for starts, and its proof gives it for all modes, because the supremum in Section 6 is over all modes and (3) does not look at the mode).
- **(P3)** For every co-adapted coupling that stays in `K`, and every `s > 0`, `P(|X_t - Y_t| ≥ s) ≤ C(s) exp(-mt)`. This is (3) in Section 5 of [P]; its proof uses only that the pair stays in `K`.
- **(P4)** For every `e > 0`, the probability that the old coupling has not met by time `e` tends to `0`, uniformly, when the start is in `K` and `|x-y| → 0`. Section 6 of [P] says this for `e = 1`; the proof is the same with `e/2` in place of `1/2`.

*`K ∩ K'` is the diagonal:* for `x ≠ y` in both, `ζ_P = ζ_N = 0` by (P1), and whatever the sign of `ζ_R` is, this contradicts (0).

## 2. Independent motions come into order faster than exp(-mt)

**Lemma 1.** Let `X`, `Y` be independent reflected Brownian motions and `T` the first time with `(X,Y) ∈ K ∪ K'`. There are `m' > m` and `C` with `P(T > t) ≤ C exp(-m't)` for all starting pairs and all `t ≥ 0`.

*Proof.* **`U` has two parts.** If `U` is empty, there is nothing to prove. Let `x ≠ y` and `|x-R| = |y-R|`, so `ζ_R = 0`. By (0), one of `ζ_N`, `ζ_P` is `> 0` and the other `< 0`. So by (P1) the pair is in `K` or in `K'`. Hence `U` is the disjoint union of `A = {(x,y) ∈ U : |x-R| > |y-R|}` and `A' = {(x,y) ∈ U : |x-R| < |y-R|}`. Both are open in `D × D`, and exchanging the points exchanges them. A path that starts in `A` cannot come into `A'` without passing `K ∪ K'`. So for a start in `A`, `T` is the first exit time from `A`.

**The rate is at least `m`.** Let `m'` be the infimum of the Rayleigh quotients `½∫|∇g|² / ∫g²` over the functions `g ≠ 0` in `H¹(D × D)` that vanish quasi-everywhere outside `A`. This is the bottom of the spectrum for the pair killed when it leaves `A`: vanishing quasi-everywhere outside `A` is the standard description of the form of the killed process. It is attained, because `H¹(D × D)` embeds compactly in `L²`. For such `g` let `g̃(x,y) = g(x,y) - g(y,x)`. The two terms live on the disjoint sets `A` and `A'`. So `g̃` has mean `0`, and the same Rayleigh quotient as `g`. The smallest positive Neumann eigenvalue of `-Δ/2` on `D × D` is `m`. So `m' ≥ m`.

**The rate is larger than `m`.** Suppose `m' = m`, and let `g` be a minimizer. Then `g̃` is a minimizer among all functions with mean `0`, so it is an eigenfunction for `m` on `D × D`. The eigenvalues there are the sums of two eigenvalues of `D`, so `g̃(x,y) = a(x) + b(y)` with eigenfunctions `a`, `b` for `m` (or `0`). It is analytic in the interior and vanishes on `K`. But `K` has inner points. For `γ < 90°` take `x` near `F` and `y` near `N`: then `ζ_F < 0`, `ζ_P < 0 < ζ_N`, since `|PF| < |PN|`, and such pairs are in the part `K₁` of `K`. For `γ ≥ 90°` take `x` near `P` and `y` near `N`: then `ζ_P < 0 < ζ_N`. So `g̃ = 0` and `g = 0`, a contradiction.

**Uniformly in the start.** Let `Q_t` be the semigroup of the pair killed when it leaves `A`. In `L²` its norm is at most `exp(-m't)`. Its kernel at time `1` is at most the kernel of two independent reflected Brownian motions, which is bounded. So for `t ≥ 1`, `P(T > t) = Q_1(Q_{t-1}1)(w) ≤ C ‖Q_{t-1}1‖₂ ≤ C' exp(-m't)`. For `A'` exchange the points. ∎

## 3. Selecting a Markov process

Let `P_t` be the semigroup of reflected Brownian motion in `D`. Let `C(w)` be the set of the laws of continuous paths in `D × D` with start `w` such that for all continuous `f` and all `s, t ≥ 0`

`E[f(X_{t+s}) | F_t] = P_s f(X_t)` and `E[f(Y_{t+s}) | F_t] = P_s f(Y_t)`,

where `F_t` is generated by both paths up to time `t`. These are the laws of co-adapted couplings. The set `{(w,Q) : Q ∈ C(w)}` is compact: the laws of `X` and of `Y` are given and depend continuously on the start, so the laws are tight, and the two identities pass to weak limits because `P_s f` is continuous. Moreover:

- **(C1)** if `S` is a finite stopping time, the law of the path after `S` given `F_S` is almost surely in `C(X_S, Y_S)`;
- **(C2)** if `Q ∈ C(w)` and `R_v ∈ C(v)` depends measurably on `v`, then following `Q` up to `S`, and then `R_v` with `v = (X_S, Y_S)`, gives a law in `C(w)`.

Stopping times may belong to `F_t` or to `F_{t+}`: as `P_s f` and the paths are continuous, the two identities hold for `F_{t+}` as well, and at stopping times in place of `t`. This gives (C1), with countably many `f`, `s` and `t`. For (C2) split into the cases `S ≤ t`, `t < S ≤ t+s` and `S > t+s`.

Let `J(w) ⊂ C(w)`, `w ∈ K`, be nonempty compact sets of laws under which the pair stays in `K`. Call the family *good* if `{w : J(w) ∩ G ≠ ∅}` is a Borel set for every closed set `G` of laws, and (C1), (C2) hold with `J` in place of `C`. A *cost* is `Φ(Q) = E ∫₀^∞ exp(at) k(X_t, Y_t) dt`, where either `a` is real and `k ≥ 0` is bounded and lower semicontinuous, or `a < 0` and `k` is continuous.

**Lemma 2.** *If `J` is good and `v(w) = min_{J(w)} Φ` is finite for all `w`, then `J₁(w) = {Q ∈ J(w) : Φ(Q) = v(w)}` is good.*

*Proof.* `Φ` is lower semicontinuous in `Q`, so `J₁(w)` is nonempty and compact. For closed `G` and real `b` the set `{w : min_{J(w) ∩ G} Φ ≤ b} = {w : J(w) ∩ G ∩ {Φ ≤ b} ≠ ∅}` is Borel. So `v` and `v_G(w) = min_{J(w) ∩ G} Φ` (`∞` if the set is empty) are Borel functions, and `J₁(w) ∩ G ≠ ∅` exactly if `v_G(w) = v(w)`. Let `S` be a finite stopping time and `Q_S` the conditional law after `S`. Then `Φ(Q) = E[∫₀^S exp(at) k dt + exp(aS) Φ(Q_S)]`. If `Φ(Q_S) > v(X_S, Y_S)` with positive probability, replace `Q_S` by a measurable choice from `J₁(X_S, Y_S)` (it exists by the selection theorem of Kuratowski and Ryll-Nardzewski): by (C2) for `J` this is allowed, and it lowers the finite number `Φ(Q)`, a contradiction. This is (C1) for `J₁`. The same formula gives (C2). ∎

**Lemma 3.** *If `J` is good, there is a measurable choice `Q_w ∈ J(w)` that is a strong Markov family.*

*Proof.* Apply Lemma 2 one after the other to the costs with `a = -i`, `k = k_j`, where `i = 1, 2, …` and the `k_j` are dense in the continuous functions. The intersection `J*(w)` of the decreasing compact sets is good. Two laws in `J*(w)` have the same `E ∫ exp(-it) k_j(X_t, Y_t) dt` for all `i, j`, so the same law of `(X_t, Y_t)` for every `t`. By (C1) at fixed times they have the same finite-dimensional laws. So `J*(w)` has one element `Q_w`, and (C1) says that the family is strong Markov. ∎

This is Krylov's method of Markov selection.

## 4. A Markov coupling in K with the exact rate

**Lemma 4.** *There is a strong Markov family `Q_w ∈ C(w)`, `w ∈ K`, under which the pair stays in `K`, the points stay together after `τ`, and `P(τ > t) ≤ C exp(-mt)`.*

*Proof.* Let `J(w)` be the set of all laws in `C(w)` under which the pair stays in `K`. As `K` is closed, `J(w)` is compact and the family has a closed graph. It is not empty by (P2): in the old coupling each point is Markov for the filtration of the driving noise, hence for the smaller one of the pair. It is good. Fix `0 < l < m`. First apply Lemma 2 with the cost `Φ(Q) = E ∫₀^∞ exp(lt) 1{X_t ≠ Y_t} dt`; the indicator of `x ≠ y` is lower semicontinuous. By (P2), `v` is bounded. Then apply Lemma 3. This gives `Q_w` with `Φ(Q_w) = v(w)`.

On the diagonal `v = 0`, so the points stay together after `τ`. By (P2) and (P4), for every `e > 0` the old coupling from a pair in `K` with `|x-y| → 0` has the cost at most `∫₀^e exp(lt) dt + o(1)`. (After time `e` use the bound in (P2). It holds with one constant from every pair in `K` and every mode that is possible there, and the probability of not having met by time `e` tends to `0`.) So `v(w) → 0` uniformly as `|x-y| → 0`. Under `Q_w`, `P(τ > 1) ≤ v(w)`, since the points are different during the whole time `[0,1]` if `τ > 1`. So there is `ρ > 0` with `P(τ > 1) ≤ exp(-m)/2` for all starts in `K` with `|x-y| ≤ ρ`.

For a fixed start let `a_t = P(τ > t)`. By the Markov property and (P3), `a_{t+1} ≤ P(|X_t - Y_t| ≥ ρ) + ½ exp(-m) a_t ≤ C(ρ) exp(-mt) + ½ exp(-m) a_t`. So `b_t = exp(mt) a_t` satisfies `b_{t+1} ≤ C' + ½ b_t`, and `b_t ≤ exp(m)` for `t ≤ 1`. So `b` is bounded by a constant that does not depend on the start. ∎

If `γ ≥ 90°`, no selection is needed: the old coupling in `K` is the mirror coupling, which is a strong Markov process by itself.

## 5. Proof of the theorem

Let the points move independently until the time `T` of Lemma 1. From then on use `Q_w` if the pair is in `K`, and `Q_w` with the points exchanged if it is in `K'`. On the diagonal, the only common part, the points stay together in both cases. What happens next depends only on the present pair. After `T` the pair stays in `K` for ever, or in `K'` for ever. For a stopping time `S`, on `{S < T}` the pair goes on with independent motions, and `T` is the first time after `S` in `K ∪ K'`; on `{S ≥ T}` the rule is read off from the present pair. So `(X, Y)` is a time-homogeneous strong Markov process. By (C2) it is a co-adapted coupling. By Lemmas 1 and 4

`P(τ > t) ≤ P(T > t) + E[C exp(-m(t-T)); T ≤ t] ≤ C exp(-m't) + C exp(-mt) E[exp(mT)]`,

and `E[exp(mT)]` is bounded for all starting pairs, because `m' > m`. ∎

**Remark.** With the old coupling in place of Lemma 4, Sections 2 and 5 give a second proof of the exact rate from all starting pairs, without the third point of [P].

**Sources.** The swap argument in Section 2 is Lemma "exit" in Section 2 of Y. Shmalo, *Efficient Markovian couplings of reflected Brownian motion in right and isosceles triangles* (8 December 2026, https://doi.org/10.5281/zenodo.24958425); there it gives `m' ≥ m` for a coordinatewise order in triangles with an angle of at least 90 degrees. For the selection: N. V. Krylov (1973); D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Chapter 12. These two are quoted from memory, and Section 3 does not depend on them.
