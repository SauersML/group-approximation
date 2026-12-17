---
rg: 2
id: a-fast-phase-without-rivals-forgets-every-start-proof
kind: route
title: "In a cheap period before a rare word, couple the state with mu in stages on shorter and shorter scales; where this fails, there is a rival"
target: a-fast-phase-without-rivals-forgets-every-start
requires:
  - a-fast-decoupled-state-on-a-line-is-alone
---

Notation as in the claim. `𝒜` is the alphabet, `D( . | . )` relative entropy, "free motion" the automaton without any conditioning. "`x` seen from `y`" is the state `x` shifted so that `y` becomes the origin.

**`mu` is extremal.** Let `mu = a mu_1 + (1-a) mu_2` with stationary `mu_1, mu_2` and `0 < a < 1`. Then `mu_1` has a density of at most `1/a` with respect to `mu`. So `|mu_1(A) - mu(A)|` is at most `1/a` times the `mu`-mean of `|P_t(x,A) - mu(A)|`, for every `t` and every local event `A`. By (Fb) this tends to 0. []

## Step 0: conditioning on a word

Fix `d > 0`. Let `S = floor(dn/(2r))`, let `A` be a word on an interval `I` of length `n`, and let `N_t` be the set of places at distance at most `r(S-t)` from `I`. So `|N_t| <= (1+d)n`. Let `X_t` be the letters on `N_t` at time `t`. Let `Q` be the law of the process on `0, ..., S` given `A` at time `S`, in one of two cases:

- *Case 1:* the process starts from a state `eta`. The entropy of `Q` with respect to free motion is `log(1/P_S(eta,A))`.
- *Case 2:* the process is stationary with law `mu`. The entropy is `log(1/mu(A))`.

Both are at most `nq`. By the chain rule the entropy is the sum of the costs `R_t`, the mean under `Q` of `D( Q(X_{t+1} | X_0, ..., X_t) | free law given X_t )`, and in case 2 of the cost of the first state. For fixed `T*` and `n` large, `[0,S]` contains at least `dn/(4rT*)` disjoint periods of `T*` steps. So for any share `s < 1`, at least the share `s` of these periods has a total cost of at most `c* = 4rqT*/(d(1-s))`. This does not depend on `n`. Call these periods cheap.

The *mean local law* of a process at time `t` is the mean of the laws of the state seen from `y`, over all `y` in `N_t`; the mean local law in a period is the mean of these over the times of the period. (Local functions whose window sticks out of `N_t` for some `y` are left out for these `y`; this changes means by `O(1/n)`.) `nu^X_t` and `nu^U_t` are the mean local laws of processes `X` and `U`.

## Step 1: typical states forget on short blocks

Let `kappa = g/(2(log|𝒜| + b))` and `h_T = floor(kappa T)`. Let `phi_T(x)` be the total variation distance between `P_T(x, .)` and `mu` on `[0,h_T)`. This depends on finitely many letters of `x`. For a word `v` on this block let `B = {x : P_T(x,v) > mu(v)}`. The `mu`-mean of `|P_T(x,v) - mu(v)|` is twice `mu(B and v at time T) - mu(B)mu(v)`, so by (Fb) it is at most `2C(h_T+2rT)^C exp(b h_T) exp(-gT)`. We add up over the `|𝒜|^{h_T}` words and use `|𝒜|^{h_T} exp(b h_T) <= exp(gT/2)`. So `mu(phi_T) <= tau_T` with `tau_T -> 0`.

Next to a block of length `h_T` we shall need corridors of total length `2rT`. So one round of coupling covers a share of about `kappa/(kappa+2r)` of the places. Let `kappa'` be half of this number; it is a lower bound for the share for all large `T`. The coupling is repeated on shorter and shorter scales.

## Step 2: coupling in stages

Fix `m` and times `T_1 > T_2 > ... > T_m` with `T_{j+1} <= e T_j`, `e` small. Let `s_0 = t_0`, `s_j = s_{j-1} + T_j` and `t' = s_m`, with `[t_0, t'+1]` inside one cheap period. Let `X` have the law `Q`. Let `U` start at time `t_0`, independent of `X`, with some law.

Before stage `j` there is a set of disjoint *good* intervals on which `X` and `U` agree at time `s_{j-1}`. Before stage 1 there is none. In stage `j` we choose *pieces*:

- each good interval, shortened by `rT_j` at both ends;
- in each gap between good intervals (and at the ends of `N`), blocks of length `h_{T_j}` with corridors of `rT_j` on both sides, all inside the gap, placed periodically with period `ℓ_j = h_{T_j} + 2rT_j` and a random offset that is uniform in one period and independent of everything else.

In free motion from given states at time `s_{j-1}` the letters on different pieces at time `s_j` are independent, since they depend on disjoint sets of places. On a shortened good interval the free laws from `X` and from `U` are equal. On a block they differ from each other by at most `phi_{T_j}(X seen from the block) + phi_{T_j}(U seen from the block)`, states at time `s_{j-1}`.

Now choose the pieces one after another. Given everything before, a piece of `X` gets its law under `Q`, given the past of `X` and the earlier pieces of `X`; a piece of `U` gets its free law; and the two are coupled as well as possible. Then fill in the rest of `X` up to time `s_j` with `Q`, given the past of `X` and its pieces, and the rest of `U` with free motion, given its state at time `s_{j-1}` and its pieces, independently of each other. So `X` keeps the law `Q`, its future does not depend on `U` given its own past, and `U` is a free run. A piece on which the two agree is good after stage `j`. All other places are not good.

**How many places are not good at the end?**

- *Cost of the conditioning.* For the piece number `i` of stage `j` let `a_{ij}` be the mean of the relative entropy of its law under `Q` with respect to its free law. By data processing and the chain rule the sum of all `a_{ij}` is at most `c*`. By Pinsker's inequality the piece fails for this reason with probability at most `(a_{ij}/2)^{1/2}`. There are `O(n)` pieces. No piece is ever longer than `h_{T_1}`, since good intervals never merge. So by Cauchy-Schwarz these failures contribute on average `O(n^{1/2})` places, with a constant that depends on `T*` and the `T_j`.
- *States that are not typical.* Given `X` and `U` at time `s_{j-1}`, each place is the left end of a block with probability at most `1/ℓ_j`. So failures of blocks because of the terms `phi` contribute on average at most `|N| ( nu^X_{s_{j-1}}(phi_{T_j}) + nu^U_{s_{j-1}}(phi_{T_j}) ) + O(1)` places.
- *Corridors and ends.* In a gap of length `k` the blocks cover all but `(1-kappa')k + 2ℓ_j` places. For small `e` every good interval before stage `j` has length at least `h_{T_{j-1}}/2`, since it was a block of some earlier stage and has lost at most `2r(T_i + T_{i+1} + ...)` for later stages `i` only. So for `j >= 2` there are `O(|N|/T_{j-1})` gaps and good intervals. Shortening and ends of gaps cost `O(T_j)` places each, together `O(e|N|)`.

Let `Delta` be the set of places of `N_{t'}` where `X` and `U` differ at time `t'`. Then

(1) `mean of |Delta| <= |N| [ (1-kappa')^m + O(me) + sum_j ( nu^X_{s_{j-1}}(phi_{T_j}) + nu^U_{s_{j-1}}(phi_{T_j}) ) ] + O(n^{1/2})`,

with `|N| = (1+d)n`. The constant in `O(me)` depends only on the automaton, `C`, `b` and `g`.

## Step 3: splice

Let `t_1 = t'+1`, and let `P'` be free motion with the law of `U`.

*Case 1, and `U` starts with the law `mu`.* Then `U` has the law `mu` at time `t'`. Take one free step from `U`; the result has the law `mu` on `N_{t_1}`. Given its past, `X_{t_1}` is independent of `U`. By data processing and convexity,

`D( Q(X_{t_1}) | mu on N_{t_1} ) <= R_{t'} + (2r+1) q · mean of |Delta|`,

since a letter whose parents agree has the same free law from `X` and from `U`, and for each other letter the quotient of the two probabilities is at most `1/p`. Now compare `(X_{t_1}, ..., X_S)` under `Q` with the stationary process. The relative entropy is at most this bound plus the sum of the `R_t` with `t >= t_1`. It is at least `log(1/mu(A))`, since `A` is certain under `Q`. So

(2) `log(1/mu(A)) <= log(1/P_S(eta,A)) + c* + (2r+1) q · mean of |Delta|`.

*Case 2, and `U` starts with the law `P_{t_0}(eta, .)`.* Then `U` has the law `P_{t'}(eta, .)` at time `t'`, and in the same way

(3) `log(1/P_S(eta,A)) <= log(1/mu(A)) + c* + (2r+1) q · mean of |Delta|`.

## Step 4: mean local laws are nearly stationary

Let `f` be a function of the letters in a window `W`, with `|f| <= 1`, and let `Pf` be its mean after one free step. By Pinsker's inequality, the difference of the means of `f` at time `t+1` and of `Pf` at time `t`, both seen from `y`, is at most `(2D_y)^{1/2}`, where `D_y` is the mean relative entropy of the letters in `y+W` at time `t+1`, given the past, with respect to free motion. Split the places `y` into `|W|` classes, so that the windows of one class are disjoint. Free letters are independent, so in each class the `D_y` add up to at most `R_t`. Hence, averaged over `y` in `N_t`, the difference is at most `(2|W|R_t/|N_t|)^{1/2} + O(1/n)`. In a cheap period `R_t <= c*`, so this tends to 0 as `n -> infinity`. For the mean over the period, a step in time makes a difference of at most `O(1/T*)`, and a step in place `O(1/n)`. For a free process the first error is absent.

So by compactness: the mean local laws in cheap periods of `X`, and in all periods of a free process, come arbitrarily close to the set of translation invariant stationary measures if first `n` and then `T*` is large, uniformly in `eta` and `A`.

## Proof of part 2

Case 1, with `U` starting from `mu`. Then `nu^U_t = mu`. Put `c_1 = c/(8(2r+1)q(1+d))`. Choose first `m`, then `e`, then `T_m, ..., T_1` so that `(1-kappa')^m`, the term `O(me)` and `sum_j tau_{T_j}` are each at most `c_1`. These choices depend on `c`, `d` and the automaton with `mu`, `C`, `b`, `g` only. Let `log(1/mu(A)) >= log(1/P_S(eta,A)) + cn`. By (2) and (1), for `n` large,

`sum_j nu^X_{s_{j-1}}(phi_{T_j}) >= 4c_1`

for every `t_0` for which `[t_0, t'+1]` lies in the cheap period. Take the mean over these `t_0`. For `T*` large compared with `T_1` the mean local law `nu^X` of the period satisfies `sum_j nu^X(phi_{T_j}) >= 3c_1`. By Step 4 there is a translation invariant stationary measure `rho` close to `nu^X`, with `sum_j rho(phi_{T_j}) >= 2c_1` and `sum_j mu(phi_{T_j}) <= c_1`. Write `rho = (1-w) mu + w nu` with `w` the share of rivals. As `0 <= phi <= 1`, we get `c_1 <= w sum_j ( nu(phi_{T_j}) - mu(phi_{T_j}) ) <= wm`. So `w >= delta = c_1/m`. []

## Proof of part 1

**(i) implies (ii).** Let `mu` have no rival. Fix `d`. We show that `|log P_S(eta,A) - log mu(A)| <= o(n)`, uniformly in `eta` and `A`.

- If `log(1/mu(A)) >= log(1/P_S(eta,A)) + cn` for some fixed `c > 0` and arbitrarily large `n`, then by part 2 there would be a stationary measure with a positive share of rivals. So `log(1/mu(A)) <= log(1/P_S(eta,A)) + o(n)`.
- For the other direction take case 2 with `U` from `P_{t_0}(eta, .)`. In a cheap period the mean local laws of `X` and of the free process from `eta` are both close to `mu`, by Step 4 and (i). So for given `T_1, ..., T_m` the mean over `t_0` of `sum_j ( nu^X_{s_{j-1}}(phi_{T_j}) + nu^U_{s_{j-1}}(phi_{T_j}) )` is at most `2 sum_j tau_{T_j}` plus an arbitrarily small error. Hence some `t_0` has at most this value, and (1) and (3) give `log(1/P_S(eta,A)) <= log(1/mu(A)) + o(n)`, if first `m`, then `e`, then the `T_j`, then `T*`, then `n` are chosen.

Now let `A` be a word on an interval of length `n` and `B` an event on finitely many places at distance `> dn` from it, both at time `S`. Given the state `eta` at time 0 they are independent, since they depend on disjoint sets of places. So `mu(A and B)` is the mean of `P_S(eta,A) P_S(eta,B)`, and this is `exp(o(n)) mu(A) mu(B)`, uniformly in `A` and `B`. Adding up over words gives the same for events `A`. This holds for every `d > 0`; letting `d` go to 0 slowly gives (D+) and (D-).

**(ii) implies (iii).** This is part 3 of `a-fast-decoupled-state-on-a-line-is-alone`.

**(iii) implies (i).** Integrate over a start with the law of a stationary measure. []

## Proof of part 3

The assumption implies (Fb), since `|mu(B and A_t) - mu(B)mu(A_t)|` is at most the `mu`-mean of `|P_t(x,A) - mu(A)|`. And (iv) implies (iii). So it remains to show that (ii) implies (iv).

Follow the proof of part 3 of `a-fast-decoupled-state-on-a-line-is-alone`, for an interval `J` of length `Mt` in place of a fixed one, so with `j = Mt/2` and `S = floor(t/2)`; the condition `S >= 2j` is not needed. The costs of the `S` steps there add up to at most `2(j+3rS)q`. So there is a time `s` with `S < t-s <= 2S` at which the cost is at most `(2M+7r)q`, if `t` is large. This is still a constant. As there, the relative entropy of the law `lambda_s` at time `s` with respect to `mu`, on the interval `N` of half-width `j + r(t-s)`, is at most `|N| K(l) + C(l,M)`, for every `l`, with `K(l) -> 0` by (ii); and `|N| <= (M+2r)t`.

Let `F(x)` be the total variation distance between `P_{t-s}(x, .)` and `mu` on `J`; it depends on `x` on `N` only. Let `h > 0` and `H = {F > h}`. By assumption `mu(H) <= (C/h)(Mt)^C exp(-gt/2)`. Always `lambda_s(H) log(1/mu(H)) <= D(lambda_s | mu on N) + log 2`. So

`lambda_s(H) <= ( (M+2r)t K(l) + C(l,M) + log 2 ) / ( gt/2 - O(log t) )`.

For `t -> infinity` the upper limit is at most `2(M+2r)K(l)/g`, for every `l`, so it is 0. The total variation distance between `lambda_t` and `mu` on `J` is at most `h + lambda_s(H)`, and `h` was arbitrary. All bounds are uniform in the start and in the place of `J`. For shorter intervals the distance is not larger. ∎
