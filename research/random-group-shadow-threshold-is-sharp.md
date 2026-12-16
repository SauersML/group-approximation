---
rg: 2
id: random-group-shadow-threshold-is-sharp
kind: claim
title: "In Gromov's density model, for each odd length, having no nontrivial sofic quotient has a sharp threshold, and its limit points lie between 1/6 and 1/2"
distinct_from:
  near-critical-random-quotients-have-no-shadow: "that is about random quotients of a hyperbolic group that is not residually P; this is about random quotients of free groups, where the place of the threshold is unknown"
---

**Setting.** Fix `m >= 2`. Let `l` be odd and let `Q(l, K)` be the quotient of the free group `F_m` by `K` independent uniform cyclically reduced words of length `l`. Let `P` be a class of groups that contains the finite groups, for example the finite, the sofic, the hyperlinear or the MF groups. Let `p_l(K)` be the probability that every
homomorphism from `Q(l, K)` to a group in `P` is trivial.

**Theorem.**
1. *Sharpness.* `p_l(K)` does not decrease with `K`. Let `K_l` be the smallest `K` with `p_l(K) >= 1/2`. Then `p_l(tK_l) >= 1 - 2^-t` and `p_l(K) <= 1 - 2^(-1/t)` for `tK < K_l`, for every integer `t >= 1`. Put `d*(l) = log K_l / (l log(2m-1))`. So for every `ε > 0`, with probability tending to `1` as `l → ∞`, `Q(l, K)` has a nontrivial
   homomorphism to a group in `P` if `K <= (2m-1)^((d*(l) - ε) l)`, and none if `K >= (2m-1)^((d*(l) + ε) l)`.
2. *Bounds.* `1/6 <= liminf d*(l) <= limsup d*(l) <= 1/2`.

**Open.** The value of `d*(l)`, and whether it converges. If the limit is `1/2` for finite groups, then random groups at every density below `1/2` have nontrivial finite quotients. If it is smaller than `1/2` for hyperlinear groups, then there are hyperbolic groups that are not hyperlinear.

**Known part.** The sharpness is the argument of Bollobás and Thomason for monotone properties. The lower bound is the theorem of Ollivier and Wise on cubulation below density `1/6` (*Cubulating random groups at density less than 1/6*, Trans. AMS 363 (2011) 4701--4733, Theorem 10.4), together with Agol's theorem.
