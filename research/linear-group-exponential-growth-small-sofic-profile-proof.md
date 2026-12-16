---
rg: 2
id: linear-group-exponential-growth-small-sofic-profile-proof
kind: route
title: Reduce modulo one prime of size n^2 and specialize t at every nonzero residue; each nontrivial short element is bad at few residues
target: linear-group-exponential-growth-small-sofic-profile
requires: []
---

`G` is `Z wr Z`: the elements `a^i b a^{-i} = (x ↦ x + t^i)`, `i ∈ Z`, generate the free abelian group of translations by `Z[t,t^{-1}]`, on which `a` acts by multiplication by `t`.

Every element of `G` is an affine map `x ↦ t^k x + P(t)` with `k ∈ Z` and `P ∈ Z[t,t^{-1}]`, and `k`, `P` are determined by the element. Left multiplication by `a^{±1}` changes `(k,P)` to `(k±1, t^{±1}P)`; right multiplication by `a^{±1}` changes it to `(k±1, P)`, and by `b^{±1}` to `(k, P ± t^k)`. Building an element of length at most `r` by right multiplications shows:

(∗) if `w ∈ B(r)`, then `|k| ≤ r`, all exponents in `P` lie in `[−r,r]`, and all coefficients of `P` have absolute value at most `r`.

## Item 1

For `e = (e_0,…,e_{m-1}) ∈ {0,1}^m` the element `b^{e_0}a b^{e_1}a⋯b^{e_{m-1}}a` has length at most `2m` and equals `x ↦ t^m x + Σ_i e_i t^i`. These `2^m` elements are different. Take `m = ⌊n/2⌋`.

## Item 2

Let `n ≥ 1`. By Bertrand's postulate for `N = 8n^2+1` there is a prime `p` with `8n^2+1 < p ≤ 16n^2+2`.

For `s ∈ F_p^×` there is a ring homomorphism `Z[t,t^{-1}] → F_p` with `t ↦ s`. Applied to the entries, it turns `w = (x ↦ t^k x + P(t))` into the affine permutation `w_s: x ↦ s^k x + P(s)` of `F_p`, and `w ↦ w_s` is a homomorphism. So `G` acts on `Ω = F_p^× × F_p` by `w·(s,x) = (s, w_s(x))`. Let `k_0 = |Ω| = p(p−1) ≤ (16n^2+2)^2` and let `π: G → Sym(Ω)` be this action.

Let `g ≠ h` in `B(n)` and `w = h^{-1}g`. Then `w ≠ 1` and `w ∈ B(2n)`, and `π(g)`, `π(h)` agree at a point exactly when `π(w)` fixes it. Write `w = (x ↦ t^k x + P(t))`. Call `s` *bad* if `w_s` is the identity.

- If `k ≠ 0`, a bad `s` satisfies `s^{|k|} = 1`, so there are at most `|k| ≤ 2n` bad `s`.
- If `k = 0`, then `P ≠ 0`. By (∗) its coefficients have absolute value at most `2n < p`, so `P` is nonzero modulo `p`. A bad `s` is a root in `F_p` of `t^{2n}P(t)`, which is a nonzero polynomial modulo `p` of degree at most `4n`. So there are at most `4n` bad `s`.

If `s` is not bad, `w_s` is an affine map different from the identity, so it fixes at most one point of `F_p`. Hence the fraction of points of `Ω` fixed by `π(w)` is at most

    4n/(p−1) + 1/p < 4n/(8n^2) + 1/(8n^2) = 1/(2n) + 1/(8n^2) < 1/n.

So `π(g)` and `π(h)` differ on more than `(1−1/n)k_0` points.

This is an approximation in the sense of Definition 2.1 of Arzhantseva and Cherix, with products exact and separation `> 1 − 1/n`. So `D^sof(n) ≤ (16n^2+2)^2` for all `n ≥ 1`.

## Item 3

By item 2, `π` is injective on `B(n)` for every `n ≥ 1`, and `π(G)` is a finite group. So every finite subset of `G` embeds into a finite group by the restriction of a homomorphism, and `G` is LEF. An injective map from `B(n)` to a finite group `Q` gives `|Q| ≥ |B(n)| ≥ 2^{⌊n/2⌋}` by item 1.

## The questions

An exponential function is not bounded by `n ↦ C(16(Cn)^2+2)^2` for any integer constant `C`. So `β ≼ D^sof` fails for `G`, and so does `L ≼ D^sof` for the LEF growth `L`, while `D^sof ≤ L` always holds (Bradford, Lemma 5.2). ∎

## Evidence

For `n = 1, 2, 3, 4` a computer went through all of `B(2n)` with the least prime above `8n^2` (this includes `8n^2+1 = 73` for `n = 3`). The largest agreement was 0.273, 0.135, 0.096 and 0.046. The proof does not use this.
