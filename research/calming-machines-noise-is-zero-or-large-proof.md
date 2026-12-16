---
rg: 2
id: calming-machines-noise-is-zero-or-large-proof
kind: route
title: Run the machine again and again; the noise shrinks geometrically, and the total loss of length is at most half
target: calming-machines-noise-is-zero-or-large
requires:
  - calming-machines-reverse-in-finite-dimension
---

Only the definition is used from the required page: `|Λv - v| ≤ K E_S(v)` and `E_S(g^(-1)Λv) ≤ θ E_S(v)` for all vectors `v` in all unitary representations of `G`, with `0 ≤ θ < 1` and `K > 0`, as on the claim page.

**1.** Suppose that the first case fails: there is `v ≠ 0` with `E_S(v) ≤ α|v|`. Let `w_0 = v` and `w_(k+1) = g^(-1)Λw_k`. Then `E_S(w_k) ≤ θ^k E_S(v)`. As `g` is unitary,

    |w_(k+1)| = |Λw_k| ≥ |w_k| - K E_S(w_k) ≥ |w_k| - K θ^k E_S(v) .

So `|w_k| ≥ |v| - K E_S(v)/(1 - θ) ≥ |v| - Kα|v|/(1 - θ) = |v|/2` for all `k`. Hence `w_k ≠ 0` and `E_S(w_k)/|w_k| ≤ 2θ^k α`, which tends to `0`. This is the second case. The two cases exclude each other.

**2.** Let `G` act on `ℓ²(X)` by `(gv)(x) = v(g^(-1)x)`. Suppose that `φ(F) ≤ h` for some finite nonempty `F`, and let `v` be the function that is `1` on `F` and `0` elsewhere. As `|sF| = |F|`, we have `|sv - v|^2 = |sF \ F| + |F \ sF| = 2|sF \ F| ≤ 2h|F|`. So `E_S(v)^2 ≤ 2|S|h|F| = α^2|v|^2`. By part 1 there are unit vectors `w` in `ℓ²(X)` with `E_S(w)` as small as we like.

Replace `w` by the function `|w(x)|`. It is a unit vector, and `E_S` does not grow, because `||p| - |q|| ≤ |p - q|` for complex numbers. Let `f = w^2 ≥ 0`, so `Σ_x f(x) = 1`. By the Cauchy--Schwarz inequality

    Σ_x |f(s^(-1)x) - f(x)| = Σ_x |w(s^(-1)x) - w(x)| (w(s^(-1)x) + w(x)) ≤ 2|sw - w| .

For `r > 0` let `F_r = {x : f(x) > r}`, a finite set. The number `|p - q|` is the length of the set of all `r > 0` for which exactly one of `p > r` and `q > r` holds, and `p` is the length of the set of all `r > 0` with `p > r`. So

    ∫ Σ_(s∈S) (|sF_r \ F_r| + |F_r \ sF_r|) dr = Σ_(s∈S) Σ_x |f(s^(-1)x) - f(x)| ≤ 2 Σ_(s∈S) |sw - w| ≤ 2√|S| E_S(w) = 2√|S| E_S(w) ∫ |F_r| dr .

Hence there is `r > 0` with `F_r` not empty and `Σ_(s∈S) 2|sF_r \ F_r| ≤ 2√|S| E_S(w) |F_r|`. So `φ(F_r) ≤ √|S| E_S(w)`, which is as small as we like. ∎

**The examples on the claim page.** *Noise:* clear. *Fences:* A tree in which at most three edges meet at a point has such a colouring: colour the edges one after another, moving away from a fixed point; at each new point one edge is already coloured, at most two are not, and two colours are left. The three permutations have order 2, so they define an action of the free product. Let `F` be the inner points of one branch. An element of `S` moves a point of `F` out of `F` only along one of the two end edges of this branch; so all three sets `sF \ F` together have at most two elements, and `φ(F) ≤ 2/(L - 1)`.
*Positive lower bound for fixed `L`.* Let `F` be finite and nonempty, and let `e` be the number of edges with exactly one end in `F`. Each such edge has one colour, so `e = Σ_s |sF \ F| ≤ 3 max_s |sF \ F|`. We show `e ≥ |F|/(3L)`. It is enough to do this for connected `F`. If `F` has no branching point, it lies inside one branch, `|F| ≤ L - 1` and `e = 2`. If it has `m ≥ 1` branching points, then the branches that touch `F` contain all of `F`. There are `m - 1` branches between two branching points of `F` that are joined through `F`, and these lie in `F`, as `F` is connected and a tree has no circles. The other `3m - 2(m - 1) = m + 2` ends of branches at points of `F` belong to branches that leave `F`, and each contains an edge with exactly one end in `F`; different ones give different edges. So `e ≥ m + 2`, and `|F| ≤ m + (L - 1)(2m + 1) ≤ 3Lm`. In both cases `e ≥ |F|/(3L)`, and so `φ(F) ≥ e/(3|F|) ≥ 1/(9L)` for every finite nonempty `F`. ∎
