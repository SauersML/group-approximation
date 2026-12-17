---
rg: 2
id: gem-all-imitation-from-halting-gap
kind: route
title: If all groups could be imitated, "this program runs forever" could be confirmed by a finite search
target: gem-one-group-defeats-all-imitation
requires: [gem-halting-width-gap]
---
Take the computable map `M -> (X, R, w)` of `gem-halting-width-gap`, and `G_M = <X | R>`.

**Step 1. A bad program exists.** Suppose that `w = 1` in `G_M` for every program `M` that runs forever. By (a), `w != 1` in `G_M` for every program that stops. So `M` runs forever exactly if `w = 1` in `G_M`. But `w = 1` in `G_M` means that `w` is, in the free group, a product of conjugates of elements of `R` and their inverses, and this is found by a finite search if it is true. So there would be a search that succeeds exactly for the programs that run forever. Together with running the program this decides the halting problem, which is impossible. Hence there is a program `M` that runs forever and has `w != 1` in `G_M`.

**Step 2. Its word dies in every imitation.** Fix this `M`, put `G = G_M`, and let `c` be the element of `G` given by `w`. So `c != 1`. Let `f_n: G -> K_n` be maps into compact groups with bi-invariant metrics `d_n` such that `d_n(f_n(g) f_n(h), f_n(gh)) -> 0` for all `g, h` in `G`. Write `|x| = d_n(x, 1)`. By invariance `|xy| <= |x| + |y|`, `|x^-1| = |x|` and `|yxy^-1| = |x|`.

- With `g = h = 1` we get `|f_n(1)| -> 0`. With `h = g^-1` we then get `d_n(f_n(g^-1), f_n(g)^-1) -> 0`.
- Give each letter `x` in `X` the value `f_n(x)`, and let `u_n` be the resulting value of a word `u`. By induction on the length of `u`, `d_n(u_n, f_n(u)) -> 0` for every fixed word `u`, where `f_n(u)` means `f_n` of the element of `G` given by `u`.
- An element `r` of `R` is `1` in `G`, so `|r_n| -> 0`. The set `R` is finite.
- By (b), `w_n` is a product of at most `k` conjugates of the elements `r_n^(+-1)`, and `k` does not depend on `n`. So `|w_n| <= k max |r_n| -> 0`.
- Hence `d_n(f_n(c), 1) <= d_n(f_n(c), w_n) + |w_n| -> 0`.

This is the statement of the target. The proof does not say which program is the bad one.
