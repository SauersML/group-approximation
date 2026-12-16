---
rg: 2
id: retreat-depth-can-be-half-the-length-proof
kind: route
title: "Whoever is n steps away from the start has passed every lamp on the ring"
target: retreat-depth-can-be-half-the-length
requires: []
---

**Notation.** Write the elements of `G_n = V_n ⋊ <t>` as `(f, k)`: the lamps `f: Z/(n+1) -> Z/2` and the place `k` in `Z` of the walker. Right multiplication by `a` changes the lamp at the place `k mod (n+1)`, right multiplication by `t^{±1}` moves the walker to `k ± 1`. So the edges of the Cayley graph for `S = { a^i t^{±1} a^j : i, j in {0,1} }` are these: the walker makes one step, and the lamp at the place which it leaves and the lamp at the place which it reaches may be changed or not. The set `S` is finite, closed under inverses, and generates `G_n`, since `t` and `a t` lie in `S`.

**Paths.** A path of `L ≥ 1` edges from `(0, 0)` to `(f, k)` is a walk of `L` steps on `Z` from `0` to `k` together with changes of lamps at visited places. Hence:

(∗) For a walk of `L ≥ 1` steps from `0` to `k`, the elements `(f, k)` that can be reached along it are exactly those for which `f` is zero outside the residues mod `n + 1` of the visited places.

**1. If `|k| ≥ n`, then `|(f, k)| = |k|` for all `f`.** The walker needs at least `|k|` steps. The straight walk from `0` to `k` visits `|k| + 1 ≥ n + 1` consecutive integers, so all residues, and (∗) applies.

**2. `|x| = 2n` for `x = (1, 0)`, all lamps on.** Take a closed walk from `0` that visits all residues, and let `-p ≤ 0 ≤ q` be its smallest and largest place. It visits exactly the `p + q + 1` integers from `-p` to `q`, so `p + q ≥ n`. A closed walk through `-p` and `q` has at least `2(p + q) ≥ 2n` steps. Conversely the walk `0 -> n -> 0` has `2n` steps and visits all residues.

**3. `rd(x) ≥ n`.** Let `0 ≤ d < n` and `r = |x| - d - 1 = 2n - d - 1`. Then `r ≥ n`, so by step 1 the ball `B(r)` contains all `(f, k)` with `|k| = n`. Along an edge the walker moves by one step. So the component of `x` in the Cayley graph without `B(r)` contains only elements `(f, k)` with `|k| < n`. There are finitely many of these, and the component is finite.

**4. `rd(x) ≤ n`.** Let `d = n`, so `r = n - 1`. Consider the ray `(1, k)`, `k = 0, 1, 2, ...`, from `x`. For `k ≥ n` its elements have length `k ≥ n` by step 1. For `0 ≤ k < n` they have length at least `|x| - k ≥ n + 1`. So the ray avoids `B(n - 1)`, and `x` lies in an infinite component of the complement. ∎

**Remark (strong depth).** The same holds for the strong depth of Lehnert and of Gapinski, Horak and Weber, read as the least `m` such that some path from `x` to an element of length `|x| + 1` never goes below the length `|x| - m`. (This is how the authors describe it in words. Their formula, Definition 1.10, asks for a path that does not enter the closed ball `B(|x| - m)`, which gives a number larger by one. Limits of ratios are the same.) An element `(f, k)` with `|k| ≤ n` has length at most `2n - |k|`: walk to the place `n` or `-n` on the side of `k`, and back to `k`; this visits all residues. So an element of length `2n + 1` has `|k| > n`, and a path to it from `x` must pass a place `k` with `|k| = n`, where the length is `n`. The ray in step 4 reaches length `2n + 1` and never falls below `n`.
