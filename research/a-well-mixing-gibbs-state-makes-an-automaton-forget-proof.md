---
rg: 2
id: a-well-mixing-gibbs-state-makes-an-automaton-forget-proof
kind: route
title: Fresh letters erase a random part of the past, and block factorization turns this into a loss of relative entropy
target: a-well-mixing-gibbs-state-makes-an-automaton-forget
requires: []
---

**Notation.** `Phi` is one step of the automaton with rule `phi(u | x_(i+N))`, `N` lies in `[-r, r]^d`, `p = min phi > 0`. `D_J(nu | mu)` is the relative entropy of the marginals on the finite set `J`. Cut `Z^d` into cubes of side `b`, called cells; `b = 1` is allowed.

**(BF) Block factorization.** `mu` has it with constant `C >= 1` if for every finite union `L` of cells, every law `nu` on the patterns of `L` and every random subset `A` of `L` such that each cell of `L` lies in `A` with probability at least `s`,

`s D_L(nu | mu) <= C E_A [ D_L(nu | mu) - D_(L minus A)(nu | mu) ]`.

By the chain rule the bracket is the mean relative entropy of the conditional laws on `A` given the rest of `L`. (`A = L`, `s = 1` shows `C >= 1`.)

## 1. (BF) and a stationary measure are enough
Let `mu Phi = mu`, with (BF).

1. *A lower bound.* `mu(pattern on L) = mu Phi(pattern on L) >= p^|L|`, since each new letter has probability at least `p`. So `D_L(nu | mu) <= |L| log(1/p)` for every `nu`.
2. *Fresh letters.* Let `k` be the sum over `u` of `min_x phi(u | x)`, so `k > 0`. If `k = 1` the rule does not look at `x` and there is nothing to prove. Otherwise `phi = k q + (1-k) psi` with a fixed law `q` and a kernel `psi`. So each new letter is, with probability `k` and independently of everything else, fresh, with law `q`; otherwise `psi` makes it from `x_(i+N)`. (`q` need not preserve `mu`.)
3. *One step.* Fix a finite `J`. Let `S` be the random set of fresh places in `J`. It is drawn without looking at `x`, so it has the same law under `nu` and `mu`. Telling `S` can only raise the relative entropy. Given `S`, the fresh letters have the law `q` in both cases and are independent of the others, and the others come from `x` on `(J minus S) + N` by one kernel. By data processing
   `D_J(nu Phi | mu) <= E_S D_((J minus S)+N)(nu | mu)`.
4. *What was erased.* Let `L` be the union of the cells that meet `J + N`, and `A = L minus ((J minus S) + N)`. A cell lies in `A` as soon as all places `i` in `J` with `i + N` meeting the cell are fresh. There are at most `b^d |N|` such places, so this has probability at least `s = k^(b^d |N|)`. With (BF)
   `D_J(nu Phi | mu) <= E_S D_(L minus A)(nu | mu) <= a D_L(nu | mu)`, where `a = 1 - s/C < 1`.
5. *Iteration.* `L` lies in `J + [-(r+b), r+b]^d`. After `t` steps
   `D_J(nu Phi^t | mu) <= a^t |J + [-t(r+b), t(r+b)]^d| log(1/p)`.
   The exponential beats the polynomial. If `nu` is stationary, the left side does not depend on `t`, so `nu = mu` on every `J`. []

## 2. Where (BF) comes from
**The cited theorem** (Caputo and Parisi, Theorem 2.3). For a nearest-neighbour interaction on `Z^d` with one bounded symmetric pair potential and one bounded site potential, any single-spin space, and strong spatial mixing in all finite sets, there is `C` such that for all finite `V`, all boundary conditions `t`, all weights `w_A >= 0` on the subsets `A` of `V` and all `f >= 0`

`(min over x in V of the sum of w_A over all A containing x) · Ent_V^t(f) <= C · (sum over A of w_A mu_V^t[Ent_A f])`.

If strong spatial mixing is known only for unions of cubes of a large side, the same holds for such `V`.

**From `V` to `mu`.** Let `L` and `A` be as in (BF), first with `b = 1`, and `f = d nu / d mu` on `L`. Take a large `V` that contains `L`, and the random block `A' = A + (V minus L)`. It contains every place with probability at least `s`, and `V minus A' = L minus A`. So `s Ent_V^t(f) <= C E_A mu_V^t[Ent(f | x_(L minus A))]`, the inner entropy taken under `mu_V^t`. Take the mean over `t` under `mu`. On the right, conditioning on `t` as well can only lower the mean conditional entropy, so the right side is at most the one for `mu`. On the left, `Ent_mu(f)` is the mean of `Ent_V^t(f)` plus the entropy of `t -> mu_V^t(f)`; the latter goes to 0 as `V` grows, since `f` is bounded and depends on `L` only, and by the mixing the influence of `t` on `L` vanishes. This is (BF) with `b = 1`.

**Longer range on a line.** Let `d = 1` and let the range be at most `b`. Read the letters of one cell, `b` neighbouring places, as one letter. Then the interaction is between nearest neighbours. Replace `A` by the union of the cells that lie wholly in `A`; this only lowers the right side of (BF). So (BF) holds with this `b`. On a line, strong spatial mixing in all finite sets holds for all bounded potentials; this is well known and quoted by Caputo and Parisi, and is not proved here. (In dimension `d >= 2` cells would also touch at corners; this case is not treated.)

*A point about the citation.* Theorem 2.3 is stated for one symmetric pair potential, the same on every edge. Joined letters, and Markov chains that are not reversible, give potentials that are not symmetric and may depend on the edge. Caputo and Parisi write in their Section 2.2.4 that potentials depending on the edge are allowed if the assumptions are uniform, without giving the proof. A reader went through their Sections 3 to 4.4 for `d = 1`: symmetry is not used, and translation invariance only to normalise `V`. For `d >= 2` this was not checked, therefore the theorem there asks for exactly the setting that is printed: one symmetric pair potential for all edges.

**The corollary.** Let `mu` be stationary for the automaton and a Markov chain of order `b` along the line. By the lower bound in 1.1 every transition probability is at least `mu(b + 1 given letters) >= p^(b+1)`, at every place. So `mu` is a Gibbs measure of range `b` with potentials that are bounded uniformly, whether it is translation invariant or not. []
