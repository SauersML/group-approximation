---
rg: 2
id: first-returns-of-random-swaps-negative-dependence-proof
kind: route
title: "Given that all points of T do well, a switch met by two of them is still a fresh coin; what their two records know in common pays for writing this coin down twice"
target: first-returns-of-random-swaps-are-negatively-dependent
requires: []
---

**The proof in three lines.** Each line of `T` writes down the coins it uses. A coin shared by two lines is written down twice: that is the debt. But given that all of `T` has done well, a shared coin is still fresh, since flipping it only exchanges two ends; so what two records know in common contains this whole coin: that is the credit, and it covers the debt.

```
(a) A coin shared by two lines of T. Flip it: the two ends change places.

      t ---+   +--- x                t ---+   +--- x
           [ k ]          flip            [ k ]             The set of ends is {x, y} before and after.
      s ---+   +--- y                s ---+   +--- y        So the good event stays: the coin is still fresh.
      t -> x,  s -> y                t -> y,  s -> x

(b) A coin shared with a line e from outside T; x is good, y is not.

      t ---+   +--- x                t ---+   +--- x
           [ k ]          flip            [ k ]             Now t ends in y, and the good event is lost.
      e ---+   +--- y                e ---+   +--- y        This coin is not fresh, but it stands in one record only.
      t -> x,  e -> y                t -> y,  e -> x

(c) The records of the two lines in (a).

      record of t:    o  o  o  k  o
      record of s:       o  k  o  o  o                      k is written down twice: the debt.
                                                            k is known to both: the credit.
```

(a) is Lemma 1, (c) is Step 3, and (b) shows why only coins shared within `T` stay fresh.

**What the author is least sure of.** Step 3 with Lemma 1. Everything else is bookkeeping. Used without proof: the chain rule, concavity and Gibbs' inequality for finite entropies (Cover and Thomas, *Elements of Information Theory*, Chapter 2).

## 1. Setting

`Π` is a finite product of fixed permutations of the finite set `V` and of independent *crossings*. Crossing `k` is a transposition `(a_k b_k)`, carried out if `ω_k = 1` and left out if `ω_k = 0`. The coins `ω_k` are independent, `P(ω_k = v) = w_k(v)`. Crossings with `w_k(1) ∈ {0,1}` are fixed permutations, so let `0 < w_k(1) < 1`. `S ⊆ V` is not empty, and `σ: S → S` is the first return map of `Π`, a bijection: `σ(i)` is the next point of `S` on the cycle of `i`.

**Theorem.** For all `T ⊆ S` and `h: S → [0,∞)`: `E ∏_{t ∈ T} h(σ(t)) ≤ ∏_{t ∈ T} E h(σ(t))`.

With `h = 1_B` this is `P(σ(T) ⊆ B) ≤ ∏_{t ∈ T} P(σ(t) ∈ B)`.

Both sides are continuous in the law of `Π` on the finite group of permutations of `V`. So the theorem holds for limits in law too. Swaps at the times of Poisson clocks are such a limit: cut the time into small steps and let every step have its own coin. (They are also a mixture of finite products, but mixtures alone would not keep the inequality.)

## 2. Lines

Write `Π = π_N ⋯ π_1`, each `π_j` a fixed permutation or a crossing. The map `(v, j−1) → (π_j(v), j)` is a permutation of `V × Z/N`. The *line* of `t ∈ S` starts at `(t,0)` and ends when it first comes back to `S × {0}`, at `σ(t)`. It passes no point twice, and lines of different points of `S` are disjoint.

A line may go round many times, but a crossing has one coin for all rounds. It has two entrances, and each is used at most once in total. A line *meets* `k` when it passes an entrance of `k`. So `k` is met once each by two lines, or twice by one line, or once, or by no line of `S` at all. Until a line meets `k`, its course does not depend on `ω_k`. In particular, whether a line meets `k` at all is not changed by flipping `ω_k`.

Let `D = D(ω)` be the set of crossings that are met by the lines of two different points of `T`.

**Exchange.** Let `k ∈ D(ω)` be met by the lines of `t` and `s`, and flip the coin `ω_k`, as in picture (a). The two beginnings and the two tails stay where they are, since both entrances of `k` are used and no tail meets `k` again. Only the joint changes. All other lines of `S` stay the same. So `k` is again in `D`, with the same `t` and `s`, and the set `σ(T)` is the same.

Let `X = ∏_{t ∈ T} h(σ(t))`. It depends only on the set `σ(T)`, because `h` is the same for all `t`; this is the only place where that is used. If `E X = 0`, there is nothing to prove. Otherwise let `μ` be the law with density `X / E X` with respect to `P`.

**Lemma 1 (shared crossings stay fresh).** *(Used twice, in Steps 2 and 3, for two different events `F`.)* Let `F ⊆ {k ∈ D}` be an event that is unchanged by flipping `ω_k`, with `μ(F) > 0`. Then `μ(ω_k = v | F) = w_k(v)`.

*Proof.* On `{k ∈ D}` the number `X` is unchanged by flipping `ω_k`. So `1_F X` is a function of the other coins, and `E[1_F X 1{ω_k = v}] = w_k(v) E[1_F X]`. ∎

For a crossing that a line of `T` shares with a line of `S \ T` this fails: the flip changes the set `σ(T)`.

## 3. Records

For `t ∈ T` let `Y_t` be the list of the crossings that the line of `t` meets for the first time, in this order, each with its state. The next crossing in the list is determined by the entries before it, since at a second meeting the state is already known. `Y_t` determines the line of `t` and `σ(t)`. Let `Y = (Y_t)_{t ∈ T}`. Let `p, p_t` be the laws of `Y, Y_t` under `P`, and `q, q_t` those under `μ`.

`Y_t = y_t` happens exactly if the coins listed in `y_t` show the listed values. So `p_t(y_t)` is the product of `w_k(state)` over the crossings in `y_t`. In the same way, if `q(y) > 0`, then `p(y)` is this product over the crossings in the union of all `y_t`. All other coins, also those on closed loops, appear in no record, and their probabilities add up to 1. (This is where it matters that closed loops carry no weight.)

A crossing is counted twice in `∏_t p_t(y_t)`, and once in `p(y)`, exactly if it lies in `D`. Hence

(1) `log [p(Y) / ∏_t p_t(Y_t)] = Σ_{k ∈ D} log 1/w_k(ω_k)`.

## 4. Proof of the Theorem

`D(·‖·)` is relative entropy, `H` entropy and `I_μ` mutual information under `μ`.

**Step 1 (credit and debt).** `X` is a function of `Y`, so `q/p = X/E X` and `D(μ‖P) = D(q‖p)`. Split `q/p = [q/∏_t q_t] · [∏_t q_t/∏_t p_t] · [∏_t p_t/p]` and take the mean of the logarithms under `μ`. By (1)

(2) `D(q‖p) = J + Σ_t D(q_t‖p_t) − E_μ Σ_{k ∈ D} log 1/w_k(ω_k)`, with the credit `J = D(q ‖ ∏_t q_t)`.

**Step 2 (the debt).** Let `η_k = Σ_v w_k(v) log 1/w_k(v)` be the entropy of the coin `k`. The event `{k ∈ D}` is unchanged by flipping `ω_k`, so Lemma 1 gives

(3) `E_μ Σ_{k ∈ D} log 1/w_k(ω_k) = Σ_k μ(k ∈ D) η_k`.

**Step 3 (the credit).** *Claim:* `J ≥ Σ_k μ(k ∈ D) η_k`.

*Idea.* The line of `t` reaches a crossing that an earlier line has passed. For somebody who knows the earlier records, the coin lies there face up. For somebody who knows only the line of `t` up to this place, it is still a fresh coin, by Lemma 1. The difference is `η_k`.

*Details.* Order `T`, and let `Y_{<t} = (Y_s)_{s<t}`. By the chain rule `J = Σ_t I_μ(Y_t; Y_{<t})`. Let `Z_1, Z_2, …` be the states in the list `Y_t`, continued by a sign `*` after its end. Again by the chain rule

`I_μ(Y_t; Y_{<t}) = Σ_j I_μ(Z_j; Y_{<t} | Z_1, …, Z_{j−1})`, and all terms are at least 0.

Fix `j` and a value `z` of `(Z_1, …, Z_{j−1})` of positive probability after which the line of `t` meets a `j`-th new crossing `k = k(z)`. (If the list has ended, the term is 0.) Everything that follows is under `μ` given `z`. Let `F` be the event that `k` is also met by the line of some `s < t`. `F` is determined by `Y_{<t}`, and on `F` so is `Z_j = ω_k`. Therefore

`H(Z_j | Y_{<t}) ≤ μ(F^c) H(Z_j | F^c)`,

`H(Z_j) ≥ μ(F) H(Z_j | F) + μ(F^c) H(Z_j | F^c)` (concavity),

where `H(Z_j | F)` is the entropy of `Z_j` under the law conditioned on the event `F`, and `H(Z_j | Y_{<t})` is a mean over `Y_{<t}`. The difference is `I(Z_j; Y_{<t}) ≥ μ(F) H(Z_j | F)`. (If `μ(F)` or `μ(F^c)` is 0, leave out the term that belongs to it.)

The event `{(Z_1, …, Z_{j−1}) = z} ∩ F` lies in `{k ∈ D}`. It is unchanged by flipping `ω_k`: it only says how the line of `t` runs until it meets `k`, and that the line of some `s < t` meets `k`, see Section 2. By Lemma 1, `H(Z_j | F) = η_k`.

Sum over `z`, `j` and `t`. Every `k ∈ D` is met by exactly two lines of points of `T` and is counted once, at the later of the two. This is the claim.

**Step 4 (end).** By (2), (3) and the claim, `D(μ‖P) ≥ Σ_t D(q_t‖p_t)`. (So far `μ` was used only through Lemma 1. The same holds for every law `μ` whose density is a function of the set `σ(T)`.) By the definition of `μ`, `D(μ‖P) = E_μ log X − log E X`, and `E_μ log X = Σ_t E_{q_t} log h(σ(t))`; under `μ` all these numbers `h(σ(t))` are positive. So

`log E X ≤ Σ_t ( E_{q_t} log h(σ(t)) − D(q_t‖p_t) ) ≤ Σ_t log E h(σ(t))`.

The last step is Gibbs' inequality, that is Jensen's inequality for the logarithm of `h p_t/q_t` under `q_t`. ∎

## 5. Corollaries

**Corollary 1.** Let `S = T ∪ E` be a disjoint union, `m = |T| ≥ 1`, `r = (1/m) Σ_{t ∈ T} P(σ(t) ∈ T)`. Then `P(σ(T) = T) ≤ r^m`.

*Proof.* Take `h = 1_T`. Since `σ` is injective, `σ(T) ⊆ T` means `σ(T) = T`. Use the inequality between the arithmetic and the geometric mean. ∎

*Pins at different times.* If the points of `T ∪ E` sit at different times of one circle, cut the circle at these times and let `V` consist of one copy of all sites for each cut. Going from each cut to the next is again a product of fixed permutations and independent swaps.

**Corollary 2.** For `s ≠ t` in `S` and real `f` on `S`, the covariance of `f(σ(s))` and `f(σ(t))` is at most 0.

*Proof.* Take `T = {s,t}` and `h = 1 + εf` with small `ε > 0`. The left side minus the right side of the Theorem is `ε^2` times this covariance. ∎

**Lemma 2.** A uniform permutation of `{1, …, k}` is a product of `k(k−1)/2` independent random swaps.

*Proof.* Induction on `k`. Let `ρ'` be uniform on the permutations that fix `k`. After it apply `c`: swap `k` and `k−1` with probability `(k−1)/k`, then `k−1` and `k−2` with probability `(k−2)/(k−1)`, and so on, last `2` and `1` with probability `1/2`. Then `c(k)` is uniform: it is `k` with probability `1/k`, `k−1` with probability `((k−1)/k)(1/(k−1)) = 1/k`, and so on. Given `c`, the product `c ρ'` is uniform on the permutations that send `k` to `c(k)`. ∎

**Corollary 3 (directed graphs).** The statement is on the target page.

*Proof.* Let `V` be the set of edges, `S` the set of edges that leave a source, and `β` a fixed bijection from the sinks to the sources; there are equally many of both, by counting the ends of the edges. At an inner vertex let `Π` first permute the incoming edges at random and then send them to the outgoing edges by a fixed bijection. An edge into a sink `j` goes to the edge that leaves `β(j)`. By Lemma 2, `Π` is a fixed permutation after a product of independent random swaps. A track is back in `S` for the first time when it has reached a sink. So the first return map to `S` is `β` after the map of Corollary 3. Apply the Theorem to `h ∘ β^{−1}`. ∎

## 6. Two small examples

*One round.* The lines of `t` and `s` enter one crossing, exchanged with probability `w`. One exit leads to `T`; the other leads to a second crossing, and from there to `T` with probability `p`, else to `E`. For `h = 1_T` the left side is `p`, the single chances are `(1−w)p + w` and `wp + 1 − w`, and their product minus `p` is `w(1−w)(1−p)^2 ≥ 0`. Credit and debt are equal here.

*Several rounds and a closed loop.* `T = {t,s}`, `E = {e}`, crossings 1, 2, 3. A straight crossing joins entrance 1 to exit 1 and entrance 2 to exit 2. Crossing 1 is crossed with probability `a`, crossing 2 is crossed with probability `b`, crossing 3 is straight with probability `p`. Wires: `t` to entrance 1 of crossing 1, `s` to entrance 2 of crossing 2, `e` to entrance 2 of crossing 3; exit 1 of each crossing to an entrance of the next one (1 to 2: entrance 1; 2 to 3: entrance 1; 3 to 1: entrance 2); exit 2 of crossings 1 and 2 to `T`, exit 2 of crossing 3 to `E`.

| crossing 1 | crossing 2 | line of `t` meets | line of `s` meets | both end in `T` |
|---|---|---|---|---|
| straight | straight | 1, 2, 3, then 1 again if 3 is straight | 2 | if 3 is straight |
| straight | crossed | 1, 2 | 2, 3, then 1 if 3 is straight | if 3 is straight |
| crossed | straight | 1 | 2 | always; if 3 is straight, there is a closed loop through 1, 2, 3 |
| crossed | crossed | 1 | 2, 3, then 1, and 2 again, if 3 is straight | if 3 is straight |

So both end in `T` with probability `1 − (1−p)(1 − a(1−b))`. The single chances are `1 − (1−a)(1−b)(1−p)` for `t` and `1 − b(1−p)` for `s`, and their product minus the probability for both is `(1−p)^2 b(1−a)(1−b) ≥ 0`.
