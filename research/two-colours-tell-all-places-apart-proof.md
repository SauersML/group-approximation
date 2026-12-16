---
rg: 2
id: two-colours-tell-all-places-apart-proof
kind: route
title: "Paint by independent coins, bound the probability that two places look the same by counting the orbits of one translation, and avoid all bad pairs with the weighted local lemma; for the converse count views, and for names use the computable local lemma"
target: two-colours-tell-all-places-apart
requires: []
---

Notation as in the claim. `β(R) ≥ R + 1`, because `G` is infinite, and `β(2R) ≤ β(R)²`. For `R ≥ 1` let `D_R` be the largest integer `D ≥ 0` with `β(D) ≤ 2^{(1-ε)β(R)}`. Statement (a) says: for `R ≥ R_0` any two different places at distance at most `D_R` have different views of radius `R`.

## 1. Two places

Let the colours `c(g)`, `g ∈ G`, be independent and fair coins. For `g ∈ G` and `s ≠ 1` let `A(R,g,s)` be the event that `g` and `gs` have the same view of radius `R`. It depends only on the colours of the places in `gB(R) ∪ gsB(R)`; these are at most `2β(R)` places.

**Lemma.** `P(A(R,g,s)) ≤ 2^{-β(R)/2}`. If `|s| > 2R`, then `P(A(R,g,s)) = 2^{-β(R)}`.

*Proof.* Let `h = gsg^{-1} ≠ 1` and `M = gB(R)`. Then `gst = h·gt`. So the event says `c(m) = c(hm)` for all `m ∈ M`. Consider the graph with the vertices `M ∪ hM` and the edges `{m, hm}`, `m ∈ M`. The event says that `c` is constant on each connected component. If there are `C` components and `N` vertices, its probability is `2^{C-N}`. Since `hm ≠ m`, every component has at least two vertices, so `C ≤ N/2`, and `C - N ≤ -N/2 ≤ -β(R)/2`. If `|s| > 2R`, then `M` and `hM` are disjoint, since `gt = gst'` with `t, t' ∈ B(R)` gives `|s| ≤ 2R`. Then `N = 2β(R)` and `C = β(R)`. ∎

## 2. Proof of (a)

Let `R_0` be a large number, to be chosen later. We want to avoid all events `A(R,g,s)` with `R ≥ R_0`, `g ∈ G` and

- `1 ≤ |s| ≤ 2R` (*near* events), or
- `2R < |s| ≤ D_R` (*far* events).

We regard them as a family with the index `(R,g,s)`; that `A(R,g,s) = A(R,gs,s^{-1})` does no harm. Together they cover all pairs of different places at distance at most `D_R`.

We use the local lemma in the weighted form (Erdős and Lovász; see Aubrun, Barbieri and Thomassé, Lemma 2.1): if there are numbers `x(A) ∈ (0, ½]` such that `P(A) ≤ x(A) Π (1 - x(A'))`, where the product is over all other events `A'` that have a place in common with `A`, then the events can all be avoided. It is stated for finitely many events. That is enough, because the space of paintings is compact and each event is open and closed. Write `b = β(R)`, `b' = β(R')`, and choose

`x = 1/(b³β(2R))` for near events, `x = 1/(b³β(D_R))` for far events.

How many events with radius `R'` have a place in common with a given event with radius `R`? The given event has at most `2b` places. For a place `v`, `v ∈ g'B(R')` holds for `b'` elements `g'`, and `v ∈ g's'B(R')` for `b'` elements `g's'`; in both cases `s'` can be chosen freely. So there are at most `4bb'β(2R')` near and `4bb'β(D_{R'})` far events. The sum of their numbers `x` is at most `8b/b'^2`. Let `τ = Σ_{R'≥R_0} β(R')^{-2}`. This is finite, and it goes to 0 for `R_0 → ∞`, because `β(R') ≥ R'+1`. Since `1 - x ≥ 4^{-x}` for `0 ≤ x ≤ ½`, the product is at least `4^{-8bτ} = 2^{-16τb}`.

So by the Lemma it is enough that for all `R ≥ R_0`

- near events: `2^{-b/2} ≤ 2^{-16τb}/b^5`, where we used `β(2R) ≤ b²`;
- far events: `2^{-b} ≤ 2^{-16τb}·b^{-3}·2^{-(1-ε)b}`, where we used the definition of `D_R`.

If `R_0` is so large that `16τ ≤ 1/4` and `16τ ≤ ε/2`, this follows from `b^5 ≤ 2^{b/4}` and `b^3 ≤ 2^{εb/2}`, which is true for all large `b`. So there is a painting that avoids all these events. This is (a). ∎

*The bound for `R_c(n)`.* Let `n` be so large that `β(n) > 2^{(1-ε)β(R_0)}`, and let `R` be the smallest number with `β(n) ≤ 2^{(1-ε)β(R)}`. Then `R > R_0` and `n ≤ D_R`, so `R_c(n) ≤ R`. Since `R - 1` is too small, `(1-ε)β(R-1) < log_2 β(n)`, and `β(R_c(n)-1) ≤ β(R-1)`.

## 3. Proof of (b)

There are `2^{β(R)}` maps `B(R) → {0,1}`. If `β(n)` is larger, then two different places in `B(n)` have the same view of radius `R`. Their distance is at most `2n`. So if `n = 2n'` or `n = 2n'+1` and all places at distance at most `n` have different views of radius `R`, then `β(n') ≤ 2^{β(R)}`. ∎

## 4. Proof of (c)

*A computable painting.* Let the word problem be solvable. We may make `ε` smaller, so let it be rational. Then we can list the elements of `G` without repetition, multiply them, and compute `β(R)` and `D_R`. Rumyantsev (arXiv:1012.0557, Theorem 4; see also Rumyantsev and Shen, Fund. Inform. 132 (2014)) proved: *for every `α < 1` there is a number `N_0` such that the following holds. Suppose that countably many conditions on 0-1-variables are given, each of which forbids one pattern on a finite set of variables (a clause); that each clause has at least `N_0` variables; that every variable is in at most `2^{αN}` clauses with `N` variables, for every `N`; and that for every variable and every `N` one can compute the list of these clauses. Then there is a computable choice of the variables that satisfies all conditions.*

Our variables are the colours. An event `A(R,g,s)` with `N` places and `C ≤ N/2` components forbids `2^C` patterns on these places, so it gives `2^C` clauses with `N` variables, `β(R) ≤ N ≤ 2β(R)`. Fix a place and `N`. For near events there are at most `N` possible radii `R`, and for each of them at most `2bb² ≤ 2N³` events that contain the place; together they give at most `2N^4·2^{N/2}` clauses. For far events `N = 2b`, so there is at most one radius, and there are at most `2b·2^{(1-ε)b}` events with `2^b` clauses each; together at most `N·2^{(1-ε/2)N}` clauses. So for `α = 1 - ε/4` the number of clauses with `N` variables that contain a given place is at most `2^{αN}` for all large `N`. All lists can be computed. So for large `R_0` there is a computable painting that avoids all events of section 2.

*The converse.* Let `c` be a painting as in (a), with some `ε < 1` and `R_0`, and suppose that there is an algorithm that computes `c(g)` from any word for `g`. Let `w` be a word of length `n`. Let `R ≥ R_0` be an integer with `(1-ε)R ≥ n log_2(|S|+1)`. Then `β(n) ≤ (|S|+1)^n ≤ 2^{(1-ε)β(R)}`. So by (a) the places 1 and `w` are different if and only if they have different views of radius `R`, that is, if and only if there is a word `t` of length at most `R` with `c(t) ≠ c(wt)`. This is a finite check. So the word problem is solvable. ∎

## 5. The table

*`Z^d`.* Here `β(R) = (2^d/d! + o(1))R^d`, so `β(R)/β(R-1) → 1`, and `log_2 β(n) = d log_2 n + O(1)`. By the two bounds `β(R_c(n))` is between `(1-o(1)) d log_2 n` and `((1-ε)^{-1}+o(1)) d log_2 n`, and so `R_c(n)` is `½(d!·d·log_2 n)^{1/d}` up to a factor between `1 - o(1)` and `(1-ε)^{-1/d} + o(1)`.

*Exponential growth.* `β(n) = e^{(h+o(1))n}` with `h > 0`. So `log_2 β(n)` and `log_2 β(⌊n/2⌋)` are between two positive multiples of `n`. Hence `(h + o(1))R_c(n) = log n + O(1)`.

*Grigorchuk's group.* `β(n) = exp(n^{α+o(1)})`, `α = 0.7674...` (Erschler and Zheng, Invent. Math. 219 (2020)). So `log_2 β(n)` and `log_2 β(⌊n/2⌋)` are `n^{α+o(1)}`, and `R_c(n)^{α+o(1)} = (α+o(1)) log n`, which gives `R_c(n) = (log n)^{1/α+o(1)}`.

*No single painting reaches the factor 1.* Let `G` have polynomial growth, and let `c` be a painting for which all `R_c(n)` are finite. Let `X` be the closure of the set of all translates of `c`. In every painting in `X`, too, two different places at distance at most `n` have different views of radius `R_c(n)`. So `X` is not the set of all paintings, and since `G` is amenable, the entropy `h` of `X` is less than 1, measured in bits per place (see Bernshteyn, arXiv:1802.07123, Proposition 2.2). The balls are a Følner sequence. So `c` has at most `2^{(h+o(1))β(R)}` views of radius `R`, and the counting of section 3 gives `β(R_c(n)) ≥ (1/h - o(1)) log_2 β(⌊n/2⌋)`.

*`k` colours.* For (a) and (b) the proof is the same, with `k^{-β(R)/2}`, `k^{-β(R)}` in the Lemma and `log_k` in the place of `log_2`. For (c) one uses Rumyantsev's Theorem 2, which allows any finite number of values, after the trick in his proof of Theorem 4: from each condition one removes a small part of its variables, those with the smallest numbers.
