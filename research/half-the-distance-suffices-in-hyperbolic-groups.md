---
rg: 2
id: half-the-distance-suffices-in-hyperbolic-groups
kind: claim
title: "In every infinite hyperbolic group, for example a free group, and in products of such groups, two colours tell any two places at distance at most n apart as soon as slightly more than log_2 |B(n/2)| places around them are in view, which is the least possible number; but in suitable lamplighter groups every painting needs nearly twice as many, that is nearly log_2 |B(n)|"
---

![A piece of the map of the free group with two generators: all 161 places at distance at most 4 from a place w, drawn by their distance from the start. Only 17 of them are not farther from the start than w](artifacts/ga-tarski/half.svg)

**The question.** Paint the places of an infinite group `G` with two colours. `B(R)` is the ball of radius `R` around 1, `β(R)` its number of places, the *view* of radius `R` from `g` is `t ↦ c(gt)`, `t ∈ B(R)`, and `R_c(n)` is the smallest `R` such that any two different places at distance at most `n` have different views of radius `R`. In [two-colours-tell-all-places-apart](two-colours-tell-all-places-apart.md) we saw: with fewer than `log_2 β(⌊n/2⌋)` places in view no painting works, and slightly more than `log_2 β(n)` are enough. For grids this is nearly the same. But if the group grows exponentially, there is a factor of 2 between the two numbers. *Which one is right?* The answer depends on the group, and both ends occur.

**Theorem 1.** Let `G` be an infinite hyperbolic group, or a direct product of finitely many hyperbolic groups of which at least one is infinite, with the union of generating sets of the factors. Let `0 < ε < 1`. There are a painting `c` with two colours and a number `R_0` such that for all `R ≥ R_0` the following holds: two different places with the same view of radius `R` have a distance `n` with `β(⌊n/2⌋) > 2^{(1-ε)β(R)}`.

So the counting bound is right: for all large `n`

`β(R_c(n) - 1) < (1-ε)^{-1} log_2 β(⌊n/2⌋)`,   and   `β(R_c(n)) ≥ log_2 β(⌊n/2⌋)` for every painting `c`.

If one factor is not virtually cyclic, this gives the exact value for most `n`: if `L = log_2 β(⌊n/2⌋)` satisfies `β(R-1) < L ≤ (1-ε)β(R)`, then `R_c(n) = R`, and no painting does better. (The other large `n` form a set of upper density `O(ε)`.)

**Why it is so.** Paint the places in the order of their distance from the start. When a place `w` gets its surroundings, it must avoid to look like the places that are there already. In a tree there are few of them: a place at distance at most `n` from `w` that is not farther from the start than `w` is reached by going some steps back towards the start and then at most as many steps away from it. So it is at distance at most about `n/2` from one of the `n` places through which one goes back, and there are only about `β(n/2)` such places, not `β(n)`. In the picture these are 17 of 161. The other places come later, and *they* have to take care not to look like `w`.

The difficulty is that the coins of one step matter for very many pairs `(w, u)`: a place `u` near the start has very many places `w` behind it. But most of these pairs have already been told apart by earlier colours. The proof counts the pairs that are still alike after each step.

**Theorem 2 (which groups?).** Let `G` have exponential growth. Let `ℓ: G → {0,1,2,...}` be a function that changes by at most 1 along each edge, and let `N(D,R)` be the largest number of places `u` at distance at most `D` from a place `w` with `ℓ(u) ≤ ℓ(w) + 2R`. Let `0 < ε < 1` and `C_0 ≥ 1`. Then there are a painting `c` and a number `R_0` such that for all `R ≥ R_0` any two different places at distance at most `D` have different views of radius `R` whenever `D ≤ C_0β(R)` and `N(D,R) ≤ 2^{(1-ε)β(R)}`.

What one needs is an order of painting in which every place has few neighbours up to distance `D` that come before it. For hyperbolic groups the distance from the start is such an order. **For amenable groups there is none:** if `G` is amenable, then `N(D,0) ≥ β(D)/2` for every `ℓ` and every `D`. So for amenable groups of exponential growth this method gives nothing new.

**Theorem 3 (the other end).** For every `η > 0` there are a finite group `K` and a finite generating set of the lamplighter group `K ≀ Z` such that for all large `n` and every painting `c` with two colours

`β(R_c(n)) ≥ (2-η) log_2 β(⌊n/2⌋)`   and   `β(R_c(n)) ≥ (1-η) log_2 β(n)`.

The reason is that a lamplighter group has sets of diameter `n` that are much larger than a ball of radius `n/2`: all settings of the lamps in one long street. Any two of them are at most `n` apart, because one walk along the street and back is enough to change one into the other; so all of them must look different. In a tree a set of diameter `n` is never much larger than a ball of radius `n/2`. So for general groups the bound with `log_2 β(n)` cannot be improved by a constant factor.

In amenable groups the answer also depends on the generators. For `Z/2 ≀ Z` with the usual generators "one step" and "switch the lamp", every painting needs at least `2n/5 - log_2 n` places in view, which is about 1.15 times `log_2 β(⌊n/2⌋)`. But with the generators "one step" and "one step, and switch the lamp that you pass", there is for each single `n` a painting that needs only slightly more than `log_2 β(⌊n/2⌋)` places in view: paint a finite quotient `Z/2 ≀_{Z/k} Z/3k`, in which nothing of length less than `2k` becomes trivial and which has only `3k·2^k` places (section 5 of the proof).

**Open.**

1. If all places at distance at most `n` look different, then the views are a colouring of the `n`-th power of the Cayley graph. So every painting needs at least `log_2 χ_n` places in view, where `χ_n` is the chromatic number of this graph. Is slightly more than `log_2 χ_n` always enough?
2. Is there one painting of the lamplighter group that is good for all `n` at the same time?

**Earlier work.** For the line see J. Beck (1981); there both numbers agree. That all countable groups have aperiodic paintings with two colours is due to Gao, Jackson and Seward; the proof with the local lemma to Aubrun, Barbieri and Thomassé (arXiv:1507.03369). Orders in which the bad events are avoided one after the other are the idea of the "lefthanded" local lemma of Pegden (arXiv:1010.5772), who used it for sequences. Dranishnikov and Schroeder (Groups Geom. Dyn. 1 (2007), arXiv:math/0611084) painted torsion-free hyperbolic groups aperiodically with nine colours; there the colour of a place depends only on its distance from the start. We found no earlier statement of Theorems 1, 2 and 3 (search of 2026-12-16; MathSciNet was not used). The idea to paint a free group sphere by sphere and to count the survivors came from the reader of the page mentioned above, and Theorem 3 from the reader of this page.
