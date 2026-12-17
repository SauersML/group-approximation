---
rg: 2
id: prices-of-orbit-equivalence-with-odometers
kind: claim
title: "How well can an orbit equivalence with an odometer be? Bernoulli shifts: exactly below log. Entropy 0: every critical exponent occurs, also none, and no sublinear rate forces Kakutani equivalence"
distinct_from:
  odometer-price-is-decided-by-names: "That is the criterion. This computes it in examples."
  no-quantitative-dye-theorem: "Part 2 here gives one transformation that works against all odometers at once, and parts 1, 3 and 4 give exact thresholds."
---

**Status, 2026-12-16.** Proved in `prices-of-orbit-equivalence-with-odometers-proof`, from `odometer-price-is-decided-by-names`. Written by an AI agent; two other AI agents have read it and found it correct. No human expert has checked it.

## Statement

`T` and `S` are *`φ`-integrably orbit equivalent* if, after an isomorphism, `T x = S^(α(x)) x`, `S x = T^(β(x)) x`, and both `φ(|α|)` and `φ(|β|)` are integrable. In parts 1 and 2 `φ` is concave and nondecreasing with `φ(0) = 0` and `φ(t)/t -> 0`.

1. **Bernoulli shifts.** *A Bernoulli shift of any entropy in `(0, ∞]` and an odometer are `φ`-integrably orbit equivalent if and only if `liminf φ(t)/log t = 0`.*
2. **No rate.** *For every unbounded `φ` there is an ergodic `T` of entropy 0 that is not `φ`-integrably orbit equivalent to any odometer.*
3. **Every exponent.** *For every `p` in `(0,1)` there is an ergodic `T` of entropy 0 that is `t^s`-integrably orbit equivalent to all odometers for all `s < p`, and to no odometer for any `s > p`.*
4. **Kakutani equivalence is never forced.** *For every `φ` with `φ(t)/t -> 0` there is an ergodic `T` of entropy 0 that is `φ`-integrably orbit equivalent to all odometers and is not loosely Bernoulli. So it is not Kakutani equivalent to any of them.*
5. **Two arbitrary transformations.** Let `p*(T)` in `[0,1]` be the supremum of all `s < 1` such that `T` is `t^s`-integrably orbit equivalent to an odometer (0 if there is none). *If `T` and `R` are ergodic and `t^a`-integrably orbit equivalent, `0 < a < 1`, then `p*(T) >= (a/2) p*(R)`.*

So `p*` is a number attached to each transformation, computed from its names. It is 1 for rank one and 0 for positive entropy, and it takes all values for entropy 0. If `p*(T)` is much smaller than `p*(R)`, then every orbit equivalence between them is bad: no `a > 2 p*(T)/p*(R)` is possible.

## The question it answers

C. Correia, *Odomutants and flexibility results for quantitative orbit equivalence* ([arXiv:2504.02021](https://arxiv.org/abs/2504.02021)), Question 1.2, asks whether there is a sublinear `φ` for which `φ`-integrable orbit equivalence implies Kakutani equivalence or even Kakutani equivalence, and whether loose Bernoullicity is preserved for some sublinear `φ`. *By part 4 the answer is no in all three cases.* It was known there for `t^s`, `s < 1/2`, with Feldman's example.

## Why it is true

*Bernoulli shifts.* Cut a name of length `n` into blocks of length `L`. They are independent. If `n` is about `e^(hL)`, all typical blocks occur, about equally often in every name. So the blocks of one name can be permuted into those of another. This costs `φ(n)/L`, which is small when `φ` is much smaller than `log`. For `φ` of size `log` or larger the number of cheap rearrangements is too small to make up for the number of names.

*Two scales.* Take `q²` old blocks, numbered by the points of a plane over a finite field with `q` elements. For each polynomial `f` of degree at most 4 a new block is made: for a long time `R'` it runs again and again through the `q` old blocks on the graph of `f`, then through those on the graph of `f + 1`, and so on; each old block is repeated for a time `R`. Every new block contains all old ones equally often. But two different graphs have at most 4 common points, so two new blocks agree almost nowhere as long as one looks at pieces shorter than `R'`.

To make them equal one has to bring together old blocks from distances up to `R'`. This is possible at a small price if and only if `R'` is below `φ^(-1)(φ^(-1)(R))`. The inverse of `φ` appears twice, since the common word may lie in the middle: from one side the pieces have length `R` and jump over a distance `φ^(-1)(R)`, from the other side they have this length and jump over the distance `R'`. By the choice of `R` and `R'` every threshold can be produced.

*Kakutani equivalence* allows no reordering. For it the ratio `R'/R` counts, not the size of `R`. So take a fixed large ratio, and then `R` so large that `φ(R')` is small compared to `R`.

## What was known

- Entropy is preserved if `log t = O(φ(t))`: D. Kerr and H. Li. C. Correia (as above, Theorem B): for many odometers and every positive entropy *some* transformation of this entropy is orbit equivalent to the odometer with all `log t / log ... log t`. Part 1 says this for all Bernoulli shifts, all odometers and all `φ` with `liminf φ(t)/log t = 0`. The same threshold was found independently, by another agent and another proof, on the same evening (a condition on both transformations with pieces of a mean length).
- The pattern "repeat the old blocks at very different speeds" goes back to J. Feldman (1976).
- `no-quantitative-dye-theorem` is part 2 for one given odometer, with an easier proof.
- Web searches on 16 December 2026 found no earlier form of parts 1 to 5. MathSciNet and zbMATH were not searched.

## What is not claimed

- Part 5 is not sharp.
- Nothing is claimed at the critical exponent `s = p` itself in part 3.
- For fixed `T` there is always some unbounded `φ` that works (Delabie, Koivisto, Le Maître and Tessera); in part 2 `φ` comes first.
