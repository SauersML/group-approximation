---
rg: 2
id: transformations-near-odometers-are-near-each-other
kind: claim
title: "At each price φ, any two transformations that can be led to an odometer can be led to each other, and no rate is lost"
distinct_from:
  odometer-price-is-decided-by-names: "That says which transformations are φ-integrably orbit equivalent to an odometer. This says that any two of them are φ-integrably orbit equivalent to each other. It does not follow, since the relation is not transitive."
  quantitative-dye-theorem: "There every cut of a name is charged with the greatest possible distance, and φ is any nondecreasing function. Here each cut has its own price, and φ is concave."
---

**Status, 2026-12-16.** Proved in `transformations-near-odometers-are-near-each-other-proof`. Statement and proof were written by an AI agent; another AI agent has read them and found them correct. No human expert has checked them. A wider search for earlier work is still running.

**In one sentence.** For each price the transformations that reach an odometer form one class, in which every two members reach each other at the same price; and membership can be read off the names.

## Statement

All transformations are ergodic and act on standard probability spaces without atoms. `φ: [0,∞) -> [0,∞)` is concave and nondecreasing with `φ(0) = 0` and `φ(t)/t -> 0`. `φ`-integrable orbit equivalence is meant for both cocycles. The distance `d_φ` of two words of the same length, and *φ-loosely Kronecker*, are defined in `odometer-price-is-decided-by-names`: one word is cut and rearranged into the other, each cut costs `1 + φ(distance)` of the two neighbours that it separates, in both directions, each wrong letter costs 1, and all is divided by the length. `T` is φ-loosely Kronecker if at infinitely many lengths most names are close to ONE common word, for every partition and every `ε`.

**Theorem.** *Any two φ-loosely Kronecker transformations are `φ`-integrably orbit equivalent.*

**Corollary (with `odometer-price-is-decided-by-names`).** *For an ergodic transformation `T` the following are equivalent:*

1. *`T` is `φ`-integrably orbit equivalent to some odometer;*
2. *`T` is `φ`-integrably orbit equivalent to all odometers;*
3. *`T` is `φ`-integrably orbit equivalent to every transformation that satisfies 1;*
4. *`T` is φ-loosely Kronecker.*

So for every `φ` there is a largest class that contains the odometers and in which any two transformations are `φ`-integrably orbit equivalent, and it is described by names. If `φ` is constant for `t >= 1`, a break costs a constant, every ergodic `T` satisfies 4, and the theorem is Dye's theorem.

**This is not a matter of transitivity.** For unbounded `φ` as above, `φ`-integrable orbit equivalence is not transitive: there are `T` and `Q` such that `T` is equivalent to `Q`, `Q` to all odometers, and `T` to none. So one cannot go from `T` to `T'` by way of an odometer. The proof builds one common system of tiles for both.

**Examples.** The class contains all odometers and isometries and all transformations of rank one, for every `φ` as above; all Bernoulli shifts, if and only if `liminf φ(t)/log t = 0`; and, for `φ(t) = t^s`, transformations of entropy 0 for each critical exponent (`prices-of-orbit-equivalence-with-odometers`). Any two of these are equivalent at each price below both of their critical ones. For two transformations of rank one this is the theorem of C. Correia and S. Petrakos ([arXiv:2609.24820](https://arxiv.org/abs/2609.24820)).

## Why it is true

Both transformations are cut into tiles of the same lengths `h_1 | h_2 | ...`, and the points of each tile are numbered. At the step from `h_n` to `h_(n+1)` one of the two is active: its tiles are rearranged so that they show the common word. The other one rests and keeps its order. Then they change roles. In the limit both have the orbits of the odometer with the sizes `h_n`.

A step of one transformation is a jump of the other one. If the active one has a cut there, the jump is about as long as the cut is wide, and the price of all cuts together is small by assumption. If the resting one makes a step, it can meet a cut of the active one only if it is close to it; and the step has a length that was fixed before the cuts were chosen. So this happens rarely, and its price is small too.

## What was known

See `quantitative-dye-theorem` and `odometer-price-is-decided-by-names`. In shape this is an equivalence theorem as in D. Rudolph's *restricted orbit equivalence*, where the transformations with one common name form one class. That theory needs a price that satisfies the triangle inequality, and `d_φ` does not. We have not read the books in full.

## What is not claimed

- Nothing about pairs in which one transformation is outside the class. They can be equivalent, for example if they are equal, and a transformation outside the class can be equivalent to one inside.
- Nothing about groups other than `Z`.
