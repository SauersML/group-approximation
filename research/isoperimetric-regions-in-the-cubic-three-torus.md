---
rg: 2
id: isoperimetric-regions-in-the-cubic-three-torus
kind: claim
title: "In the cubic flat three-torus the regions with least surface for their volume are balls, tubes around shortest closed geodesics, slabs, and their complements (OpenAI)"
---
**ESTABLISHED (literature import)** by `isoperimetric-regions-in-the-cubic-torus-via-openai`. The theorem is due to
OpenAI, [*The Isoperimetric Conjecture for the Cubic Flat Three-Torus*](https://github.com/openai/math/tree/main/preprints/The-Isoperimetric-Conjecture-for-the-Cubic-Flat-Three-Torus-September-24-2026), 24 September 2026.

**In plain words.** Take a cube in which one comes in again on the opposite side when one leaves it. Which part of it has a given volume and the smallest surface? A small part should be a ball. A larger one is a tube that runs once through the cube, and a still larger one a slab between two parallel walls. For more than half of the volume one takes what such a part leaves over. Nothing
else can win.

**Statement.** Let `0 < V < 1` and `v = min(V, 1 - V)`. Among the subsets of `R^3/Z^3` with finite perimeter and volume `V` the smallest perimeter is

```text
min( (36 pi)^(1/3) v^(2/3), 2 (pi v)^(1/2), 2 ).
```

For `V <= 1/2` the minimizing sets are, up to isometries and null sets, exactly these: a ball if `V <= 4 pi/81`; a round tube about a shortest closed geodesic if `4 pi/81 <= V <= 1/pi`; a slab between two coordinate tori if `V >= 1/pi`. At `4 pi/81` and at `1/pi` both kinds occur. For `V > 1/2` they are the complements of the
sets for `1 - V`.

**History, as told in the paper.** The prediction is in work of Hauswirth, Perez, Romon and Ros. Hadwiger had half the volume for the cube, Morgan and Johnson very small volumes, and Acerbi, Fusco and Morini volumes near one half, the last two without ranges that reach the volumes where the shape changes. Milman had explicit ranges, for balls up to the volume `0.1205` (the end is `4 pi/81`, about `0.155`), and reduced the question about the smallest perimeter to the two volumes `4 pi/81` and `1/pi`, with a method of Hauswirth, Perez, Romon and Ros. What the proof uses about the possible shapes of a best surface is due to Ritore and Ros and to Hauswirth, Perez, Romon and Ros.

**What it gives us.** No page here depends on it yet.

**Not said.** Only the cubic torus is treated, not other flat tori.
