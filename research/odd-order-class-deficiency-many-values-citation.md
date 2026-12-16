---
rg: 2
id: odd-order-class-deficiency-many-values-citation
kind: route
title: "Import two registered Lean proofs on Kourovka 20.52 (not run by us) and multiply by a cyclic group"
target: odd-order-class-deficiency-many-values
requires: []
---
Citation import, at statement level. This route is as reliable as its source: two formal proofs that we have not run. The last step below has no Lean proof; Section 5 of Ben Avi's `NOTES.md` states it too.

**Sources.** `result` in [`Challenge.lean`](https://github.com/marcosmartinsalvador/conjecture-proofs-palomar/blob/cc2c9abe671ff1219cd8d573aeac3436ff1dd176/kourovka_20_52_class_deficiency/Challenge.lean) with the proof in [`Solution.lean`](https://github.com/marcosmartinsalvador/conjecture-proofs-palomar/blob/cc2c9abe671ff1219cd8d573aeac3436ff1dd176/kourovka_20_52_class_deficiency/Solution.lean), at commit `cc2c9abe671ff1219cd8d573aeac3436ff1dd176`, entry [PALOMAR-2026-11-27-000085](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000085&version=1). `Kourovka2052.kourovka_20_52_family` in [`palomar/Challenge.lean`](https://github.com/arielbenavi/kourovka-20-52/blob/29d3cf3cce924cdb346df8b1b1e88a5eb23417f3/palomar/Challenge.lean) with the proof in [`palomar/Solution.lean`](https://github.com/arielbenavi/kourovka-20-52/blob/29d3cf3cce924cdb346df8b1b1e88a5eb23417f3/palomar/Solution.lean), at commit `29d3cf3cce924cdb346df8b1b1e88a5eb23417f3`, entry [PALOMAR-2026-12-08-000062](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000062&version=1).

**From the Lean statements to the claim.**

- `Attained m` says: there is a finite group `G` of odd order with two elements that do not commute and `|G| = k(G) + 16 m`. `result` says that `Attained m` holds for every `m > 0` that is odd or for which `padicValNat 2 m`, the exponent of 2 in `m`, is odd.
- `kourovka_20_52_family` gives for every `r : ℕ` such a group with `|G| = k(G) + 16 · 2^(3^r - 1)`.
- *All `m` with `v(m) = 3^r - 1`.* Write `m = 2^(3^r - 1) a` with `a` odd, take `G` from the second theorem and let `C` be the cyclic group of order `a`. Then `|G × C| = a |G|` and `k(G × C) = a k(G)`, so `|G × C| - k(G × C) = 16m`; and `G × C` is non-abelian of odd order.
