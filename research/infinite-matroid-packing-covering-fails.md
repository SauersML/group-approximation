---
rg: 2
id: infinite-matroid-packing-covering-fails
kind: claim
title: "Two infinite matroids on one countable set can admit neither packing and covering nor intersection (OpenAI)"
---
**ESTABLISHED (literature import)** by `infinite-matroid-packing-covering-fails-via-openai`. The theorem is due to
OpenAI, [*A Counterexample to the Infinite Matroid Packing/Covering Conjecture*](https://github.com/openai/math/tree/main/preprints/A-Counterexample-to-the-Infinite-Matroid-Packing-Covering-Conjecture-September-24-2026), 24 September 2026.

**In plain words.** A matroid is an abstract notion of independence, as for vectors. For two finite matroids on one set there is always a
clean split: on one part one finds disjoint spanning sets, on the other part independent sets that cover everything. For infinite
matroids this was conjectured too. It fails, already on a countable set.

**Statement (in ZFC).** There are a countably infinite set `E` and two matroids `M_0`, `M_1` on `E` such that each is equal to its own dual, and
1. `E` is not the union of a set independent in `M_0` and a set independent in `M_1`;
2. there is no partition of `E` into a packing part and a covering part for the pair;
3. there is no set `J`, independent in both, with a partition `J = J_0 + J_1` such that the closure of `J_0` in `M_0` and the closure of
   `J_1` in `M_1` together are `E`.

So the packing/covering conjecture (Bowler and Carmesin) and the matroid intersection conjecture are false for infinite matroids in
general. The separate covering conjecture and packing conjecture of Bowler and Carmesin are false too (Corollary 7.1 of the
paper). Both matroids are infinite direct sums of copies of one uniform matroid that is equal to its dual, built in ZFC.

**History, as told in the paper.** Bowler and Carmesin showed that packing/covering and intersection are equivalent. Bowler and Geschke
had self-dual infinite uniform matroids under an additional axiom (Martin's axiom for countable orders). Whether
they exist in ZFC was open; the paper builds one. The original intersection conjecture, of Nash-Williams, is about finitary matroids. Joo
proved it on countable sets, and packing/covering on countable sets for direct sums of finitary and cofinitary matroids. Joo also proved
the intersection statement if one of the two is a direct sum of finitely many uniform matroids, and asked about two arbitrary direct
sums of uniform matroids on a countable set. The example answers this with no.

**What it gives us.** No page here depends on it yet. Warning for arguments that pass from finite to infinite matroids: the
intersection theorem does not survive in general. (The exchange of single elements between bases does; it is part of the axioms.)

**Not said.** The matroids are neither finitary nor cofinitary. The conjecture of Nash-Williams, for finitary matroids, is not touched.
