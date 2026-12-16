---
rg: 2
id: peelable-tiles-survive-random-sections
kind: claim
title: A tile that can be peeled off every finite set stays a tile in quotients that have random sections with few errors
---
**Definitions.** Let H be a group. A finite set T ⊂ H is a *tile* if H is a disjoint union of left translates cT. Let T = F ∪ Z with Z = {z_1, …, z_k}, k ≥ 1, and put

Q_i = (z_i⁻¹T \ {1}) · T⁻¹ · Z, for i = 1, …, k.

An element x of a finite set B ⊂ H is *free in B* if for some i the set xQ_i contains no element of B except possibly x. For κ > 0 the pair (F, Z) is *κ-peelable* if every nonempty finite set B ⊂ H has at least κ|B| free elements.

Let A be a finite symmetric generating set of H and π : H → Ḡ a surjective homomorphism. A *random section* of π with error η is a random map s : Ḡ → H with π(s(g)) = g for all g, such that for each g in Ḡ and a in A the probability of s(gπ(a)) ≠ s(g)a is at most η. No invariance is assumed.

**Statement.**

1. (Peeling.) If every nonempty finite subset of H has a free element, then T = F ∪ Z is a tile of H.
2. (Transfer.) Suppose that (F, Z) is κ-peelable in H, and that π : H → Ḡ has a random section with error η, where η · Σ |q| < κ; the sum is over the elements q ≠ 1 of Q_1 ∪ … ∪ Q_k, and |q| is the word length. Then π(T) is a tile of Ḡ.
3. (Composition.) If H → H' and H' → H'' have random sections with errors η and η', for A and its image, then the composition has a random section with error η + η'.

**Why it is useful.** Part 1 is about finite sets only. It needs no element of infinite order, unlike `ping-pong-tile-lemma`, see `ping-pong-tiles-exclude-torsion-and-amenability`.
