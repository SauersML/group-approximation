---
rg: 2
id: pdn-groups-have-zero-first-l2-betti-number-proof
kind: route
title: Run OpenAI's argument on a Cayley complex with zero first homology and use the dendrite theorem for FP_2 groups
target: pdn-groups-have-zero-first-l2-betti-number
requires:
  - fp2-groups-acting-on-dendrites-split
---

Below, "the paper" is OpenAI, *The Singer conjecture in dimension four*, 25 September 2026, and all numbers of sections and statements are those of the paper.
"The preprint" is hexagon:2611.01043v1.

**Step 1. Duality groups have the listed properties.** Let `G` be a Poincare duality group of dimension `n >= 3`. It is of type `FP`, so it is torsion-free and of type `FP_2`. Let `k = F_2`. For every
subgroup `J`, duality and Shapiro's lemma give `H^i(G; k[G/J]) = H_(n-i)(J; k)`. The orientation character plays no role, because signs are trivial over `F_2`.
- With `J` trivial: `H^1(G; kG) = 0` and `H^2(G; kG) = 0`, because `n - 2 > 0`. The first one gives one end, since `G` is finitely generated and infinite.
- With `J` trivial or infinite cyclic: `H^1(G; k[G/J]) = 0`, because `n - 1 > 1`. By the proof of Lemma 2.6, which uses only a finite generating set, `G` does not split
  over `J`. In a torsion-free group every two-ended subgroup is infinite cyclic.

**Step 2. The complex.** Let `G` have the properties in the second statement of the claim. Write `G = F/N` with `F` free on a finite set. As `G` is of type `FP_2` over `Z`, the abelianization of
`N` is generated, as a `ZG`-module, by the classes of finitely many relators. New generators for initial words of these relators make all of them have length
at most three, and the property is kept. Let `C` be the 2-complex with vertex set `G`, the Cayley graph as its 1-skeleton, and one free orbit of 2-cells for each of these
relators. It is the complex of the paper, with one difference: it need not be simply connected, but

    H_1(C; Z) = 0,   hence   H^1(C; A) = 0 for every abelian group A.

`C` is connected and locally finite, `G` acts freely with finitely many orbits of cells, and each edge lies in a bounded number of 2-cells.

**Step 3. Where the paper uses that its complex is simply connected.** In four places, and each time `H_1(C; Z) = 0` is enough.
1. *Lemma 2.5* (one end) extends the chains of `C` to a free resolution. This needs exactness in degrees 0 and 1.
2. *Lemma 2.7* (a positive first L2-Betti number gives a function of finite energy that does not come from finitely supported ones) uses that a real 1-cocycle on
   `C` is a gradient, and again the resolution. In place of the universal cover of a finite complex one takes any contractible complex with a free action of `G`; Lemma 2.2 allows this.
3. *Lemma 3.1* (level sets are dually connected) uses that a real 1-cocycle on `C` has a potential.
4. *Proposition 5.3* (the boundary has zero first Cech cohomology mod 2) uses the resolution over `k`, and that a 1-cocycle on `C` with values in `k` has a potential.

In the other places in Sections 3 to 5 where the complex appears, only the bounds in Step 2 are used, namely in Lemmas 3.3, 4.1 and 5.1.

**Step 4. Where the paper uses a finite presentation of the group.** The preprint lists the direct uses of finite presentation in Sections 3 to 10 (its Table 1, property G1): 3.1, 3.3, 4.1, 5.3, 6.2, 6.4,
6.5 and 7.1. The first four are in Step 3. In 6.4, 6.5 and 7.1 the proofs use a finite generating set only. What is left is Lemma 6.2. It says that the dendritic quotient `D(B)` of
the boundary `B` is a point, and for this it cites Bowditch's Lemma 1.4, which is stated for finitely presented groups.

**Step 5. Lemma 6.2 without a finite presentation.** `D(B)` is a dendrite or a point, and the action of `G` on it is a convergence action (Proposition 6.1 (iii)). Every orbit in `B`
is dense by Proposition 4.5, and `B -> D(B)` is continuous, surjective and equivariant. So every orbit in `D(B)` is dense. `G` is also of type `FP_2` over `F_2`, since its relation module
mod 2 is a quotient of the integral one. If `D(B)` had more than one point, `G` would split over a trivial or infinite cyclic
subgroup, by `fp2-groups-acting-on-dendrites-split`. A group with one end does not split over the trivial subgroup, and a splitting over an infinite cyclic subgroup is excluded
by assumption. So `D(B)` is a point. The rest of the proof of Lemma 6.2 cites Theorem 6.1 of Bowditch's memoir on treelike structures, which is for finitely
generated groups.

So Sections 3 to 10 give a contradiction if the first L2-Betti number is positive, as in Theorem C of the preprint. QED

**What was read.** On 2026-12-16 we read Sections 2 to 6 of the paper and Section 7.1 for this question, and searched Sections 7 to 10 for the complex and for presentations. For
Sections 7 to 10 we rely on Table 1 of the preprint.
