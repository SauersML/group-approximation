---
rg: 2
id: finite-extensions-of-cat0-groups-virtually-simple
kind: claim
title: A finite extension of a torsion-free CAT(0) group is virtually the group of a nonpositively curved simple complex of finite groups only if it splits over a subgroup of finite index
---

A complex of groups is **simple** if all its twisting elements are trivial. As in
`cat0-group-that-is-never-a-simple-complex-of-groups`, it is **nonpositively curved** if it
is developable and its development, with the given metric, is a complete CAT(0) space, and all
local groups are finite. "Virtually" means: for some subgroup of finite index.

**Theorem 1.** Let `Q` be a torsion-free group that acts properly and cocompactly by
isometries on a CAT(0) space `X`. Let `F` be a finite group and

`1 → F → E → Q → 1`

an extension. Then `E` is a CAT(0) group, and the following are equivalent:

- (a) the extension splits over some subgroup `Q'` of finite index in `Q`;
- (b) `E` is virtually torsion-free;
- (c) only the trivial element of `F` lies in all subgroups of finite index of `E`.

They follow from

- (d) `E` is virtually the fundamental group of a nonpositively curved simple complex of
  finite groups.

If `X` is a polyhedral complex with finitely many shapes of cells and `Q` acts by cellular
isometries, then (d) is equivalent to (a), (b) and (c).

So every extension of this kind in which a nontrivial element of `F` lies in all subgroups of
finite index answers the last question of Haglund's Problem 20 in Farb, Hruska and Thomas
(arXiv:0803.2484): "Is there a CAT(0) group Γ which is not virtually the fundamental group
of any (nonpositively curved) simple complex of groups?"

**Theorem 2 (a small example).** Let `P` be the set `Z[i] × Z/5` with the product

`(v,c)(w,d) = (v + w, c + d + ω(v,w))`, `ω(v,w) = Re v · Im w − Im v · Re w mod 5`,

and let

`Γ = < P, t | t ((2−i)w, c) t^{-1} = ((2+i)w, c) for all w ∈ Z[i], c ∈ Z/5 >`.

1. `Γ` acts properly and cocompactly on the product of the plane and the 10-regular tree.
2. The element `z = (0,1)` is central of order 5, and `Γ/<z>` is torsion-free.
3. `z` lies in every subgroup of finite index of `Γ`.

So no subgroup of finite index of `Γ` is the fundamental group of a nonpositively curved
simple complex of finite groups.

The quotient `Γ/<z>` is a group of Leary and Minasyan (*Commensurating HNN extensions:
nonpositive curvature and biautomaticity*, arXiv:1907.03515); they show that it acts
properly and cocompactly on the product of the plane and the 10-regular tree.

**What this changes.** The page `cat0-group-that-is-never-a-simple-complex-of-groups` answers
the same question with a different group. That group acts on a two-dimensional complex and
has no finite quotients, which `Γ` does not give: `Γ` has many finite quotients. But its proof
needs the simple groups of Burger and Mozes and a gluing theorem. Theorem 2 needs neither.
Its proof is one page long, and the Lean proof below uses the same group.

**An answer was within reach since 1984.** Raghunathan, *Torsion in cocompact lattices in coverings
of Spin(2,n)*, Math. Ann. 266 (1984), 403–419, proves this as the Main Theorem. Let `n` be odd (and
`n ≥ 3`), let `G` be the universal covering of `Spin(2,n)`, and let `π_1 ≅ Z` be the kernel of
`G → Spin(2,n)`. Then every lattice in `G` contains `8π_1`. The corrigendum, Math. Ann. 303 (1995),
575–578, replaces the proof of one assertion and says that all stated results are correct.

Take a cocompact lattice in `G` whose image in the adjoint group is torsion-free, and divide it by
`8mπ_1` with `m ≥ 2`. The group `π_1` has finite index in the centre of `G`, so this is an extension as
in Theorem 1. Here `X` is the symmetric space, and `F` is the part of the centre in the lattice,
modulo `8mπ_1`. The subgroup `8π_1/8mπ_1` of `F` has order `m`. It lies in all subgroups of finite
index, because their preimages in `G` are lattices too. So Theorem 1 and Raghunathan's theorem
together answer the question. We read the introduction of the paper and the whole corrigendum, not
the proof of the theorem.

More groups with the property that Theorem 1 asks for are in print. Toledo (*Projective varieties with
non-residually finite fundamental group*, Publ. Math. IHÉS 77 (1993)) writes on page 105
that Nori, and independently Catanese and Kollár, used the same theorem to get fundamental groups
of projective varieties in which the intersection of all subgroups of finite index is a finite
cyclic group. The step from (c) to (a) is standard too; for central extensions see Stover and
Toledo, arXiv:2105.12772. What we did not find in print is the link to Haglund's question, that is,
the step from (d), and the example in Theorem 2.

**What stays open here.** The negatively curved case: is there a torsion-free group `Q`, acting
properly and cocompactly on a CAT(-1) space, with a finite extension that splits over no
subgroup of finite index? Such an extension is a hyperbolic group that is not residually
finite. For hyperbolic groups in general see `hyperbolic-group-without-finite-quotients`.

## Lean

The answer to Haglund's last question with the group `Γ` of Theorem 2 is proved in Lean, in
the folder `GroupApproximation/HaglundCat0Group` (`HaglundCat0Group.main_result` in
`Solution.lean`). It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, and
it assumes no published theorem. It says that there is a CAT(0) group no subgroup of finite
index of which is isomorphic to the fundamental group of a simple complex of finite groups
with a CAT(0) development; the proof takes `Γ`. A CAT(0) development means here: the
fundamental group acts by isometries on a complete CAT(0) space, and the stabilizer of every
point lies in a conjugate of a local group.

Every nonpositively curved complex of groups with a complete development has this property.
This step is quoted from the theory of complexes of groups and is not proved in Lean. Theorem
1 in its general form is not in Lean either.

## Status

Proved in `finite-extensions-of-cat0-groups-virtually-simple-proof`. One AI reader redid all
calculations and found the proof correct, apart from one wrong theorem number in a citation. The
text around the theorems was then changed along the points of the reader, who has not read the
changed text. Web searches by us and by the reader found no earlier answer to Haglund's last
question; there was no citation index.
The use of a central extension of a Leary–Minasyan group comes from the Lean work of this
project on Haglund's question. The arithmetic of Theorem 2 was also checked by a small exact
computation. No human expert has checked this page.
