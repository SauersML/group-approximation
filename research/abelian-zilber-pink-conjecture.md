---
rg: 2
id: abelian-zilber-pink-conjecture
kind: claim
title: "Inside an abelian variety a subvariety has only finitely many largest intersections that are bigger than expected (OpenAI)"
---
**ESTABLISHED (literature import)** by `abelian-zilber-pink-conjecture-via-openai`. The theorem is due to
OpenAI, [*The abelian Zilber–Pink conjecture*](https://github.com/openai/math/tree/main/preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026), 24 September 2026.

**In plain words.** Two surfaces in space usually meet in a curve; dimensions tell what to expect. In an abelian variety (a group whose
elements are the points of a compact algebraic set) one can cut a given shape with all the subgroups, moved by points of finite order.
There are infinitely many of these. Still, the cuts that come out larger than expected all lie in finitely many of them.

**Statement.** Let `A` be an abelian variety over a number field and `X` an irreducible closed subvariety, over the algebraic closure. A
torsion coset is a translate of an abelian subvariety by a point of finite order. Let `S` be the smallest torsion coset that
contains `X`. For a torsion coset `T` in `S`, a component `Y` of the intersection of `X` and `T` is called atypical if
`dim Y > dim X + dim T - dim S`. Then:
1. `X` has only finitely many atypical subvarieties that are maximal under inclusion.
2. If `X` lies in no proper torsion coset, then the points of `X` that lie in torsion cosets of codimension at least `dim X + 1` are not
   Zariski dense in `X`.
3. Let `G` be a subgroup of finite rank of the group of points over the algebraic numbers, and let `X` be contained in no translate of a proper
   algebraic subgroup. Then part 2 also holds with the torsion cosets moved by all elements of `G`. If `X` is a curve, the set is finite.

**History, as told in the paper.** The conjecture goes back to Zilber and Pink. The case of points of finite order is the theorem of Raynaud (Manin--Mumford). For
curves it was known: in powers of a CM elliptic curve by Viada and by Remond and Viada, in all abelian varieties over number fields by Habegger and
Pila, and in semiabelian varieties by Barroero, Kuehne and Schmidt. In higher dimension there were results under conditions on quotients or heights
(Remond, Habegger, Viada, Habegger and Pila). That there are only finitely many maximal atypical subvarieties was known for those of codimension one in `X` (Habegger and Pila), and
for all of them if `X` has codimension two in a power of an elliptic curve and lies in no proper torsion coset (Checcoli, Veneziano and Viada; Hubschmid and Viada). The step from part 2 to part 1 is a reduction of Barroero and Dill.

**What it gives us.** No page here depends on it yet.

**Not said.** The paper gives no bound for the number of maximal atypical subvarieties. It treats abelian varieties over the algebraic numbers,
not semiabelian or Shimura varieties.

**Our remark on the complex numbers.** By the abstract of Barroero and Dill, *On the Zilber--Pink conjecture for complex abelian varieties*, Ann. Sci. Ecole Norm. Sup. 55 (2022),
261--282, [arXiv:1909.01271](https://arxiv.org/abs/1909.01271), the conjecture for abelian varieties over any field of characteristic zero follows from the case of the algebraic
numbers. So with the theorem above it holds for all complex abelian varieties. The OpenAI paper states only its own case, and we have not read the proof of Barroero and Dill.
