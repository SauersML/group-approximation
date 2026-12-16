---
rg: 2
id: sofic-radicals-are-read-off-automorphisms
kind: claim
root: true
title: "A countable group with trivial centre is the sofic radical of some countable group if and only if it is invisible inside some countable group of its own automorphisms"
artifacts:
  - notes/new-branches/shadow-of-a-group.md
distinct_from:
  visible-quotient-permanence-table: "That computes the invisible part of groups built from other groups. This asks which groups can be the invisible part."
  approximation-radical-calculus: "That is a calculus for the radical of the class MF. This is a question about sofic groups and about the radical as an abstract group."
---

**OPEN.** Main question of the programme "the shadow of a group".

**In plain words.** Which groups can be exactly the invisible part of a larger group, the part that disappears in every finite imitation?

**What an answer makes possible.** One could look at a piece of a group and say in advance whether finite models can ever lose it.

**Exact statement.** For a countable group `G` let `R(G)` be the sofic radical: the elements that every homomorphism from `G` to a sofic group kills. Let `R` be a countable group with trivial centre, and let `Inn(R)` be its group of inner automorphisms, which is a copy of `R`. Then the following are equivalent.

- (a) `R` is isomorphic to `R(G)` for some countable group `G`.
- (b) There is a countable group `Q` with `Inn(R) <= Q <= Aut(R)` and `Inn(R) <= R(Q)`.

Condition (b) speaks only about `R` and its automorphisms.

**What is proved.** Items 3 and 4 are in `when-a-normal-subgroup-can-be-hidden` and `rf-groups-that-are-whole-hidden-parts`, each checked by one AI reviewer; the others are short and not reviewed.
1. *(a) implies (b).* Let `R = R(G)` and let `C` be its centralizer in `G`. Since `R` has trivial centre, it embeds in `Q = G/C`, which acts faithfully on `R` by conjugation. A homomorphism from `Q` to a sofic group gives one from `G`, so it kills `R`.
2. *(b) implies (a) if `Q/Inn(R)` is sofic.* Then `R(Q)` is contained in `Inn(R)`, so it is equal to it, and `G = Q` works.
3. *A weaker question has a complete answer.* Some nontrivial element of `R` is invisible in some countable group in which `R` is normal if and only if some finitely generated group of automorphisms of `R` is not sofic.
4. *Finitely generated residually finite groups, with or without centre.* Such a group is the sofic radical of a countable group if and only if it is abelian. Then every finitely generated group of its automorphisms can occur as the action, for example `SL(d,Z)` on `Z^d`. So the symmetric group on three letters is always visible.
5. *Simple groups.* For an infinite simple group `R` condition (b) says that `Aut(R)` contains a finitely generated group that is not sofic. By the proof of item 3, `Inn(R)` meets `R(Q)` for some countable `Q` between `Inn(R)` and `Aut(R)`, and since it is simple it is contained in `R(Q)`. An example is the finitary alternating group of a countably infinite set. It is a sofic radical (`finitary-alternating-group-is-a-whole-hidden-part`).

6. *Finitely generated groups with trivial centre.* Some finitely generated infinite simple sofic group is a sofic radical, of a finitely generated group with residually finite quotient (`fg-simple-sofic-group-is-a-whole-hidden-part`, given a preprint). This was the first test of this page.
7. *A necessary condition.* If a finitely generated group is a sofic radical, all its finite quotients are abelian. So a finitely generated solvable group is a sofic radical if and only if it is abelian (`fg-hidden-parts-have-only-abelian-finite-quotients`).
8. *Another form of (a).* `R` is a sofic radical if and only if some countable group `G` has a surjection onto a countable group `Q` with `Inn(R) <= Q <= Aut(R)` that carries `R(G)` onto `Inn(R)` (`fg-hidden-parts-have-only-abelian-finite-quotients`, part 3). In (b) only `G = Q` is allowed, but `R(Q)` may be larger than `Inn(R)`.
9. *Finite quotients do not decide it.* If `R` is sofic with trivial centre and `Out(R)` is amenable, no element of `R` other than 1 is ever invisible. This holds for a certain finitely generated infinite simple amenable group. Brin's group `2V` is finitely generated, infinite and simple, too, and is its own sofic radical (`groups-with-amenable-outer-automorphisms-never-hide`). So the condition in item 7 is not sufficient for groups with trivial centre, not even for simple ones.

So what is open is (b) when `Q/Inn(R)` is not sofic.

**The centre matters.** Every finite cyclic group is a sofic radical (`hill-extensions-over-sl6z-are-nonsofic`, which depends on a preprint), and its automorphism group is finite. For groups with centre that are not finitely generated and residually finite we have no candidate for the answer.

**The next test.** Is there a countable group `R` with trivial centre that satisfies (b), but only with groups `Q` for which `Q/Inn(R)` is not sofic?

**Related.** Which part of a given group is invisible: `kun-thom-wreath-sofic-radical-is-fibre-parity-kernel`, `free-lamp-radical-is-free`. Every invisible element has a finite reason: `hyperlinear-radical-is-finitely-witnessed`.

**Who can use it.** Whoever studies an extension and wants to know which kernels can be hidden from finite models.

## Attempts

- **Pull back to a sofic quotient (2026-12-16).** *Idea.* Let `Q` be as in (b) and `O = Q/Inn(R)`, not sofic. Choose a sofic group `P` with a surjection to `O`, and let `G` be the group of pairs in `Q x P` with the same image in `O`. Then `G/R = P` is sofic, so `R(G) <= R`, and only `R <= R(G)` has to be shown.
  *Where it breaks.* `R` can become visible in `G`, and it does if `P` is chosen badly. Let `O_1` be an infinite simple group that is not sofic, `B` a nontrivial finite group, `Q = B * O_1`, and `R` the kernel of `Q -> B x O_1`, a free group of infinite rank. Its centralizer in `Q` is trivial, so `Q <= Aut(R)`. Every homomorphism from `Q` to a sofic group kills `O_1` and therefore `R`, so (b) holds for `Q`. Let `F` be a free group with a surjection to `O_1`, and `P = B x F`. Then `G` is the free wreath product of `B` and `F` over the action of `F` on the set `O_1`. All actions of free groups on sets are sofic (D. Gao, https://arxiv.org/abs/2402.17150), so `G` is sofic by `gkp-free-wreath-permanence`, and `R(G) = 1`. (This `R` is a sofic radical for another reason, see `free-lamp-radical-is-free`, so it is not a counterexample to the claim.)
  *What would revive it.* A sofic group `P` with a normal subgroup `K` such that the action of `P` on the set `P/K` is not sofic. We do not know one. In the known nonsofic actions of sofic groups the stabilizer is not normal. (The action is sofic if `P/K` is sofic, if `K` is amenable, or if `P` is free. Another agent of the project has a sketch, not checked, that it is not sofic if `K` is an infinite Kazhdan group and `P/K` has no nontrivial hyperlinear quotient. A sofic `P` of this kind is missing. This line is not continued.)
- **Embed in a finitely generated simple group (2026-12-16), for the first test.** *Idea.* By the lemma in `finitary-alternating-group-is-a-whole-hidden-part` it is enough to find a finitely generated simple sofic group `S`, a sofic group `Q` that acts on `S`, and a `Q`-invariant subgroup `V` of `S` such that `V x| Q` is not sofic. Then `S` is the sofic radical of `S x| Q`. There are candidates for the pair `(V, Q)`: the lamps and the acting group of a nonsofic wreath product of Kun and Thom, or `V = U/z(Z)` and `Q = SL_3(Z[1/2])^2`, where `U` is the unipotent part of the dyadic group in `dyadic-de-cornulier-thom-group-is-nonsofic`.
  *Where it breaks.* `V` has to be embedded in a finitely generated simple sofic group so that the action of `Q` extends. The embeddings into finitely generated simple groups that we looked at choose generators or an enumeration of `V`, and `Q` does not respect the choice. The finitary alternating group respects it, but is not finitely generated.
  *How it was solved the same day.* We still do not know such an embedding for `V` alone. But some finitely generated amenable group `N` contains `V`, and `Q` acts on it. For such `N` there is one: put lamps at the elements of a group made from `N`, and take the alternating full group of all lamp switches and shifts on all patterns. Nothing is chosen, so `Q` acts on it (`fg-simple-sofic-group-is-a-whole-hidden-part`).
