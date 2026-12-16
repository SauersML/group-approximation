---
rg: 2
id: sofic-radicals-are-read-off-automorphisms
kind: claim
root: true
title: "A countable group with trivial centre is the sofic radical of some countable group if and only if it is invisible inside some countable group of its own automorphisms"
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

**What is easy** (short arguments, not reviewed).
- *(a) implies (b).* Let `R = R(G)` and let `C` be its centralizer in `G`. Since `R` has trivial centre, it embeds in `Q = G/C`, which acts faithfully on `R` by conjugation. A homomorphism from `Q` to a sofic group gives one from `G`, so it kills `R`.
- *(b) implies (a) if `Q/Inn(R)` is sofic.* Then `R(Q)` is contained in `Inn(R)`, so it is equal to it, and `G = Q` works.
- *A consequence of the first point.* A finitely generated residually finite group `R` with trivial centre is never a sofic radical, unless it is trivial. For then `Aut(R)` is residually finite (Baumslag), so every countable subgroup of it is sofic. For example, the symmetric group on three letters is always visible.

So what is open is (b) when `Q/Inn(R)` is not sofic.

**The centre matters.** Every finite cyclic group is a sofic radical: `Z/n` is the invisible part of a central extension of a finite-index subgroup of `SL(6,Z)` (`hill-extensions-over-sl6z-are-nonsofic`, which depends on a preprint). Its automorphism group is finite. For groups with centre we have no candidate for the answer.

**Related.** Which part of a given group is invisible: `kun-thom-wreath-sofic-radical-is-fibre-parity-kernel`, `free-lamp-radical-is-free`. Every invisible element has a finite reason: `hyperlinear-radical-is-finitely-witnessed`.

**Who can use it.** Whoever studies an extension and wants to know which kernels can be hidden from finite models.
