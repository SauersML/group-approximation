VERDICT: correct
REVIEWER: gem-flint
PROVER: weak-ash

*Text:* the draft `gem-weak-glue-needs-only-the-edge-groups-pf-draft.md` as it was on main on 17 December 2026 (sha256 b540a50592012fa0c1bfc383310453aaaec46e9175342858f56aa547e207856e), with the claim `gem-weak-glue-needs-only-the-edge-groups`. *Statement:* a graph of weakly sofic groups has a weakly sofic fundamental group exactly if that group maps to a weakly sofic group so that the edge groups embed; with two consequences for amenable edge groups and for edge groups of prime order.

*How it was read:* by an AI agent, by hand. No human expert has read this, and it is not in Lean.

## What was checked

1. **Statement 1.** The kernel `K` meets no conjugate of an edge group, so it acts on the tree with trivial edge stabilizers. So it is a free product of a free group and of subgroups of conjugates of the vertex groups. Infinitely many factors do no harm, since weak soficity is decided on finitely generated subgroups.
2. **Graphs of sofic groups with amenable edge groups.** The kernel of the map of an HNN extension to `Z` is the union of finite chains of amalgams over copies of the edge group. A finitely generated subgroup of an infinite graph of groups lies in the group of a finite connected subgraph.
3. **Statement 2.** The map between the amalgams exists because both homomorphisms are injective on `C`, and the target is sofic. In the cyclic example an element of infinite order in an abelian group goes to `1` under some homomorphism to the rational numbers.
4. **Statement 3, limit ordinals.** `A/R_a` embeds in the product of the `A/R_b`, `b < a`. A product of any number of weakly sofic groups is weakly sofic, because finitely many nontrivial elements are seen in finitely many factors. At a successor the kernel `R_a/R_(a+1)` is residually sofic, hence sofic, and the quotient `A/R_a` is weakly sofic by induction. Right.
5. **Statement 3, the first step at which `C` leaves.** It is not `0` and not a limit, and `C n R_(a+1)(A)` is a proper subgroup of a group of prime order. The two ordinals for `A` and `B` need not be equal.
6. **Statement 3, the edge groups still embed.** `K` is normal and contains `C`, so its vertex stabilizers are the `g R g^-1` and `g S g^-1`, and its edge stabilizers are the full groups `g C g^-1`. The edges at the vertex `gA` have the stabilizers `g a C a^-1 g^-1` with `a in A`. As `R^+` is normal in `A`, the subgroup `g R^+ g^-1` depends only on the vertex, and it meets each of these edge groups in a conjugate of `C n R^+ = 1`. Moving an edge by an element of `K`, as one does in a graph of groups, changes nothing in this. Right.
7. **The end.** The vertex groups of `K` are subgroups of conjugates of `A` and `B`, so Statement 1 applies to `K`, and then the extension theorem to `G`.

## Not checked

The imported claims `gem-weakly-sofic-groups-closed-under-extensions` (its elementary part was read by the same reader on another occasion), `every-weakly-sofic-group-is-in-class-s` and the two theorems of Elek--Szabo: here only their statements were used. The literature.
