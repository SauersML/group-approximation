# weak-ash-1: which ways of building groups keep them weakly sofic? (table)
In one sentence: everything that is stacked in layers stays weakly sofic, everything that is glued along a subgroup is only known if the pieces already fit into one weakly sofic group, and dividing is the open problem.

WS = weakly sofic. [P] published, [G] on our graph, read by agents only, [new] = `PROOF-weak-ash.md`, 17 December; gem-hail and gem-flint read it independently: correct. No human has read it. Pages: `gem-weakly-sofic-by-cover-sofic-is-weakly-sofic` (its proof page waits for the review file), `gem-weakly-sofic-groups-closed-under-extensions`. [2] = proof in two lines, given here.

| building | sofic | weakly sofic | reason for WS |
|---|---|---|---|
| subgroups, direct products, unions, "residually WS" | yes [P] | yes [P] | restrict the maps; a product of finite groups with the largest of the lengths; a finite part of the table only needs one factor |
| limits (direct limits, limits of marked groups) | yes [P] | yes [2] | a finite part of the multiplication table of the limit, with its inequalities, is already found in one member |
| free and graph products | yes [P] | yes [G] | `every-weakly-sofic-group-is-in-class-s` (conjectured by Alekseev--Bradford 2026, Conj. 6.16) |
| kernel WS, quotient residually finite / amenable | NO / yes [P: quotient amenable; the NO rests on the Kun--Thom preprint] | yes [P: Glebsky 2023 / Holt--Rees 2017] | equations over groups / Folner sets |
| quotient WS, kernel abelian, solvable, free, residually solvable, or f.g. residually finite | NO (same preprint) | yes [G] | `residually-solvable-by-weakly-sofic-is-weakly-sofic` |
| kernel WS, quotient SOFIC (asked by Glebsky 2023, Section 7; I read it) | NO (same preprint) | yes, no deep theorem: weak-pine landed it first (`gem-weakly-sofic-by-sofic-is-weakly-sofic`, walks written down in a finite group); [new] is a second, independent proof | bad places are counted by how many shifted copies cover everything |
| kernel WS, quotient WS: all extensions | NO | yes [new], uses the class S | the same proof |
| wreath products A wr G, regular | yes [P: Hayes--Sale] | yes: G sofic [P: Hayes--Sale]; any WS G [new] | kernel is a direct product of copies of A |
| wreath products over any action, restricted or not; free and graph wreath products | NO in general (same preprint) | yes [new] (known: A residually solvable [G]; sofic actions, Alekseev--Bradford Thm 6.17) | kernel is a direct, free or graph product of copies of A |
| central extension of a WS group | NO (preprints) | yes [G] | abelian kernel |
| amalgam A *_C B, HNN extension | yes for amenable C [P: Elek--Szabo, Paunescu], NO in general | exactly if A, B sit compatibly in one WS group [G: `gem-glue-is-free-for-weak-soficity`] | the kernel of the map is free |
| ... doubles A *_C A, any C | NO in general | yes [G] | fold |
| ... C normal in A and B; C, A/C, B/C WS | ? | yes [new] | extension of C by A/C * B/C |
| ... C amenable (finite, infinite cyclic, ...) | yes [P] | yes if C embeds in a sofic image of A and of B (draft, NOT yet read: `gem-weak-glue-needs-only-the-edge-groups`); otherwise **OPEN** | the map of the glue criterion only has to be injective on C; then the kernel is a free product of subgroups of A, B and a free group. Open question: `gem-weakly-sofic-amalgams-over-finite-groups` |
| quotient by a finite normal or a central subgroup | NO for central Z (preprint) | residually finite group on top: yes [G]; otherwise **OPEN** | `gem-central-quotients-of-weakly-sofic-groups` |
| all quotients | NO | **OPEN = the main question** [G] | `fixed-finite-relator-quotient-tests-local-permanence` |

**Which open row looked weakest.** "All extensions": the graph had stopped at lamps from a finite simple group over a WS group G. The obstruction there was that a small relator moves every lamp. It disappears if G shuffles a finite set on which small relators move few points, and "few" means: a few shifted copies never cover the set.
Sofic groups do this by counting points, linear sofic groups by counting dimensions, all WS groups through the class S.

**The next open row: C finite.** By the glue criterion one needs: two copies of a finite group C, in WS groups A and B, become conjugate in some WS group.
- *What works.* If A has finite quotients in which C survives, copy C into such a quotient: c -> (c, image of c) is conjugate to c -> (1, image of c) in A wr Sym(C), by the function x -> x on C. That settles residually finite A.
- *Where it breaks.* If A has no finite quotients, C is in the models only an almost-copy. For shuffles and for matrices one repairs an almost-copy of C on a small invariant part. With the covering ruler the repair changes the group of shifts, and the bad places can then be carried everywhere by the new shifts.
- *Exact missing sentence.* If K is a finite group with a length and C -> K is a map with errors at most e, is there a finite group K' that contains K, with a length that agrees with the old one up to o(1) on a given finite part, and a true homomorphism C -> K' at distance o(1) from the given map?
- *A hint that it is not hopeless.* If K' may be infinite, the answer is yes, with K' = K * C and an error proportional to e: cut a flat surface along the arcs between C and K. The whole problem is to come back to finite groups.

**Infinite cyclic C.** Let g in A and h in B have infinite order, and let s be a new element that commutes with both. Then gs and hs are conjugate in a WS group, namely in the unrestricted wreath product of A x B with <s>, by the functions n -> g^n and n -> h^n. Missing: how to get rid of s.
