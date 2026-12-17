# gem-lichen-5: which known groups have cheap copies?
STATUS: table complete for the candidates asked for. Two rows are new and on main as open claims (read only by me): Röver-Nekrashevych groups, Leavitt path algebras.
The other rows rest on pages of main or on papers; "opened" says what I read myself.

**What is asked.** *Rooms*: a crew A, a mirror sigma, and arbitrarily many movers p_k, so that each room k has a crew A_k of the same kind inside A and p_j does not disturb room k. *Cheap*: one order for N rooms
costs less than e sqrt(N) letters, for every e > 0 and suitable N. Rooms and cheap together: finite matrices see A as commutative (cards/PROOF-gem-pulley.md, no reader yet; with a central sign: gem-cheap-copies-and-a-hidden-switch, proved).

| Group | Rooms | Cheap | Imitated on average / by shuffles | MF | Exact reason |
|---|---|---|---|---|---|
| Thompson's V | yes | **no**, N copies cost about N | yes (sofic, by a preprint) | open here | exact-copying-prices-of-v-and-2v |
| **Brin's nV, n >= 2** | yes | **yes**, 2^k rooms for about k letters | no | no | 2V sits in nV (brin-thompson-nv-embeds-in-mv). A = what lives in one half |
| **Full groups, two paradoxical directions** | yes | **yes** | no | no | they contain 2V (product-full-groups-contain-two-tapes) |
| Full groups of Z^d | - | can cost only N^(1/d) | yes, sofic | - | invariant measure and amenable orbits (amenable-orbit-full-group-subgroups-are-sofic). So cheap copies alone are harmless |
| **Röver-Nekrashevych, 82 marked letters** | yes | **yes**, 82^L rooms for 9^L letters | **no (new)** | no | gem-rover-nekrashevych-group-that-is-not-hyperlinear. Contains no 2V. From 3 marked letters on by a second proof |
| Röver's group; all G amenable or of subexponential activity | - | - | yes, sofic | - | amenable-self-similar-rn-groups-are-sofic, subexponential-activity-rn-groups-are-sofic |
| Neretin's group, degree >= 10, without topology | yes | by the second proof, not by price | no (new) | no | contains the group two rows above, or its glued subgroup |
| **Units of L_K(E), two cycles meet** | **yes** (contain V) | **not known** | no | no | rooms: gem-units-of-leavitt-path-algebras-dichotomy. Not imitable: properly-infinite-rings-have-nonhyperlinear-units, by other tools |
| **Units of L_K(E), no two cycles meet** | **no rooms at all** | - | open | open | every f.g. subgroup other than 1 has a finite quotient other than 1 (same page). Opened: arXiv:1401.2140 |
| Units of L tensor L | yes | yes | no | no | contain 2V (leavitt-square-units-have-no-unitary-or-rank-models) |
| **Aut(F_infinity)**, GL(V), U(l^2), Homeo(Cantor), Sym(N) | yes | **yes**, one order for infinitely many rooms | no | no | contain Sym(N), so the hotel of eight permutations, and 2V for MF |
| Aut(F_n), Out(F_n) | no | - | yes | yes | residually finite (Baumslag; Grossman) |
| Finitary automorphisms of F_infinity, and what is amenable on top of them | - | - | yes, sofic | - | increasing union of residually finite groups; sofic by amenable is sofic (Elek-Szabo) |
| Map of an infinite graph | yes | yes | no | no | contains Sym(N) as soon as the graph has infinite type (infinite-graphs-finite-type-or-everything) |
| **Map(S), S infinite genus, no planar ends, self-similar ends** | yes | **yes** | no | no | contains every countable group, so the hotel. Opened: arXiv:2007.01982, Theorem 6.2(1) |
| Map(S), other S of infinite type | not decided | not decided | no | - | mapping-class-groups-imitable-iff-finite-type, through a left-orderable group. Often torsion-free, so crews of order two do not exist |
| Map(S), S finite type | no | - | yes | yes | residually finite (Grossman) |
| Interval exchanges | - | - | yes, sofic | - | opened: arXiv:1101.5909, Corollary 7.3 |
| Linear groups over a field | **no rooms** | - | yes | - | N nonabelian commuting crews make the commuting matrices N times smaller; at most n^2 of them |

"-" in the columns Rooms and Cheap: not needed, as the group can be imitated; the theorem then says that they are not both there.

**Three lessons.**
1. *Two independent directions are not necessary.* In V_X(G) there is only one direction, the depth of the word. The second hand is a tree automorphism that works at many places at once and never contracts anything.
   That is why it escapes the linear price of local-similarity-groups-pay-linear-copying-cost, which needs an attracting point.
2. *Rooms alone are common and harmless in shuffles* (V). *Cheap copies alone are harmless* (Z^d, d >= 3). Every known group that has both dies.
3. *The simplest example is still Sym(N).* For a paper: Sym(N), then 2V as the finitely presented one. V_X(G) is the example that shows that the theorem gives more than "contains 2V".

**MF and the sign.** For average errors no sign is needed. For the worst-case norm there are two ways.
- *Finitely generated and simple* (2V, nV, [V_X(G), V_X(G)]), or containing such a group (all others marked "no"): no sign is needed (total-collapse-holds-for-every-matrix-ideal).
- *With a sign, in our own proof.* **The Pauli group of infinitely many qubits.** Its elements: rearrange the qubits in any way, flip finitely many (F), change the sign if the number of lit ones in a set J is odd (J any set), change the sign.
  This is a central extension of (finite sets x all sets) x| Sym(N) by c = -1, with X_F Z_J = (-1)^|F n J| Z_J X_F. All ten moves of the hotel are in it, by their definition. So c -> 1 in every imitation, in the worst-case norm and on average,
  by PROOF-gem-lichen-2 as it stands. For finitely many qubits it is a group of matrices with c = -1. *So: finitely many qubits are matrices, infinitely many with all their permutations and parities are not even nearly so.*
- *No sign over Sym(N) or nV themselves.* A perfect group whose second homology is zero has no central extensions other than products. Both kinds are acyclic (Sym(N): de la Harpe-McDuff; nV: arXiv:2408.08081, Theorem 6.34; read in search excerpts only). So the sign has to come from lamps.

**Corrections to what I had thought.** (1) "Map(S) of infinite type: yes" is true in our sense only for the surfaces in the table. (2) Leavitt path algebras are not a clear yes: they contain V, and V pays the full price. A copying rule that treats all ring elements alike
needs at least about N letters, since its linear part has tensor rank N; whether a rule for the finitely many generators can be cheaper I do not know.

**Open and worth a try.** The price of N copies in GL_3 of L_K(1,2). By the rule above everything hangs on one element: "rotate the first k+1 letters", 2^k = N. In V it costs at least about N. In GL_3?
