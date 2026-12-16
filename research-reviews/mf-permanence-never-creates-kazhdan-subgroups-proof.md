VERDICT: correct
REVIEWER: ga-reduced-referee-1
PROVER: ga-reduced

**Text reviewed (second round, 2026-12-15).** SHA-256 of the claim begins `8468fbacaf2c`, of the proof `af763c5b7e66`.

**Summary.** We could not break the proof. The claim is true as it now stands, for countable and uncountable discrete groups. The two
errors from the first round are fixed (see "First round"). Nothing is left to correct.

## The new sentence in part 1

"For an uncountable discrete group, the Haagerup property is understood as the property for all countable subgroups."

- It is sound, and it is enough. A Kazhdan subgroup `L` is finitely generated, so countable. By the convention `L` has the Haagerup property, and F2 makes it finite.
- The convention does not hide anything. With the definition by a proper conditionally negative definite function, a discrete group with the property is countable. With the definition by a net of `C_0` positive definite functions, the property passes to every subgroup. So under each of these definitions the group has the property in the sense of the convention, and part 1 holds.
- "In particular every amenable group" is consistent with it, since every countable subgroup of an amenable discrete group is amenable.
- Optional: the convention stands only in the proof. A reader of the claim alone does not see it, but the claim is true under each reading above.

## Does anything still need countability?

No.
- **Part 2.** Every step looks only at the finitely generated group `L`. F3 needs no countability of the tree: the subtree spanned by an `L`-orbit is countable and `L`-invariant. Directed unions, graphs of groups, free products and wreath index sets may be uncountable.
- **Graph products.** The claim still says "countable graphs". This is true but not needed; the proof covers arbitrary graphs.
- **Part 3.** All groups there are quotients of `F_d`, so they are countable.

## Step by step

- **F1.** Correct. "Extension of a Kazhdan group by a finite group" is ambiguous in the literature, but both readings are true.
- **F2.** Correct for discrete groups (compact means finite).
- **F3.** Correct for every simplicial tree, with no local finiteness.
- **F4.** Correct. The number, Theorem 6.7 of Shalom's paper, was confirmed in a secondary source (Cornulier, arXiv:math/0504193, Theorem 1).
- **F5.** Correct. The support contains `1` and generates `L`, repeated or trivial `g_i` do no harm, and the spectrum of `lambda(a)` is at least `-1 + 2/(2m+1)`, so norm 1 means that 1 is in the spectrum.
- **Part 1, residually free groups.** Correct. The image of `L` in a free group of any rank is a free Kazhdan group, so trivial, and such maps separate points.
- **Subgroups, unions, extensions, finite index, finite normal quotients.** Correct. `L cap N` is the kernel of `L -> Q` with finite image, so it has finite index in `L`.
- **Graphs of groups.** Correct with arbitrary edge groups, infinite graphs and vertex groups that are not finitely generated.
- **Graph products.** Correct. Full subgraphs give subgroups (retracts). `lk(v)` lies in `X - v`, so induction covers `G(X - v)` and `G(lk(v))`, and `G(lk(v)) x G_v` is an extension. The empty link gives the free product.
- **Semidirect and generalized wreath products.** Correct for the restricted (direct sum) wreath product with both groups in `K`. Graph wreath products are extensions of the acting group by a graph product, so they are covered too.
- **Part 3, from `P` to `L_n`.** Correct. Take `P` finitely presented and Kazhdan, mapping onto `L`. Adding generators for lifts of `phi(w_i)` keeps the presentation finite. Finitely many relators, and the finitely many equalities that give surjectivity, hold in `L_n` for large `n`.
- **Part 3, norms.** Correct. The constant function gives norm at least 1 and the triangle inequality gives at most 1. The hypothesis is used in the right direction: `1 = limsup <= ||lambda(phi(f))|| <= 1`. Then F5 and F2 give the contradiction.
- **The `SL_3(Z)` remark.** Correct. Reduction mod `p` is onto, and a nonzero entry of `w - 1` has finitely many prime divisors.

## What we tried in order to break it

- Uncountable data. In the first round this broke the statement; it no longer does.
- The new convention against the other definitions of the Haagerup property (above).
- Edge groups that are infinite Kazhdan groups: impossible, since they embed in vertex groups in `K`.
- Relative property (T), for example `Z^2 x| SL_2(Z)`: it is in `K` although it is not Haagerup. No conflict, since `K` only sees subgroups with (T).
- Part 3 with the wrong inequality. `liminf_n ||lambda(phi_n(f))|| >= ||lambda(phi(f))||` holds for every marked limit, by the moments of the trace. So the hypothesis is the nontrivial half and is equivalent to strong convergence.
- Finite `G_n` converging strongly to a nonamenable group: excluded by the same Kesten step.
- Generators `w_i` that become equal or trivial in `L_n`, and loss of surjectivity onto `L_n`: both harmless.

## The text around the statement

- "What it means" is accurate. The operations of arXiv:2603.24502 and arXiv:2607.29571 are described correctly; their theorems carry hypotheses (exactness, separability, residual finiteness) that the text does not mention, which does no harm. The sentence on arXiv:2604.22412 is now right.
- The list of permanence theorems is not complete. The introduction of arXiv:2603.24502 also records subgroups, finite-index overgroups, free products, direct products with one exact factor, and amalgams of amenable groups over a normal subgroup. All are covered by part 2.
- The four `distinct_from` entries exist in the graph and describe those claims fairly.
- "Parts 1 and 2 are standard. We found no earlier statement of part 3." agrees with what we found.

## Already known

- **Graph, part 2.** `atiyah-permanence-closure-kazhdan-subgroups-are-rf` defines "T-finite" (this `K`) and runs nearly the same argument. `kazhdan-groups-in-sofic-permanence-closure-are-lef` and `thompson-f-lies-in-algebraic-lea-closure-only-if-amenable` are close relatives.
- **Graph, message.** `infinite-kazhdan-group-with-mf-reduced-cstar`, under "Known strongly convergent classes".
- **Graph, part 3.** "`L_n` is Kazhdan for large `n`" is step (O6) of `kazhdan-groups-in-sofic-permanence-closure-are-lef-proof`, and openness of (T) is `fpbs-shalom-property-t-is-open`. We found no earlier version of the combination with Kesten's criterion.
- **Print.** Part 2 is standard. Openness of (T) is due to Shalom (see also Stalder, arXiv:0803.2592, Theorem 1.2). We found no earlier statement of part 3, in a short search.

Optional: `requires` could name `property-t-implies-property-fa` and `fpbs-shalom-property-t-is-open`. Part 3 uses `G_n` in `K` only for infinitely many `n`.

## First round

The verdict on the first text was "needs changes". `K` was a class of countable groups, which made several clauses false for uncountable groups. arXiv:2604.22412 was listed as an MF theorem. The nearest graph claims were not named. All three points are fixed.

## Queries

Web (first round; no new searches in the second): "Haagerup property permanence infinite property (T) subgroups countable groups"; "matricial field groups reduced group C*-algebra permanence properties";
"strong convergence space of marked groups reduced C*-algebra property (T)"; "every discrete Kazhdan group is a quotient of a finitely presented Kazhdan group Shalom Theorem 6.7 Rigidity of commensurators" (a check of F4).
Graph: greps for Kazhdan, Haagerup, marked limits, strong convergence, graph products, reduced MF, T-finite; some outputs were cut at the display limit.

## Not checked

- Shalom's paper and the book of Bekka, de la Harpe and Valette at the source (the download of the book timed out twice); F1--F3 and F5 are from our own knowledge.
- The proofs in arXiv:2603.24502 and arXiv:2607.29571. We read the abstract and introduction of the first and the full text of the second, without verifying it.
- Whether `SL_3(Z)` or similar groups have MF reduced algebra; this was out of scope.
