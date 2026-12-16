# Which constructions keep groups sofic or hyperlinear: table of 2026-12-15

"Yes" means that the class is closed under the construction. "No" means that there is a counterexample. Most of the "no"
entries rest on unrefereed preprints of August to December 2026. Entries without a link to a claim were read in the cited
source and have no node of their own.

| Construction | Sofic | Hyperlinear |
|---|---|---|
| Subgroups, direct products, direct limits, free products | yes: `elek-szabo-sofic-permanence` | yes, standard |
| Amalgam or HNN extension over an amenable subgroup | yes: `elek-szabo-amalgams-over-amenable-subgroups-are-sofic`; Ciobanu--Holt--Rees, arXiv:1212.2739, Theorem 1.2 | yes: `amenable-edge-hnn-preserves-hyperlinearity`; Brown--Dykema--Jung for amalgams |
| Amalgam over a nonamenable subgroup, even with residually finite factors | no: `kt-pair-group-double-is-nonsofic` | no: `kt-doubles-are-mf-but-not-hyperlinear`, `hyperlinear-rf-gluing-permanence-fails` |
| Amalgam of two groups with amenable quotients that agree on the edge group, under conditions on the kernels | yes: `amalgams-with-retract-kernels-are-sofic` | yes, since sofic groups are hyperlinear |
| Cyclic amalgam of at least five groups along abelian subgroups, under similar conditions | yes: `long-cyclic-amalgams-are-sofic` | yes, since sofic groups are hyperlinear |
| Cyclic amalgam of at least five groups, glued groups may be nonabelian, if `A_3` and `A_5` are solvable, under similar conditions | yes: `cyclic-amalgams-with-solvable-edges-are-sofic` | yes, since sofic groups are hyperlinear |
| Graph product | yes: `graph-products-preserve-sofic-and-hyperlinear` | yes: same claim |
| Regular wreath product, sofic acting group | yes: `regular-wreath-over-sofic-group-permanence` | yes: same claim |
| Regular wreath product, acting group a central quotient of a sofic group | not in general, the acting group can be nonsofic: `central-cyclic-quotient-can-destroy-soficity` | yes: `wreath-over-central-quotient-is-hyperlinear` |
| Regular wreath product, any hyperlinear acting group | no, the acting group is a subgroup | yes: `wreath-products-of-hyperlinear-are-hyperlinear` |
| Unrestricted regular wreath product, amenable acting group | yes: Arzhantseva--Berlai--Finn-Sell--Glebsky, arXiv:1802.04688; `brude-sasyk-amenable-quotient-permanence` | yes: Brude--Sasyk, Theorem 1.1, same route |
| Unrestricted regular wreath product, residually finite acting group | no: `unrestricted-wreath-of-sofic-groups-can-be-nonsofic` | no: same claim |
| Generalized wreath product, amenable stabilizers | yes for a sofic acting group: `gkp-wreath-permanence-theorem` with arXiv:2408.15470, Theorem 1.7 | yes for every hyperlinear acting group: same claim |
| Generalized wreath product over a sofic action | yes: `gkp-wreath-permanence-theorem` | yes: `gkp-connes-embeddable-generalized-wreath-permanence` |
| Generalized wreath product over an arbitrary action, residually finite acting group | no: `kun-thom-nonsofic-wreath` | no: `kun-thom-wreath-family-is-not-hyperlinear` |
| Extension with amenable quotient | yes: `amenable-quotient-preserves-metric-approximability` | yes: same claim |
| Extension with amenable kernel and virtually free quotient | yes: over a free quotient it is a graph of groups with amenable edge groups; then use the row above | yes: `amenable-by-virtually-free-twisted-crossed-products-are-ce` |
| Semidirect product, finitely generated residually finite kernel | yes: `fg-rf-kernel-split-extensions-preserve-soficity` | yes: same claim |
| Semidirect product, finitely generated solvable kernel of derived length at most 2 | yes: same claim, with P. Hall's theorem | yes: same |
| Semidirect product, finitely generated solvable kernel of derived length 3, residually finite quotient | no: `fg-solvable-kernel-split-extension-can-be-nonsofic`, and over `Sp(2g,Z)`, `g >= 5`, `dl-three-kernels-over-sp2gz-contain-deligne` | OPEN; it contains the question whether Deligne's extensions are hyperlinear: `dl-three-kernels-over-sp2gz-contain-deligne` |
| Semidirect product, finitely generated solvable kernel of derived length at most 4, residually finite quotient | no: `fg-solvable-kernel-split-extension-nonhyperlinear` | no: same claim |
| Semidirect product, abelian kernel of infinite rank, residually finite quotient | no: `sofic-semidirect-product-closure-fails` | no: `fg-nonhyperlinear-free-abelian-by-rf-kazhdan` |
| Non-split extension with finite kernel | no, for a cyclic central kernel of any order `n >= 2`, with a residually finite quotient with property (T): `hill-extensions-over-sp10z-are-nonsofic`, given Section 2 of Thom's preprint arXiv:2612.24298 | OPEN |
| Quotient by a finite normal subgroup | yes: `sofic-quotients-by-finite-normal-subgroups-are-sofic` | yes: the algebra of the quotient is a corner of `L(G)` cut by a central projection |
| Quotient by a central subgroup | no, already for an infinite cyclic one: `central-cyclic-quotient-can-destroy-soficity` | yes: `central-quotients-preserve-hyperlinearity` |
| Quotient by a normal subgroup with property (T) | OPEN: `sofic-quotients-by-kazhdan-normal-subgroups-are-sofic` | not checked |

**A limit of the positive rows.** Monod's groups `G_n`, `n >= 9`, have only trivial maps to the groups that the usual constructions produce from amenable and residually finite ones: subgroups, products, extensions, limits, graph products, doubles, and graphs of groups with amenable edge groups (for even `n` with a condition on the edge groups); see `monod-groups-avoid-graphs-of-amenable-groups`. The two rows on quotients, by finite normal subgroups and by central subgroups, do not lead to `G_n` either: `quotients-do-not-lead-to-monod-groups`.

**The open hyperlinear entry for semidirect products.** Among finitely generated solvable kernels only derived length 3 is left. The
obstruction to soficity behind `fg-solvable-kernel-split-extension-can-be-nonsofic` gives nothing there, because its examples are hyperlinear. For the nonsofic examples over `Sp(2g,Z)` hyperlinearity is not known. The kernel in the known counterexample to
hyperlinearity has derived length 4 (see the review of its proof). A positive answer would be strong: every extension of a group of integer matrices by a countable abelian group embeds in such a semidirect product
(`abelian-extensions-embed-with-fg-solvable-kernel`), so all of Deligne's central extensions of `Sp(2g,Z)` would be hyperlinear. For `g = 8` the opposite has been announced (A. Dogon, in preparation, as reported in arXiv:2612.24298). The wreath product row was open in the first version of this table. It is now settled:
`wreath-products-of-hyperlinear-are-hyperlinear` needs no soficity of the acting group.

## Crossed products of the hyperfinite factor

Here `G` acts on the hyperfinite II_1 factor `R`, and the question is whether the crossed product is Connes-embeddable. This is Problem 6.3 of Weichen Gao, https://arxiv.org/abs/2012.07940v3.

| Action of a hyperlinear group `G` on `R` | Connes-embeddable crossed product |
|---|---|
| Any action, `G` amenable or free | yes: same paper, Example 4.3 for free groups |
| `G` permutes the tensor factors of `R^(X)`, amenable stabilizers | yes: `bernoulli-over-hyperlinear-groups-is-embeddable` |
| `G` acts on the Poisson algebra of `B(l^2(G))` through the regular representation | yes: `poisson-crossed-product-over-hyperlinear-embeddable` |
| An arbitrary action, `G` residually finite | not always: K. Zeng, arXiv:2610.03424, Theorem 4.1, for a group with property (T); more actions in `crossed-product-of-r-by-rf-group-not-embeddable` |
