---
rg: 2
id: bernoulli-over-hyperlinear-groups-is-embeddable
kind: claim
title: For a hyperlinear group every Bernoulli crossed product with a Connes-embeddable base is Connes-embeddable
distinct_from:
  wreath-products-of-hyperlinear-are-hyperlinear: "That is the statement for groups; this is the statement for tracial von Neumann algebras, deduced from it."
  gkp-connes-embeddable-generalized-wreath-permanence: "That needs a sofic action on the index set; this needs amenable stabilizers instead."
  binary-free-and-ordinary-coset-wreaths-share-hyperlinearity: "Its item 3 gives the case of an abelian algebra M; this allows every Connes-embeddable M."
---
Let `H` be a countable hyperlinear group acting on a countable set `X` with amenable stabilizers, and let `(M, tau)` be a tracial von Neumann algebra
with separable predual that embeds, preserving the trace, into an ultrapower of the hyperfinite II_1 factor `R`. Let `H` act on the tensor
product `M^(X)` of copies of `M` indexed by `X`, taken with respect to `tau`, by permuting the factors. Then the crossed product of `M^(X)` by `H` embeds in an ultrapower of `R`.

In particular every Bernoulli action of a hyperlinear group is hyperlinear in the sense of Paunescu
(https://arxiv.org/abs/1002.0605, Definition 1.3): the crossed product of `L^infinity(Y^H)` by `H` is Connes-embeddable for every standard probability space `Y`. For abelian `M`
and a transitive action this was already on main.

**An open question in print.** Weichen Gao, *Relative embeddability of von Neumann algebras and amalgamated free products*, with an appendix by M. Junge and D. Gao (https://arxiv.org/abs/2012.07940v3), writes on p. 3, after Proposition 1.3,
that "apart from the case where `G` is either amenable or a free group, it is still open whether" the crossed product of `R^(G)` by `G`, for left multiplication, "is QWEP or not". The question returns on p. 31 in Problem 6.3, for a group that permutes any countable set. If the crossed product is QWEP, then
`G` is hyperlinear. So with this claim the answer to the question on p. 3 is: exactly when `G` is hyperlinear. For sofic `G` this follows already from the theorem of Hayes and Sale (https://arxiv.org/abs/1608.02610, Theorem 3(ii)),
applied to a lamp group with `L(A) = R`. For an arbitrary permutation action the crossed product need not be QWEP, even when `G` is residually finite: K. Zeng (https://arxiv.org/abs/2610.03424, Theorem 4.1); see also
`crossed-product-of-r-by-rf-group-not-embeddable`. The second case of Problem 6.3 is `poisson-crossed-product-over-hyperlinear-embeddable`.
