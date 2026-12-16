---
rg: 2
id: fpbs-fixed-price-countable-from-finitely-generated
kind: claim
title: Fixed price for all finitely generated groups would give it for all countably infinite groups
artifacts:
  - research/artifacts/fpbs/docs/fixed-price-conditional-traffic.md
  - research/artifacts/fpbs/docs/fixed-price-reuse-compression.md
  - research/artifacts/fpbs/docs/fixed-price-countable-passage.md
  - experiments/malnormal-stage-absorption-2026-09-17/absorb.py
  - experiments/malnormal-stage-absorption-2026-09-17/results.txt
---

**TRUE, BUT EMPTY (2026-12-16)**, by `fpbs-fixed-price-countable-from-finitely-generated-empty`. The assumption "every infinite finitely generated group has fixed price" is false (OpenAI, 5 October 2026, not refereed; `fpbs-rank-100-amalgam-has-no-fixed-price`). So the implication holds for a trivial reason and says nothing about any group. Do not use it as a result. What is left of the idea, and open: can one pass from the finitely generated subgroups of *one* group to that group? The text below was written while the assumption was open.

**Statement.** Assume every infinite finitely generated group has fixed price. Prove that every countably infinite group does. The original finite-routing arguments use finitely many generator demands. Section 9 of the conditional-traffic artifact now extends the variational identities to arbitrary countable groups when the base action has finite cost, by explicitly paying a generating graphing's unprocessed tail. It does not produce vanishing defect from the finitely generated Fixed Price hypothesis, or handle a finite-cost source over an infinite-cost base. No route establishes the passage.

## Attempts

Exhaust Gamma by finitely generated subgroups Gamma_n. Under the hypothesis,
the restriction to Gamma_n has an action-independent cost c_n. Its orbit
relations exhaust the full action relation, so the definition of pseudocost
gives only the shared upper bound

    PC(R_alpha) <= liminf_n c_n.

It does not show equality with this particular bound, or equality between
the pseudocosts of two actions. This remains a gap even if cost and pseudocost
are assumed equal. For the cost-one case, the increasing-union argument is
already used in `fpbs-amen2-case-split-countable-exhaustion-proof`.

**Source correction, September 10, 2026.** In
[Tucker-Drob, arXiv:1211.6395](https://arxiv.org/pdf/1211.6395), Proposition
6.7 gives the exhaustion inequalities, and Corollary 6.8 gives C=PC for
finite-cost or treeable relations, as well as PC=1 iff C=1. Corollary 6.5,
previously cited here, instead concerns upper semicontinuity for finitely
generated groups. Question 7.6 asks whether PC<C can occur at all; the earlier
wording must not be read as asserting a known strict example. No source
checked supplies the universal passage claimed by this node.

The exhaustion bound can be arbitrarily loose even for known fixed-price
groups. Take Gamma_n=F_(4^n) x (Z/2Z)^n, nested by the free-factor and
coordinate inclusions. Their fixed prices are
1+(4^n-1)/2^n, which diverge, while their union is
F_infinity x direct-sum_N(Z/2Z), of fixed price one because it has an
infinite amenable normal subgroup. For the finite-stage values, choose
trees on the orbits of the finite factor and one free-generator bridge
from each block representative. The quotient is a free-group tree, so
the resulting graphing is a generating treeing of cost
1-2^(-n)+4^n 2^(-n), and treeings attain cost. This avoids assuming
finite-index multiplicativity for a specified arbitrary action.
This is the explicit pattern
in [Gaboriau's lectures, Exercise 2.60(1)](https://perso.ens-lyon.fr/gaboriau/Travaux-Publi/ME-Cost-L2-Lectures/ME-Cost-L2-lectures.pdf),
not a new example. It rules out identifying cost with the liminf of the
costs of an arbitrary finitely generated subgroup exhaustion.

The extended traffic theorem identifies two remaining requirements for
the universal objective: obtain simultaneous near-optimal budget and
vanishing defect for every finite-cost base factor, and exclude finite-cost
extensions of infinite-cost free bases. The first would equate all finite
action costs via product projections. The second would exclude mixed
finite/infinite action costs. Neither follows here from the hypothesis
of this node, and neither is asserted proved.

**Countable passage audit, September 12, 2026.** Details and proofs are in
`research/artifacts/fpbs/docs/fixed-price-countable-passage.md`. Every tool
used was re-read from source:
- Tucker-Drob arXiv:1211.6395, Sections 6 and 7;
- Abert-Weiss arXiv:1103.1063;
- Burton-Kechris arXiv:1611.07921, Section 7.1;
- Gaboriau's Cout paper and his lecture notes of October 3, 2025.

The results:

- **Unconditional criterion.** A countably infinite Gamma has fixed price iff
  C(Gamma) = infinity, or C(s_Gamma) = C(Gamma) < infinity and every free
  action has finite cost.
  - The proof uses Abert-Weiss, Tucker-Drob Corollaries 6.8 and 6.20, and
    Proposition 6.26(1).
  - Suppose C(s_Gamma) = C(Gamma) < infinity. Then a free action of infinite
    cost gives, on its own orbit relation, a positive answer to Tucker-Drob
    Question 7.6.
- **Optimized exhaustion.** Take the bound PC <= liminf_n c_n above over the
  best finitely generated exhaustion. It equals
  sigma(a) = sup_F inf{C(a|Delta) : Delta f.g., F in Delta}.
  In the F_(4^n) x (Z/2Z)^n example, sigma = 1.
- **Under this node's hypothesis.** Let c* = sup_F inf c(Delta), with the inf
  over infinite f.g. Delta containing F. If C(Gamma) < infinity, every free
  action a satisfies C(Gamma) <= PC(a) <= PC(s_Gamma) <= c*.
  - So fixed price follows from two conditions together:
    (L) c* <= C(Gamma), and (U) every free action has finite cost.
  - (U) holds unconditionally in three cases (lectures Theorem 2.45,
    Corollaries 2.48 and 2.49): Gamma has an infinite f.g. normal subgroup,
    an infinite f.g. commensurated subgroup, or is a Gaboriau chain over an
    infinite f.g. base.
- **Obstruction.** The hypothesis fixes only the costs of subgroup relations
  E_{a|Delta}. By contrast, p_F and PC are infima over arbitrary intermediate
  relations (Tucker-Drob Lemmas 6.2 and 6.14), which the hypothesis does not
  control. A group Gamma for which the passage fails must be neither f.g. nor
  locally finite, must have C(Gamma) < infinity, and must fall into one of
  two cases:
  - **(A)** C(Gamma) < PC(s_Gamma) <= c*. Here (L) fails and s_Gamma is not
    treeable.
  - **(B)** PC(b) = C(Gamma) for all free b, but some free b has
    C(b) = infinity. This is a free-action positive answer to Question 7.6,
    and Gamma then has none of the subgroups listed under (U).
- **Test group.** Gamma_inf = ker(<a,b,t | tat^-1 = aba^-1, tbt^-1 = b^2> -> Z)
  is locally free, not f.g., and not free. It has fixed price 2 and c* = 2.
  - The upper bound is Theorem 2.45 over F_2.
  - The lower bound is the cost vs beta_1 inequality with beta_1^(2) = 1.
    The beta_1 computation uses Lueck's dimension theory, which was not
    re-read from source.

None of this derives (L) or (U) from the hypothesis. The node stays open.

**i.i.d. stagewise absorption on the Gamma_mal stage (September 17, 2026).**
Take `Delta_0 = <a, cac^{-2}> <= Delta_1 = <a,c>`. Put `a`- and `b`-edges
everywhere and `c`-edges on an i.i.d. set `A` of density `eps`, with the root's
own `c`-edge removed. Then test whether `e ~ c` inside the radius-`R` ball of
`F(a,c)` (`absorb.py`, `results.txt`). Truncation makes this a lower bound.
Estimated absorption probabilities, from 40 to 60 trials each:
- `R=10`: 0 at `eps=0.05`, 0.03 at 0.08, 0.07 at 0.12, 0.17 at 0.16, 0.43 at 0.2, 0.93 at 0.25, 1.0 at 0.5.
- `R=6, 8`: the same shape, with no growth at `eps=0.05`.
Evidence only: absorption through local certificates jumps sharply at
`eps ~ 0.2`. If that threshold is positive in the infinite graph, i.i.d.
seeding with the same density at every stage of the tower gives total cost
`sum eps_n = infinity`, so a summable budget would need non-i.i.d. (adapted)
seed sets. This proves nothing: the infinite-radius threshold could be 0, and
a Peierls bound fails because certificate out-degree is unbounded. The node
stays open.
