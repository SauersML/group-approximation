---
rg: 2
id: euclidean-building-lattices-are-monotileable
kind: claim
title: Every group acting properly and cocompactly on a locally finite thick Euclidean building is monotileable
---
**Definitions.** A group G is *monotileable* if every finite subset lies in a finite set T such that G is a disjoint union of left translates cT.

**Statement.** Let Δ be a locally finite thick Euclidean building of dimension at least 1, irreducible or not, and let G be a group acting on Δ by automorphisms, properly (stabilizers of cells are finite) and cocompactly (finitely many orbits of chambers). Then G is monotileable.

**A printed question.** MacManus and Mineh ([arXiv 2401.09545](https://arxiv.org/abs/2401.09545), Question 6.2) ask: "If G is a group acting geometrically on a (higher rank) symmetric space or (Euclidean) building, is G monotileable?" The theorem answers this with yes for thick locally finite Euclidean buildings. (Isometries of a thick building preserve the set where it branches, so they are automorphisms.) For symmetric spaces of noncompact type the answer is yes for a simple reason: modulo a finite kernel such a group is a finitely generated linear group, hence residually finite (Malcev), hence monotileable, and finite kernels do no harm. Euclidean buildings that are not thick are not treated here.

**What is new in it.** Many of these groups are residually finite, and then nothing is to be shown. The theorem also covers cocompact lattices on products of trees, among them the simple groups of Burger and Mozes (*Lattices in product of trees*, Publ. Math. IHÉS 92, 2000), and cocompact lattices on exotic two-dimensional buildings. Cocompact lattices on exotic Ã₂-buildings are not linear (Bader, Caprace and Lécureux, [arXiv 1608.06265](https://arxiv.org/abs/1608.06265)), so residual finiteness cannot be taken from linearity there. Titz Mite and Witzel found lattices on C̃₂-buildings that are not residually finite ([arXiv 2509.05054](https://arxiv.org/abs/2509.05054)), and by Lécureux and Witzel ([arXiv 2605.06163](https://arxiv.org/abs/2605.06163)) these are virtually simple. (These three papers are cited from their abstracts.) For products of trees more is true: `groups-on-products-of-trees-are-monotileable`.

**Idea.** The group acts on the compact space Y of chambers at infinity. A strongly regular element pushes all chambers opposite to its repelling chamber towards its attracting chamber. In higher rank infinitely many chambers are not opposite to a given one, and they are not pushed there, so the usual ping-pong with two players does not work. But finitely many players are: finitely many sets Opp(r_j) cover Y. The lemma `ping-pong-tile-lemma` allows this. That generic points are moved by every nontrivial element follows from properness. Strongly regular elements and their dynamics at infinity come from Caprace and Ciobotaru ([arXiv 1304.6210](https://arxiv.org/abs/1304.6210)). That their attracting and repelling chambers can be prescribed approximately follows from a random walk along galleries, for which the counting measure on chambers is stationary.

**Literature.** Searched on 2026-12-16: this graph, arXiv listings and a few queries by a referee. We found no earlier answer.
