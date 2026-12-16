---
rg: 2
id: f2xf2-in-paunescu-class
kind: claim
title: Every p.m.p. action of F2 x F2 is sofic
distinct_from:
  f2xf2-admits-nonsofic-action: that is the negation
  paunescu-sofic-action-class-permanence: that records the families known to lie in Paunescu's class, none of which contains F2 x F2; this asks for the simplest product of two free groups
---

**OPEN.** `F_2 × F_2` lies in Păunescu's class `𝒮`: every p.m.p. action of
`F_2 × F_2` on a standard probability space is sofic (Păunescu Definition 1.4).
Equivalently, any two commuting p.m.p. actions of `F_2` on the same space combine
into a sofic action of the product.

By `product-tree-lattices-in-paunescu-class-iff-f2xf2` this is equivalent to the
same statement for any cocompact lattice in `Aut(T_p) × Aut(T_q)`, `p, q >= 3`,
and it implies soficity of all of them, including Radu's lattice
(`radu-bmw-lattice-sofic-from-f2xf2-paunescu-class`).

## Attempts

* **Amalgamation over amenable subgroups** (Păunescu Theorem 3.9). The natural
  splitting `F_2 × F_2 = (F_2 × Z) *_(F_2 × 1) (F_2 × Z)` is over a nonamenable
  subgroup. Dies at the amenability hypothesis of Theorem 3.5.
* **Treeable groups** (Alpeev Theorem 5.1). `F_2 × F_2` is not treeable: its
  second `ℓ²`-Betti number is `1`, and treeable groups have vanishing higher
  `ℓ²`-Betti numbers (Gaboriau). Dies.
* **Products of sofic actions** are sofic (Cordeiro Theorem 3.6; Alpeev
  Theorem 4.2). A general action of `F_2 × F_2` is not a product: the actions
  induced from irreducible lattices of products of trees are not. Dies at
  non-product actions.
* **Difficulty.** A proof would settle soficity of every cocompact lattice in a
  product of two regular trees, which Cornulier (arXiv:0906.3374, p. 4) records
  as unknown for the Burger--Mozes groups. Ioana (arXiv:1909.00282) shows
  `F_m × F_n` is not permutation stable, which concerns almost actions and
  decides nothing here.
* **Bounded literature check.** No statement of this question or its answer was
  found in Păunescu (2011), Alpeev (2017), Cordeiro (2016), Bowen--Burton (2021),
  or in four web searches.
* **All recorded permanence operations together (ga-actions, 2026-12-15).** Dead, also in combination. Every group obtained from amenable
  and treeable groups by subgroups, measure equivalence, amalgams and HNN extensions over amenable subgroups, amenable quotients and
  increasing unions has vanishing `ℓ²`-Betti numbers in degrees at least `2`
  (`sofic-action-permanence-stops-at-higher-l2-betti`), and `F_2 × F_2` has `b_2 = 1`.
* **Property MD.** Dead. It would make all actions sofic, but `F_2 × F_2` fails it, by the negative solution of the Connes embedding
  problem (Fournier-Facio and Willett, arXiv:2603.18456, after Question 1.6).
* **What a proof would also give (ga-actions, 2026-12-15).** Every action of a product of two free groups on a countable set would be
  sofic, so every countable group, sofic or not, would be left-right sofic (`product-free-set-actions-via-f2xf2-paunescu-class`).
* **Convexity of the space of models (ga-actions, 2026-12-15).** Live. Models of one free factor can be mixed by disjoint union, and the
  action is sofic if and only if some measure on them is almost invariant under relabelling by the other factor
  (`nonsofic-f-x-f-actions-have-lipschitz-certificates`). If the other factor were amenable, averaging would give such a measure; for a free
  factor no way to find one is known. It would be enough to treat all actions in one weak neighborhood of the trivial action.
