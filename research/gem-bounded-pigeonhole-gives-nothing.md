---
rg: 2
id: gem-bounded-pigeonhole-gives-nothing
kind: claim
title: If a bounded formula turns "x_i equals x_j" into "z = 1" for all pairs of a long enough queue of words, then z = 1 already, so the pigeonhole principle at bounded cost cannot show that a group is not weakly sofic
distinct_from:
  chromatic-codes-kill-marks-in-every-bi-invariant-approximation: "That page shows what a bounded-area code with infinite chromatic number would give. This one shows that such codes do not exist on complete graphs or on shift graphs, in any finitely presented group."
  involution-mark-difference-codes-have-uniform-clique-bound: "That bounds cliques when the mark is an involution and the edge word is one conjugate of it, with an explicit constant. This has any mark, any bounded number of conjugates, and shift graphs, but no explicit constant."
  gem-recurrence-certificates-cost-linear-area: "That treats queues made of powers of one letter, with a linear lower bound. This treats all queues of words, with no rate."
---
**Status.** Complete proof, resting on one cited theorem of Sela. Reviewed by another AI agent of the project; Sela's proof itself was not checked again.

**The plan that is closed here.** A finite group has finitely many elements, so in an endless queue of words `x_1, x_2, ...` two have the same value. Suppose that
"`x_i = x_j`" always forces "`z = 1`" after using at most `C` broken relations, with one `C` for all pairs. Then `z` is within `C` errors of 1 in every finite group with
every bi-invariant distance (and in every compact one), and a group in which `z` is not 1 is not weakly sofic, not sofic, not hyperlinear and not MF. The argument is right.
The theorem says that no group and no queue satisfy its hypothesis.

**Setting.** `F` is a free group of finite rank at least 2, `R` a finite subset, `G = F/<<R>>`, `z` in `F`. "A word `w` costs at most `C`" means: `w` is a product
of at most `C` conjugates of elements of `R` and their inverses. A relation on tuples over `F` is *Diophantine* if it says that a fixed finite system of
equations with constants in `F` has a solution.

**Theorem A (a queue).** Let `D(p,q)` be a Diophantine relation. There is `N` such that for all tuples `p_1, ..., p_N` and `q_1, ..., q_N` over `F`:
if `D(p_j, q_i)` holds for all `i < j`, then `D(p_j, q_j)` holds for some `j`.

**Theorem B (pairs).** Let `E(x,y)` be a Diophantine relation between two tuples of the same length. There is `L` such that the following holds.
If tuples `x_(ij)`, for `1 <= i < j <= L`, satisfy `E(x_(ij), x_(jk))` for all `i < j < k`, then `E(x,x)` holds for some tuple `x` over `F`.

**Consequences.** For every `F, R, z` with `z != 1` in `G`, and every `C`, there is a number `N` such that:

1. *Pigeonhole.* For any words `x_1, ..., x_N` there are `i < j` such that `z` is **not** a product of at most `C` conjugates of elements of
   `R`, of `x_i^-1 x_j`, and of their inverses.
2. *Pigeonhole for pairs.* For any words `x_(ij)`, `i < j <= N`, there are `i < j < k` such that `z` is not such a product with `x_(ij)^-1 x_(jk)` in place of `x_i^-1 x_j`.
3. *Commutator codes.* There are no words `c_v, h_v, a_v` on the vertices of the complete graph with `N` vertices, nor of the shift graph on `N` points, for which
   all `[c_v,h_v] (a_v z a_v^-1)^-1` and all `[c_w,h_v]`, `(v,w)` an edge, cost at most `C`.
4. *Carmichael stars.* There are no conjugates `u_1, ..., u_N` of `z` in `F` for which all `u_i^3` and all `(u_i u_j)^2`, `i < j`, cost at most `C`.

Proof: `gem-bounded-pigeonhole-gives-nothing-proof`.

## What it closes
- The pigeonhole plans for a group outside the weakly sofic class that ask for one bounded formula and a queue of words.
- `leavitt-steinberg-bounded-area-carmichael-lift` (consequence 4 with the three-cycle as `z`).
- In `binary-leavitt-bounded-area-chromatic-code` and `lifted-thompson-t-bounded-area-chromatic-code`: all codes on graphs with arbitrarily large complete subgraphs or
  shift graphs. Complete graphs and shift graphs were the graphs tried there.

## Attempts
- **What is not covered.** Graphs of large chromatic number without large complete or shift graphs inside, for example graphs with no short cycles. The equational
  property alone does not bound their chromatic number: a relation in which two different points never have two common neighbours has the property for a trivial reason, and
  such graphs can have any chromatic number. Exact question: if `D` is a Diophantine subset of `F` without 1, can the graph on `F` with edges `x - xd`, `d` in `D`, be coloured with
  finitely many colours? A yes closes all codes.
- **Iterating Theorem B** to triples `x_(ijk)` breaks at one step: the solution found is a pair of families `(a_h), (b_k)` with a common point, but it need not have
  the property "every solution for the `b_k` is related to every solution for the `a_h`", which the proof of Theorem B uses.
- **What would revive the plan.** (a) A queue that depends on the finite group and is not given by words of `F`. This is the certificate of Glebsky and Rivera itself
  (`non-weakly-sofic-group-exists`): `z` a product of `C` conjugates of relators in every finite group, for a reason that is not one formula. (b) An estimate that comes from
  the distance and not from counting relators.
