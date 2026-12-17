---
rg: 2
id: gem-diophantine-sets-are-equational
kind: claim
title: Over a free group, a relation "some x solves the system S(x,p,q) = 1" allows only boundedly many strict steps when conditions with different q are piled up (Sela)
---
Let `F` be a free group of finite rank at least 2. Let `D(p,q)` be a **Diophantine relation**: `p` and `q` are tuples of elements of `F`, and `D(p,q)` holds
when some tuple `x` over `F` solves a fixed finite system of equations `S(x,p,q) = 1` with constants from `F`.

**Theorem (Sela).** There is a number `N = N(D)` such that every sequence of values `q_1, ..., q_m` for which the sets

    D(.,q_1),   D(.,q_1) and D(.,q_2),   ...,   D(.,q_1) and ... and D(.,q_m)      (sets of values p)

become strictly smaller at each step has length `m <= N`.

The roles of `p` and `q` can be exchanged, because the theorem applies to every Diophantine relation. The bound counts values in `F` itself, no larger model is needed.

Relations with this property are called equations in the sense of Srour. The full theory of `F` does not have the property for all formulas (Sela; Mueller and Sklinos,
arXiv:1703.04169), so "Diophantine" matters.
