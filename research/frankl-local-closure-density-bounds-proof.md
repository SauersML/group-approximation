---
rg: 2
id: frankl-local-closure-density-bounds-proof
kind: route
title: Fill the fibres over the nonempty members, then feed in two explicit families
target: frankl-local-closure-density-bounds
requires: []
---
For a family F and an element i let d_i(F) be the number of members without i minus the number of members with i. F is rare if and only if every element occurs and d_i(F) >= 1 for all i. Write V(m,k) = sum_{i=0}^{k} C(m,i), which is 0 for k < 0.

## Proof of (a)

Let E be a rare R-locally union-closed family of subsets of [k] with ∅ in E. On the disjoint union of [n] and [k] put

    F' = {(X,Y) : X in F, X ≠ ∅, Y ⊂ [k]} ∪ {(∅,Y) : Y in E}.

Closure. Take two members at distance at most R. Their first parts have distance at most R, so the union of the first parts is in F. If it is not empty, the second part is free and the union is in F'. If both first parts are empty, use that E is R-locally union-closed.

Frequencies. For i in [n], removing ∅ from F lowers d_i by one, so d_i(F') = 2^k (d_i(F) - 1) + |E| >= 1. For j in [k] the full fibres contribute 0, so d_j(F') = d_j(E) >= 1. Every element occurs. Also ∅ is in F'.

Density. |F'|/2^(n+k) = (|F| - 1 + |E|/2^k)/2^n. Start with E = F and iterate. The dimension grows by n in each step, and the densities converge to the fixed point of p -> (|F| - 1 + p)/2^n, which is (|F| - 1)/(2^n - 1).

## Proof of (b)

Let A and B be disjoint sets with R elements each, z a further element, and y a fixed element of B. On A ∪ {z} ∪ B, with n = 2R + 1, write a set as (part in A, 1 or 0 for z in or out, part in B). Let F consist of
- (i) (∅, 0, Y) for all Y ⊂ B: 2^R sets;
- (ii) (∅, 1, Y) for |Y| >= 2: 2^R - 1 - R sets;
- (iii) (A minus {a}, 1, ∅) for a in A: R sets;
- (iv) (A, 0, Y) and (A, 1, Y) for Y ⊂ B with y not in Y: 2^R sets.

So |F| = 3·2^R - 1.

Closure for pairs at distance at most R. Two sets of types (i), (ii): the union is of type (i) if both are, and otherwise of type (ii). Two sets of type (iii): the union is (A, 1, ∅), type (iv). A set of type (iii) or (iv) with one of type (iv): the union is of type (iv). Type (iii) with (i): the distance is (R - 1) + 1 + |Y|, so Y = ∅ and the union is the set of type (iii). Type (iii) with (ii): the distance is R - 1 + |Y| >= R + 1. Type (i) or (ii) with (iv): the distance is at least |A| = R, with equality only if the other parts agree, and then one set contains the other.

Frequencies. An element a of A lies in R - 1 sets of type (iii) and 2^R of type (iv), so d_a = 3·2^R - 1 - 2(2^R + R - 1) = 2^R - 2R + 1 >= 1. The element z lies in (2^R - 1 - R) + R + 2^(R-1) = 3·2^(R-1) - 1 sets, so d_z = 1. An element of B other than y lies in 2^(R-1) sets of type (i), 2^(R-1) - 1 of type (ii) and 2^(R-1) of type (iv), so d = 1. The element y lies in 2^(R-1) + 2^(R-1) - 1 sets, so d_y = 2^R + 1. Every element occurs.

So F is rare and R-locally union-closed, and ∅ is in F. By (a), theta_R >= (3·2^R - 2)/(2^(2R+1) - 1). With N = 2^R this exceeds 1/(N - 1) if and only if (3N - 2)(N - 1) > 2N^2 - 1, that is N^2 - 5N + 3 > 0, which holds for N >= 8.

## Proof of (c)

Let q >= 1 and R = 6q - 1. Let A and M be disjoint sets with 4q elements each; write sets as (part in A, part in M). Let F consist of
- (∅, ∅), and (∅, Y) for |Y| >= 3q;
- (g, ∅) for g ⊂ A with 1 <= |A minus g| <= q;
- (A, ∅), and (A, Y) for |Y| >= 3q + 1.

Closure for pairs at distance at most R. For (∅, Y) with Y ≠ ∅ and (g, ∅) the distance is at least 3q + 3q = R + 1. For (∅, Y) with Y ≠ ∅ and (A, ∅) it is at least 7q > R. In all other pairs the union is a member: (∅, ∅) changes nothing; the union of (∅, Y) and (∅, Y') is of the first kind; the union of (g, ∅) and (g', ∅) is (g ∪ g', ∅), of the second kind or (A, ∅); a union of any member other than those just treated with (A, Y'), |Y'| >= 3q + 1, or of (g, ∅) with (A, ∅), has first part A and a second part that is empty or has at least 3q + 1 elements.

Size. The number of Y ⊂ M with |Y| >= 3q is V(4q, q), with |Y| >= 3q + 1 it is V(4q, q-1), and there are V(4q, q) - 1 sets g. So |F| = 2V(4q, q) + V(4q, q-1) + 1.

Frequencies. Let a be in A. Sets of the first line do not contain a: 1 + V(4q, q) of them. Sets of the third line do: 1 + V(4q, q-1). Among the g, those with a missing are V(4q-1, q-1) and those with a are V(4q-1, q) - 1. So

    d_a = V(4q,q) - V(4q,q-1) + V(4q-1,q-1) - V(4q-1,q) + 1 = C(4q,q) - C(4q-1,q) + 1 >= 1.

Let j be in M. Over all Y with |Y| >= s, the number without j minus the number with j is -C(4q-1, s-1), because the sum over all Y is 0 and over |Y| <= s - 1 it is V(4q-1, s-1) - V(4q-1, s-2) = C(4q-1, s-1). With s = 3q and s = 3q + 1, and with the sets (∅, ∅), (A, ∅) and the g, none of which contains j,

    d_j = 2 + (V(4q,q) - 1) - C(4q-1, 3q-1) - C(4q-1, 3q) = 1 + V(4q,q) - C(4q, 3q) >= 1,

since C(4q, 3q) = C(4q, q) <= V(4q, q). Every element occurs. So F is rare and R-locally union-closed, with n = 8q, and by (a)

    theta_R >= (|F| - 1)/2^(8q) >= 2 C(4q,q)/2^(8q).

The largest term of the binomial expansion of (1/4 + 3/4)^(4q) is the one with index q, so C(4q,q) (1/4)^q (3/4)^(3q) >= 1/(4q+1), that is C(4q,q) >= 2^(8q) 3^(-3q)/(4q+1). Hence theta_R >= 2·3^(-3q)/(4q+1) for R = 6q - 1.

For general R >= 1 put q = ⌈(R+1)/6⌉. Then R <= 6q - 1. A (6q-1)-locally union-closed family is R-locally union-closed, so theta_R >= theta_(6q-1).
