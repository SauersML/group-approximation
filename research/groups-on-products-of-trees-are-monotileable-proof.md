---
rg: 2
id: groups-on-products-of-trees-are-monotileable-proof
kind: route
title: Induction on the number of trees, with the theorem on general type actions for one factor at a time
target: groups-on-products-of-trees-are-monotileable
requires: [general-type-hyperbolic-actions-are-monotileable]
---
We use known facts (Chou): extensions of monotileable groups by monotileable groups are monotileable; directed unions of monotileable groups are monotileable; residually finite groups are monotileable (a set of representatives of a normal subgroup of finite index can be chosen to contain a given finite set). So finite groups, ℤ and the subgroups of the infinite dihedral group are monotileable.

Call a group *hereditarily monotileable* if all its subgroups are monotileable. A group with a normal hereditarily monotileable subgroup of finite index is hereditarily monotileable, by the first fact.

*Reduction.* The hypothesis passes to subgroups of G. We may leave out factors that are points. The elements of G that preserve each factor form a normal subgroup of finite index, so we may assume that G preserves each factor, that is, G acts on every T_i and the action on X is the diagonal one. After subdividing the edges of all trees we may assume that G acts on every T_i without inversions. Vertex stabilizers stay hereditarily monotileable: the stabilizer of a vertex of the subdivided product has a normal subgroup of finite index, with quotient in (ℤ/2)ⁿ, that fixes a vertex of X. So it is enough to prove, by induction on n:

*If a group G acts on a product of n trees, preserves each factor, has no inversions, and all vertex stabilizers are hereditarily monotileable, then G is monotileable.*

For n = 0 the space X is a point and G is the stabilizer of this point, so it is monotileable by hypothesis.

Let n ≥ 1 and X' = T_2 × … × T_n.

(∗) *If a subgroup H of G fixes a vertex v of T_1, then H is monotileable.* Indeed the stabilizer in H of a vertex w of X' fixes the vertex (v, w) of X, so it is hereditarily monotileable. By induction, applied to the action of H on X', H is monotileable.

Consider the action of G on T_1. By the classification of group actions on trees without inversions (Tits; no finiteness condition is needed) at least one of the following cases occurs.

1. **G fixes a vertex of T_1.** Use (∗).

2. **G preserves a line in T_1.** The elements that fix the line pointwise form a normal subgroup. It is monotileable by (∗), and the quotient is a subgroup of the infinite dihedral group.

3. **G fixes an end of T_1.** The Busemann function of this end gives a homomorphism G → ℤ. A hyperbolic element that fixes the end has it as an end of its axis, and its value is plus or minus its translation length. So the kernel N contains no hyperbolic element. Each element of N fixes a vertex, and, since it fixes the end, it fixes all vertices of a ray that leads to this end. Two rays to the same end have a common subray. So every finitely generated subgroup of N fixes a vertex and is monotileable by (∗). N is the directed union of these subgroups, so N is monotileable. G/N is a subgroup of ℤ, so G is monotileable.

4. **There are two hyperbolic elements in G without a common end.** So the action on T_1, which is a hyperbolic space, is of general type. Let K be the normal subgroup of the elements that fix every point of the limit set Λ. Let k be in K and let A be the axis of one of the two hyperbolic elements. Then k fixes both ends of A, so it preserves A and acts on it as a translation, possibly trivial. Λ contains an end that is not an end of A, for example an end of the axis of the other element. The ray to it from A leaves A at one vertex a. Since k fixes this end and preserves A, it fixes a. So k fixes A pointwise. Hence K fixes a vertex of T_1 and is monotileable by (∗). By `general-type-hyperbolic-actions-are-monotileable` G is monotileable. ∎
