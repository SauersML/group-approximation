---
rg: 2
id: bending-along-walls-that-cross-proof
kind: route
title: Walls that separate two points are nested or cross, so the ordered product is well defined, and the walls met twice cancel from the inside
target: bending-along-walls-that-cross
requires: []
---
Notation as in the claim. "Wall" means a wall in the orbit GW. For a wall V and a point x let V(x) be the halfspace of V that contains x. For x, y in X let S(x,y) be the finite set of walls that separate x from y.

**0. The elements R_V.** If hW = h'W, then h^-1h' maps W to itself and does not exchange its sides, so it is in C and fixes W^+. As R commutes with pi(C), R_V and V^+ are well defined. Clearly pi(g)R_Vpi(g)^-1 = R_{gV} and gV^+ = (gV)^+. If V = hW and V' = h'W cross, then W and h^-1h'W cross, so by (Cr) R commutes with R_{h^-1h'W}. Conjugating with pi(h) we see that *R_V and R_{V'} commute if V and V' cross.*

**1. The order.** *Let V, V' be different walls in S(x,y). If they do not cross, then V(y) is a proper subset of V'(y), or conversely.* Both V(y) and V'(y) contain y, and both V(x) and V'(x) contain x. As the walls do not cross, V(y) and V'(x) are disjoint, or V(x) and V'(y) are. In the first case V(y) is contained in V'(y), in the second V'(y) is contained in V(y). The inclusion is proper, as the walls are different.

So on S(x,y) the relation "V before V' if V'(y) is a proper subset of V(y)" is a partial order, and two walls that are not comparable cross. Any two linear orders that extend a partial order on a finite set can be connected by exchanging neighbours that are not comparable. Their factors commute by 0. So A(x,y) is well defined. The translate by g maps S(x,y) to S(gx,gy) and preserves the order and the signs. So A(gx,gy) = pi(g)A(x,y)pi(g)^-1.

**2. The cocycle identity.** Let x, y, z be points. A wall which separates two of them separates exactly two of the three pairs. Let

S = S(x,y) cap S(y,z), T_1 = S(x,y) \ S, T_2 = S(y,z) \ S.

So the walls in S separate y from {x,z}, those in T_1 separate x from {y,z}, those in T_2 separate z from {x,y}, and S(x,z) is the disjoint union of T_1 and T_2.

*The walls in S cancel.* We prove by removing the walls of S one after the other: if A(x,y) and A(y,z) are written in admissible orders, their product equals the product over T_1, in an admissible order of S(x,y) restricted to T_1, times the product over T_2, in an admissible order of S(y,z) restricted to T_2. Let S be non-empty, and choose V in S such that V(y) is minimal among the sets V'(y), V' in S. *V can be put last in A(x,y).* Otherwise there is V' in S(x,y) such that V'(y) is a proper subset of V(y). As z is not in V(y), it is not in V'(y). So V' is in S, against the minimality. *V can be put first in A(y,z).* Here the order is given by the halfspaces that contain z. If V' in S(y,z) has to stand before V, then V(z) is a proper subset of V'(z), so V'(y) is a proper subset of V(y). As x is not in V(y), it is not in V'(y), and V' is in S, again against the minimality. The sign of V in A(x,y) is 1 if V(y) = V^+ and -1 if not, and in A(y,z) it is 1 if V(z) = V^+ and -1 if not. As V(z) is the complement of V(y), the two factors are inverse to each other and cancel. The remaining factors stand in the restricted orders, and we continue with S \ {V}. In the later steps the same argument applies: a wall V' outside S never has to stand after V in the first product or before V in the second, and among the remaining walls in S the wall V is chosen minimal.

*The rest is A(x,z).* For V in T_1 we have V(y) = V(z). So the order of T_1 and the signs in A(x,y) and in A(x,z) agree. For V in T_2 both are defined by V(z) in A(y,z) and in A(x,z). It remains to see that no V_2 in T_2 has to stand before a V_1 in T_1 in A(x,z). This would mean that V_1(z) is a proper subset of V_2(z). But y is in V_1(z) and not in V_2(z). So A(x,y)A(y,z) = A(x,z). This proves part 1.

**3. Part 2.** By part 1,

pi_R(gg') = A(o,gg'o)pi(gg') = A(o,go) A(go,gg'o) pi(g)pi(g') = A(o,go) pi(g)A(o,g'o)pi(g)^-1 pi(g)pi(g') = pi_R(g)pi_R(g').

A(x,x) = 1, so A(y,x) = A(x,y)^-1. For another base point o',

A(o,go) pi(g) = A(o,o') A(o',go') A(go',go) pi(g) = A(o,o') A(o',go') pi(g) A(o',o),

since A(go',go) = pi(g)A(o',o)pi(g)^-1. So the two homomorphisms are conjugate by A(o,o').

**4. Part 3.** By the last formula with o' = y, pi_R(p) = A(o,y) A(y,py) pi(p) A(o,y)^-1, and A(y,py) = 1 for p in P.

**5. Part 4.** Let D = E + F, a closed subspace of H + L that is invariant under pi(C). R_t maps D to itself, is 1 on the orthogonal complement of D, and is unitary. As v intertwines the actions of C on E and F, R_t commutes with pi(C). If hW crosses W, then by (O) pi(h)D = p_1(h)E + p_2(h)F is orthogonal to D. pi(h)R_tpi(h)^-1 is 1 on the complement of pi(h)D. Two unitaries that preserve the orthogonal subspaces D and pi(h)D, respectively, and are 1 on their complements commute. So (Cr) holds. For fixed g, pi_t(g) is a finite product of the unitaries R_{t,V}^{+-1} and pi(g), so it is continuous in t in the operator norm, and pi_0 = pi. If dim E = r, each R_{t,V} - 1 has rank at most 2r, and for a product of N unitaries that differ from 1 by operators of rank at most 2r the difference from 1 has rank at most 2rN.

**6. The remarks.** They are not used in the claim. If no translate of W crosses W, the set of walls GW has the structure of the set of edges of a tree on which G acts without inversion (Dunwoody's theorem for nested families of halfspaces with finite intervals). The stabilisers of the edges are the conjugates of C, and pi_R is the bending of pi along this tree. The formula for Z_x: as the subspaces pi(h)(E+F), hC in G/C, are pairwise orthogonal, all R_{t,V} commute, and Z_x^-1Z_y is R_{t,V} on the subspace of V if y is in V^+ and x is not, R_{t,V}^-1 if x is in V^+ and y is not, and 1 otherwise. This is A(x,y). The induced case: the blocks are permuted by G as the cosets of G_1, and A(o,go) is the product of its parts in the blocks; on the block of G_1 only the walls in G_1W act, and these do not cross. QED
