---
rg: 2
id: flow-fractional-tree-method-limit
kind: claim
title: On a cyclically 6-edge-connected cubic graph with girth at least 6 and at least 70 vertices, edge weights of total at least n − 1 always violate 5p(C) < 3|C| + 2 on some bond C
---
**The condition.** Let q ≥ 2 and L ≥ 1 be integers and let G be a connected loopless graph with n ≥ 2 vertices and m edges. Say that G satisfies T(q, L) if there is p ∈ R^E with p(E) ≥ n − 1 and

q·p(C) < L·|C| + 2 for every bond C of G.

A graph is *cyclically 6-edge-connected* if no cut with fewer than 6 edges has a cycle on both sides.

**Statement.**
1. *Averaging.* If a finite nonempty list of N bonds covers every edge exactly t ≥ 1 times and T(q, L) holds, then q(n − 1)t < Lmt + 2N.
2. A cyclically 6-edge-connected cubic graph of girth at least 6 with at least 70 vertices does not satisfy T(5, 3).
3. Let G be a cyclically 6-edge-connected cubic graph of girth at least 11. Then for every p ∈ R^E with p(E) ≥ n − 1 there is a bond C with |C| = 11 and 5p(C) ≥ 35 = 3|C| + 2.
4. A simple 4-connected triangle-free 5-regular graph with at least 66 vertices does not satisfy T(3, 1).
5. Let G be a simple 5-regular graph of girth at least 8 in which no cut with fewer than 12 edges has a cycle on both sides. Then for every p ∈ R^E with p(E) ≥ n − 1 there is a bond C with |C| = 23 and 3p(C) ≥ 27 = |C| + 4.

**Where the condition comes from.** The approximation method produces a real vector u with |u_e| ≤ q·p_e whose net outflow is integral, lies in a prescribed class modulo q and has the parity of the degrees. Here p is a point of the spanning tree polytope, or the constant 1/τ, where τ is the least value of e(P)/(|P| − 1) over vertex partitions P with at least two parts; 1/τ is at least (n − 1)/m. If q·p(C) < |C| + 2 for every bond C, parity and the cut criterion for orientations (Lemma 16 of Jafari, arXiv 2610.07034v4) give an orientation with that outflow. This is how Lemma 17 there works, with q = 3 and constant p. Lemma 26 there supplies the vector for general p with 0 < p_e < 1. T(5, 3) is the same condition after replacing every edge by three copies, which is the case of nonzero values modulo 5.

T(q, L) by itself is weaker than what the method needs, because p is not tied to the spanning tree polytope, and it does not give the orientation: join two vertices by three parallel edges with p(E) = 2 on them, and add a pendant edge with p = 0. Then T(5, 3) holds, but there is a bridge. Failing a weaker condition is a stronger statement.

**Why item 3.** For a flow the boundary is zero, and then the net outflow η(S) in the tripled graph is divisible by 5 as well as having the parity of |C|. On the 7-edge bonds behind item 2 the first value above 3·7 with both properties is 25, not 23, so using divisibility gets past those bonds, at least for constant p = (n − 1)/m, where 5p(C) = (70/3)(n − 1)/n < 25. On an 11-edge bond the first such value is 35 = 3·11 + 2, so item 3 blocks the argument even with divisibility.

**What follows.** A smallest counterexample to Tutte's 5-flow conjecture is cubic, cyclically 6-edge-connected and of girth at least 11 (Kochol 2004 and 2010), so it has at least 94 vertices and items 2 and 3 apply. The argument just described, applied directly to that graph, therefore does not work for any choice of p, even if one also uses that the outflows are divisible by 5.

By `flow-approximation-exact-criterion` the assumption p(E) ≥ n − 1 costs nothing for proofs that reach all real targets: every bound with that property satisfies it. A proof that reaches only the finitely many targets belonging to one modulus q is not covered. There only about (q − 1)(n − 1)/q is forced (from the theorem of Li, Lai and Luo), and with that total the averaging used here blocks nothing.

**What does not follow.** Item 4 concerns arbitrary prescribed boundaries, as in Lemma 17. For 3-flows outflows are also divisible by 3, and the first bad value on the 11-edge bonds used there is 15 and not 13. Item 5 settles that case under its stronger assumptions on girth and cuts: on a 23-edge bond the first bad value is 27. It says nothing about a smallest counterexample to the 3-flow conjecture, for which no such girth bound is quoted here. Nothing is said about approximations with a smaller total error, about arguments that use more information, or about applying the method to another graph built from the counterexample. Jafari's Lemma 27 already goes beyond the condition: it allows an excess of exactly 2 and removes it by using a vertex whose boundary is zero. The condition can also hold on arbitrarily large sparse graphs whose bonds are all small: a cycle with every edge doubled satisfies T(3, 1) for every length, with p constant.
