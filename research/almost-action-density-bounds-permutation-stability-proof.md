---
rg: 2
id: almost-action-density-bounds-permutation-stability-proof
kind: route
title: Describe an almost action by the type of a near true action, the place of its d points, and few corrections
target: almost-action-density-bounds-permutation-stability
requires: []
---
We use log d! = d log d + O(d). For 0 <= e <= 1 the number of permutations of d points (or of maps from d points to d points) that agree with a given partial map outside at most ed points is at most 2^d d^{ed}, so its logarithm is at most e d log d + O(d). (E)

**0. The simple inequalities.** Hom(G,Sym(d)) lies in V(R,a,d), and V(R,a,d) in Sym(d)^n. The trivial action shows t(G) >= -1 and c(d) >= 1. A G-set with d points gives at most d! elements of Hom(G,Sym(d)). So |Hom(G,Sym(d))| <= d! c(d), and t(G) <= s(G).

**1. Generators.** Let y_1,...,y_l be other generators with kernel N', y_j = w_j(x), x_i = v_i(y) in G. Let R' be finite in N' and a > 0. Let R consist of the words s(w_1(x),...,w_l(x)), s in R', and x_i^-1 v_i(w_1(x),...,w_l(x)). The map A -> B = (w_j(A))_j sends V_x(R,a',d) to V_y(R',a,d) for a' <= a. If A lies in the fibre over B, each A_i agrees with v_i(B) outside a'd points. By (E) a fibre has at most e^{n a' d log d + O(d)} elements. So b_x(G) <= limsup log|V_y(R',a,d)|/log d! - 1 + n a'. Let a' -> 0, then take the infimum over R' and a. By symmetry b_x(G) = b_y(G).

**2. Uniform form of stability.** Let G be k-flexibly stable and e > 0. *There are a finite R in N, a > 0 and d_0 such that for every d >= d_0 and A in V(R,a,d) there are D with d <= D <= (k+e)d and r in Hom(G,Sym(D)) such that r(x_j) and A_j agree on {1,...,d} outside at most ed points, for j = 1,...,n.* Otherwise enumerate N = {w_1,w_2,...}. For each i there are d_i >= i and A^i in V({w_1,...,w_i},1/i,d_i) without such D and r. Choose words u_g that represent the elements g of G and put f_i(g) = u_g(A^i). As u_{gh}^-1u_gu_h is in N, the f_i satisfy the condition in the definition; also A^i_j and f_i(x_j) agree outside d_i/i points for large i, because x_j^-1u_{x_j} is in N. The r_i given by stability contradict the choice of A^i for large i.

**3. The counts.** Let R, a, d_0 be as in 2, and A in V(R,a,d), with D and r.

*For k = 1.* A is determined by D, r and the corrections. So |V(R,a,d)| <= sum_{d <= D <= (1+e)d} |Hom(G,Sym(D))| times (2^d d^{ed})^n. As 1 + t(G) >= 0, we get 1 + b(G) <= (1+e)(1 + t(G)) + ne. Let e -> 0. With t(G) <= b(G) this is part 2 of the claim.

*For all k.* Let X be the G-set {1,...,D} with the action r, up to isomorphism, and i: {1,...,d} -> X the injective map given by the inclusion. For x in {1,...,d} the value r(x_j)x is i^-1(x_j i(x)) if x_j i(x) lies in the image of i, and otherwise it is not in {1,...,d}, so that x is one of the at most ed points where A_j is corrected. So A is determined by D, X, i and the corrections. The number of choices is at most

(k+e)d max_{d <= D <= (k+e)d} (c(D) D^d) (2^d d^{ed})^n.

log D^d = d log d + O(d). For D >= d, log c(D) <= (s(G) + o(1))D log D, and D log D <= (k+e)d log d + O(d). So 1 + b(G) <= (k+e)s(G) + 1 + ne. Let e -> 0.

**4. Groups with only p-quotients.** The image of an action of G on d points is a p-group, so it lies in a Sylow p-subgroup of Sym(d), which has order at most p^{d/(p-1)}. All Sylow p-subgroups are conjugate. So up to isomorphism each action is given by an n-tuple in a fixed one, and c(d) <= p^{nd/(p-1)}. So s(G) = 0.

**5. The values.** For F_n everything is Sym(d)^n. Let P be a finite group. The type of a P-set with d points is given by the multiplicities of the finitely many transitive P-sets, so c(d) is at most a polynomial in d, and s(P) = 0. A P-set in which the transitive P-set Y occurs m_Y times has an automorphism group of order at least the product of the m_Y!. Its logarithm is sum m_Y log m_Y + O(d) = (sum m_Y) log d + O(d) >= (d/|P|) log d + O(d), because sum m_Y |Y| = d and |Y| <= |P|. So |Hom(P,Sym(d))| <= c(d) (d!)^{1 - 1/|P| + o(1)}. If |P| divides d, the free P-sets attain this. So t(P) = -1/|P|. QED
