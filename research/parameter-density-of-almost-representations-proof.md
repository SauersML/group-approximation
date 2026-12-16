---
rg: 2
id: parameter-density-of-almost-representations-proof
kind: route
title: Matrices near a given one in rank form a variety of small dimension, so a stable group cannot have more almost representations than true ones; and a power relation costs only its share of the dimension
target: parameter-density-of-almost-representations
requires: []
---
We use the following facts on dimension. (D1) The d x d matrices of rank at most s form a closed variety of dimension s(2d-s) <= 2sd for s <= d. (D2) If f: X -> Y is a morphism of varieties (not necessarily irreducible) and all fibres have dimension at most c, then dim X <= dim(closure of f(X)) + c; and dim(closure of f(X)) <= dim X. (D3) Let f: X -> Y be a morphism of smooth varieties, Y' a smooth closed subvariety of Y of codimension c, and x a point with f(x) in Y'. Then every irreducible component of f^-1(Y') that contains x has codimension at most c in X at x. (Near f(x), Y' is given by c equations.) V(R,a,d) is closed, since it is given by the vanishing of minors.

**1. Independence of the generators.** Let y_1,...,y_l be other generators, with kernel N', y_j = w_j(x) and x_i = v_i(y) in G. Let R' be a finite set in N' and 0 < a <= 1. Let R be the finite set in N that consists of the words s(w_1(x),...,w_l(x)), s in R', and x_i^-1 v_i(w_1(x),...,w_l(x)), i <= n. The map A -> B = (w_j(A))_j sends V_x(R,a,d) to V_y(R',a,d). If A is in the fibre over B, then rank(A_i - v_i(B)) <= ad for all i. So by (D1) and (D2)

dim V_x(R,a,d) <= dim V_y(R',a,d) + 2n a d^2.

As V_y(R',a,d) becomes smaller when a does, taking the infimum over R' and a gives b_x(G) <= b_y(G), and by symmetry equality. For t(G) the same maps are inverse to each other on true representations.

The inequalities -1 <= t(G) <= b(G) <= n-1 are clear: the trivial representations show dim >= 0, Hom(G,GL_d(C)) is contained in each V(R,a,d), and this in GL_d(C)^n.

**2. Stability.** Let G be k-flexibly stable in rank over C.

*(a) Uniform form.* Let e > 0. *There are a finite R in N, a > 0 and d_0 such that for every d >= d_0 and A in V(R,a,d) there are D with d <= D <= (k+e)d and r in Hom(G,GL_D(C)) with rank(p r(x_j) p - A_j) <= ed for j = 1,...,n.* Otherwise enumerate N = {w_1,w_2,...}. For each i there are d_i >= i and A^i in V({w_1,...,w_i},1/i,d_i) for which there are no such D and r. For g in G choose a word u_g in F that represents g, with u_{x_j} = x_j if the x_j are different elements of G. (If x_j = x_l in G, then x_j^-1x_l is in N, and the difference of A^i_j and A^i_l has rank at most d_i/i for large i; so any choice will do.) Let f_i(g) = u_g(A^i). As u_{gh}^-1u_gu_h is in N, rank(f_i(gh) - f_i(g)f_i(h)) <= d_i/i for large i. So there are r_i as in the definition of stability, and for large i they satisfy D_i <= (k+e)d_i and rank(p_ir_i(x_j)p_i - A^i_j) <= ed_i. This is a contradiction.

*(b) Count.* Let R, a, d_0 be as in (a), d >= d_0. For d <= D <= (k+e)d let S_D be the variety of pairs (r,A) in Hom(G,GL_D(C)) x GL_d(C)^n with rank(p r(x_j) p - A_j) <= ed for all j. By (D1) and (D2), dim S_D <= dim Hom(G,GL_D(C)) + 2ned^2. V(R,a,d) is contained in the union of the finitely many images of the S_D under (r,A) -> A. So

dim V(R,a,d) <= max_{d <= D <= (k+e)d} dim Hom(G,GL_D(C)) + 2ned^2.

For d -> infinity, dim Hom(G,GL_D(C)) <= (1 + t(G) + o(1))D^2 for all D >= d. As 1 + t(G) >= 0, we get 1 + b(G) <= (k+e)^2(1 + t(G)) + 2ne. Let e -> 0.

**3. Torsion groups.** Let G be a finitely generated torsion group. By the theorems of Burnside and Schur every finitely generated torsion subgroup of GL_D(C) is finite. So each r in Hom(G,GL_D(C)) factors through a finite quotient of G. A finitely generated group has only countably many finite quotients, and a finite group has only finitely many representations in dimension D up to conjugation. So Hom(G,GL_D(C)) is a union of countably many orbits of GL_D(C). An irreducible complex variety is not a union of countably many proper closed subvarieties. So each irreducible component of Hom(G,GL_D(C)) is the closure of an orbit, and its dimension is at most D^2 - 1, because scalars act trivially. So t(G) <= 0.

**4. Power relations.** Let G_m = < x_1,...,x_n | r_1^{q_1},...,r_m^{q_m} >, and m not larger than the number of relations. Let P be a finite quotient of G_m in which r_i has order exactly q_i for i <= m. Let l >= 1, d = l|P|, and let A^0 in GL_d(C)^n be the images of the generators in l times the regular representation of P. An element of order q in P acts on l copies of the regular representation with all q-th roots of 1 as eigenvalues, each of multiplicity d/q. So the conjugacy class C_i of y_i := r_i(A^0) in GL_d(C) is a closed smooth subvariety (y_i is diagonalisable) of codimension q_i(d/q_i)^2 = d^2/q_i, and y^{q_i} = 1 for all y in C_i.

Apply (D3) to the morphism GL_d(C)^n -> GL_d(C)^m, A -> (r_1(A),...,r_m(A)), the subvariety C_1 x ... x C_m and the point A^0. There is an irreducible component Z of the preimage that contains A^0 and has

dim Z >= n d^2 - sum_{i <= m} d^2/q_i.

All A in Z satisfy r_i(A)^{q_i} = 1 for i <= m, so Z is contained in Hom(G_m,GL_d(C)).

Now let R be a finite set in N and a > 0. Each element of N is a product of conjugates of finitely many of the r_i^{q_i} and their inverses. So there is m such that R lies in the kernel of F -> G_m. Then Hom(G_m,GL_d(C)) is contained in V(R,a,d) for all d. With d = l|P|, l -> infinity, we get limsup dim V(R,a,d)/d^2 >= n - sum_i 1/q_i. This proves the claim.

**5. The values.** For F_n all varieties are GL_d(C)^n. For a finite group P with irreducible representations of dimensions n_1,...,n_s, the orbit of the representation with multiplicities m_1,...,m_s has dimension d^2 - sum m_i^2, where d = sum m_in_i. By the Cauchy-Schwarz inequality d^2 <= |P| sum m_i^2, with equality if m_i = ln_i. As there are finitely many orbits for each d, t(P) = -1/|P|. If G maps onto H, then t(G) >= t(H); this gives t(F_2 x F_2) >= t(F_2) = 1. QED
