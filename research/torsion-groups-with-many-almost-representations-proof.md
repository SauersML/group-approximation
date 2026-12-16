---
rg: 2
id: torsion-groups-with-many-almost-representations-proof
kind: route
title: Kill one element after the other by a high power of p, keep all finite p-quotients chosen before, and see that solutions near a finite p-quotient cannot leave the residually p world
target: torsion-groups-with-many-almost-representations
requires: [parameter-density-of-almost-representations]
---
p is a prime. A *p-quotient* of a group is a finite quotient whose order is a power of p. A group is *residually p* if its p-quotients separate its elements. For a group H let H^ be the quotient of H by the intersection of the kernels of all its p-quotients. H^ is residually p, and H and H^ have the same p-quotients. F is the free group on x_1,...,x_n, and quotients of F are compared by their kernels: if ker(F -> H) lies in ker(F -> H'), we say that H' is a quotient of H.

**1. A lemma.** *Let r_1,...,r_m be in F, q_1,...,q_m powers of p, H = < x_1,...,x_n | r_1^{q_1},...,r_m^{q_m} >, and P a p-quotient of H in which r_i has order exactly q_i for all i <= m. Then for every multiple d of |P|*

dim Hom(H^,GL_d(C)) >= (n - sum_i 1/q_i) d^2.

*Proof.* Let A^0 in Hom(H,GL_d(C)) be d/|P| copies of the regular representation of P, and Z the irreducible component from part 4 of the proof of `parameter-density-of-almost-representations`: Z is an irreducible closed subvariety of Hom(H,GL_d(C)), contains A^0 and has dimension at least (n - sum_i 1/q_i)d^2. We show that Z is contained in Hom(H^,GL_d(C)).

Let O(Z) be the ring of regular functions on Z, a domain, and R its local ring at the point A^0, with maximal ideal I. R is a noetherian local domain that contains O(Z), and R/I = C. The matrix entries of the coordinates give a tuple A in GL_d(O(Z))^n whose value at each point B of Z is B. As Z lies in Hom(H,GL_d(C)), A defines a homomorphism from H to GL_d(O(Z)), hence to GL_d(R). Let L be its image in GL_d(R), and K the kernel of the reduction L -> GL_d(R/I) = GL_d(C). The reduction is the homomorphism given by A^0, and its image is isomorphic to P. So K is normal in L and L/K is isomorphic to P. As L is finitely generated, so is K.

*K is residually p.* Let U_s be the group of matrices in GL_d(R) congruent to 1 modulo I^s. K lies in U_1. [U_i,U_j] lies in U_{i+j}, and U_i/U_{i+1} is isomorphic to the additive group of d x d matrices over I^i/I^{i+1}, a complex vector space. So U_1/U_s is nilpotent and torsion-free. Finitely generated torsion-free nilpotent groups are residually p (Gruenberg), and the intersection of the U_s is 1, because the intersection of the I^s is 0 (Krull).

*L is residually p.* For k in K, k not 1, let M be a normal subgroup of K of p-power index that does not contain k. M has finitely many conjugates under L; their intersection M' is normal in L, and K/M' embeds in a finite product of p-groups. So L/M' is a p-group, and k is not in M'. Elements outside K are separated by L/K = P.

So the homomorphism H -> L factors through H^. If w in F is trivial in H^, then w(A) = 1 in GL_d(R), hence in GL_d(O(Z)), and w(B) = 1 for all B in Z. This proves the lemma.

**2. The construction.** Let 0 < e < 1, and let s_1, s_2, ... be a list of all elements of F. We construct r_m in F, powers q_m of p, the groups G_m = < x_1,...,x_n | r_1^{q_1},...,r_m^{q_m} >, and p-quotients P_m of G_m such that

(i) r_i has order exactly q_i in P_m for i <= m;
(ii) no element of F of length at most m that is not 1 in G_m^ becomes 1 in P_m;
(iii) P_j is a quotient of G_m for j <= m;
(iv) q_m >= 2^{m+1}/e for m >= 1.

Let G_0 = F and P_0 = 1. Suppose that everything is constructed up to m. Let r = r_{m+1} be the first element in the list that has infinite order in G_m^; if there is none, stop. G_m^ is residually p, and the image of G_m in a finite product of p-quotients is a p-quotient. Separate the elements r, r^2, ..., r^M from 1, where M is large. We get a p-quotient Q of G_m which has P_0,...,P_m as quotients and in which the order q of r is at least 2^{m+2}/e. Put q_{m+1} = q, a power of p. As r^q = 1 in Q, Q is a quotient of G_{m+1}. So P_0,...,P_m are quotients of G_{m+1}. In Q the element r has order exactly q, and r_i, i <= m, has order exactly q_i, by (i) for P_m and because r_i^{q_i} = 1. In the same way there is a p-quotient P_{m+1} of G_{m+1} which has Q as a quotient and satisfies (ii). It satisfies (i).

Let N_m be the kernel of F -> G_m^. Every p-quotient of G_{m+1} is one of G_m, so N_m is contained in N_{m+1}. Let N be the union of all N_m and G = F/N.

**3. The construction does not stop, and G is infinite.** By (iv), sum_i 1/q_i <= e/2. So by the lemma, for all m and all multiples d of |P_m|,

(3.1) dim Hom(G_m^,GL_d(C)) >= (n - e/2)d^2 > d^2.

By part 3 of the proof of `parameter-density-of-almost-representations`, dim Hom(T,GL_d(C)) <= d^2 - 1 for every finitely generated torsion group T. If the construction stops at m, then G_m^ is a torsion group, which contradicts (3.1). If G is finite, N is finitely generated, so N = N_m for some m, and G_m^ = G is finite. This contradicts (3.1) as well.

**4. G is residually p and every element has finite order, a power of p.** P_j is a p-quotient of G_m, hence of G_m^, for all m >= j. So N_m lies in ker(F -> P_j) for all m >= j, and P_j is a quotient of G. Let g in F have length l and let g not be in N. Then g is not in N_l, so by (ii) its image in P_l is not 1. So G is residually p.

Suppose that s_k has infinite order in G. Then it has infinite order in each G_m^. So r_{m+1} is one of s_1,...,s_k for all m. The elements r_1, r_2, ... are different, because r_i has finite order in G_m^ for i <= m. This is a contradiction. So G is a torsion group. An element of finite order in a residually p group has p-power order: a power of it of order prime to p is trivial in every p-quotient.

**5. The densities.** By part 3 of `parameter-density-of-almost-representations`, t(G) <= 0. Let R be a finite set in N and a > 0. Then R lies in N_m for some m, so Hom(G_m^,GL_d(C)) is contained in V(R,a,d) for all d. By (3.1), limsup dim V(R,a,d)/d^2 >= n - e/2. So b(G) >= n - 1 - e/2. If G were k-flexibly stable in rank over C, then by part 2 of the same claim n - e < 1 + b(G) <= k^2(1 + t(G)) <= k^2. QED

**6. Remark: the first L2-Betti number of G is at least n - 1 - e/2.** This is not used in the proof. Note that N may contain more than the consequences of the relations r_i^{q_i}. Let Q be a p-quotient of G_m which has P_m as a quotient, and K the kernel of G_m -> Q. By the method of Reidemeister and Schreier, K has a presentation with |Q|(n - 1) + 1 generators and sum_{i <= m} |Q|/q_i relators, because r_i has order exactly q_i in Q. So b_1(K) >= |Q|(n - 1 - e/2). Let D be the kernel of G_m -> G_m^. It lies in K. The image of D in the free abelian group K/[K,K] modulo torsion is trivial: this group is residually p, and each normal subgroup of K of p-power index contains a normal subgroup of G_m of p-power index, hence D. So b_1(K/D) = b_1(K). Now G_m^ is finitely generated and has a descending chain of such normal subgroups K/D with trivial intersection. By Lück and Osin (https://arxiv.org/abs/1011.4739) its first L2-Betti number is at least the upper limit of b_1(K/D)/|Q|, so at least n - 1 - e/2. The groups G_m^ converge to G in the space of marked groups, and the first L2-Betti number is upper semicontinuous there (Pichot).
