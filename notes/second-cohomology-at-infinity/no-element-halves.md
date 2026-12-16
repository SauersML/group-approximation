# Halving in H^2(G; ZG) (ga-l2, 16 December 2026; by hand; Theorem 1, Lemma 2 and Theorem 4 were read by op-manifolds, no error found, and by nil-2, who misses one reason in Theorem 4 and calls one sentence of section 3 an overstatement)

G is finitely generated and one-ended, S a finite generating set, Γ its Cayley graph (edges g -- gs, G acts from the left).
D = H^2(G; ZG), a right ZG-module. One-ended means H^0(G; ZG) = H^1(G; ZG) = 0. D is torsion-free, because H^1(G; F_p G) = 0.
Finite presentation is not used in 1 and 2.

## 1. No element of infinite order halves

**Theorem 1.** Let g in G have infinite order, and let L be a subgroup of D of finite rank with L g = L. Then L is finitely generated.

In particular D contains no x != 0 with x g = 2 x, and none with q(g) x = 0 for which x can be halved for ever.

*Proof.* C = <g>. Let q in Z[t] be the primitive minimal polynomial of g on L ⊗ Q; q(0) != 0. So L lies in K_q = ker(q(g) on D).
Put V = Z[t, 1/t]/(q), torsion-free because q is primitive. Then 0 -> ZG -> ZG -> Ind V -> 0 (first map: q(g) times), Ind V = V ⊗_{ZC} ZG.
As H^1(G; ZG) = 0, K_q = H^1(G; Ind V).
Think of Ind V as the functions m : G -> V with m(cg') = c m(g') that vanish outside finitely many cosets C g', and of Coind V as all such functions.

(a) H^1(G; Coind V) = H^1(C; V) = V/(g-1)V is a finitely generated group (Z/q(1), or Z if q(1) = 0). Let L_0 be the kernel of L -> V/(g-1)V. L/L_0 is finitely generated. It is enough to show that L_0 is.

(b) A class in L_0 is given by an equivariant F : G -> V such that for each s in S, F(g's) = F(g') outside finitely many cosets C g'. So there is a finite set K such that F is constant on each component U of Γ - CK. There are finitely many U up to C.
Let C_U be the stabilizer of U in C.

(c) *If C_U = 1, then U is finite.* The edges between U and CK lie in finitely many C-orbits, and if e and ce are two of them, then cU = U, so c = 1. So there are finitely many. G is one-ended, so U or its complement is finite. The complement contains gU, which is disjoint from U. So U is finite.
Enlarge K by these finite U (finitely many orbits). Now each C_U is <g^m> with m >= 1, and F(U) lies in V^{g^m}.

(d) Let W = {v in V : g^m v = v for some m >= 1}. It is a pure submodule of finite rank, and g has a fixed finite order m on it. F has values in W outside CK. So the class of F becomes 0 in H^1(G; Ind V/W), and it comes from H^1(G; Ind W), on which g^m acts trivially.
So L_0 lies in D^{g^m}.

(e) *D^c is free abelian for c of infinite order.* This is q = t - 1, V = Z. D^c = H^1(G; Z[<c>\G]). By (a) and (b) it is an extension of a subgroup of Z by the group of functions F : <c>\G -> Z that are constant on the components of the graph <c>\Γ outside a finite set, modulo constants and functions of finite support. This is the group of locally constant functions from the space of ends of <c>\Γ to Z modulo constants. It is countable and free. A subgroup of finite rank in a free abelian group is finitely generated. So L_0 is. []

(In (d) the action of g on classes: H^1(G; Ind W) = ker of the polynomial of W on D, and that polynomial divides t^m - 1.)

## 2. Divisible classes, and classes carried by a subgroup

For a group C let c_0(C) be the functions C -> Z_p (p-adic integers) that tend to 0 at infinity, and Q_C = c_0(C)/ZC.

**Lemma 2.** The subgroup D_p of all elements of D that can be divided by p for ever is H^1(G; Q_G).
*Proof.* c_0(G) is the limit of (Z/p^n)G, and H^i(G; (Z/p^n)G) = 0 for i = 0, 1. So H^i(G; c_0(G)) = 0 for i = 0, 1, and H^1(G; Q_G) is the kernel of D -> H^2(G; c_0(G)).
An element of the kernel is divisible: f = δh with h in c_0; modulo p^n, h is an integral cochain h_n of finite support, and f - δh_n is p^n times an integral cochain.
Conversely H^2(G; c_0(G)) is a cokernel of a map between p-complete torsion-free groups (cochains and cocycles). So it is derived p-complete, and Hom(Z[1/p], -) of it is 0. So a class that can be divided for ever goes to 0. []

In a 2-complex Y: x is a cocycle f with compact support, h is a 1-cochain that tends to 0 p-adically, and δh = f. Loops far away from the support of f wind around it a number of times that is divisible by a high power of p.

**Lemma 3.** If H is a subgroup of C that contains an element c of infinite order, then Q_C^H = 0.
*Proof.* Let u in c_0(C) with u - cu in ZC. Outside finitely many points u is constant along the orbits of c, which are infinite, and u tends to 0. So u is 0 on all but finitely many orbits, and there it is 0 near both ends. So u has finite support, and u(c^n k) - u(c^(n+1) k) in Z gives integral values. []

This is false for infinite locally finite H: if H is the union of finite H_1 < H_2 < ..., put u = p^n on H_(n+1) - H_n. This is how halving happens in the lamplighter group.

**Theorem 4.** Let C be an infinite finitely generated subgroup of G, without infinite torsion subgroups. Suppose that C has at most two ends and that H^2(C; ZC) has no element that can be divided by p for ever. Then no class x != 0 in D_p is carried by C, that is: comes from H^1(G; Ind_C^G Q_C), or: has an h with support in CK, K finite. In particular x = p x a is impossible for a in ZC.

*Proof.* H^1(G; Coind Q_C) = H^1(C; Q_C). If C has one end, this is 0 by Lemma 2 for C. So the class is given by an equivariant F : G -> Q_C, constant on the components U of Γ - CK. If C_U is finite, U is finite as in (c). (C_U finite: finitely many edges in the boundary; C/C_U is infinite.) If C_U is infinite, F(U) = 0 by Lemma 3. So F has finite support modulo C, and the class is 0.
If C has two ends, take C = Z (finite index). H^1(C; Q_C) = Z_p/Z. There is an infinite U, since G is not virtually Z; so C_U = <g^m>, and the class restricted to C_U is 0. The restriction Z_p/Z -> H^1(<g^m>; Q_C) is injective. So the class is 0 on C, and one goes on as before. []

## Known before (16 December 2026, two searches and the text of Mihalik's manual, arXiv:2507.17060)

The question is open; no counterexample is known. Nearest: Farrell, Topology 13 (1974) (with an element of infinite order H^2(G; F_2 G) has dimension 0, 1 or infinity).
A search excerpt recalls from memory a theorem of Bowditch on invariant lines in H^2(G; FG) (Planar groups and the Seifert conjecture): NOT CHECKED. Theorems 1 and 4 were not found, but they may be known.

## 3. What this means for attack 3

- A stable letter t with x t = 2 x is impossible in every one-ended finitely generated group. The same holds for x = 2 x a with a in Z[t, 1/t], and for a in the group ring of Z^n or of any one-ended subgroup whose own H^2 is free.
- If G is torsion-free (dimension two), a class that can be halved for ever is a torsion-free module over Z[g, 1/g] for every g != 1. So it needs a "tree" of translates, not a line.
- For a free subgroup C the same argument gives a class in H^1(C, {C_U}; Q_C), relative to the stabilizers C_U. If the C_U are finitely generated, the theorem of Mihalik and Tschantz for C amalgamated with C_U x Z over the C_U excludes it. [C_U infinitely generated: TO CHECK.]
