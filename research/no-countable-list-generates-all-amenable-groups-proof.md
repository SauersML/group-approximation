---
rg: 2
id: no-countable-list-generates-all-amenable-groups-proof
kind: route
title: "Every countable amenable group lies in finitely generated amenable groups in which every nontrivial normal subgroup contains such a group again, and Folner functions have no common bound"
target: no-countable-list-generates-all-amenable-groups
requires: []
---

Theorems 1 and 2 are stated on the page `no-countable-list-generates-all-amenable-groups`.

## The embedding

**Theorem 3.** Every countable amenable group G lies in f.g. amenable groups Gamma_0, Gamma_1, ..., each containing G, such that every
nontrivial normal subgroup of Gamma_m contains a copy of some Gamma_k with k > m.

**Theorem 3 implies Theorem 2.** Stage 0 is B; a successor stage adds one extension or one directed union; a limit stage is the union. Every
stage is closed under subgroups and quotients. Suppose G is not in B, and take the least stage that contains some Gamma_m. It is not stage 0,
since G would be in B, and not a limit. Not a union: Gamma_m is f.g. Not an extension of Q by N: if N = 1, then Q = Gamma_m came earlier;
otherwise N contains some Gamma_k, which came earlier. So no Gamma_m is obtained. QED

**A perfect group H.** G x Z lies in a f.g. amenable group K (Olshanskii-Osin). In the functions Z -> K extended by the shift t, let c(k) be k on
n >= 0 and 1 on n < 0, and L = < c(K), t >. L is f.g.; it is amenable, because its functions are 1 near minus infinity and constant near plus
infinity. [c(k), t^±1], with the right sign, is k at one place, so K embeds in [L,L]. Put
H = { (l_1,...,l_5) in L^5 : l_1 l_2 l_3 l_4 l_5 in [L,L] } x| A_5.
It is amenable and contains [L,L] at place 1, hence G x Z. Let e_ij(l) be l at i and l^-1 at j.
- Perfect: [e_12(l), e_13(m)] = [l,m] at place 1, so [L,L]^5 lies in [H,H]. In the abelianization e_12(l) + e_23(l) + e_31(l) = 0; a 3-cycle
  gives 3 e_12(l) = 0, and (12)(34) gives 2 e_12(l) = 0. A_5 is perfect.
- F.g.: A_5 and the e_12(s), s a generator of L, give [s,s'] at one place, its conjugates, so [L,L]^5, and then all e_ij(l).

**Construction.** Let a_n, p_n be in H, q_n = a_n p_n, a_n^2 != 1, p_n not in {1, a_n, a_n^-1, a_n^-2}. On the tree H^*, H moves the first
letter by left translation; b_n(h) fixes the first letter and acts as b_{n+1}(h) below 1, as h below p_n and below q_n, trivially elsewhere.
Gamma_n = < H, b_n(H) >.

**Step 1: Gamma_n = Gamma_{n+1} wr H (restricted), and Gamma_n is perfect.** {1, p_n, q_n} meets its translate by a_n only in q_n, so
[b_n(h), a_n b_n(k) a_n^-1] is [h,k] below q_n. H is perfect, so H acts below q_n alone, by conjugation below every letter, and then b_{n+1}(H)
below 1 alone. Two perfect subgroups generate Gamma_n.

**Step 2: normal subgroups.** Let N be normal in Gamma_m and g in N move a vertex v of level d; then d >= 1. For x, y in the copy of Gamma_{m+d}
below v one has [[x,g],y] = [x,y], since g x g^-1 lives below gv. So N contains the derived group of this copy, which is the copy.

**Step 3: the parameters can be chosen so that Gamma_0 is amenable.**
- Same ball at level n. Mark H wr H by H and b(k) = k at place 1. A word is a product of conjugates b_n(k_i)^(g_i) times some g in H. For words of
  length <= 2R+1, g_i^-1 g_j lies in the ball of radius 2R. If p_n, q_n, a_n lie outside it, then the places g_i, g_i p_n, g_i q_n do not
  collide, and at each of them one sees the product of the k_j with g_j = g_i, under b_{n+1}, id, id. All three maps are injective, whatever
  the later parameters are. So the word is trivial in Gamma_n exactly when it is trivial in H wr H: the balls of radius R agree.
- From level n to level 0. As 1, p_j, q_j are distinct, each letter of a word at level j gives at most one letter at each place of level j+1. So a
  word of length <= l at level j is trivial exactly when its H-part is and certain words of length <= l at level j+1 are. Hence the ball of radius R of
  Gamma_0 does not change when Gamma_n is replaced by H wr H.
- Choice. Let D_n be Gamma_0 with H wr H in place of Gamma_n. By Step 1 it lies in an iterated restricted wreath product of copies of H, so it is
  amenable, and it depends only on the parameters of the levels < n. It has a (1/n)-Folner set in some ball. Now choose a_n, a power of an
  element of infinite order, and then p_n, so far out that this ball, with room for the boundary, is the same in Gamma_0.

Doing this for every n gives Folner sets for a fixed finite generating set: Gamma_0 is amenable. Gamma_m lies in Gamma_0, below 1...1. QED

## Proof of Theorem 1

Fol_A(x) is the least size of a finite set F in A with |boundary F| <= |F|/x. Up to constants it does not grow in quotients, nor in f.g.
subgroups (Erschler; quoted by Olshanskii-Osin). Suppose a countable set of blocks sufficed. By Theorem 2 every f.g. amenable group is a quotient
of one of the countably many f.g. subgroups A_1, A_2, ... of the blocks. Take s(x) > x max_{i<=x} Fol_{A_i}(x^2) + x. Some f.g. amenable D satisfies
s(x) <= C Fol_D(Cx) + C (Erschler, Gromov; Olshanskii-Osin, Cor. 1.5). If D is a quotient of A_i, this fails for large x. QED

## Which uncountable lists are ruled out

Consider countable groups with a sequence of generators x_1, x_2, ... (repetitions and the trivial element are allowed), that is, normal subgroups
of the free group on these letters. They form a compact space.

**Theorem 4.** If every block has such a sequence for which it lies in a fixed countable union of closed sets of amenable groups, then the blocks do
not yield all countable amenable groups by the four operations.

Proof. Let G_k be the subgroup generated by x_1, ..., x_k. "G_k has a (1/n)-Folner set in its ball of radius r" is an open condition that grows with
r. On a closed set of amenable groups these conditions form a cover, so one r(k,n) serves the whole set and bounds the Folner functions of all G_k
in it. A f.g. subgroup of a block lies in some G_k, and up to constants Folner functions do not grow in subgroups: cut a Folner set into
cosets, one of the pieces is as good. So again countably many functions bound those of all f.g. subgroups of blocks. QED

These are the lists whose entries are certified by a parameter from a countable set and a statement that finitely many words in the generators, each
known to be trivial or not, refute if it is false: "solvable of length d"; for k generators, "growth at most C n^d". Amenability itself has the
opposite form: for every n there is a finite set.

**Compactness is needed.** Among multiplication tables on the natural numbers, a space that is not compact, ONE closed set of amenable groups contains
a copy of every infinite countable amenable group: an entry of a table is an unbounded number and can announce how far to look for a Folner set.
Proof. Let x_0 = 1, x_1, ... be the elements in the order of the table, f(0) the largest index of a product of two of x_0, x_1, and f(i+1) that of a
product of two elements of index <= f(i)+1. Let C be the set of tables such that, for every i, x_0, ..., x_i have a (1/(i+1))-Folner set inside
{x_0, ..., x_f(i)}. For each i finitely many entries decide this, so C is closed, and its groups are amenable. Conversely let an infinite amenable
group be listed up to E = {x_0, ..., x_f(i)}, beginning with 1, x_1, x_1^2. List next some y outside E with y x_1 outside E. Then list, all without y x_1: a (1/(i+2))-Folner set
for x_0, ..., x_{i+1}, moved by a right translation off y x_1; the products of two elements of E and y; the next element of the group. Then list
y x_1. Its index is f(i+1). In the end every element is listed, and the table is in C. QED

## Theorems 1 and 4 from printed theorems

This way avoids Theorem 3. It goes through residually finite groups.
1. *A f.g. residually finite amenable group E with Fol_E(x) >= s(x) for all large x, for any given nondecreasing s.* Let a_i, b_i be the images in
   P_i = PSL_2(F_p), p = p_i >= 5, of the generators of order 2 and 3 of PSL_2(Z). By Selberg these groups are expanders: there is c > 0 such that
   |Aa_i - A| + |Ab_i - A| >= c|A| for every A in P_i with |A| <= |P_i|/2. In the finite group F_i = P_i wr Z/3i let t be the shift, a the lamp a_i at
   place 0, and b the lamp b_i at place i. In words of length < i/2 the lamps a and b never meet, so there F_i looks like Z/6 wr Z. Let E be generated
   by the diagonal t, a, b in the product of all F_i. It is residually finite. It maps onto Z/6 wr Z, and the kernel lies in the direct sum of the
   F_i, so E is amenable.
   Let F in E be finite with |Fg - F| <= |F|/x for g = t, a, b, and put W(L) = |La - L| + |Lb - L| + 2i|Lt - L|. Then W(F) <= (2i+2)|F|/x. Let f(y)
   be the number of elements of F over y in F_i. The sets L_k = {f >= k} have sizes with sum |F|, and the sum of the W(L_k) is at most W(F). So some
   nonempty L = L_k has W(L) <= (2i+2)|L|/x, and |L| <= |F|. The lamp b_i at place 0 is t^i b t^-i or its mirror image, a word of length 2i+1, so it
   moves at most |Lb - L| + 2i|Lt - L| elements of L out of L. So in some coset of P_i (the lamps at place 0) L has a nonempty part A with
   |Aa_i - A| + |Ab_i - A| <= (2i+2)|A|/x. If x > (2i+2)/c, then |A| > |P_i|/2. So Fol_E(x) >= |P_i|/2 for x > (2i+2)/c. Choose p_i with
   |P_i| >= 2 s((2i+4)/c). Then Fol_E(x) >= s(x) for all x > 4/c.
2. E lies in a f.g. simple amenable group S (Kionke-Schesler, arXiv:2304.09307, Theorem 1.2), and Fol_S is at least Fol_E, up to constants.
3. A f.g. simple group that the four operations yield is a quotient of a subgroup of one block. Choose s above the countably many functions that
   bound the blocks: contradiction.

The same way gives the statement of Theorem 2 for every G that is a quotient of a subgroup of a f.g. residually finite amenable group. Such are the f.g.
solvable groups, since free solvable groups are residually finite, and the f.g. amenable groups that are LEF, which means that each finite ball is also a
ball of a finite group: take the diagonal in the product of finite marked groups that converge to G. We do not know whether every countable amenable
group is of this kind. Theorem 3 does not need it.
