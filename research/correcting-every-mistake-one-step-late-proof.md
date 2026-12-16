---
rg: 2
id: correcting-every-mistake-one-step-late-proof
kind: route
title: Sorting places on an orbit, constant averages of affine maps, and an extreme point
target: correcting-every-mistake-one-step-late
requires: []
artifacts:
  - research/artifacts/op-knots/late_shelter.py
  - research/artifacts/op-knots/late_sets.py
---

Notation: `F` is a shelter for `S` if for every `g` in `F` there is an *answer* `w` with `g s w` in `F` for all `s` in `S ∪
{1}`.

## Item 1: topological full groups

*Proof.* Fix a point y and call T^n y the place n. G acts faithfully on the places Z, each element with bounded steps. Let N
= {0, 1, 2, ...}. The group L of all g in G with gN = N is locally finite (Giordano, Putnam and Skau; see the claim page).

*Sets instead of elements.* Let Y be a finite family of sets g^-1 N, and suppose that for every C in Y there is u in G with u
s^-1 C in Y for all s in S ∪ {1}. For C in Y choose t_C in G with t_C^-1 N = C. Then t_C s u^-1 = n t_C' with C' = u s^-1 C
and n in L. The finitely many n generate a finite group H. So the elements h t_C (h in H, C in Y) form a shelter, with the
answers u^-1.

*The family Y.* Let S ∪ {1} have J elements, with steps at most d ≥ 1, and K = 2dJ·2^J. A set C *changes* at n if exactly one
of n, n+1 lies in C. Let Y be all sets g^-1 N that change at most 2^J times and agree with N outside [-K, K]. N is one of
them. Take C in Y. Each of the J sets s^-1 C differs from C only within d of a change. So all places except at most K lie in
all of these sets or in none. Now sort a window [-M, M) with M ≥ K + d + 2: places in none go left, places in all go right,
the mixed ones in between, ordered by the pattern of the sets that contain them. This is a permutation π of the window that
depends on C only; exchange two places that lie in all sets, if necessary, to make it even. Afterwards each set consists of
at most 2^J blocks. The number of places that g carries out of N minus the number it carries into N is a homomorphism to Z,
so it is 0 on G. So each sorted set still has as many places in the window as N, 0 lies in or at the edge of the mixed part,
and the set agrees with N outside [-K, K].

*π comes from G.* Choose an open and closed U around y with T^m U ∩ U = ∅ for 0 < |m| < 2M. A permutation σ of the window
gives the element of [[T]] that sends T^i x to T^σ(i) x for x in U. The alternating group is perfect, so π gives some u in G.
Elsewhere on Z this u permutes only places inside intervals m + [-M, M) with |m| ≥ 2M, where every set s^-1 C is full or
empty. So u s^-1 C lies in Y for all s.

*D lies in G.* Take U with U, TU, T²U, T³U disjoint, and let f be the first return map of U. Let r exchange U with TU and T²U
with T³U by T. Let h be f on U and T f^-1 T^-1 on TU. Let τ exchange U with TU by T, and let σ exchange U with T²U and TU
with T³U by T². Then h = f τ f^-1 τ^-1 and r = τ σ τ^-1 σ^-1, where f is extended by the identity. So both lie in G. Also h
has infinite order, and r h r^-1 = h^-1. ∎

## Two general obstructions

**Lemma A (no compass).** *Let G act by affine maps on R^n without a common fixed point, and let 0 be a convex combination of
the linear parts of finitely many elements. Then G does not give shelter.*

*Proof.* Let E be finite, c_e > 0, sum 1, with zero sum of the c_e times the linear parts. Then the map z -> sum c_e e(z) is
constant; call its value v. We may assume that some e in E moves v. If not, take g with gv ≠ v. On the segment from v to gv
at most one point is fixed by g, so choose 0 < t < 1 such that v' = (1-t)v + t gv is not. Replace E by E ∪ gE with weights
(1-t)c_e and t c_e. The constant value is now v', and for any e in E one of e, ge moves v'.

Let F be a shelter for EE, K the convex hull of the points hv with h in F. For h in F with answer w, and e in E, the points h
e e' w v lie in K, and their average with weights c_e' is h e v. So hev lies in K. Now choose h such that hv is an extreme
point of K. Since v = sum c_e e(v), we get hv = sum c_e hev. So hev = hv, that is ev = v, for all e in E, a contradiction. ∎

**Lemma B.** *Let G have an irreducible representation over R or C with all determinants of absolute value 1 and unbounded
image. Then G does not give shelter.*

*Proof.* We write g also for its matrix. If A, B ≠ 0, then A g B ≠ 0 for some g in G, since the images gB(k^n) span. By
compactness there are a finite S_1 and 0 < c < 1 with max ‖A s B‖ ≥ c‖A‖‖B‖ over s in S_1, for all A, B. Take t in G with ‖t‖
large, and let F be a shelter for S_1 ∪ S_1 t. Let h in F have the largest norm, with answer w. From S_1 we get c‖h‖‖w‖ ≤
‖h‖, so ‖w‖ ≤ 1/c, and ‖w^-1‖ ≤ C, where C depends only on c and n because |det w| = 1. From S_1 t we get some s with ‖h s t
w‖ ≥ ‖h s t‖/C ≥ c‖h‖‖t‖/C > ‖h‖ if ‖t‖ > C/c. Contradiction. ∎

## Item 2: groups of integer matrices

Property (P): there is a finite normal series with finite or free abelian factors in which every element of G acts on every
free abelian factor with positive real eigenvalues only.

*Proof that (P) is enough.* Refine the series so that each free abelian factor A is irreducible over Q. Induct on its length.
Let A be its last term, Q = G/A. If A is finite, take all lifts of a shelter in Q. Let A = Z^d. By Lemma C (a) below, G acts
on A ⊗ R in suitable coordinates by diagonal matrices with entries t_i(g) > 0: positive eigenvalues give positive traces, so
0 is not a convex combination. Let F' be a shelter in Q for the image of S. Choose lifts q~ of its elements and lifts w~(q)
of the answers. Then q~ s w~(q) = n(q,s) q'~ with n(q,s) in A. At g = x q~, x in A, answer with w~(q)m, m in A. The new
position is (x + n(q,s) + t(q')m) q'~. Let t_min, t_max be the extreme values of the t_i on F'. Take for m the lattice point
nearest to -x/t_max. Then the new coordinates are at most (1 - t_min/t_max)|x_i| + const. So a large box is mapped into
itself, and it contains finitely many x. ∎

*Lemma C.* Let Q be virtually polycyclic with (P), W an irreducible real representation of Q that is not one-dimensional with
positive values. Then (a) 0 is a convex combination of finitely many ρ(q), and (b) H^k(Q, W) = 0 for all k.
(a) A normal subgroup Q_0 of finite index acts diagonally on W ⊗ C (Mal'cev, Clifford). Q acts on Q_0^ab ⊗ Q through a finite
group, by (P) with positive eigenvalues, so trivially. So the absolute values of the weights of Q_0 are invariant under Q,
and by irreducibility they are all equal. So the matrices ρ(q)/|det ρ(q)|^(1/dim W) lie in a compact group; let U be the
closure of the group they form. U is irreducible and not trivial, so the average of all u in U is the projection to its fixed
vectors, 0. This average lies in the relative interior of the convex hull of U, so 0 is a convex combination of finitely many
elements of the dense subgroup. Change the weights by the positive factors.
(b) Refine the series so that its free abelian factors are irreducible over Q, and induct on its length; for Q = 1 there is
no such W. Let N be its last term. W^N is 0 or W. If it is 0, then H^*(N, W) = 0. If it is W, then H^j(N, W) is Λ^j(N ⊗ R)* ⊗
W (only j = 0 for finite N), and by (a), as above, N ⊗ R is a sum of positive characters. So it is a sum of modules χ ⊗ W
with χ positive, which are again as in the lemma, and H^*(Q/N, χ ⊗ W) = 0 by induction. Use the spectral sequence. ∎

*Proof that (P) is necessary.* First let G be virtually polycyclic without (P), of smallest Hirsch length among those that
give shelter. Let A be a normal free abelian subgroup, irreducible over Q. G/A gives shelter, so it has (P), and A fails. A ⊗
R is semisimple, so it has an irreducible quotient W as in the lemma. By (b) with k = 2 the map A -> W extends to a cocycle
on G. So G acts on W by affine maps, A by translations that span W, without fixed point. With (a) this contradicts Lemma A.
Now let G ⊂ GL_n(Z) be not virtually polycyclic, so not virtually solvable (Mal'cev). Divide each composition factor of C^n
by |det|^(1/dim). If all images were bounded, G would be a discrete subgroup of an amenable Lie group and virtually solvable
by Tits. So Lemma B applies. ∎

## The examples for item 2

*Nilpotent groups.* G acts trivially on the factors of a central series, so (P) holds.

*Z² ⋊_A Z with det A = 1 and trace t.* If t ≥ 2, both eigenvalues are real and positive, so (P) holds. For t ≤ 1 the group
acts on R² by the maps z -> A^k z + x without a common fixed point. If t ≤ 0, then A² - tA + 1 = 0 is, after division by 2 -
t, a convex combination of 1, A and A². If t = 1, then A³ = -1. So the group does not give shelter by Lemma A. If A has trace
3, then -A has trace -3, and both groups contain Z² ⋊ Z with the matrix A² as a subgroup of index 2.

*Wallpaper groups.* If the point group is trivial, the group is Z². If it contains a rotation other than 1, the average of
the point group is 0, and Lemma A applies to the plane. Otherwise it has order 2 and contains a reflection. Then the group
acts on the line that is reversed by the reflection, with translations that are not trivial, and Lemma A applies to this
line.

## Item 3: hyperbolic spaces

*Proof.* Fix o in X, write |p| = d(o, p) and (p|q) for the Gromov product at o. We need C such that for every L there is a
finite S in G with this property: |so| >= L for all s in S, and for every p in X there are s, s' in S with (p|so) <= C,
(p|s'o) <= C and (s^-1 o|s'^-1 o) <= C. By Gromov's classification of actions on hyperbolic spaces there are only two cases.
Either there are two elements a, b with axes and four different ends; then S = {a^N, a^-N, b^N, b^-N} with N large, since p
can be near only one of the four ends. Or there are an a with an axis and an r that exchanges its ends; then S = {a^N, a^-N,
a^N r, a^-N r}. If p is near the end of a^N, take s = a^-N and s' = a^-N r: both move o towards the other end, and their
inverses move o towards different ends.

Let F be a shelter for S, and R the largest |ho| for h in F, reached at h with answer w. Put p = h^-1 o and y = wo. Then
d(s^-1 p, y) = |hswo| <= R for all s in S. Take s, s' for this p. Then |s^-1 p| = d(p, so) = R + |so| - 2(p|so) >= R + L -
2C, the same for s', and the paths from o to s^-1 p and s'^-1 p pass near s^-1 o and s'^-1 o, so they separate early: (s^-1
p|s'^-1 p) <= C' with C' independent of L. So the two points have distance at least 2(R + L - 2C - C'), and y cannot be
within R of both if L is large. ∎

*Examples.* A free product acts on its Bass-Serre tree, the group of a closed surface of negative Euler characteristic on the
hyperbolic plane, its mapping class group on the curve complex (Masur and Minsky; for the smallest surface it is GL_2(Z),
which acts on a tree), and Out(F_n) on the complex of free factors (Bestvina and Feighn), for n = 2 as GL_2(Z).

## Item 4: subgroups of finite index

Let G be finitely generated and H of finite index with b_1(H) > b_1(G). (By transfer b_1(H) is never smaller than b_1(G).)
Replace H by a normal subgroup of G of finite index inside it; b_1 does not get smaller. By Shapiro's lemma H^1(H, R) =
H^1(G, R[G/H]) is a sum of groups H^1(G, W) over irreducible representations W of G/H, and the trivial one contributes
b_1(G). So H^1(G, W) ≠ 0 for some nontrivial irreducible W. A cocycle that is not a coboundary is an affine action of G on W
without a common fixed point. Its linear parts are the elements of a finite group, and their average is 0. So G does not give
shelter by Lemma A. ∎

## Item 5: the robot

The robot has a position p in the plane and a heading. In one step a push a (|a| ≤ 1) and a turn by θ (|θ| ≤ α) happen, and
then the robot moves by a command that depends only on what is known before the step. In the coordinates of the old heading
the command is a vector m, and the new position is p + a + R_θ m, where R_θ is the turn by θ.

*α < 90 degrees.* Let ε = cos α and m = -εp. Then |p - εR_θ p|² = |p|²(1 - 2ε cos θ + ε²) ≤ |p|²(1 - ε²). So the new distance
from 0 is at most (1 - ε²)^(1/2) |p| + 1, and it stays bounded.

*α ≥ 90 degrees.* Now turns by 90 and by -90 degrees are allowed, and R_90 + R_-90 = 0. Suppose that all positions that can
occur stay bounded, and let ρ be the supremum of their distances from 0. Take a position p that can occur with |p|² > ρ² - 1,
and a push a of length 1 at a right angle to p. The command m is the same for both turns, so the two positions p + a + R_90 m
and p + a + R_-90 m have the midpoint p + a. So one of them has distance at least |p + a| = (|p|² + 1)^(1/2) > ρ from 0.
Contradiction. ∎

## The example with a locally finite normal subgroup

*If N is a locally finite normal subgroup of G and G/N gives shelter, then G gives shelter.* Take a shelter F' in G/N for the
image of S, lifts q~ and lifts w~(q) of the answers. Then q~ s w~(q) = n(q,s) q'~ with n(q,s) in N. The finitely many n(q,s)
generate a finite group N_0, and the elements x q~ with x in N_0 form a shelter, with the answers w~(q). ∎ For the
lamplighter group take N = the lamps and G/N = Z.
