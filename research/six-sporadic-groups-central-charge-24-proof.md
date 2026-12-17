---
rg: 2
id: six-sporadic-groups-central-charge-24-proof
kind: route
title: "Proof: involutions correspond to Ising vectors, which excludes 2^3; then the list of V_1 and the least degrees of characters"
target: six-sporadic-groups-central-charge-24
requires: []
---

Statements and notation as on the page `six-sporadic-groups-central-charge-24`.

## Known facts used

(F1) V holomorphic, c = 24, V_1 = 0: the graded trace of 1 is J = q^-1 + 196884 q + 21493760 q^2 + ... For an involution e of V there is one
     irreducible e-twisted module V(e); T_e(tau) = sum Tr(e|V_n) q^{n-1} is a modular function on Gamma_0(2) up to a character, and T_e(-1/tau) = ch V(e)
     (Dong-Li-Mason; van Ekeren-Moeller-Scheithauer, arXiv 1507.08142, EMS; the constant is 1 by EMS, Proposition 5.5). Its weights lie in Z/2 for all vectors, or in 1/4 + Z/2 for all.
     They are >= 0 (Moeller, arXiv 1803.03702, Theorem 2.1).
(F2) V^E is strongly rational for E finite abelian (Miyamoto; Carnahan-Miyamoto). The irreducible V^e-modules are V^+ = V^e, V^- (e = -1), and the two
     eigenspaces of V(e); all are simple currents. If their weights, V^e excepted, are positive, their sum is an abelian intertwining algebra, and the sum over an
     isotropic subgroup H with H = H^perp is a holomorphic VOA (EMS, Theorem 5.16). For E = 2^2 every irreducible V^E-module lies in some V(x), x in E, V(1) = V
     (Dong-Ren-Xu, arXiv 1507.03306, Theorem 3.3).
(F3) If V' is holomorphic, c = 24, V'_1 abelian and not 0, then V' = V_Leech (Dong-Mason).
(F4) The orbifold of V_Leech by a lift of -1 is V# (Frenkel-Lepowsky-Meurman).
(F5) c = 24, V_1 not 0: V_1 is abelian and V = V_Leech, or V_1 is semisimple of rank at most 24, generates a full subVOA, and (dim V_1 - 24)/24 = h_i/k_i for each simple ideal
     (dual Coxeter number h_i, level k_i, a positive integer) (Schellekens; Dong-Mason; for the integrality
     Dong-Mason, Integrability of C_2-cofinite VOAs, math/0601569). The automorphisms trivial on V_1 form an abelian group (Betsumiya-Lam-Shimakura,
     arXiv 2203.15992, Theorem 1.1 and Proposition 3.12 for rank < 24, Remark 3.1 for rank 24). Rank 24 means V is a Niemeier lattice VOA. c = 8, 16: V = V_L, L = E8, E8+E8, D16+ (Dong-Mason).
(F6) Least degrees of non-trivial characters: J1 56, J3 85, J4 1333, O'N 10944, Ly 2480, Ru 378. Schur multipliers 1, 3, 1, 3, 1, 2. Faithful
     characters of covers: 3.J3: 18, no other below 45; 3.O'N: 342 and more; 2.Ru: 28, not self-dual, then more than 50. (ATLAS.)
     Characters of J1, value on an involution, value on an element of order 3: 1: 1, 1; 56 (two): 0, 2; 76a: 4, 1; 76b: -4, 1; 77a: 5, -1; 77b, c: -3, 2;
     120 (three): 0, 0; 133a: 5, 1; 133b, c: -3, -2; 209: 1, -1. (Test: the sums of squares are 120 and 30, the three columns are orthogonal.)
(F7) None of the six is involved in M (Griess; Wilson for J1). Each contains an elementary abelian subgroup of order 8.
(F8) Traces on the adjoint module of E8: involutions 24, -8 (centralizers E7 A1, D8); elements of order 3: 77, 14, 5, -4 (E7 T1, D7 T1, E6 A2, A8).
(F9) A finite 2-group without a normal elementary abelian subgroup of order 8 has only sections 2^r with r <= 4 (MacWilliams, Trans. AMS 150 (1970) 345-408;
     quoted from arXiv 2312.13251, Proposition 3.1).

## Proof of Theorem 2

Let e be an involution of V; t = (eta(tau)/eta(2 tau))^24 = q^-1 - 24 + 276 q - ..., the Hauptmodul of Gamma_0(2);
1/t(-1/tau) = 2^-12 q^{-1/2} (1 - 24 q^{1/2} + 276 q - ...). Write a_h = dim V(e)_h.

**Step 1: weights in 1/4 + Z/2 do not occur.** Suppose they do. T_e has the character of Gamma_0(2) that is 1 on tau+1 and -1 on the stabilizer of 0, so also -1 on the elliptic element. Hence T_e is 0
at the elliptic point, where t = -64, and T_e = sqrt(1 + 64/t) (t + b + d/t). [Only these powers: simple pole at infinity; at 0 the exponents are >= -3/4.]
The constant term at infinity is 0 (V_1 = 0): -24 + 32 + b = 0, b = -8. At 0:
T_e = 8 t^{-1/2}(1 + t/128 + ...)(d/t - 8 + ...), with t^{-1/2} -> 2^-6 q^{-1/4}(1 - 12 q^{1/2} + ...). So a_{1/4} = d/2^15 and
a_{3/4} = 8(-36 d 2^-18 + (d/128 - 8) 2^-6) = -4 a_{1/4} - 1 < 0. Contradiction.

**Step 2: two types.** Weights in Z/2, T_e = t + 24 + b/t + d/t^2. Then a_0 = d/2^24, a_{1/2} = b/2^12 - 48 a_0, a_1 = 24 - 24(b/2^12) + 1128 a_0
= 24 (1 - a_{1/2} - a_0). The a_h are integers >= 0, so
a_0 + a_{1/2} is 0 or 1. If a_0 = 1 then b = 48 2^12, d = 2^24; for these values T_e = J, all traces of e are full, e = 1: excluded. So
 type B: V(e)_{1/2} = 0, dim V(e)_1 = 24;   type A: dim V(e)_{1/2} = 1, V(e)_1 = 0.

**Step 3: type B gives V#.** V' = V^e + (integral part of V(e)) is holomorphic, c = 24 (F2; the weights of V(e) are at least 1). V'_1 = V(e)_1 has dimension 24; the dual involution e' is
-1 on V(e), so on V'_1, and V'_1 has no part in V^e_1 = 0. So [V'_1, V'_1] = 0, V' = V_Leech by (F3), and V is the orbifold of V_Leech by e'. e' is -1 on
V'_1, so it is a lift of -1; all lifts are conjugate under the torus. By (F4) V = V#.

From now on V is not V#, so all involutions have type A.

**Step 4: axes.** Let psi span V(e)_{1/2}. The weights of V(e) are at least 1/2, so (F2) applies: the four modules form an abelian intertwining algebra. V^e + (part of V(e) of weights 1/2 + Z) is a simple superalgebra SV, SV_0 = C, SV_1 = 0, so psi pairs non-trivially with
itself and is a free fermion F. Let a_e in V^e be its Virasoro vector, c = 1/2. On V^e its types are L(1/2,0), L(1/2,1/2). psi maps V^- to the integral part of V(e), so it has
integral modes there, and V^- has type L(1/2,1/16) only. So e = tau(a_e), where tau(a) is 1 on types 0, 1/2 and -1 on type 1/16.
Conversely let a be any vector of V_2 generating L(1/2,0), with tau(a) = e of type A. Write V^e = F^0 x C^0 + F^1 x C^1, F = F^0 + F^1 the fermion algebra for a, where Y is the
tensor product of Y_F and an operation J on C = C^0 + C^1 (the spaces of intertwining operators have dimension at most 1). Y local and Y_F super-local make J
super-local, so F x C is a simple superalgebra with even part V^e; the odd part N = F^1 x C^0 + F^0 x C^1 is an irreducible V^e-module with weights in 1/2 + Z, so N is the
half-integral part of V(e), and it holds the fermion of a in weight 1/2. As this space is a line, **a = a_e**. And tau(a) = 1 is
impossible: then all of V has types 0, 1/2 for a, and N, built from V in the same way, would be a second irreducible V-module. So axes and involutions correspond one to one. (**)
Shift: the same construction turns any V^E-module with types 0, 1/2 for a into another one (F^i -> F^{i+1}). (***)
[Types A and B, and the correspondence of involutions and Ising vectors, are known in this setting: Miyamoto; Yamauchi (2A-orbifold construction); for V# see arXiv 2508.01037.]

**Step 5.** Let s_e = the automorphism of V^e that is 1 on type 0 and -1 on type 1/2 for a_e. Let e, f be commuting involutions, e not f. f fixes a_e by (**), so f commutes with s_e on V^e; and
e fixes a_f, so a_f is in V^e. **Claim: s_e(a_f) = a_{ef}.**
On V^e, tau(s_e(a_f)) = s_e f s_e^-1 = f. So on V it is f or ef. If it is ef, (**) gives the claim. Suppose it is f. Then s_e(a_f) = a_f by (**), so a_f = x a_e + u, x a number, u in weight 2
of the commutant of a_e. From a_f . a_f = 2 a_f (product a_(1)b) x^2 = x. If x = 1, then a_f . a_e = 2 a_e; but the vectors of V_2 with L_0-eigenvalue 2 for a_f are the multiples of a_f, since
the remaining conformal vector then has weight 0 on them and V_0 = C; so a_e = a_f, e = f, excluded. If x = 0, a_e and a_f commute. For E = <e,f>, V^E has types 0, 1/2 for both. Shift V^E by both
fermions (***): this is an irreducible V^E-module N' with the vector psi_e x psi_f of weight 1. On the part of V where e, f have eigenvalues (-1)^i, (-1)^j the fermions have monodromy (-1)^i and (-1)^j, so N' has monodromy
(-1)^{i+j}, the eigenvalue of ef: N' lies in V(ef). So V(ef)_1 is not 0, but ef has type A. Contradiction.

**Step 6.** Suppose E = 2^3 in Aut(V). All a_x, x in E, x not 1, lie in V^E, s_x preserves V^E, and r s_x r^-1 = s(r(a_x)) for r in Aut(V^E), where s(a) is defined by the types of a on V^E. Let e, f, g generate E. By Step 5
s_e s_f s_e = s(s_e(a_f)) = s_{ef}. Apply both sides to a_g:  s_e s_f s_e (a_g) = s_e s_f (a_{eg}) = s_e (a_{efg}) = a_{fg};  s_{ef}(a_g) = a_{efg}.
So a_{fg} = a_{efg}, and by (**) e = 1. Contradiction. QED

## Proof of Theorem 1

V_1 = 0 (so c = 24). If V = V#, the group would lie in M, against (F7). If not, Theorem 2 forbids the subgroup 2^3 of (F7).

V_1 not 0, V_1 abelian: G lies in Aut(V_Leech) = torus.Co_0; G is simple, so it is a subgroup of Co_0, which is involved in M: excluded.

V_1 semisimple. By (F5) (for c = 8, 16: V is generated by V_1 up to a finite central matter, and the automorphisms trivial on V_1 again are abelian) G acts faithfully on V_1. It permutes at most 24 simple ideals,
and a non-trivial permutation action would give a non-trivial character of degree at most 23, against (F6). So G keeps each ideal s, and, Out(s) being solvable, acts by inner automorphisms; for some s not trivially.
- s = A_n, n <= 24: a projective representation of degree at most 25. By (F6) only J3 is possible, with all constituents of one non-trivial character of the centre of 3.J3: degree 18, s = A17.
- s = B_n, C_n, D_n, n <= 24: a projective representation of degree at most 49 with an invariant form, so the centre acts by 1 or -1. Linear: degree at least 56, no. 2.Ru: 28 is not self-dual, so 56 at least, no.
- s = G2, F4: 7, 26 < 56, no. s = E7: J4, O'N, Ly, Ru act on the adjoint module, 133 < 378, no. J1 and J3 have odd multiplier, so they act linearly on the 56-dimensional module, which
  has an alternating form. J3: 56 < 85, no. J1: it would be an irreducible character of degree 56; but all characters of J1 are of orthogonal type, as the degrees 1, 56 (2), 76 (2), 77 (3), 120 (3), 133 (3), 209
  have sum 1464 = 1 + number of involutions. No.
- s = E6: J1 acts linearly on 27 dimensions, 27 < 56, no. The others act on the adjoint module, 78 < 85, no.
- s = E8: degree 248, so J1 or J3. J1: a character of degree 248 with value 24 or -8 on the
  involution is one of seven: 2*77a+77b+17; 76a+77a+77b+18; 76b+2*77a+18; 2*76a+77b+19; 76a+76b+77a+19; 4*56+24; 2*76a+76b+20 (77b may be 77c; any of the two
  characters 56). On elements of order 3 they are 17, 20, 17, 23, 20, 32, 23, none of the values in (F8). No. J3: 248 = m + 85 n, n = 1 or 2. Let x be the value of a character of degree 85 on an involution (the two such
  characters are conjugate, and x is rational). J3 has 26163 = 3^4 17 19 involutions, one class, and 26163 x/85 is an integer, so 5 divides x; x = 85 mod 4 (determinant 1); 2x^2 <= 1920, the order of the centralizer. So x = 5, -15 or 25,
  and m + n x is one of 168, 148, 188, 88, 48, 128. None is 24 or -8 (F8). No.
So G = J3 and s = A17, c = 24. The level k has 323 k/(k+18) <= 24, so k = 1, dim V_1 = 24 + 24 * 18 = 456, and the other ideals have total dimension 133 and h_i = 18 k_i. Of dimension at most 133
with h divisible by 18 there is only E7. So V_1 = A17 E7, of rank 24, V = V_N.

J3 acts: N/(A17 + E7) is generated by [3,1] in Z/18 x Z/2 (norm 3*15/18 + 3/2 = 4; order 6, and 6^2 = 18*2). SL_18(C) acts on V_N; a scalar z acts on the glue class [j, *] by z^j, and j is divisible by 3; so the scalars of order 3 act
trivially. 3.J3 is in SL_18(C) with its centre as these scalars. So J3 = 3.J3/3 acts, faithfully as it is simple. QED

## Proof of the Corollary

For V = V# this is (F7). Let V be another one, and suppose that G, one of the six, is a quotient of a finite subgroup of Aut(V). Take such a subgroup L of least order, with
kernel K. A maximal subgroup of L that does not contain K would map onto G; so K lies in the Frattini subgroup of L, and K is nilpotent. L' maps onto G, so L is perfect.
Let T = O_2(K), normal in L. By Theorem 2 and (F9) T/Phi(T) = 2^r, r <= 4. L acts on it through a perfect group L/C. If this is not trivial, then KC is not L (L/C would be nilpotent), so KC/K,
a proper normal subgroup of G, is trivial, and G is a quotient of a subgroup of GL_4(2), of order 20160. But each of the six orders has a prime divisor 11, 13 or 17. So L acts trivially on T/Phi(T), hence as
a 2-group on T, hence trivially: T is central. L/O_{2'}(K) is a perfect central extension of G by T, so T is a quotient of the Schur multiplier (F6).
- G not Ru: T = 1 and |K| is odd. By Schur-Zassenhaus the subgroup 2^3 of G lifts to L, against Theorem 2.
- G = Ru: |T| <= 2. Ru contains 2^6 (ATLAS: the maximal subgroup 2^6.U3(3).2). A Sylow 2-subgroup P of its preimage in L has P/T = 2^6; but P contains no 2^3, against (F9). QED
