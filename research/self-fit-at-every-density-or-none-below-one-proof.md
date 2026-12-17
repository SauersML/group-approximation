---
rg: 2
id: self-fit-at-every-density-or-none-below-one-proof
kind: route
title: Finite rules can be carried from the coins to labels on a small copy, so densities multiply; and coins on a copy of density one half cost half as much
target: self-fit-at-every-density-or-none-below-one
requires: []
---
Written by an AI agent (strike-1) on 16 December 2026. The definitions and the notation are those of `self-fit-at-every-density-or-none-below-one`.

## Proof of Theorem A

*1 is in T(G)*: take M = Y with the action.

*Cutting and padding.* Changing M by a set of small mass n changes the mass of the good points by at most a constant (depending on B) times n, since the maps are injective: z is lost only if one of the at most |B|^2 points c(bz) is lost.
So if t_k -> t > 0 with t_k in T(G), then t is in T(G).

*Sums.* Put two copies side by side on different levels i.

*Products.* Let t1, t2 be in T(G), and let B, r be given. Take a (B,r')-copy of mass t2 in Y. It is given by the sets M_i and by sets P(b,i,g,j): the y in M_i with b(y,i) = (gy,j). Drop all but finitely many g, replace all these sets by sets that
depend on finitely many coordinates of y and on a finite partition of [0,1], and undefine a map wherever it now breaks a rule (two values, value outside M, two points with one image). Broken rules are seen on finitely many coordinates, and they have small measure.
So we may assume that the copy is given by a *finite rule*, with a finite set Q of coordinates and a finite set E of elements g.

Now take a (B',r'')-copy of G of mass t1 on a set M1 over Y, with B' large against Q and E. Put independent labels, uniform in [0,1], on the points of M1. Let Y' be the resulting extension of Y.
At a good z in M1 read the finite configuration y_z(q) = the label at q^-1 z. (In Y itself, y(q) is the label at q^-1 y in the same sense, namely (q^-1 y)(e) = y(q).) For g in E and all needed q
the label at q^-1(gz) = (q^-1 g)z is y_z(g^-1 q) = (g y_z)(q). So near good points the labels behave as in Y, and with the same law. Let
M' = all (z,i) with z in M1 good and y_z in M_i, and b(z,i) = (gz,j) if y_z is in P(b,i,g,j) and gz is good.
All rules that held for the finite rule in Y hold here at the points whose needed neighbours are good; in particular the maps are injective, because two points with one image would be visible in one finite configuration, and in Y this has probability 0.
The mass of M' is t1 t2 up to a small error, and the bad points have small mass. So we have the wanted copy, but over Y' in place of Y.

*Y' is Y again.* A label in [0,1] is worth a sequence of labels in [0,1]. So Y' has independent labels on M1 x N, over Y. Both M1 x N and Y x N have infinite mass, and R is ergodic, so there is a measure preserving bijection between them that stays inside orbits and depends only on Y.
Carrying the labels over gives Y' = Y x [0,1]^G as G-spaces, and this is ([0,1]^2)^G = Y. After padding, t1 t2 is in T(G).

*The alternative.* Let t < 1 be in T(G). Then t^n is in T(G) for all n, so are all multiples k t^n, and these are dense in (0,oo). As T(G) is closed, it is everything. []

## Proof of Theorem B

Let s < oo and let T(G) contain 1/2. Take a finite probability space K with entropy k > s, and L = K^2, of entropy 2k. Let l be the partition of L^G by the coordinate at e, and n > 0.

*A cheap code over G.* By Seward (1501.03367, Theorem 1.10) R_G(L^G) = min(2k, s) = s. So L^G has a generating partition of entropy less than s + n. Approximating it: there are finite sets F, W in G and a finite partition a that depends only on the coordinates in F, with
H(a) + H(l | a_W) < s + 4n, where a_W is the join of the wa, w in W. (Compare `bernoulli-rokhlin-deficit-has-a-finitary-witness`.) The letter of the translate at w is read at the points wf.

*The same code on a small copy.* Let B be finite and symmetric and contain e, F, W, WF, and take a (B,r)-copy of G of mass 1/2 on M over Y. Put independent letters of L on the points of M, and call this extension of Y D. For z good let a(z) be the value of a on the letters at f^-1 z, f in F; for z bad let a(z) be trivial.
If z and all w^-1 z are good, then f^-1(w^-1 z) = (wf)^-1 z, and these points are distinct for distinct wf. So the letter at z and the values a(w^-1 z), w in W, have the same joint law as l and the wa over G. All other z have mass at most (|W| + 1) r.
Consider two partitions of D: A(y) = the list of the a(y,i), and C(y) = the list of the letters at the points (y,i) of M. Together with Y and G they generate D. By subadditivity (1501.03367, Corollary 2.5)

R_G(D | Y) <= H(A | Y) + H(C | Y and all translates of A) <= (1/2)(H(a) + H(l | a_W)) + (|W| + 1) r 2k.

With r small this is at most (1/2)(s + 4n) + n.

*The true price.* Letters of K^2 on M are letters of K on two copies of M, which have mass 1 together. As R is ergodic, these two copies can be carried onto Y inside the orbits, by a bijection that depends only on Y. So D = Y x K^G over Y.
By Seward (Weak containment and Rokhlin entropy, arXiv 1602.06680, Corollary 1.3) R_G(Y x K^G | Y) = R_G(K^G) = min(k, s) = s. The corollary is used for the free action K^G and the Bernoulli shift Y. This is allowed because Y is itself a Bernoulli shift; for two arbitrary free actions the same equality is open.

So s <= s/2 + 3n for every n > 0, and s = 0. []

## Proof of the Corollary

Suppose that for some t0 < 1 and all B and d there are (B, d t)-copies of mass t <= t0. If t < 1/4, repeat the copy until its mass lies in [1/2, 3/4]; the share of the bad points stays the same. So we have copies for all B and d with masses in [1/4, max(t0, 3/4)]. Let B grow to G and d go to 0. A subsequence of the masses converges, and by padding the limit is in T(G).
It is below 1, so G fits into itself by Theorem A, and s(G) is 0 or oo by Theorem B. []

## Proof of Proposition C

Let B_h be the Bernoulli shift of base entropy h, and s = s(G).

*T = oo.* As s > 0, there is a free ergodic action of positive Rokhlin entropy, so B_oo has infinite Rokhlin entropy (Seward, 1501.03367, Theorem 1.12). That of B_s is at most s.

*s < T < oo.*
Suppose that B_T and B_s are isomorphic. Then B_T has a generating partition P with H(P) = s whose translates are independent. Write B_T = B_f x B_(T-f) with 0 < f <= T - s, and let F be the sigma-algebra of the first factor. By Corollary 1.3 of 1602.06680, for the free action B_(T-f) and the Bernoulli factor B_f,
R_G(B_T | F) = min(T - f, s) = s. By Theorem 1.5 there, H(P_V | F) >= |V| s = H(P_V) for all finite V. So all translates of P together are independent of F. But P generates, so F is trivial, against f > 0. []
(P may have infinitely many pieces; s is finite, and that is enough. The splitting uses that the base entropy decides the Bernoulli shift, Seward 1805.08279.)

## Remark

It is not enough to ask for copies with a small bad set and mass below 1 for one pair (B,r): Y without a small set is such a copy. So the Corollary compares all masses up to t0 < 1, and measures the bad set against the mass.
