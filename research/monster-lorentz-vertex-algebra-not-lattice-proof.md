---
rg: 2
id: monster-lorentz-vertex-algebra-not-lattice-proof
kind: route
title: "Proof: the lattice side contains sl_3 in its Lie algebra of physical states, and finite dimensional subalgebras of the monster Lie algebra have dimension at most 6"
target: monster-lorentz-vertex-algebra-not-lattice
requires: []
---

## Statement
Let X1 = V-natural x V_{II_1,1} and X2 = V_{II_25,1}, over C, with their standard conformal
vectors of central charge 26. There is no isomorphism X2 -> X1 of conformal vertex algebras.

## Notation
D = L_{-1}. P_n(X) = vectors v with L_0 v = n v and L_k v = 0 for k > 0. P_1(X)/D P_0(X) is
a Lie algebra with bracket [u,v] = u_0 v. X1 has an invariant bilinear form with (1,1) = 1, and
m = P_1(X1)/rad is the monster Lie algebra; D P_0 lies in rad.

## Facts used
F1 (Borcherds 1992) m is graded by Z^2, dim m_(a,b) = c(ab) for (a,b) not (0,0), and
   dim m_(0,0) = 2, where j - 744 = sum c(n) q^n, so c(-1) = 1, c(0) = 0, c(n) = 0 for n < -1.
F2 (Jurisich, J. Pure Appl. Algebra 126, 1998) m = u^- + gl_2 + u^+, where u^+ is the sum of the
   m_(a,b) with a, b > 0, u^- the sum with a, b < 0, and both are free Lie algebras.
F3 (Shirshov, Witt) subalgebras of free Lie algebras are free. So a finite dimensional one
   has dimension at most 1.

## Lemma. A finite dimensional subalgebra s of m has dimension at most 6.
Grade m by d = a + b. By F1 degree 0 is gl_2, the positive part is u^+, the negative part u^-.
Let gr s be the span of the top degree components of the elements of s. It is a graded subspace
of m of the same dimension as s. It is a subalgebra: the bracket of two top components is
0 or the top component of the bracket. Its positive part is a finite dimensional subalgebra
of u^+, so of dimension at most 1 by F3. The same holds for the negative part. The
degree 0 part lies in gl_2. So dim s <= 1 + 4 + 1.

## Proof of the statement
II_{25,1} contains a root lattice A_2. The vectors e^r (r a root of A_2) and h_{-1}1 (h in the span
of A_2) lie in P_1(X2), and modulo D P_0 they span a Lie algebra sl_3. An isomorphism f that
preserves the conformal vectors maps P_n(X2) onto P_n(X1) and commutes with D. So we get
a homomorphism of Lie algebras

    sl_3 -> P_1(X2)/D P_0(X2) -> P_1(X1)/D P_0(X1) -> m.

It is not zero. For a root r put u = f(e^r), v = f(e^{-r}). In X2, e^r_1 e^{-r} = k 1 with k = 1 or
-1, so u_1 v = k 1. As u is in P_1, invariance gives (u,v) = (u_{-1} 1, v) = -(1, u_1 v) = -k. This is
not 0, so u is not in the radical. Since sl_3 is simple, the homomorphism is injective, and
m has a subalgebra of dimension 8. This contradicts the lemma. QED
