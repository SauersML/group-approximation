---
rg: 2
id: schatten-stability-always-has-a-linear-rate
kind: claim
title: A finitely presented group that is stable in an unnormalized Schatten p-norm, 1 < p < infinity, is stable with a linear rate, and it is enough to find a representation at bounded distance after dilation
distinct_from:
  blsw-real-lattice-frobenius-stability: that proves Frobenius stability for certain lattices by cohomology vanishing; this is a statement about every stable group, with no cohomology in it.
---
**Setting.** Let `Gamma = <S | R>` be a finite presentation and `1 < p < infinity`. On `M_k(C)`
use the unnormalized norm `||x||_p = (Tr |x|^p)^(1/p)`; for `p = 2` this is the Frobenius norm. A
map `phi : S -> U(k)` extends to the free group on `S`. Put
`def(phi) = max_{r in R} ||phi(r) - 1||_p`.

**Statement.** The following are equivalent. In each of them the constants do not depend on the
matrix size `k`, and the condition is required for all `k`.

- (a) `Gamma` is stable: for every `eps > 0` there is `delta > 0` such that for all `k`, every
  `phi : S -> U(k)` with `def(phi) <= delta` has a homomorphism `psi : Gamma -> U(k)` with
  `||phi(s) - psi(s)||_p <= eps` for all `s in S`.
- (b) `Gamma` is stable with a linear rate: there are `C` and `delta_0 > 0` such that every `phi`
  with `def(phi) <= delta_0` has a homomorphism `psi : Gamma -> U(k)` with
  `||phi(s) - psi(s)||_p <= C def(phi)`.
- (c) There are `eta > 0` and `K < infinity` (no smallness is asked of `K`) such that every `phi`
  with `def(phi) <= eta` has a homomorphism `psi : Gamma -> U(k)` with `||phi(s) - psi(s)||_p <= K`.
- (d) There are `eta > 0` and `K < infinity` such that for every `phi : S -> U(k)` with
  `def(phi) <= eta` there are a unitary representation `Psi` of `Gamma` on some Hilbert space `H`,
  possibly infinite-dimensional, and an isometry `W : C^k -> H` with
  `||Psi(s) W - W phi(s)||_p <= K` for all `s in S`.

The point is that (d), which only asks for a bounded error and allows infinite-dimensional
representations, already gives (b). What gives (d) its force is that one `K` must serve all matrix sizes
in the unnormalized norm.

**A printed belief that this contradicts.** M. A. Garcia Morales and L. Glebsky, *Property of defect
diminishing and stability*, Int. Electron. J. Algebra 31 (2022), 49--54, prove that a finitely
presented group is stable with a linear rate if and only if it has "defect diminishing". On page 49
they write: "we do not know examples of (U(n), || . ||_p)-stable groups without the defect
diminishing. Still, we do believe that such groups should exist." For `1 < p < infinity` there are
none. Their norm `|| . ||_p` is the unnormalized one. The quoted sentences are in the journal version,
not in arXiv:1911.11752.

**What it says about cohomology.** F. Fournier-Facio, arXiv:2512.09180v2, constructs Frobenius
stable groups with `H^2(Gamma; V)` nonzero for every nonzero unitary `V`. A remark there says that it "is
tempting to say that Gamma is Frobenius stable with a superlinear rate. However, our
non-vanishing result says nothing about alpha", where `alpha` in `H^2(Gamma; V)` is the class that
De Chiffre--Glebsky--Lubotzky--Thom attach to an asymptotic homomorphism. By this claim the rate is
linear for every finitely presented one. By the results quoted in that remark (De
Chiffre--Glebsky--Lubotzky--Thom and Garcia Morales--Glebsky), a finitely presented group is
therefore Frobenius stable if and only if `alpha = 0` for every asymptotic homomorphism. So
the vanishing of these classes is an exact criterion, and not only a sufficient one.

**Limits.** Nothing is claimed for `p = 1` or for normalized norms. For `p = 1` the proof gives a new
defect of the same order as the old one, so there is no gain. For the operator norm the
equivalence is false: there (c) holds with `K = 2` for every group, since any two unitaries are at distance
at most 2. No group is shown to be stable here. Passing through a dilation to a
representation on a larger space is a standard tool (compare M. De Chiffre, N. Ozawa, A. Thom,
arXiv:1706.04544, for amenable groups). We found no earlier proof of this statement in arXiv and web searches on 2026-12-15.
