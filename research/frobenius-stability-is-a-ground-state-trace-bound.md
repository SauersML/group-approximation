---
rg: 2
id: frobenius-stability-is-a-ground-state-trace-bound
kind: claim
title: A finitely presented group is Frobenius stable exactly when matrices below its twisted Laplacians have trace at most a constant times the squared defect
distinct_from:
  schatten-stability-always-has-a-linear-rate: that gives the equivalence with a bounded dilation error; this computes the best dilation error exactly, by a dual problem in the group C*-algebra.
  frobenius-stability-forces-degree-two-gap: that is a necessary condition near true representations; this is an equivalence for all almost representations.
---
**The picture.** An almost representation `phi` twists the Laplacian of the group. For a true representation no positive
amount of energy can be taken out of the twisted Laplacian: `E(phi) = 0` below. A defect lifts the energies. The group is stable exactly when,
for small defect, the total lift is at most a constant times the square of the defect. For `Z^2` the twist is a magnetic field and
the lift is the lowest Landau level: it is linear in the field, not quadratic, and this is why `Z^2` is not stable.

**Setting.** `Gamma = <S | R>` is finitely presented and `C*(Gamma)` is its full group C*-algebra. For `phi : S -> U(k)` let
`def(phi) = max_(r in R) ||phi(r) - 1||_2`, in the unnormalized Frobenius norm (0 if `R` is empty). Let `phi^c(s)` be the complex conjugate matrix. Put

    Delta_phi = sum_(s in S) |1 - phi^c(s) (x) s|^2   in M_k (x) C*(Gamma),        |x|^2 = x^* x,
    E(phi)    = max { tr Y : Y = Y^* in M_k,  Y (x) 1 <= Delta_phi }.

**Statement.**

1. `E(phi)` is the smallest value of `sum_(s in S) ||Psi(s) W - W phi(s)||_2^2`, over all unitary representations `Psi` of `Gamma` on Hilbert
   spaces `H` and all isometries `W : C^k -> H`. Moreover `E(phi + phi') = E(phi) + E(phi')` for direct sums.
2. The following are equivalent.
   - (a) `Gamma` is Frobenius stable: for every `eps > 0` there is `delta > 0` such that for all `k` every `phi` with `def(phi) <= delta` is within `eps`
     of a homomorphism `Gamma -> U(k)` on `S`.
   - (b) There are `eta > 0` and `C` such that `E(phi) <= C def(phi)^2` for all `k` and all `phi : S -> U(k)` with `def(phi) <= eta`.
   - (c) There are `eta > 0` and `K` such that `E(phi) <= K` for all `k` and all `phi : S -> U(k)` with `def(phi) <= eta`.
3. Let `lambda(phi)` be the smallest point of the spectrum of `Delta_phi`. If `Gamma` is Frobenius stable, then
   `lambda(phi) <= C def(phi)^2/k` for `def(phi) <= eta`.
4. *Example.* Let `Gamma = Z^2` and let `phi_n` be the pair of clock and shift matrices of size `n >= 32`. Then `lambda(phi_n) >= pi/n`, so
   `E(phi_n) >= pi`, while `def(phi_n)^2 <= 4 pi^2/n`. So `Z^2` is not Frobenius stable.

**How to use it.** To show that a group is not stable, give matrices `phi` with small defect and one matrix `Y` with
`Y (x) 1 <= Delta_phi` and a trace that is large compared with `def(phi)^2`. No distance to an unknown representation has to be estimated. If finite-dimensional
representations separate the points of `C*(Gamma)`, the inequality has to be checked only in those.

**Limits.** This is an exact criterion, but not a cohomological one, and it decides no new group by itself. It is for the Frobenius norm only,
because the duality uses the scalar product. That `Z^2` is not stable is known (Voiculescu; De Chiffre--Glebsky--Lubotzky--Thom). The tools
(Stinespring dilation, extension of positive functionals) are standard. We found no earlier statement of the criterion in
web searches on 2026-12-16.
