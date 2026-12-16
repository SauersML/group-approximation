---
rg: 2
id: fd-cohomology-does-not-decide-frobenius-stability
kind: claim
title: A finitely generated group can have the same finite-dimensional unitary representations and cohomology as the trivial group and still not be Frobenius stable
distinct_from:
  frobenius-stability-forces-degree-two-gap: that shows the two conditions are necessary for finitely presented groups; this shows that they are not sufficient for finitely generated ones.
  bs12-has-no-fd-h2-but-is-not-frobenius-stable: there the uniform bound fails; here both conditions hold.
---
**Definition.** A countable group `G` is *Frobenius stable* if for all maps `phi_n : G -> U(k_n)` with `||phi_n(gh) - phi_n(g) phi_n(h)||_2 -> 0` for all `g, h`,
in the unnormalized Frobenius norm, there are homomorphisms `psi_n : G -> U(k_n)` with `||phi_n(g) - psi_n(g)||_2 -> 0` for all `g`.

**Statement.** Let `G` be an infinite finitely generated simple group that is locally embeddable into finite groups (LEF). For example, let `G` be the commutator subgroup of the
topological full group of an infinite minimal subshift. Then:

1. Every finite-dimensional unitary representation of `G` is trivial, `H^1(G; V) = 0` for each of them, and all cup products of classes of degree one
   vanish. There are a finite set `R_0` of relations of `G` and a constant `C` such that
   `dist(b, Z^1(G; V)) <= C max_(r in R_0) |(db)(r)|` for every finite-dimensional unitary `V` and every cochain `b` on the generators. Here `d` is the map given by the Fox
   derivatives, and `V^S` has the maximum norm.
2. `G` is not Frobenius stable.
3. In the example, `H^n(G; V) = 0` for all `n >= 1` and all finite-dimensional unitary `V`. So `G` has the same finite-dimensional unitary
   representations, and the same cohomology in them, as the trivial group. The trivial group is Frobenius stable.

**What it shows.** The two conditions in `frobenius-stability-forces-degree-two-gap` look only at true finite-dimensional representations. An almost
representation can be far from all of them. By 3, no condition on finite-dimensional unitary representations and
their cohomology can decide Frobenius stability for all finitely generated groups. For finitely presented groups an exact criterion, which looks at
the almost representations themselves, is `frobenius-stability-is-a-ground-state-trace-bound`.

**Limits.** The example uses a known principle: a finitely generated group that is stable and approximable is residually finite
(De Chiffre--Glebsky--Lubotzky--Thom for finitely presented groups). `G` is not finitely presented, because finitely presented LEF groups are residually finite. For finitely presented groups we do
not know whether the two conditions are sufficient; see the Attempts in `frobenius-stability-forces-degree-two-gap`.
