---
rg: 2
id: titz-witzel-lattice-is-non-hyperlinear-or-llp-failure
kind: claim
title: Each simple Titz-Witzel lattice is a non-hyperlinear witness or a torsion-free simple LLP failure separating nothing known
distinct_from:
  kac-moody-lattice-is-non-hyperlinear-or-llp-failure: that dichotomy runs at the non-uniform Kac--Moody lattices where the LP side is still an open fork; this runs at the uniform Titz-Witzel simple lattices where LP failure is proved, so the alternative is sharper: LLP here would simultaneously produce the witness and separate LLP from LP.
  titz-witzel-lattices-fail-lp: that is the unconditional LP failure; this is the resulting two-horn alternative for the LLP question.
---

**THEOREM.**  Let `Gamma^` be one of the five simple Titz Mite--Witzel
CAT(0) Kazhdan groups.  Exactly one of the following holds:

```text
(a) Gamma^ is not hyperlinear — an explicit finitely presented
    torsion-free SIMPLE non-hyperlinear group, closing the goal; or
(b) Gamma^ is hyperlinear, and then C^*(Gamma^) fails the LLP (while it
    fails LP unconditionally), Gamma^ is not weakly ucp-stable, and any
    eventual LLP proof for any group in the class would separate LLP
    from LP for group C*-algebras.                               (TWD1)
```

In case (b) the LLP failure is of a kind not covered by any published
mechanism: `Gamma^` is simple (so the Ioana--Spaas--Wiersma
finite-dimensional realizability condition is vacuous — scalar-image
projective representations only), torsion-free (so no char-p module
pair exists), normalizes no distorted `Z^k`
(`twin-lattices-exclude-known-llp-fences` part (b)), and has property A
subgroups (part (d)), so neither known LLP-failure family embeds.  The
candidate is therefore strictly sharper than the Kac--Moody one on every
axis on which they differ: uniform, torsion-free, explicit small
presentations (15 generators, 24 short relations at q = 2), LP-status
decided, and the same closed refutation surface.

**Note (2026-12-15): if two recent preprints are right, the LLP failure in (b) holds in any case.** The five groups contain `F_2 x F_2` (`simple-titz-witzel-groups-contain-f2-x-f2`). Ioana, arXiv:2611.36797, and Roydor, arXiv:2611.31147 (both not refereed),
give that `C^*` of a group with such a subgroup fails the LLP (`f2xf2-full-cstar-algebra-fails-llp`). If this is right:

- `C^*(Gamma^)` fails the LLP whether or not `Gamma^` is hyperlinear (`simple-titz-witzel-full-cstar-algebras-fail-llp`). The dichotomy stays true, but it no longer says anything about hyperlinearity, and these groups are no longer candidates for a non-hyperlinear group by this route.
- The remarks above that rest on an open LLP question are superseded: that no published mechanism covers the failure, that "neither known LLP-failure family embeds", that the candidate is "strictly sharper than the Kac--Moody one", the "same closed refutation surface", and in `distinct_from` that the LLP
  here would give a witness and separate the LLP from the LP.
- Not shown: that `Gamma^` is not weakly ucp-stable when it is not hyperlinear.

**Correction (2026-12-15).** "15 generators, 24 short relations at q = 2" above is the presentation of the extension of `Gamma_1^2` by a group of order 2 (Titz Mite--Witzel, arXiv:2509.05054v2, Proposition 4.3). That extension has torsion and is not simple. The simple group `Gamma_1^2` has the presentation of
Corollary 4.4 there, with 14 generators, once a misprint is corrected: the eighth relator repeats the sixth and should be `h_9^-1 h_8 h_2^-1` (found and checked by the referee of this note).
