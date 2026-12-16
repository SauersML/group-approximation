---
rg: 2
id: virtual-fibering-criterion-fails-in-dimension-7
kind: claim
title: "Reported: some closed aspherical 7-manifold with RFRS group and vanishing L2-Betti numbers over all fields does not virtually fiber over the circle, against a conjecture of Kielak (Peng)"
distinct_from:
  virtually-rfrs-pd3-groups-are-3-manifold-groups: that is a positive result in dimension three; this is a reported counterexample in dimension seven.
---
**Source.** Contributed by Xuyang Peng: *A counterexample to Kielak's virtual fibering conjecture for aspherical manifolds*, <https://hexagonmath.org/abs/2612.02589v1>, 16 December 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the source names GPT-6.3 Astra as the author of proofs and text.

**What we checked** (16 December 2026). We read Theorem A, the conjecture as quoted there and the introduction. We did not check the proof.

## Statement

There is a closed connected orientable smooth aspherical 7-manifold `M` whose fundamental group `G` is RFRS (residually finite rationally solvable) and has vanishing L2-Betti numbers in every degree over every field, such that for every subgroup `H` of finite index and every epimorphism from `H` onto `Z` the kernel is not finitely presented. In particular no finite cover of `M` fibers over the circle (Theorem A).

Over a field `k` the L2-Betti numbers are dimensions over the Hughes-free division ring of `kG`; for the rational numbers they are the ordinary ones.

This is a counterexample to Conjecture 4.6 of Kielak as quoted in the paper: a closed aspherical manifold with RFRS group virtually fibers over the circle if and only if these numbers vanish.

By a theorem of Fisher, Italiano and Kielak, cited there, some such kernel is an orientable Poincaré duality group of dimension six over every field. So homology sees a fibre, and only finite presentation fails.

## What it gives us

- Homological criteria with coefficients in all fields do not detect finite presentation of a kernel, not even for Poincaré duality groups.
- Dimension three is not affected, and so neither is `virtually-rfrs-pd3-groups-are-3-manifold-groups`.
