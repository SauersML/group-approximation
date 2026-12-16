---
rg: 2
id: gal-conjecture-holds-for-flag-homology-spheres
kind: claim
title: "Reported: the gamma vector of every flag homology sphere over F_2 is nonnegative (Gal's conjecture), and so the Charney-Davis conjecture holds (Gupta)"
---

**Source.** Anish Gupta, *Tate squares, Singer vanishing and Gal's conjecture*, Zenodo, 14 December 2026,
<https://doi.org/10.5281/zenodo.25208164>.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed. The record says that the work was
developed "with substantial assistance from AI research systems". It reports an audit by an AI (Claude Opus 5.5; "not human peer
review") that found no logical gaps, and 41 theorems in Lean 4, compiled without `sorry` or added axioms, that cover "the
algebraic/combinatorial core". So, by its own account, Lean does not cover the whole claim. We checked none of this.

**What we checked** (16 December 2026). We read only the abstract and the disclosure, through the public metadata at DataCite
(<https://api.datacite.org/dois/10.5281/zenodo.25208164>). We read neither the paper nor the Lean files. The record gives no link to
the Lean code that we could see.

## Statement

A simplicial complex is *flag* if every set of vertices that are pairwise joined by edges spans a simplex. For a homology sphere `L`
of dimension `d - 1` the `h`-polynomial is symmetric, so it can be written as the sum of `gamma_i t^i (1 + t)^(d - 2i)` over
`0 <= i <= d/2`. Gal's conjecture says that all `gamma_i` are at least 0 if `L` is flag.

The abstract claims this for all flag simplicial spheres and, more generally, for all finite flag homology spheres over the field
with two elements. This includes integral homology spheres, but not complexes that are homology spheres only over the rationals. For `d = 2e` the number `(-1)^e h(-1)` is `gamma_e`, so the Charney--Davis conjecture follows; the abstract states
it "in all even dimensions", that is, for even `d`; the sphere `L` itself then has odd dimension `d - 1`.

**Input.** The abstract names as topological input a vanishing theorem of Singer type, in characteristic two and for `l^2`, for finite
aspherical Poincaré duality complexes whose fundamental groups embed in right-angled Artin groups.

## What it gives us

- *Our pages.* `raag-skew-field-betti-numbers-of-finite-index-subgroups` computes Betti numbers with coefficients in skew fields for
  subgroups of finite index in a right-angled Artin group. The reported theorem is about Poincaré duality subgroups of any index. No page of ours has to change.
- *Beside the reported counterexample to the Singer conjecture in dimension seven* (X. Peng, <https://hexagonmath.org/abs/2612.02336v1>).
  As stated the two do not contradict each other: this one speaks only of groups that embed in right-angled Artin groups. If both
  hold, the fundamental groups of Peng's manifolds embed in no right-angled Artin group. Reason: a closed aspherical manifold is, up to
  homotopy, a finite aspherical Poincaré duality complex. If its group embedded in a right-angled Artin group, the `l^2` theorem would
  make all its `l^2`-Betti numbers zero, since dimension seven is odd and has no middle degree. We have no independent proof that these
  groups embed in no right-angled Artin group.
