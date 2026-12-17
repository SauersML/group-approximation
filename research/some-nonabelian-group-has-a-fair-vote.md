---
rg: 2
id: some-nonabelian-group-has-a-fair-vote
kind: claim
title: "Some nonabelian group has a rule for two voters that is unanimous, and symmetric up to one relabelling"
refuted_by:
  - groups-with-a-fair-vote-are-abelian
---

**REFUTED** by `groups-with-a-fair-vote-are-abelian`.

**Statement.** There are a nonabelian group `G`, an element `t` of `G` and a homomorphism `m : G × G → G` with `m(h,g) = t m(g,h) t^-1` and `m(g,g) = g` for all `g, h` in `G`.

**Why it was wanted.** No unitary group `U(n)` with `n ≥ 1` has a continuous rule of this kind. A group that has one could have been a candidate for a group that matrices can't imitate: see `non-mf-via-a-fair-vote`.
