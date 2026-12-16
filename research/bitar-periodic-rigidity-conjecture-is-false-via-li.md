---
rg: 2
id: bitar-periodic-rigidity-conjecture-is-false-via-li
kind: route
title: A group without weakly aperiodic rules is periodically rigid for a trivial reason
target: bitar-periodic-rigidity-conjecture-is-false
requires: []
---
**Input** (Wentao Li and GPT-6.2 Astra, *A non-virtually-free group with decidable domino problem*, 2026, Theorem 1). There is a group `G` with two generators such that

- (a) `G` contains finite subgroups of unbounded order;
- (b) every nonempty subshift of finite type on `G` contains a configuration that factors through a finite quotient of `G`.

**`G` is periodically rigid.** Let `x` be a configuration as in (b), and let `K` be the kernel of the map to the finite quotient. Then `K` has finite index in `G` and fixes `x`. So the orbit of `x` is finite. Hence no nonempty subshift of finite type on `G` is weakly aperiodic. (The empty subshift satisfies both definitions, if one admits it.) So every weakly aperiodic subshift of finite type on `G` is strongly aperiodic.

**`G` is infinite, and neither virtually `Z` nor virtually `Z^2`.** It is infinite by (a). Suppose that `G` has a torsion-free subgroup of finite index `d`. A finite subgroup `F` of `G` acts on the `d` cosets of it, and the action is free, because the stabilizers are finite subgroups of conjugates of a torsion-free group, hence trivial. So the order of `F` divides `d`. This contradicts (a). QED

*Changes after the review.* Only wording, scope and credits were changed, as the reader proposed. The new text was not read again.
