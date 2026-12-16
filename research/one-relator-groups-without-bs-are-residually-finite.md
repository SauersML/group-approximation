---
rg: 2
id: one-relator-groups-without-bs-are-residually-finite
kind: claim
title: "A finitely generated one-relator group without Baumslag-Solitar subgroups is linear over the integers, hence residually finite (OpenAI)"
---
**ESTABLISHED** by `one-relator-without-bs-residually-finite-proof`. The result is due to
OpenAI, [*Virtual compact specialness of hyperbolic one-relator groups*](https://github.com/openai/math/tree/main/preprints/Virtual-compact-specialness-of-hyperbolic-one-relator-groups-September-25-2026), 25 September 2026, Sections 18 and 18.1.

**Statement.** Let `X` be finite and `r` in `F(X)`. If `G = <X | r>` contains no subgroup isomorphic to `BS(m,n)` with `m, n`
nonzero, then `G` embeds in `GL_N(Z)` for some `N`. In particular `G` is residually finite.

**In plain words.** If a group with one relation has an element that no finite quotient sees, then it contains a
Baumslag--Solitar group.

**What it gives us.** Every search for a one-relator group with bad finite quotients can be restricted to relators whose group
contains some `BS(m,n)`. The converse fails: `Z^2 = BS(1,1)` is residually finite.
