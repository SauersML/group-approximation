---
rg: 2
id: one-relator-groups-without-bs-are-hyperbolic
kind: claim
title: "A finitely generated one-relator group without Baumslag-Solitar subgroups is hyperbolic (OpenAI)"
---
**ESTABLISHED (literature import)** by `one-relator-groups-without-bs-are-hyperbolic-via-openai`. The theorem is due to
OpenAI, [*Baumslag-Solitar-free one-relator groups are hyperbolic*](https://github.com/openai/math/tree/main/preprints/Baumslag-Solitar-free-one-relator-groups-are-hyperbolic-September-25-2026), 25 September 2026.

**In plain words.** A group with a single defining relation is either negatively curved, or it contains one of the well-known
bad groups `BS(m,n) = <a, t | t a^m t^-1 = a^n>`. There is no third possibility.

**Statement.** Let `X` be a finite set and `r` a word in the free group on `X`. If `G = <X | r>` has no subgroup isomorphic to
`BS(m,n)` for any nonzero integers `m, n`, then `G` is word-hyperbolic. Trivial relators and proper powers are allowed. The
converse is classical: hyperbolic groups have no such subgroups.

**History, as told in the paper.** Gersten asked the question. For proper powers it is Newman's spelling theorem. Linton proved
it for negative immersions and gave a criterion through hierarchies
(`linton-z-stable-one-relator-hierarchy-theorem`); the case of primitivity rank two was what remained.

**What it gives us.**
- To see that a one-relator group is hyperbolic, it is enough to exclude Baumslag--Solitar subgroups. In our lists of short
  relators (`length15-16-free-piece-residue-classes-hyperbolic-special`,
  `length21-singular-relators-z-stable-hierarchy-special`) this was one of two conditions; the second one, the Z-stable
  hierarchy, is no longer needed (for virtual specialness use `hyperbolic-one-relator-groups-are-virtually-special`).
- Together with `hyperbolic-one-relator-groups-are-virtually-special` it gives
  `one-relator-groups-without-bs-are-residually-finite`.
