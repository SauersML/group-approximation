---
rg: 2
id: semialgebraic-universal-covers-are-products
kind: claim
title: "If the universal cover of a normal projective variety is semialgebraic, it is a product of a bounded symmetric domain, an affine space and a projective variety (OpenAI)"
---
**ESTABLISHED (literature import)** by `semialgebraic-universal-covers-are-products-via-openai`. The theorem is due to
OpenAI, [*Semialgebraic universal covers of normal projective varieties*](https://github.com/openai/math/tree/main/preprints/Semialgebraic-universal-covers-of-normal-projective-varieties-September-24-2026), 24 September 2026.

Part 2 is due to OpenAI, [*Symmetry of semialgebraic bounded domains with compact quotient*](https://github.com/openai/math/tree/main/preprints/Symmetry-of-semialgebraic-bounded-domains-with-compact-quotient-September-24-2026), 24 September 2026.

**In plain words.** Unroll a compact algebraic variety completely. Usually the result is wild. If it can be described by finitely many
polynomial inequalities, then it is one of the obvious examples: a symmetric domain, a flat space, a compact piece, or a product
of these.

**Statement.**
1. *Kollar--Pardon conjecture.* Let `X` be a connected normal projective complex variety. Its universal cover is biholomorphic to
   a semialgebraic open subset of a projective variety if and only if it is biholomorphic to `D x C^m x F` with `D` a bounded symmetric
   domain, `m >= 0` and `F` a simply connected normal projective variety. (`D` and `F` may be points.)
2. *Bounded domains.* Let `U` be a nonempty connected bounded semialgebraic open subset of a complex affine variety, and let a group of
   biholomorphisms act on `U` properly discontinuously with compact quotient. Then `U` is smooth and biholomorphic to a bounded
   symmetric domain. The group need not act freely.

**History, as told in the papers.** Both questions are from Kollar and Pardon, who proved a case with lattices. Nakayama treated
covers that are affine spaces, and Claudon, Hoering and Kollar quasi-projective covers, both assuming abundance. For part 2, Frankel
had proved the same conclusion for bounded convex domains, and Zimmer for bounded domains with a boundary of class `C^(1,1)` that
cover a compact manifold (they are balls). Vey's theorem on divisible Siegel domains is an input of part 2. The proof
of part 1 uses another paper of OpenAI, on fundamental groups of special compact Kaehler manifolds. (Their paper on log abundance is
needed only for additional statements on quasi-projective covers.)

**What it gives us.** In part 2 the group is a cocompact lattice in the automorphism group of a bounded symmetric domain. That
is a linear group, so the acting group is finitely generated, residually finite and virtually torsion-free (Malcev, Selberg).
So groups without these properties never act in this way on a bounded semialgebraic set.
