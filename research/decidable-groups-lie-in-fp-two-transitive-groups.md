---
rg: 2
id: decidable-groups-lie-in-fp-two-transitive-groups
kind: claim
title: Every finitely generated group with solvable word problem embeds in a finitely presented group with a faithful two-transitive action on a countable set and finitely generated point stabilizers
distinct_from:
  permutational-boone-higman-conjecture: that asks for a type (A) action, with finitely many orbits of pairs; this gives a single orbit of ordered pairs of distinct points, and implies it.
  every-countable-group-lies-in-a-faithful-ha2-actor: that has no finite presentation of the actor; finite presentation is the content here.
---

**Statement.** Let `G` be a finitely generated group with solvable word problem. There is a finitely presented group
`Γ ⊇ G` acting faithfully and two-transitively on a countably infinite set `X`, such that every point stabilizer is
finitely generated.

**Addendum (affine form).** One can take `X = S`, an infinite elementary abelian 2-group, and `Γ = S ⋊ W` with `W <= Aut(S)`
finitely generated and transitive on `S \ {0}`, where `S` acts by translations and `W` by automorphisms.

**Shape of the construction.** With `B, A, φ, R, ψ` from `fp-algebra-mapping-into-its-simple-subalgebra`, `Γ` is the
mapping torus `⟨B^6 ⋊ St_6(R), t | t^(-1) g t = Θ(g)⟩` of the endomorphism `Θ` induced by `φ` and `ψ`. `Θ` need not be
injective, but it kills the Steinberg kernel (`split-coefficient-maps-kill-steinberg-kernels`). So `Γ ≅ (M^6 ⋊ E) ⋊ Z`, where
`M = lim(B, φ)`, `E = lim E_6(R)`, and `X = M^6`.

**Consequences.** The addendum gives `decidable-groups-embed-in-orbit-finite-affine-actors`. The statement gives `permutational-boone-higman-conjecture` through `pbh-via-fp-two-transitive-groups`, and then
`boone-higman-conjecture` through `boone-higman-via-permutational-boone-higman`.

**Source.** OpenAI, *Finite algebraic envelopes and the Boone–Higman conjecture*, 23 September 2026, Theorem 1.2
([paper](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Finite-algebraic-envelopes-and-the-Boone-Higman-conjecture-September-23-2026)),
read 2026-12-15. As of that date it is a preprint without journal review, and we found no published check by an outside
expert. Its authors report a Lean formalization of their Theorem 1.1 (the Boone–Higman conjecture). Their public Lean sources also
contain a theorem `envelope`, labelled as Theorem 1.2, which is the statement here (without the addendum). We have not
built or audited that code. An outside rerun of that Lean proof is public:
a [certificate](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json) in Carlos Toledo's public repository [cert-machine](https://github.com/carlostoledo1891/cert-machine)
(run of 10 October 2026, entry `BooneHigman`) reports that the Lean kernel and the independent kernel nanoda both accept
the authors' proof of their
formal version of Theorem 1.1. It says itself that this does not compare the formal statement with the paper. So this
checks the machine proof.
It is not a reading of the paper by an expert. The
graph therefore carries the full proof,
in `decidable-groups-lie-in-fp-two-transitive-groups-proof` and the nodes it requires. The mathematical credit belongs to
the source.

**State of checking (2026-12-15).** The source is an unrefereed preprint, and the mathematics is its authors', not ours. This
write-up was checked by AI referees only. We have not built the authors' Lean proof of their main theorem.
