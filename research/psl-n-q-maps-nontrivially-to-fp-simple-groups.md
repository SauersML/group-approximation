---
rg: 2
id: psl-n-q-maps-nontrivially-to-fp-simple-groups
kind: claim
title: For infinitely many n there is a nontrivial homomorphism from PSL_n(Q) to a finitely presented simple group
distinct_from:
  gl-n-q-embeds-in-fp-simple-group: that asks for embeddings of every GL_n(Q); this asks only for nontrivial homomorphisms of the simple groups PSL_n(Q) for infinitely many n, and is equivalent to it by gl-n-q-root-needs-only-nontrivial-psl-maps.
  gl-n-q-root-needs-only-nontrivial-psl-maps: that is the established equivalence; this is the target in its weakest form.
---

**ESTABLISHED (2026-12-16)** by `psl-n-q-maps-nontrivially-to-fp-simple-groups-via-bh`, from OpenAI's proof of the
Boone--Higman conjecture
([paper](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Finite-algebraic-envelopes-and-the-Boone-Higman-conjecture-September-23-2026),
`boone-higman-conjecture`). The text below was written while this was open. Explicit or smaller hosts are still of
interest.

For infinitely many `n >= 2` there are a finitely presented simple
group `S` and a nontrivial homomorphism `PSL_n(Q) -> S`. It is enough to map
`PSL_n(Q)` nontrivially into any group that embeds in a finitely presented
simple group, and for odd `n` one may use `SL_n(Q) = PSL_n(Q)`.

By `gl-n-q-root-needs-only-nontrivial-psl-maps` this is equivalent to
`gl-n-q-embeds-in-fp-simple-group`; route `gl-n-q-root-via-nontrivial-psl-maps`
records the direction into the root. It is the form to aim a construction at
when faithfulness is the awkward part, for example after passing to a quotient.

## Attempts

None beyond those of the root.
