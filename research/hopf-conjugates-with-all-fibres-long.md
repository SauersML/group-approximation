---
rg: 2
id: hopf-conjugates-with-all-fibres-long
kind: claim
title: "The Hopf fibration of the three-sphere can be moved by a diffeomorphism so that all fibres become as long as one likes, measured by the old connection form"
distinct_from:
  long-periods-on-s3-need-large-stretching: "that says that this cannot be done with bounded geometry; here nothing is said about the size of the derivatives"
---

Let `Z` be the field of the Hopf circle action on `S^3` with period 1, and `l` the connection form of the round Hopf fibration, `l(Z) = 1`.

**Theorem.** For every `K` there is a diffeomorphism `g` of `S^3` such that `X = g_*Z` satisfies `l(X) > 0` everywhere and every closed orbit of `X` has `l`-length at least `K`.

**In words.** All orbits of `X` are circles, all of them are long, and all of them always go forward. The device: in a small box, wind the fibres around a disc, squeeze the disc, unwind it while it is small, and let it grow again. The winding gains length, the unwinding costs hardly any.

**Remark.** `X` is not a Reeb field of a form with the same volume, because the squeezing does not preserve area.

**Use.** It is one step of a construction that was meant to lead to a minimal flow, see `three-sphere-has-a-minimal-flow`. The step cannot be repeated with bounded constants.

**Status.** Proved by hand by an AI agent and read by another one. No human expert has read it. No search for earlier sources was made, and nothing is claimed about novelty.
