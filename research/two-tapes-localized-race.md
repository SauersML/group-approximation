---
rg: 2
id: two-tapes-localized-race
kind: route
title: "Use a single resolvent scale instead of recovering the Choi state"
target: brin-2v-tracial-collapse
requires: ["two-tapes-channel-closure", "two-tapes-one-scale"]
artifacts:
  - research/artifacts/two-tapes-branches/localized-audit.md
---

**Superseded on 2026-12-15 by `brin-2v-tracial-collapse-proof`.** That route has a blind review by an AI agent; this one has only internal checks. This route is not independent of it: it uses sections 1 to 5, the minimax step of section 7 and section 8 of the same note. No error in it is known. The claim `two-tapes-one-scale` is not superseded: it gives an explicit rate.

Alternate proposed proof. Use §§1–5, the opening minimax step of §7 and the amplification of §8 in two-tapes-choi-game.md, with U=U₁ throughout. Before minimax require both the mark and its inverter in chart zero to commute to 1/n with every other transported good channel, by the very same inclusion of supports. Directly omit the competitor from each occurrence of Y in the one mixed test, then apply the attached finite estimate. No tightness or square-root reconstruction claim for arbitrary channels is required. Not external verification.
