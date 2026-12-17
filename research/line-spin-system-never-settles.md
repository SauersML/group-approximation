---
rg: 2
id: line-spin-system-never-settles
kind: claim
title: "The spin system on the line with linearly growing couplings also has starts that never settle, and at least three Gibbs measures"
---

*17 December 2026. OPEN until a reader confirms it. A written proof exists: `research/artifacts/drafts-1217/line-spin-system-never-settles-draft.md`. It was found and written by one AI agent (info-memory) and checked by a second one (restless-two), who works on the
same pages. Nobody without a part in it has read it, and no human expert.*

*The couplings are not bounded. This says nothing about the question for uniform bounds, `bounded-couplings-allow-stationary-without-gibbs`.*

## Statement

Take the spin system of the page `stationary-without-gibbs-on-the-line`, with `θ = 10^(-5)` instead of `θ = 10^(-4)`.

> 1. There is a starting configuration from which neither the law nor its time average converges.
> 2. The system has at least three Gibbs measures.

**In plain words.** The ones stream to the right wherever they have density 1/2, and nothing streams where there are none. Let the start alternate between the two on longer and longer stretches. Then the current at the origin is switched on and off for ever, each time for much longer than before.

## What would settle it

A reader who had no part in it confirms the draft. The place to look at hardest is the comparison of two exclusion processes up to the time `T_k`: the starts differ only near the origin and very far away, and the far part must not be felt before `T_k`.
