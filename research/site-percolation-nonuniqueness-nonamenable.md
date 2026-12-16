---
rg: 2
id: site-percolation-nonuniqueness-nonamenable
kind: claim
title: "Reported: site percolation on every nonamenable quasi-transitive graph has a phase with infinitely many infinite clusters (Pei)"
distinct_from:
  fpbs-benjamini-schramm-universal: that is bond percolation on Cayley graphs, a theorem of OpenAI; this is site percolation on all nonamenable quasi-transitive graphs.
---
**Source.** Contributed by Yan Ru Pei: *Nonuniqueness of site percolation on nonamenable quasi-transitive graphs*, <https://hexagonmath.org/abs/2611.00251v1>, 10 November 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks it "A mix of human-written and AI-generated text. Human understanding: some parts"; the source names Claude Opus 5.5 for finding and writing the proof, steered by Pei. The proof uses three texts that are not refereed: OpenAI's theorem on bond percolation, a section of Tran and Nguyen, arXiv:2609.07026, and a companion paper of Pei.

**What we checked** (16 December 2026). We read Theorem 1.1, Corollary 1.2 and the introduction. We did not check the proof.

## Statement

Let `G` be an infinite connected locally finite quasi-transitive graph that is not amenable. For independent site percolation on `G` with parameter `p`:

1. at the critical value `p_c` the matrix of connection probabilities is a bounded operator on square-summable functions;
2. it stays bounded a little above `p_c`, and `p_c < p_u`, where `p_u` is the uniqueness threshold;
3. there is an interval above `p_c` such that in the standard coupling there are almost surely infinitely many infinite clusters for all parameters in the interval at once.

The same holds for bond percolation, which is site percolation on the line graph.

**The question.** Benjamini and Schramm, 1996.

## What it gives us

- For bond percolation the theorem is OpenAI's, see `fpbs-benjamini-schramm-universal`. The new part is the site form, which contains it.
