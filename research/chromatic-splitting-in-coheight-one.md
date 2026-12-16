---
rg: 2
id: chromatic-splitting-in-coheight-one
kind: claim
title: "For h ≥ 2 and odd primes p such that p-1 does not divide h-1, the K(h-1)-local sphere splits off the K(h-1)-localization of the K(h)-local sphere (Barthel, Mann, Ray, Schlank, Senger, Weinstein and Zhou)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Tobias Barthel, Lucas Mann, Rin Ray, Tomer M. Schlank, Andrew Senger, Jared Weinstein and Xinyu Zhou, [*On the chromatic splitting conjecture in coheight 1*](https://arxiv.org/abs/2611.27879), arXiv 2611.27879v1, 20 November 2026, Theorem A, Corollary B and Theorem C.

**Statement.** Let `S_K(h)` be the localization of the sphere spectrum at Morava K-theory of height `h` and an odd prime `p`, let `L` be the localization at `K(h-1)`, and let `h ≥ 2`.
1. If `p-1` does not divide `h-1`, then the canonical map from the function spectrum of `BZ_p` into `S_K(h-1)` to `L S_K(h)`, a map of `E_∞`-rings, has a retraction. In particular the unit map `S_K(h-1) → L S_K(h)` splits.
2. For `h = 2` this map from the function spectrum to `L S_K(2)` is an isomorphism.

**The question it answers.** The part of coheight one of Hopkins's weak chromatic splitting conjecture, for primes with the stated condition. Part 2 was known from calculations of Shimomura and Yabe for `p > 3` and of Goerss, Henn, Karamanov, Mahowald, Rezk and Shimomura for `p = 3`; the proof here is different. In Remark 5.1.6 the authors mention two later developments in coheight one, both produced with AI: a disproof of the weak form for primes that are small relative to `h`, reported by Beaudry and Schlank, and a proof of the strong form for `p > h+1`, claimed in a document of OpenAI.

**What it gives us.** It fits with `weak-chromatic-splitting-conjecture-is-false`, where the map before the localization at `K(h-1)` has no left inverse at height `h = p` for `p ≥ 5` and at height `h = p+1` for `p ≥ 7`. At height `p` the condition fails, because `p-1` divides `p-1`. At height `p+1` it holds for every odd `p`, because `p-1` does not divide `p`; so for `p ≥ 7` the map there splits after this localization but not before. Related: `strong-chromatic-splitting-fails-at-height-three`.
