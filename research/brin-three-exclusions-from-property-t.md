---
rg: 2
id: brin-three-exclusions-from-property-t
kind: route
title: "Property (T) alone excludes MF, sofic and hyperlinear models of nV"
target: brin-higher-tapes-three-exclusions
requires:
  - brin-all-finite-tapes-kazhdan
  - higher-brin-groups-via-branching-pairs
  - sofic-implies-hyperlinear
---

A second proof of the target. It uses property (T), and none of the direct collapse arguments for `2V`.

Let `n >= 2` and `G = nV`. `G` has property (T) by `brin-all-finite-tapes-kazhdan` (written proof, reviewed by AI agents only; no human expert and no proof assistant has checked it; large `n` is due to Sauer
and Schesler, preprint). So by `higher-brin-groups-via-branching-pairs` every homomorphism from `G` to the unitary group of a tracial matrix
ultraproduct, or of a norm corona of matrix algebras, is trivial. A countable hyperlinear group embeds in a group of the first kind, and a countable MF group in one of the second kind. `G` is countable and not
trivial, so it is neither hyperlinear nor MF. Sofic groups are hyperlinear (`sofic-implies-hyperlinear`), so `G` is not sofic.

**Credit.** That property (T) of `nV` excludes hyperlinear models of the same `nV` is Corollary A.5 of Fournier-Facio's appendix to Sauer and Schesler, arXiv:2610.09524v2, https://arxiv.org/abs/2610.09524, a preprint. The
appendix proves it with Corollary D of Alekseev, Liu and Thom (`hyperlinear-infranormal-pair-centralizer-is-normal`). Its Theorem A.10 excludes MF models of `(n+1)V`, one dimension higher.
