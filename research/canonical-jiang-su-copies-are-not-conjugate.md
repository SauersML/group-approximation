---
rg: 2
id: canonical-jiang-su-copies-are-not-conjugate
kind: claim
title: "The two canonical copies of the Jiang-Su algebra in its full free square are not approximately unitarily equivalent"
---

**ESTABLISHED (2026-12-16)** by `jiang-su-copies-not-conjugate-via-pagliero`.

Let `Z *_C Z` be the full unital free product of two copies of the Jiang–Su algebra. There is no sequence of unitaries `u_n` in it
such that `u_n i_0(z) u_n^* → i_1(z)` for every `z` in `Z`, where `i_0` and `i_1` are the two canonical embeddings.

**What it changes for us.** `stw99-problem-lxiii-z-embedding-uniqueness` is refuted, and so are
`stw63-canonical-free-product-copies-are-aue` and `stw63-all-z-embeddings-asymptotically-unitary`. K-theory, traces and ideals
do not see the difference (`z-embedding-invariants-collapse-before-cu`).

**Where uniqueness holds.** For embeddings into a *selfless* C\*-algebra, for example the reduced C\*-algebra of a free group,
any two unital embeddings are asymptotically unitarily equivalent (Theorem B of the paper).

**Open.** Do `i_0` and `i_1` induce different maps of Cuntz semigroups? See `stw63-distinct-cu-maps-counterexample`.
