---
rg: 2
id: p-adic-section-conjecture-holds
kind: claim
title: Over a p-adic field the rational points of a curve of genus at least two correspond exactly to the conjugacy classes of splittings of its fundamental exact sequence (OpenAI)
---

**ESTABLISHED (literature import)** by `p-adic-section-conjecture-holds-citation`. The result is OpenAI's, not ours.

Let `k` be a finite extension of `Q_p` and `X` a smooth proper geometrically connected curve over `k` of genus at least two. Its étale
fundamental group fits into an exact sequence

`1 -> pi_1(X over the algebraic closure of k) -> pi_1(X) -> G_k -> 1`,  with `G_k` the absolute Galois group of `k`.

A rational point of `X` gives a continuous splitting `G_k -> pi_1(X)`, well defined up to conjugation by the geometric group on the
left. **Theorem.** This map from `X(k)` to conjugacy classes of continuous splittings is a bijection, for every prime `p`.

*Over number fields.* According to the abstract, the paper also gets Grothendieck's section conjecture for those smooth proper
geometrically connected curves of genus at least two whose finite-cover descent locus equals the set of rational points. This includes the modular curves `X_0(N)` and `X_1(N)` of
genus at least two over `Q`.

**What it gives us.**

- Rational points become pure group theory: `X` has a point over `k` if and only if the sequence of profinite groups splits, and the
  points are counted by the conjugacy classes of splittings.
- It is a model of a statement in which an extension of groups remembers the set of rational points exactly, with nothing lost and
  nothing added. That the extension determines the curve itself is a different statement and is not claimed here. No page of ours uses
  the theorem so far.

**What it does not say.** The section conjecture over number fields in general stays open there. Curves that are not proper are not covered.

Source: OpenAI, *The p-adic section conjecture*, 6 October 2026, https://github.com/openai/math/tree/main/preprints/The-p-adic-section-conjecture-October-6-2026
