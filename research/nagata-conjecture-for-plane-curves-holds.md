---
rg: 2
id: nagata-conjecture-for-plane-curves-holds
kind: claim
title: A plane curve of degree d has total multiplicity less than d sqrt(r) at r >= 10 very general points (OpenAI)
---

**ESTABLISHED (literature import)** by `nagata-conjecture-for-plane-curves-holds-citation`. The result is OpenAI's, not ours.

**Theorem.** Let `r >= 10`. For all `r`-tuples of distinct points of the complex projective plane outside a countable union of proper closed subsets the following
holds. If a nonzero effective plane curve of degree `d >= 1` has multiplicity at least `m_i` at the `i`-th point, then

`m_1 + ... + m_r < d sqrt(r)`.

The curve may be reducible and may have repeated components, and one exceptional set serves for all degrees and all multiplicities. The paper
extends the theorem to every uncountable algebraically closed field of characteristic zero.

**What it gives us.**

- *Equal multiplicities.* A curve with multiplicity at least `m` at all `r` points has degree greater than `m sqrt(r)`. So on the blowup of the plane at these points, if
  a class `d L - m (E_1 + ... + E_r)` with `d >= 1` and `m >= 0` contains an effective curve, its self-intersection `d^2 - r m^2` is positive.
- By the paper the multipoint Seshadri constant of a line at such points is `1/sqrt(r)`, which is irrational if `r` is not a square.
- No page of ours uses it so far.

**What it does not say.** Nothing for fewer than ten points: at nine points a cubic always exists, so the strict inequality fails there. The introduction gives no explicit points for
which it holds.

Source: OpenAI, *Nagata's conjecture for plane curves*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Nagatas-Conjecture-for-Plane-Curves-September-23-2026
