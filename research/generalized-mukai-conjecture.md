---
rg: 2
id: generalized-mukai-conjecture
kind: claim
title: "A smooth Fano manifold of dimension n, Picard number r and pseudoindex i satisfies r(i - 1) <= n, with equality only for powers of a projective space (OpenAI)"
---
**ESTABLISHED (literature import)** by `generalized-mukai-conjecture-via-openai`. The theorem is due to
OpenAI, [*The generalized Mukai conjecture*](https://github.com/openai/math/tree/main/preprints/The-Generalized-Mukai-Conjecture-September-24-2026), 24 September 2026.

**In plain words.** Fano manifolds are the positively curved ones among the shapes given by polynomial equations. Two numbers describe such a shape: how many independent kinds of curves it has, and how large its simplest curves are. Both cannot be large at once, and the extreme case is a product of equal projective spaces.

**Statement.** Let `X` be a smooth connected complex projective variety of dimension `n >= 1` whose anticanonical divisor `-K` is ample. Let `r` be its Picard number and `i` its pseudoindex, the smallest value of `-K.C` for a rational curve `C` in `X`. Then `r(i - 1) <= n`, and equality holds exactly if `X` is isomorphic to the product of `r` copies of the
projective space of dimension `i - 1`.

**History, as told in the paper.** The conjecture goes back to Mukai; the form with the pseudoindex is due to Bonavero, Casagrande, Debarre and Druel. Wisniewski had introduced the pseudoindex and proved that `2i > n + 2` forces `r = 1`. Bonavero, Casagrande, Debarre and Druel proved the conjecture up to dimension four, and Andreatta, Chierici and Occhetta in dimension five. It was known for toric (Casagrande), horospherical (Pasquier) and spherical varieties (Gagliardi, Hofscheier
and Pearson), there also with mild singularities, and for `i > n/3` (Novelli, after work with Occhetta).

**What it gives us.** No page here depends on it yet.

**Not said.** Singular varieties are not treated; the earlier results for toric, horospherical and spherical varieties allow Q-factorial singularities (in the first two cases for Gorenstein varieties) and do not follow from this theorem.
