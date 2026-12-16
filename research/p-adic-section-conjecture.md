---
rg: 2
id: p-adic-section-conjecture
kind: claim
title: "Over p-adic fields the rational points of a curve of genus at least two correspond exactly to the conjugacy classes of splittings of its fundamental exact sequence (OpenAI)"
---
**ESTABLISHED (literature import)** by `p-adic-section-conjecture-via-openai`. The theorem is due to
OpenAI, [*The p-adic section conjecture*](https://github.com/openai/math/tree/main/preprints/The-p-adic-section-conjecture-October-6-2026), 6 October 2026.

**In plain words.** Grothendieck expected that a curve with enough holes is determined by its fundamental group, and even that its points
can be read off from this group: each solution of the equations with coordinates in the field is a way to split the group. The
second statement is now proved for `p`-adic number fields.

**Statement.** Let `k` be a finite extension of `Q_p` and `X` a smooth proper geometrically connected curve over `k` of genus at least two. Its
etale fundamental group is an extension of the Galois group `G_k` by the geometric fundamental group `Delta`, the profinite
completion of a surface group. Sending a rational point to the splitting it induces gives a bijection from `X(k)` to the set of
continuous splittings `G_k -> pi_1(X)`, up to conjugation by `Delta`.

Global consequence (their Section 8, with results of Harari, Stix and Stoll): the same holds for a curve over a number field if its
rational points are exactly the adelic points that survive finite descent. This includes the modular curves `X_0(N)` and `X_1(N)` of genus at
least two over `Q`.

**History, as told in the paper.** Grothendieck's letter to Faltings of 1983 has the conjecture over fields finitely generated over the prime
field; this is its local form. The birational form was proved by Koenigsmann, with a refinement by Pop. Pop and Stix showed that
every splitting comes from a valuation, which reduces the problem to excluding valuations without a point; Pajwani continued this
approach. Bresciani proved the conjecture for so-called toric sections, and also showed that a splitting without a point lifts to some
finite etale cover on which all closed points have degree divisible by `p`. A main input of the proof is the theorem of Mochizuki and
Tsujimura on resolution of nonsingularities, which extends results of Tamagawa and Lepage.

**What it gives us.** No page here depends on it yet. For group theory (our translation): the extension of
`G_k` by a profinite surface group that comes from a curve of genus at least two splits exactly if the curve has a rational point. Then
the classes of splittings are the points of the curve over `k`. The extension remembers the set of points exactly, for every prime `p`; that it
determines the curve itself is a different statement and is not claimed here.

**Not said.** The conjecture over number fields is not proved in general. Curves with points removed are not treated. An edition of 24 September 2026 has the same theorem.
