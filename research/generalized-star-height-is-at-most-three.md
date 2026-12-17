---
rg: 2
id: generalized-star-height-is-at-most-three
kind: claim
title: "Every regular language has a regular expression with complements in which stars are nested at most three deep (OpenAI)"
---
**ESTABLISHED (literature import)** by `generalized-star-height-is-at-most-three-via-openai`. The theorem is due to
OpenAI, [*Generalized Star Height at Most Three*](https://github.com/openai/math/tree/main/preprints/Generalized-Star-Height-at-Most-Three-September-25-2026), 25 September 2026.

**In plain words.** Regular expressions describe sets of words with "or", "then" and "repeat" (the star). If "not" is allowed as
well, one never needs more than three levels of repetition inside repetition, no matter how complicated the language is.

**Statement.** Let `Sigma` be a finite alphabet. A generalized regular expression uses the empty language, the empty word, letters,
union, concatenation, complement in `Sigma^*` and star; its height is the depth of nested stars. Every regular language over `Sigma`
has such an expression of height at most `3`.

**History, as told in the paper.** Eggan related the height without complement to the cycles of automata; it is unbounded, already
over two letters (Dejean and Schuetzenberger). Height zero is
known to be the same as recognition by a finite aperiodic monoid (Schuetzenberger). Height at most one was known for several
classes, among them the languages recognized by finite commutative groups (Henneman) and by finite nilpotent groups of class two
(Pin, Straubing and Therien). Two companion
papers of OpenAI prove the bounds thirteen and four with other methods; one of them is
OpenAI, [*Generalized Star Height at Most Four*](https://github.com/openai/math/tree/main/preprints/Generalized-Star-Height-at-Most-Four-September-25-2026), 25 September 2026.

**What it gives us.** No page here depends on it yet. The words that are trivial in a finite group form a regular language, so
the bound three applies to the word problem of every finite group, whatever the generators; for groups that are nilpotent of class at
most two the bound one was known. It also applies to regular languages that belong to infinite groups, for example to the geodesic
words of a hyperbolic group (regular by Cannon and Gromov) and to the words that lie in a subgroup of finite index.

**Not said.** It is not known whether height one always suffices; the paper gives no language of height two. The question has its own page, `generalized-star-height-is-at-most-one`; there you also find a claim of December 2026 that two levels suffice. No bound on the length
of the expression is claimed.
