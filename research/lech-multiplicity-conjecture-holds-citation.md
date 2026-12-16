---
rg: 2
id: lech-multiplicity-conjecture-holds-citation
kind: route
title: "Citation of OpenAI, Lech's multiplicity conjecture, main theorem of the introduction"
target: lech-multiplicity-conjecture-holds
requires: []
---

**By citation.** OpenAI, [*Lech's multiplicity conjecture*](https://github.com/openai/math/tree/main/preprints/Lechs-multiplicity-conjecture-September-23-2026), 23 September 2026, main theorem of the introduction.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Lechs-multiplicity-conjecture-September-23-2026/paper.pdf

**Statement used.** The target is the main theorem with the same definition of the multiplicity.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this work. **The Lean files do not cover the theorem.** According to their page `lean/docs/194.md` they show a supporting statement in characteristic `p`, on Dutta multiplicities over complete local domains; the theorem on flat local homomorphisms is outside them. We did not run them.

**What we checked.** The statement and the introduction, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** The question is Lech's (1960, 1964), who proved it if the source has dimension at most two. Ma proved it for sources of equal characteristic and dimension three (2017), and for standard graded algebras over a perfect field, localized at the homogeneous maximal ideal (2023). Further cases are due to Hanes (1999) and Meng. Yhee (2023) showed that the sequences of modules used by Ma do not exist over every local domain. The complexes in the proof go back to Iyengar, Ma and Walker (2022).
