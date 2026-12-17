---
rg: 2
id: generalized-star-height-is-at-most-one
kind: claim
root: true
title: "Every regular language has a regular expression with complements in which no star stands inside another star"
distinct_from:
  generalized-star-height-is-at-most-three: "That is the bound three, for all regular languages. This asks whether the bound one holds."
---

**OPEN**, as far as we found on 16 December 2026: no proof, and no regular language that is known to need height two.
[MathWorld](https://mathworld.wolfram.com/GeneralizedStarHeight.html) also calls it open (page updated on 16 December 2026).

**In plain words.** Regular expressions describe sets of words with "or", "then" and "repeat" (the star). If "not" is allowed as well,
is a repetition inside a repetition ever really needed?

**Statement.** Let `Sigma` be a finite alphabet. A generalized regular expression uses the empty language, the empty word, letters,
union, concatenation, complement in `Sigma^*` and star; its height is the depth of nested stars, and `h(L)` is the least height of an
expression for `L`. The claim: `h(L) <= 1` for every regular language `L` over every finite alphabet.

**Who asked.** Nobody seems to know. J. Brzozowski and B. Liu
([arXiv:1012.3962](https://arxiv.org/abs/1012.3962), 2010, introduction) write that it is not clear who considered the problem
originally, and that R. McNaughton and S. Papert reported in their monograph of 1971 (*Counter-Free Automata*) that it had been open
"for many years". So the question is older than 1971.

## What is known

| Bound | For which languages | Source | Checked by whom |
|---|---|---|---|
| 0 | exactly the languages recognized by finite aperiodic monoids; so not `(aa)*` | Schuetzenberger | classical |
| 1 | finite commutative groups | Henneman, as cited by OpenAI (below) | published |
| 1 | finite nilpotent groups of class two | J.-E. Pin, H. Straubing, D. Therien, [Inform. Comput. 101 (1992), 219-250](https://doi.org/10.1016/0890-5401(92)90063-L) | published |
| 1 | finite groups with an abelian normal subgroup whose quotient is a power of `Z/2` | the same paper, Theorem 7.6 | published |
| 1 | finite groups with an abelian normal subgroup whose quotient is a power of `Z/p`, for any prime `p`; for example `A_4` | `abelian-by-elementary-abelian-groups-have-star-height-one` | proved here by hand, found correct by two other AI agents; whether it is new is not settled |
| 1 | Rees zero-matrix semigroups over abelian groups | T. Bourne, N. Ruskuc, [arXiv:1603.06236](https://arxiv.org/abs/1603.06236) | not checked here |
| 1 | all finite nilpotent groups | Peng (below), Corollary 14.2 | claimed, with Lean code |
| 3 | all regular languages | OpenAI, [*Generalized Star Height at Most Three*](https://github.com/openai/math/tree/main/preprints/Generalized-Star-Height-at-Most-Three-September-25-2026), 25 September 2026 | preprint, with Lean code; see `generalized-star-height-is-at-most-three` |
| 2 | all regular languages | Peng (below), Theorem 1.1 | claimed, with Lean code |

**The bound two.** X. Peng, [*Generalized Star Height at Most Two: Finite Prefix Codes and Periodic Restarts*](https://hexagonmath.org/2612.01516v1),
version 1 of 13 December 2026, claims `h(L) <= 2` for every regular language over a finite alphabet, with complements taken over the
same alphabet. How far to trust it:
- The record says that the text is mainly written by AI and that no human has checked and understood it.
- There is a public [Lean repository](https://github.com/Galuisss/generalized-star-height-lean) whose theorem `height_two` states this
  bound. Its automatic check is shown as passed. We did not run it, and we know of no independent check.
- The paper uses parts of OpenAI's paper on the bound three, so it is not independent of it.

If this claim holds, our two pages on the bound three, `generalized-star-height-is-at-most-three` and
`generalized-star-height-is-at-most-three-via-openai`, are superseded: they stay true, but three is no longer the best bound.

**An equivalent form of the question** (Peng, Corollary 12.1; in the Lean repository `height_one_iff`). Height one suffices for all
regular languages over `Sigma` if and only if `h(K*) <= 1` for every `K` of the following kind: `K` is the union of a finite language
and finitely many languages

    u ( D* ∩ A F* B ∩ A' F* B' ) v

where `u` and `v` are words, `D` is a finite prefix code, `F`, `A`, `B`, `A'`, `B'` are finite languages, and `D` and `F` are the same
in all members of the union. This too is claimed there and was not checked by us.

## What we did not find or could not read

- The passage in the book of McNaughton and Papert itself; we quote it from Brzozowski and Liu.
- *Generalized Star Height One for Computations via Run Padding*, [Zenodo, 9 October 2026](https://zenodo.org/records/23254500), claims
  height one for *padded* languages of permutation groups whose letters are single cycles, with examples built on the alternating group
  `A_5`. By now its LaTeX source was read, but the proofs were not checked. What it covers is described on `abelian-by-elementary-abelian-groups-have-star-height-one`.
- For Peng's paper we rely on a detailed reading report of its source, not on a check of the proofs.

## Attempts

- 16 December 2026: stopped after the reading, no road was tried.
- 17 December 2026: counting first returns to a state of `Z/p`. It gives height one for the groups in the table. *Where it breaks:* with
  `Z/4` in place of `Z/p` the code of first returns is not star-free in general. The smallest group that is left, as far as we see, has
  order 20. See `abelian-by-elementary-abelian-groups-have-star-height-one`.
