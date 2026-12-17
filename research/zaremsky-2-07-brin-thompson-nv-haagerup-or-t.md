---
rg: 2
id: zaremsky-2-07-brin-thompson-nv-haagerup-or-t
kind: claim
title: "Zaremsky Problem 2.7 resolved: do the Brin-Thompson groups nV (n >= 2) have the Haagerup property, or property (T)?"
root: true
---

**Status (2026-12-16).** Property (T) yes, Haagerup no, for every `n ≥ 2`. Property (T) is proved in Lean 4 for every `n ≥ 2` (`brin-all-finite-tapes-kazhdan`), and by a written proof that several AI agents reviewed. The step from there to "not Haagerup" is standard. No human expert has reviewed this. For all large `n` property (T) is a theorem of Sauer and Schesler (preprint).

M. C. B. Zaremsky, *Some open problems*, Section 2, Problem 7, verbatim:
"Do the Brin–Thompson groups nV (n ≥ 2) have the Haagerup property? Or
Property (T)?" ([copy of October 2025](https://web.archive.org/web/20251227150449/https://zaremsky.github.io/open_problems.pdf))

**Who asked.** By its own words the list was made on 15 June 2023 and later problems carry a date; this one carries none. For property (T) it is the earliest print that we found.
The question on the Haagerup property is older: H. Matui asked it in 2016 for a larger family of groups that contains all `nV`, see `brin-thompson-2v-is-not-a-t-menable`.
Others who asked about `2V` are named in `brin-2v-has-kazhdan-t`.

This claim is the question. It has two parts, Haagerup and (T), and is
established only through an answer route that decides both:

- **For all `n ≥ 2` at once:** `zaremsky-2-07-by-all-kazhdan`, from `brin-all-finite-tapes-kazhdan`, which is proved in Lean.
- **By ranges of `n`** (added 2026-12-15): `zaremsky-2-07-by-ranges`. The answer there is (T) yes and Haagerup no for every `n ≥ 2`.
  - *Large `n`:* `brin-groups-nv-are-kazhdan-for-large-n`, Theorem 1.1 of Sauer--Schesler, arXiv:2610.09524v2 (preprint, not refereed). No bound on `n` is given there.
  - *`n = 2`:* `brin-2v-has-kazhdan-t`, a result of this repository, proved in Lean 4 and by a written proof that several AI agents checked, one of them blind. No human expert has checked either. It settles the Haagerup half for every `n ≥ 2`, since `2V ≤ nV`.
  - *The finitely many `n ≥ 3` that are not large:* `brin-groups-nv-are-kazhdan-from-three-tapes`. The Lean proof and the written proof of `brin-all-finite-tapes-kazhdan` cover them. AI reviewers found no gap in the written one; no human expert has checked either.

The two answers below need a claim that fails for large `n` by Sauer--Schesler, so they are dead:

- **Haagerup yes**: `zaremsky-2-07-by-haagerup` requires
  `brin-thompson-groups-nv-are-a-t-menable` and
  `brin-thompson-groups-nv-lack-property-t` (the second follows from the first,
  see `brin-thompson-nv-lack-property-t-from-a-t-menability`).
- **Haagerup no, (T) no**: `zaremsky-2-07-by-neither` requires
  `brin-thompson-2v-is-not-a-t-menable` and
  `brin-thompson-groups-nv-lack-property-t`.

Never write a `requires: []` route into this claim.

## Precise reading

`nV` is Brin's group of homeomorphisms of the Cantor cube `C^n`,
`C = {0,1}^N`, that are piecewise canonical on a finite partition into dyadic
bricks `[w_1] x ... x [w_n]`: each piece goes to a brick by the product of the
prefix replacements `w_i u ↦ w_i' u`. The list asks, for every `n >= 2`,
whether `nV` is a-T-menable and whether `nV` has Kazhdan's property (T).

Structure that settles quantifiers:

- `nV <= mV` for `n <= m` via `g ↦ g x id_{C^{m-n}}` (a product-canonical map on
  each brick `B x C^{m-n}`). The Haagerup property passes to subgroups, so
  Haagerup for all `nV` is equivalent to Haagerup for every `nV`, and failure
  for `2V` gives failure for every `nV`, `n >= 2`. A mixed answer (2V
  a-T-menable, some larger `nV` not) would need its own per-`n` claims.
- An infinite a-T-menable group does not have (T), so "Haagerup yes" answers
  both parts. Property (T) does not pass to subgroups, so the (T) part is
  per `n` in general.

Known, with sources to be quoted verbatim before any citation route:

- `V` (the case `n = 1`) has the Haagerup property: Farley, "Proper isometric
  actions of Thompson's groups on Hilbert space", IMRN 2003.
- `nV` is finitely presented and simple (Brin), of type `F_infinity`
  (Kochloukova–Martínez-Pérez–Nucinkis; Fluch–Marschler–Witzel–Zaremsky), and
  has Serre's property FA (Kato, arXiv:1504.06680).
- Genevois, arXiv:1804.01791, proves that `V` is hyperbolically elementary and
  has property `FW_infinity`: every action on a finite-dimensional CAT(0) cube
  complex fixes a point, while `V` acts properly on an infinite-dimensional one.
- Fournier-Facio–Wu–Zaremsky, arXiv:2603.24687 (Theorem 6.5 in v2, via
  Genevois's criterion and property NL), prove `FW_infinity` for abstract
  twisted Brin–Thompson groups `SV_G` (Definition 2.12). The paper does not say
  explicitly whether untwisted `nV`, `n >= 2`, is covered; to be checked in the
  text. If it is, any proper cubical action of `nV` must be on an
  infinite-dimensional complex, as for `V`.
- Callard–Salo, arXiv:2208.00685 (ETDS 44, 2024), abstract: "the
  higher-dimensional Brin-Thompson groups mV admit distortion elements; in
  particular, 2V (unlike V) does not admit a proper action on a CAT(0) cube
  complex". As quoted by lane z2-19-glnz-q-2v, Theorem E gives
  `|f^n| = O(log^4 n)`. So the Haagerup part cannot be settled "yes" by any
  proper cubical action, finite- or infinite-dimensional: a proof must use
  non-cubical walls or Hilbert-space methods.
- Kojima–Sheng, arXiv:2603.18410: `nV` contains continuum many copies of
  `(Q, +)` for `n >= 2`, which gives the same cubical conclusion. `Q` is
  amenable, so this does not obstruct the Haagerup property.
- Neither result touches the (T) part.

Open status: a bounded search on 2026-09-13 (web search, the arXiv HTML of
2603.24687, the abstracts of Kato 1504.06680 and Cornulier, Annales Henri
Lebesgue 4 (2021)) found no answer to either part. The web search budget ran
out, so MathSciNet and later arXiv listings were not checked.

## Attempts

- 2026-09-13 (lane z2-07-nv-haagerup): see the answer claims for the approaches
  in progress: a commensurated set of standard charts that proves
  a-T-menability of `V` and why it fails for `n >= 2`; the Stein–Farley
  complex of `nV`, which is not CAT(0); relative-(T) subgroups as the
  obstruction side; amenable actions without finite orbits as a route to
  "no (T)".
- 2026-09-17 (sw-106, random cone characters): the relative-(T) input of
  `brin-thompson-2v-not-a-t-menable-via-cantor-integer-maps` is false.
  `(C(C,Z) ⋊ V, C(C,Z))` has no relative (T), and every relatively rigid
  subset of `C(C,Z)` has bounded depth. See
  `cantor-integer-maps-pair-lacks-relative-property-t`. The route now needs
  `(C(C,Z) ⋊ V, Z·1_{[0]})` relatively (T), which is equivalent to relative (T)
  of the centre `Z·1_C`, or rigid sets outside `C(C,Z)`.
