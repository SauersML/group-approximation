---
rg: 2
id: burton-group-has-all-bernoulli-shifts-isomorphic-citation
kind: route
title: Burton's Lean theorem all_bernoulli_shifts_isomorphic (registered 12 November 2026), then co-induction
target: burton-group-has-all-bernoulli-shifts-isomorphic
requires:
  - bernoulli-entropy-counterexample-constraints
  - whitehead-universal-finitely-presented-container
  - countable-group-embeds-in-two-generator-simple-group
---
**Item 1 by citation.** Checked 2026-12-16.

**Source.** Peter Burton, *A countable group all of whose nontrivial Bernoulli shifts are isomorphic: Lean certificates and
accompanying note*, Zenodo 24150766, version 2.0.0, 11 November 2026. The note is *Finitary collapse of Bernoulli shifts from an
algebraic splitting*, dated 25 October 2026, Hexagon 2611.01333v1.

**The Lean statement, quoted from `all-collapse/Challenge.lean`.**

```lean
theorem all_bernoulli_shifts_isomorphic :
    ∃ (G : Type) (_ : Group G) (_ : Countable G),
      ∀ (L L' : Type) [MeasurableSpace L] [StandardBorelSpace L]
        [MeasurableSpace L'] [StandardBorelSpace L']
        (lam : Measure L) (lam' : Measure L') [IsProbabilityMeasure lam]
        [IsProbabilityMeasure lam'],
        (∀ a : L, lam ≠ Measure.dirac a) → (∀ a : L', lam' ≠ Measure.dirac a) →
        ShiftIsomorphic G (bernoulli G lam) (bernoulli G lam')
```

`ShiftIsomorphic` is a bijection, measurable in both directions, between shift-invariant measurable sets of full measure, which
preserves the measures and commutes with the shift. The group in the proof is `N x (Z/2 wr Z)`
(`all-collapse/README.md`; `Collapse.G₀` in `Collapse/Main.lean`).

**Dates.** The first version, for a finite uniform alphabet `A` against `A x A`, is of 26 and 27 October 2026
(PALOMAR-2026-10-27-000030). All bases: 11 and 12 November 2026 (PALOMAR-2026-11-12-000001). This graph listed the question as open
until 16 December 2026. We were not first and had no proof.

**Status of the source.**

- Not refereed. Burton says that no human has fully checked the proofs. The registry reports a passed mechanical check.
- Read here: the Lean statement with its definitions, and the last file of the Lean proof. No `sorry` occurs outside the statement file.
  The Lean code was **not** built or replayed here.
- Checked by hand here (op-latin): the note's proof for finite alphabets, Theorem 1.4, Sections 2 to 6, given its Hypothesis 1.1. No gap
  found. The Lean proof for all bases uses a different argument, which was not followed here.
- **Not checked here:** OpenAI's construction of the algebraic data, and Sections 7 to 9 of the note (codes with finite windows, all
  bases by coding over the integers, graphs).
- `N` is finitely presented: OpenAI, *A Counterexample to Kaplansky's Direct-Finiteness Conjecture in Characteristic Two*,
  23 September 2026, section "The glued group". Read here.

**Item 2** is proved on the claim page from item 1 and the three premises.
