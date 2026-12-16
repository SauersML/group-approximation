---
rg: 2
id: kl-length-six-coincidence-saturated-torsion-residue
kind: claim
title: The coincidence-saturated length-six words with a torsion sign-change coefficient inject over every group
distinct_from:
  kl-length-six-one-coincidence-words-inject: that settles exactly one coincidence under conditions on the light cycle; this is the open statement for at least two coincidences, where every weight test with involution loops is impossible.
  kl-even-syllable-words-reduce-to-shorter-equations: that settles the two families lying in G * <t^2> by substitution; this is the open residue after those families are removed.
  kl-sign-index-two-infinite-order-loops-inject: that removes every case with both sign-change coefficients of infinite order; this concerns the torsion case that theorem leaves.
---

**ESTABLISHED (2026-12-16)** through `kl-length-six-residue-via-nonsingular-systems`, from OpenAI's theorem on nonsingular systems (5 October 2026). The text below was written while this was open.

Let `G` be any group and `w` cyclically reduced, not a proper power, of variable
length six and class `+++++-` or `++++--`, with at least one sign-change
coefficient of finite order. Normalize by the shift `t -> s c^(-1)` of
`kl-even-syllable-reduction-proof`, and write the same-sign labels in run order.

**Residue shapes** (`g != 1`, loops `y` at `t^-` and `x` at `t^+`, at least one
of finite order):
- `+++++-`, P-labels normalized so a repeated label is `1`:
  - all four equal: `(1,1,1,1)`, i.e. `w = t^5 y t^(-1) x`;
  - three equal: `(1,1,1,g)`, `(1,1,g,1)`, `(1,g,1,1)`, `(g,1,1,1)`;
  - two pairs: `(1,1,g,g)`, `(1,g,1,g)`, `(1,g,g,1)`.
- `++++--`, N-label normalized to `1`, P-labels:
  - `(1,1,g)`, `(g,1,1)`, `(1,g,g)`, `(g,g,1)`, `(g,1,g)`, `(g,g,g)`.

Claim: every word in these shapes injects its coefficient group.

These are the words with at least two same-sign coincidences not covered by
`kl-even-syllable-words-reduce-to-shorter-equations` (shapes `(1,1,1)` and
`(1,g,1)`) or by `kl-sign-index-two-infinite-order-loops-inject`.

**Why it matters.** With the other length-six fences, a length-six
Kervaire--Laudenbach violation over any group lies in this residue, or is one
of the one-coincidence or four-sign-change exceptions. A violation over
`L_(F_2)(1,2)^x` would also prove that group non-hyperlinear
(`kervaire-laudenbach-holds-for-hyperlinear`) and non-MF
(`kervaire-laudenbach-holds-for-mf`).

## Attempts

- **Relative weight test.** Impossible when both loops are involutions:
  - (WT2) on `y^2` and `x^2` forces weight one on both loops;
  - each trivial same-sign 2-cycle needs total weight two on its edges;
  - at least two coincidences leave at least three heavy corners, or two
    disjoint pairs, costing at least three;
  - the total exceeds the budget `n - 2 = 4`.
- **Substitution `z = t^2`.** Works only when every `t`-syllable exponent is
  even. `+++++-` always has a syllable `t^(-1)`. `++++--` is even exactly for
  `(1,1,1)` and `(1,g,1)`. Everything else here is odd.
- **Levin.** Needs all exponents of one sign; not applicable.
- **Next attack, not run.** Curvature redistribution on pictures in the style
  of Edjvet--Howie and Evangelidou: positive curvature sits only on degree-two
  regions labelled `y^2`, `x^2` or a trivial same-sign 2-cycle, and must be
  pushed to neighbouring discs. Alternatively, the index-four core for
  `+++++-`, where `w` has `z`-length one with `z = t^4`.
- **Novelty.** Edjvet--Juhász, *Non-singular equations over groups* I and II,
  could not be read: the session web budget was exhausted. Ivanov--Klyachko's
  length-six theorem assumes torsion-free coefficients and does not apply.
- **The index-core next attack does not apply as an application of
  `kl-cyclic-cover-words-have-an-index-m-core` (checked 2026-09-12).** That
  window lemma needs `w = C t^m` with `C` in the free product `G_0 * ... *
  G_(m-1)` of the levels `0..m-1`, where `g^(k) = t^k g t^(-k)`. The residue
  words have variable length six but `|deg| < 6`, so the partial sums of the
  `t`-exponents overshoot `m-1`:
  - `+++++-` has `deg = 4` and its partial sums reach `+5` before the single
    `t^(-1)`, so a loop coefficient sits at level `4` or `5`, above `m-1 = 3`;
  - `++++--` has `deg = 2` and its partial sums reach `+4`, above `m-1 = 1`.
  Peeling `t^m` off the right therefore leaves conjugate levels above `m-1`. For
  the cleanest shape `(1,1,1,1)` of `+++++-`, `w = t^5 y t^(-1) x`, direct
  expansion gives the exact identity
  `w = y^(5) x^(4) t^4`
  (levels `4` and `5` appear), and for the general `++++--` shape
  `w = t a_1 t a_2 t a_3 t y t^(-1) 1 t^(-1) x`,
  `w = a_1^(1) a_2^(2) a_3^(3) y^(4) x^(2) t^2` (level `4` appears). So these are
  not window words, and the "index-four/two core" route is the paired-relator
  cyclic cover (Reidemeister--Schreier with `t^m = C^(-1)` folded back in), not
  the window lemma. Folding `t^m = C^(-1)` produces a self-referential core
  relator `C = a_1^(1)(C^(-1)a_2 C)(C^(-1)a_3^(1)C)(C^(-2) y C^2)(C^(-1) x C)`
  for `++++--`, which does not reduce to a length `<= 5` equation in general;
  this matches the cyclic-cover node's own remark that its `m >= 2` relators do
  not fold. So the viable remaining attack is genuine curvature redistribution
  on the pictures, not a core substitution.
- **Substitution and dihedral fences (2026-09-12, lane
  `kl-curvature-redistribution`, bfa2e6677).**
  - `kl-substituting-a-short-inner-word-preserves-injectivity`: `v(u)` injects
    when `v` does and `u` is nonsingular of variable length at most five.
  - A hand count of degrees and cancellations at length six finds these
    compositions:
    - for `+++++-`, outer `z^2 c` with inner `+++-` or `-+++`, and outer
      `z^4 c` with inner `++-` or `-++`;
    - for `++++--`, only outer words of length three with inner
      `h t h' t h''`, which give the settled families `(1,1,1)` and `(1,g,1)`.
  - `kl-length-six-residue-squares-and-fourth-powers-inject` settles, for every
    loop order, `(1,1,g,1)` with `g = y`, `(g,1,1,1)` with `g = y^(-1)`,
    `(1,g,1,1)` with `g = x`, and `(1,1,1,g)` with `g = x^(-1)`. Every
    composition forces a label equal to a loop coefficient, so no whole shape is
    a composition.
  - `kl-two-coefficient-residue-word-with-involution-loops-injects`: `(1,1,1,1)`
    injects whenever `<x, y>` is hyperlinear, in particular with involution loops.
  - With involution loops, the case of the Leavitt search, the open shapes are:
    the seven `+++++-` shapes other than `(1,1,1,1)`, outside the four sub-cases
    above; and all six `++++--` shapes.
- **Weight regimes and involution-loop curvature (2026-09-12, lane
  `kl-curvature-redistribution`, 2cf7bde45, a63352293).**
  - `kl-three-coincidence-residue-words-inject-with-room-for-loops`: the seven
    three-coincidence shapes inject whenever some `alpha in [0,1]` has
    `alpha k_y >= 2` and `(1 - alpha) k_x >= 2`, and `g` avoids the short loop
    words (C1)-(C2). In particular they inject:
    - when one loop has infinite order and `g` is outside its cyclic subgroup;
    - when both loops have order at least four, under small relations.
  - The two-pair shapes leave no weight room for any torsion loop.
  - `kl-involution-loop-residue-with-interior-light-label-injects`:
    `(1,1,g,1)` and `(1,g,1,1)` with involution loops inject when `g` is neither
    `x` nor `y`, `g x g^(-1) != y`, `g != y x` and `g^2 x g^(-1) y != 1`. Each loop
    square hands its curvature `pi` to its two neighbours.
  - Still open with involution loops:
    - `(1,1,1,g)` and `(g,1,1,1)`: one loop square's neighbours sit at the light
      corner, and a region like `g x^2 g^(-1) y^2` can take two transfers at
      weight two;
    - the three two-pair `+++++-` shapes;
    - all six `++++--` shapes: the receivers are same-sign pairs `(a_3, n)` and
      `(n, a_1)`, and the N-corner can lie in two of them.
- **Small-picture census and Leavitt scan (2026-09-12, 2823e4c7d; see
  `research/artifacts/kl-curvature-redistribution-2026-09-12.md`).**
  - **Census.** Every dipole-free planar pairing of two or four discs has at
    least two nontrivial faces in `Z(g) * C_(k_y)(y) * C_(k_x)(x)`. This holds for
    all fourteen shapes and twelve loop-order settings. A control with dipoles
    kept recovers the gluing of `w` to `w^(-1)`.
  - **Leavitt scan.** Over `L_(F_2)(1,2)^x`, 216 coefficient triples (six
    involutions, six labels) for the thirteen involution-open shapes give no
    pairing of area at most four with at most one nontrivial face. A larger pass
    is recorded in the artifact.
- **One-sided loop weights (2026-09-12, lane `kl-remaining-shapes`; see
  `kl-three-equal-residue-shapes-inject-for-every-loop-order`).**
  - **Method.** Put weight `1` on the heavy triple and on one loop, and `0` on the
    light corner and on the other loop.
    - The power regions of the zero-weight loop are then the only positive
      regions.
    - Each hands `2 pi / d` across each of its `d` arcs to a region that reads the
      weighted loop next to a heavy end corner: `a_1` when the weight is on `y`,
      `a_4` when it is on `x`.
    - The receiver gains weight two per transfer.
  - **Result.** The four three-equal `+++++-` shapes inject for every loop order,
    outside three short relations between `g` and the loops. For involution loops
    these relations are (I1)-(I3), so the exception `g^2 x g^(-1) y = 1` is gone.
  - **Still open with involution loops.**
    - `(1,1,1,g)` and `(1,g,1,1)`: `g = y`, `g = y x`, or `g x g^(-1) = y`.
    - `(g,1,1,1)` and `(1,1,g,1)`: `g = x`, `g = y x`, or `g x g^(-1) = y`.
    - The three two-pair `+++++-` shapes. All four P-corners lie in heavy pairs,
      so both loops get weight zero, and a transfer brings only weight one.
    - All six `++++--` shapes.
      - With the weight on `y`, the receiver `(n, a_1)` sits across a zero power
        of `x`. In `(1,1,g)` the trivial region `n a_1 x^(k_x)` has weight two
        and can take `pi`.
      - With the weight on `x`, the receiver `(a_3, n)` contains the light corner
        of `(1,1,g)`.
      - `(g,1,1)` is the mirror of `(1,1,g)`. In `(g,g,g)` the N-corner is light,
        so each receiver gains only weight one.
  - **Other small orders.** The node lists the open set of each shape.
  - **Not tried.** Relative asphericity with a Freiheitssatz for the two-pair
    shapes. Edjvet--Juhász and Bogley--Pride were not read at source.
- **Hyperlinear coefficient fence (2026-09-13, lane `hl-kl-short-equations`; see
  `kl-length-six-residue-words-with-hyperlinear-coefficients-inject`).**
  - Localize to `A = <g, x, y>` and apply the hyperlinear theorem. Every residue
    word whose label and loops generate a hyperlinear group injects, for every
    shape.
  - With involution loops and `g in <x, y>`, `A` is dihedral. This settles the
    relations `g = x`, `g = y` and `g = y x` that the one-sided curvature node
    left open for the three-equal shapes, and every two-pair `+++++-` and
    `++++--` word with `g in <x, y>`.
  - **Still open with involution loops.**
    - The four three-equal `+++++-` shapes: only `g x g^(-1) = y` with `g`
      outside `<x, y>`.
    - The three two-pair `+++++-` shapes and all six `++++--` shapes: only `g`
      outside `<x, y>`.
    - In each case `A` must be neither hyperlinear nor MF.
  - **Checked dead end.** `t -> s g^(-1)` sends `(1,1,1,g)` with
    `y = g x g^(-1)` to an equal-loop word, and `s -> r g` sends it back to the
    original, so the conjugate relation is not a substitution reduction.
- **Composition census (2026-09-13, lane `hl-kl-short-equations`, MSI job
  731699; see `research/artifacts/kl-length-six-composition-census-2026-09-13.md`).**
  - Searched identities `w ~ sigma_u(v)^(+-1)` in the free models `Z * C_2 * C_2`
    (involution loops) and `Z * C_2` (`y = g x g^(-1)`).
  - Bounds: outer `z`-length at most 5, inner `t`-length at most 5, coefficient
    words of length at most 2 (at most 1 once the inner length is 4 or more).
  - Only the settled `++++--` controls `(1,1,1)` and `(1,g,1)` turn up, with
    `u = t^(+-2)`. So short-inner-word substitution certifies none of the open
    involution shapes at those sizes. What is left is a picture argument with `g`
    outside `<x, y>`, or a certificate that uses relations beyond the free model.
