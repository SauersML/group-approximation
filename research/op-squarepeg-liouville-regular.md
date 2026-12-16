---
rg: 2
id: op-squarepeg-liouville-regular
kind: claim
title: Every Liouville regular Jordan curve, in particular every Jordan curve of finite length, inscribes a square
---
**Definition.** Write `(x, xi)` for the coordinates of the plane and `lambda = xi dx`. A Jordan curve `c: S^1 -> R^2` is *Liouville regular* (in the
first paper: *admits a continuous Legendrian lift*) if there are smooth Jordan curves `c_n -> c`, uniformly, such that the functions
`f_n(t) = integral of lambda along c_n from 0 to t`, `t` in `R`, converge uniformly on compact sets to a continuous function `f: R -> R`.

**Statement (Asano and Ike).** Let `0 < theta < pi`. A `theta`-rectangle is a rectangle whose diagonals meet at the angle `theta`; a square is a `pi/2`-rectangle.

1. A Liouville regular Jordan curve inscribes a `theta`-rectangle for every `theta` in `(0, pi)`.
2. Every rectifiable Jordan curve and every locally monotone Jordan curve is Liouville regular.
3. A Jordan curve is Liouville regular if it is a cyclic concatenation of finitely many Jordan arcs `gamma = (x, xi)` such that for each of them
   `xi` has finite `p`-variation and `x` finite `q`-variation for some `p, q >= 1` with `1/p + 1/q > 1`, or `x` has bounded variation. In particular
   this holds for finite `p`-variation of the curve with some `p < 2`.
4. The boundary of a bounded Jordan domain is Liouville regular if, for a conformal map `phi` of the unit disc onto the domain, the lengths
   `integral_r^1 |phi'(s e^{i theta})| ds` tend to `0` uniformly in `theta` as `r -> 1`. This includes Hölder domains, John domains and quasicircles.

**Sources.** T. Asano, Y. Ike, *The Rectifiable Rectangular Peg Problem*, arXiv:2412.21057v5, Theorem 1.3 and Corollaries 1.4, 1.5 (items 1, 2). T. Asano, Y. Ike,
*Liouville regular Jordan curves*, arXiv:2609.11598v3, Theorems 1.6, 1.7 and Corollary 1.8 (items 3, 4). Both are preprints as of 2026-12-15; the
first uses microlocal sheaf theory. We cite them and did not check their proofs.

**What it does not cover.** Jordan curves for which no smooth approximation has uniformly convergent swept areas, for instance a curve with a point round which both
arms wind inwards so slowly that the area swept by an arm is infinite.

Jordan curves of positive area need no regularity: by Lebesgue's density theorem they inscribe a `theta`-rectangle for every `theta` in `(0, pi)` (arXiv:2412.21057v5, Remark 5.5).
