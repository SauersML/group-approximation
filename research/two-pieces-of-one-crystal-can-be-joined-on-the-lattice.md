---
rg: 2
id: two-pieces-of-one-crystal-can-be-joined-on-the-lattice
kind: claim
title: "Two typical pieces of the same crystal can be joined across a plate of thickness h, without leaving the lattice, at a cost per area that is summable over h = 1, 2, 4, 8, ..."
---

**OPEN (17 December 2026), as far as we found.** This is the step that removes a dislocation line cheaply. It is the main thing missing for `a-radial-pair-potential-has-a-crystal` in `R^3`.

**In plain words.** A dislocation line is a line in a crystal around which the rows of particles do not close: whoever walks around it ends up one row further. To remove it, one cuts the crystal along a surface spanned by the line, shifts one side by one row and glues. A perfect crystal would fit again exactly. At positive temperature the particles tremble, and the two faces don't fit in detail. If the misfit costs a fixed amount per area, large lines cannot be removed. Can the misfit be spread over a plate of thickness `h`, so that the cost per area goes to zero?

## The statement

Classical particles in `R^3` with a stable pair potential at temperature 1. `Γ` is a lattice, `K` runs through its shortest dual vectors. A configuration *fits `Γ` up to `δ`* in a region if in every cube of a fixed side `r` in it the average of `e^{iK·x}` over the particles differs by at most `δ` from its value for the crystal with lattice `Γ`.

Let `X` and `X'` be two configurations that are typical for this crystal and fit `Γ` up to `δ`. Put `X` on the left and `X'` on the right of an empty plate of area `R^2` and thickness `h ≤ R`. Let `Z(X | X')` be the partition function of the plate, over all fillings that fit `Γ` up to `2δ`. Then

    log Z(X | X')  ≥  (1/2) log Z(X | X) + (1/2) log Z(X' | X') - s(h) R^2,      Σ_{h = 2^j} s(h) < ∞.

For a dislocation line, `X'` is `X` shifted by a vector of `Γ`.

*The words "fits `Γ`" matter.* Without them a smooth shear does the job at cost about `1/h`, but it doesn't help: a smooth map of space never removes a dislocation line.

*What we expect (a guess).* Only the long waves of a crystal carry information across a thick plate. They suggest `s(h)` of order `h^{-2}`.

## Why it matters

Take a radial pair potential that is integrable over `R^3`, with an attractive tail that rewards density waves of the right wavelength up to distance `l`. The reward for order at scale `l` is then `c(l)/l` per volume with `Σ c(l) < ∞` over `l = 2^j`. In a box of side `l` this is `c(l) l^2`, less than a constant times the area of a cut. So a cut with a fixed cost per area is never paid for, and one with cost `s(l)` is, if `c(l)` is large compared to `s(l)`.

## Attempts

By one AI agent, 17 December 2026, read by nobody else. These are comparisons of costs, not theorems.

1. **Cut out a box and move it into place.** *Dead for radial integrable potentials in `R^3`:* the reward in a box of side `l` is `o(l^2)`, the cut costs a constant times `l^2`.
2. **A smooth shear** over thickness `h`. *Dead:* it costs only about `1/h` per area, but the line is still there afterwards.
3. **Let single particles jump** by the lattice vector, with a probability that grows slowly across the plate. The density waves do not notice it. *Dead in this form:* half-way through the plate the correlations between neighbours are wrong, and this costs a constant per volume of the plate.
4. **Bound the force of the tail.** At scale `l` the force on a block is at most of order `1/l` with high probability. *Dead:* a straight dislocation line is in equilibrium, so no force shows it.

## Where it is blocked

We know no way to bring the trembling of one side over into that of the other through typical states of the same crystal, at a cost that goes to zero with the thickness.

**Paths.**

1. *Count information.* For bounded potentials of finite range, a box of side `L` shares at most `C L^2` with its outside. By the chain rule, the information that the shell at distance `2^k` to `2^{k+1}` adds to what lies beyond it is summable over `k`, per area. So at most distances, almost everything a box shares with a shell can be read off from farther out as well. In a crystal this should be only the position of the lattice and the long waves. *First step:* show this, and pass from mutual information to the relative entropy of independent samples with respect to the true state. *Killed by* a crystal in which two independent, aligned samples keep a positive cost per area at every distance.
2. *Start from a model in which a shift by a lattice vector is free.* A. Giuliani and F. Theil (*Long range order in atomistic models for solids*, J. Eur. Math. Soc. 24, 2022, arXiv:1907.07923; seen in excerpts) prove positional order at low temperature in a three-dimensional elastic model with dislocation lines. There the energy is quadratic and the dislocations are separate variables. *First step:* find particles with a pair potential whose energy differs from such a model by a small and local term. *Killed by* a proof that the trembling and the lines cannot be separated for any pair potential.
3. *Many soft particles in each cell.* Then the density waves are almost fixed, and the deviations from them are nearly Gaussian. Keep the waves, and lead only the deviations from one side over to the other. *First step:* compute `s(h)` for the Gaussian part alone. *Killed by* a Gaussian cost that is not summable.
4. *Avoid the repair.* A trial state made of independent, aligned samples in boxes needs no removal of lines inside the boxes; it only needs the statement for typical pairs. *First step:* write down which comparison of free energies this gives for one more scale of the tail. *Killed by* a tail for which order on one scale does not carry over to a box twice as large.
