---
rg: 2
id: triangular-lattice-is-universally-optimal
kind: claim
title: "Among planar point configurations of density one the triangular lattice has the least energy per point for every nonnegative completely monotone function of the squared distance (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Universal optimality of the triangular lattice*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Universal-optimality-of-the-triangular-lattice-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `g : (0, ∞) -> [0, ∞)` be smooth with `(-1)^r g^{(r)} >= 0` for all `r >= 0`, for example `e^{-πat}` with `a > 0` or `t^{-p}` with `p > 0`. For a locally finite set `P` in the plane whose number of points in the disc of radius `R` about 0 is asymptotic to `πR^2`, let `E_g(P)` be the lower limit, as `R -> ∞`, of the sum of `g(|x - y|^2)` over the ordered pairs of
different points of `P` in this disc, divided by the number of points in the disc. Then `E_g(P)` is at least the sum of `g(|a|^2)` over the nonzero vectors `a` of the triangular lattice of covolume one, and this is the value for that lattice. Infinite values are allowed.

A second paper treats the planar Coulomb case: the renormalized energy of Sandier and Serfaty is least for the triangular lattice.

Another proof of the statement above, with smaller finite systems of equations, is OpenAI, [*An atomic certificate for triangular-lattice universal optimality*](https://github.com/openai/math/tree/main/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026), 26 September 2026, Theorem 1.1. OpenAI's scope page on Lean names this later paper.

**The question it answers.** The planar case of the conjecture of Cohn and Kumar on universal optimality. In dimensions 8 and 24 the analogous theorem is due to Cohn, Kumar, Miller, Radchenko and Viazovska. Among lattices of covolume one in the plane the triangular lattice was known to be best (Rankin, Cassels, Ennola and Diananda for inverse powers; Montgomery for Gaussians).

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** The list of all configurations with the least energy: the paper says that it identifies the minimum value and not all minimizers. Also the stronger form in which Cohn and Kumar stated the conjecture, with a sharp auxiliary function for each potential: the paper has one for each Gaussian and does not claim the rest.
