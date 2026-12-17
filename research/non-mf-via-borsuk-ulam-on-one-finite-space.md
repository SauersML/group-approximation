---
rg: 2
id: non-mf-via-borsuk-ulam-on-one-finite-space
kind: route
title: "Dead. Let the near-representations of a group respect a finite symmetry that a theorem of Borsuk-Ulam type forbids on one finite space"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - borsuk-ulam-obstruction-survives-repetition
---

**This road is closed**, in the form where the space is chosen before the size of the matrices. The obstacle is a theorem: `repeated-models-carry-every-free-finite-symmetry`.

**The idea.** Find a group whose near-representations by unitary `n × n` matrices would give a continuous map from a space `X` into `U(n)` with `f(gx) = α(g) f(x) β(g)*` for a finite group of symmetries, although topology forbids such a map.

**How far it got.** Three forms were tried, on 17 December 2026.
1. *Scalar symmetry*, `f(gx) = χ(g) f(x)`, as in the theorem of Borsuk and Ulam. What topology really gives is that `n` must be divisible by a large number.
2. *Symmetry from the left and from the right*, as above. The same.
3. *Symmetry by conjugation*, `f(gx) = α(g) f(x) α(g)*`. The constant map 1 has it, so nothing is forbidden.

**Where it dies.** A near-representation can be repeated `N` times. The errors stay the same, and the size becomes `nN`. For a suitable `N` the forbidden map exists, for every finite group of symmetries that acts freely on a given finite complex.

**What is not closed.**
- *A space that grows with `n`.* One finite set of group elements and one bound for the errors would have to give symmetric maps from spaces of all dimensions. Repetition does not remove this obstruction. No group is known that does it. It asks for infinitely many things at one price, so it may turn out to be a form of a reason that is known already (many copies for the price of one).
- *Infinite groups of symmetries.*
- *An obstruction by a rational class*, together with a group that forces it to be nonzero.
