---
rg: 2
id: wreath-of-hopfian-groups-can-be-non-hopfian
kind: claim
title: For every prime p some torsion-free hyperbolic group G has a non-Hopfian wreath product Z/p wr G, although Z/p and G are Hopfian
distinct_from:
  direct-finiteness-fails-in-every-positive-char: that is the failure of direct finiteness for group algebras; this is its translation into group theory.
  stable-finiteness-reduces-to-prime-field: that is another theorem of Bradford and Fournier-Facio, about the field; this is about Hopfian groups.
---
**Statement.** For every prime `p` there is a finitely presented torsion-free hyperbolic group `G` such that the restricted regular wreath product `Z/p ≀ G` is not Hopfian. Both `Z/p` and `G` are finitely generated Hopfian groups.

**The questions it answers.**
- *Kourovka Notebook*, Problem 21.22 (H. Bradford, F. Fournier-Facio): "Is the (standard, restricted) wreath product G ≀ H of two finitely generated Hopfian groups Hopfian?" No.
  The notebook adds: "The same question where G is assumed to be abelian or nilpotent is equivalent to Kaplansky's direct finiteness conjecture". So the answer is immediate once that conjecture fails.
- H. Bradford and F. Fournier-Facio, *Hopfian wreath products and the stable finiteness conjecture*, arXiv:2211.01510v2, p. 5, Question 1.14: "Do there exist finitely generated Hopfian groups Δ, Γ such that Δ ≀ Γ is non-Hopfian?" Yes.

**An earlier answer (correction, 2026-12-15).** The first version of this file said that we had found no place where the answer is written down. There is one: A. Kriebel, *Two consequences of group-algebra and planar Fourier certificates: wreath products and triangle bounds*, version 1.0.0, 6 October 2026, https://doi.org/10.5281/zenodo.23203143, Theorem 1. It derives from OpenAI's torsion-free counterexample to
direct finiteness over `F_2`, and from the theorem that every finitely generated group embeds in a finitely generated Hopfian group, a finitely generated Hopfian group `H` such that `C_2 ≀ H` is not Hopfian, and it names Problem 21.22 and Question 1.14. So both questions were answered there first, as far as we know. What this file adds is every prime `p` in place of 2, and a finitely presented hyperbolic group `G`,
from the later preprint of Mghirbi and Douglas.

**Credit.** This is a corollary of other people's theorems. Bradford and Fournier-Facio proved that `A ≀ Γ` is Hopfian for all finitely generated abelian `A` and all finitely generated Hopfian `Γ` if and only if Kaplansky's direct finiteness conjecture holds
(their Theorem 1.3; Theorem 4.2 is the precise version for `(Z/n)^d ≀ Γ`). The conjecture fails: OpenAI, September and October 2026, and for torsion-free hyperbolic groups in every positive characteristic N. Mghirbi and S. Douglas, arXiv:2611.04599. The statement here is Theorem 4.2 of
Bradford and Fournier-Facio with `n = p`, `d = 1`, applied to these groups, and the endomorphism in `wreath-of-hopfian-groups-can-be-non-hopfian-proof` is theirs. The text of the *Kourovka Notebook* that we read (arXiv:1401.0300, December 2026) lists 21.22 without an answer.

**Trust.** Everything rests on `direct-finiteness-fails-in-every-positive-char`, an unrefereed preprint whose authors report a Lean proof that was not replayed here.

**What it does not say.** The examples have an abelian base. Nothing is said here about `F ≀ Γ` for a nonabelian free group `F`, the next question in the same paper.
