---
rg: 2
id: curvature-jets-identify-closed-manifolds
kind: claim
artifacts: []
title: "For every dimension there is a number m such that conditions on the curvature tensor and its first m derivatives can express exactly those properties of closed manifolds that pass to finite covers"
distinct_from:
  curvature-identifies-closed-manifolds: that asks for the same with the curvature tensor alone, without derivatives; it is proved from dimension 5 on, false in the dimensions 2 and 3, and open in dimension 4.
---
**In plain words.** A finite cover of a space looks the same near every point as the space itself. So a condition that is checked point by point cannot hold on a space and fail on its finite covers. This is the only restriction. For example, there is a condition on the curvature and finitely many of its derivatives that a closed manifold can satisfy if and only if it is simply connected, and another one that only the standard sphere can satisfy.

**For triangulations the same phenomenon is in print.** D. Cooper, L. Mavrakis and P. Patel, *Combinatorial characterizations and branched manifolds* ([arXiv:2510.06514](https://arxiv.org/abs/2510.06514), 2025), study families of manifolds that are given by a finite list of allowed local triangulations. Their Theorem 6.2, applied to a closed manifold `M`, says that there is such a list whose manifolds are exactly the finite covers of `M`. Here the local data are the curvature and its derivatives.

All manifolds are closed, connected and smooth, of dimension `n >= 2`.

**Theorem.** *There is a number `m = m(n)` such that for every class `P` of `n`-manifolds, closed under diffeomorphisms, the following are equivalent.*
(i) *`P` contains with `M` all finite covers of `M`.*
(ii) *There is an open `O(n)`-invariant set `C` of lists `(R, ∇R, ..., ∇^m R)` such that `M` is in `P` if and only if `M` has a metric whose list lies in `C` at every point and in every orthonormal frame.*

*In particular, every `M` has a metric `g` such that every `N` with a metric whose lists are close enough to those of `g` is a finite cover of `M`.* The metrics on `N` are arbitrary, and nothing is assumed about its size.

Proof: `curvature-jets-identify-closed-manifolds-proof`. It is short and uses standard tools. The condition `C` is not explicit.

**What is classical here.** If two spaces have *exactly* the same set of values of all these invariants, they are related by coverings. This is E. Cartan's equivalence method in its global form: P. Olver, *Equivalence, Invariants, and Symmetry* (1995), Theorem 14.30, which we know from R. L. Fernandes and I. Struchiner, [arXiv:1103.5850](https://arxiv.org/abs/1103.5850), Corollary 6.10. Both speak of coframes; a metric gives one on its frame bundle. What the theorem adds is that *nearly* the same values are enough, and that every property that passes to finite covers can be expressed.

## Status

Proved by us, and read as correct by one independent reader (an AI, not a human expert). The reader's proposals for the wording were worked in after the reading, and the reader has confirmed the new text.
We found no earlier statement for data that are only close, in about sixty web searches on 16 and 17 December 2026, most of them read in excerpts. *Not looked at:* arXiv's own search, MathSciNet, zbMATH, Google Scholar, and M. Gromov's *Partial Differential Relations*, where a remark of this kind could be found; and A. Katsuda, *A pinching problem for locally homogeneous spaces* (J. Math. Soc. Japan 41, 1989), which we know by title only. Related results in print are named at the end of the proof.
