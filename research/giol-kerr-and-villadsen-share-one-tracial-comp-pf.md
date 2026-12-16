---
rg: 2
id: giol-kerr-and-villadsen-share-one-tracial-comp-pf
kind: route
title: "All of them have uniform property Gamma and the Poulsen simplex of traces, and the completion depends on the simplex alone"
target: giol-kerr-and-villadsen-share-one-tracial-completion
requires:
  - shifts-with-moving-alphabet-have-poulsen-measures
  - stw99-problem-xx-villadsen-algebras-uniform-gamma
---

**The simplex decides.** Let `A` be a separable unital nuclear C\*-algebra with at least one trace. Its uniform tracial completion with respect to all traces is an amenable factorial tracially
complete C\*-algebra ([arXiv 2310.20594](https://arxiv.org/abs/2310.20594), Corollary 4.10), and it is separable in the uniform 2-norm. It has property `Γ` if and only if `A` has uniform property `Γ` (the same paper,
Proposition 5.20). In that case it is isomorphic to `(R_T, T)`, where `T` is the trace simplex of `A` (Theorem C there). So it is enough to see that each algebra has uniform property `Γ`
and that its traces form the Poulsen simplex `S`.

**1 and 2.** Uniform property `Γ` is Theorem A (2) of A. Vaccaro, [arXiv 2604.24682](https://arxiv.org/abs/2604.24682), for all free minimal actions of countably infinite groups with finite conjugacy classes on
compact metric spaces. Such groups are amenable. As the action is free, the traces of `C(X) ⋊ G` correspond to the invariant probability measures on `X`, by an affine homeomorphism. In case 2
they form the Poulsen simplex by part 3 of `shifts-with-moving-alphabet-have-poulsen-measures`.

The subshifts of Giol and Kerr are free and minimal. They belong to the corollary on nested blocks there. In Section 2 of their paper the alphabet is `Y × [0,1]`, where `Y` has more than one point, and the
sets `D_n,j` are the factors `Y_n,j × I_n,j` of their block `B_n`. The block `B_n+1` lies in a power of `B_n`, so the sets are nested. For more than `d l_n` of the places `Y_n,j` is the whole space `Y`, with a fixed
number `d > 0`. Take a product metric on `Y × [0,1]`. Then the condition of the corollary holds with `ε` equal to the diameter of `Y`. In Section 3 the alphabet is `Y`, again with more than one
point, without the interval, and the same argument applies.

**3.** Uniform property `Γ` is `stw99-problem-xx-villadsen-algebras-uniform-gamma` (Vaccaro, Theorem A (1)). The trace simplex is the Poulsen simplex by G. A. Elliott, C. G. Li and Z. Niu, [arXiv 2209.10649](https://arxiv.org/abs/2209.10649),
Theorem 4.5. We mean the simple algebras of Section 2 of that paper, which include those of Villadsen from 1998. If such an algebra is not `Z`-stable, its mean dimension is not zero, so the limit in
Theorem 3.4 of that paper is not zero. This gives condition (4.1) there, and Theorem 4.5 with Remark 4.6 applies. The statement is also in [arXiv 2310.20594](https://arxiv.org/abs/2310.20594), before Question 5.30.

**4.** Infinite-dimensional simple unital AF algebras are `Z`-stable (Jiang and Su), and separable nuclear `Z`-stable algebras with traces have uniform property `Γ` (Castillejos, Evington, Tikuisis, White and Winter). Every
metrizable Choquet simplex is the trace simplex of a simple unital AF algebra (Blackadar; Goodearl). ∎
