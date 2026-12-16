---
rg: 2
id: nilpotent-groups-with-stable-midpoints-are-abelian
kind: claim
title: A finitely generated nilpotent group in which every two points have a stable middle is abelian up to finite index, and then all finite sets have centres
distinct_from:
  heisenberg-groups-have-no-midpoints-for-pairs: that is the case of the Heisenberg groups; here all nilpotent groups are treated, which needs an algebraic step on commuting homomorphisms.
  groups-in-which-every-finite-set-has-a-centre: there nilpotent groups are treated under the stronger condition that all finite sets have centres with one common constant.
---
**Setting.** Let `G` be a finitely generated group with a word metric `d`, and `k >= 2`. As in `heisenberg-groups-have-no-midpoints-for-pairs`, a *middle for `k` points* is a map `c: G^k -> G` with a number `K` such that `d(c(x,...,x), x) <= K`, such that `c` changes by at most `K` if its arguments are permuted, and such that `d(c(x_1,...,x_k), c(y_1,...,y_k)) <= K max d(x_i,y_i) + K`. A *Carnot group* is a simply connected nilpotent Lie group whose Lie algebra is `n = V_1 + ... + V_s` with `[V_1,V_i] = V_(i+1)`, with a Carnot-Caratheodory metric that comes from a norm on `V_1`.

**Statement.**

1. If a Carnot group `N` has, for one `k >= 2`, a Lipschitz map `m: N^k -> N` that is symmetric in its arguments and satisfies `m(x,...,x) = x`, then `N` is abelian.
2. For a finitely generated group `G` with a nilpotent subgroup of finite index the following are equivalent: `G` has a middle for pairs; `G` has a middle for `k` points for one `k >= 2`; all finite sets of `G` have centres with one common constant; `G` has an abelian subgroup of finite index.
3. The same equivalence holds for all groups with a subgroup of finite index that is a semidirect product of `Z^n` and `Z^r`.
4. A coarse median on `G` (in the sense of Bowditch) is a middle for three points. So groups as in 2 and 3 have a coarse median, of any rank, only if they have an abelian subgroup of finite index. For virtually nilpotent groups and finite rank this is a theorem of Kim; the proof here is different.

**What it says.** In which groups can one always meet in the middle? In these two large families there is nothing between yes and no. Either every finite set has a stable centre, or not even two points have a stable middle. And the answer is yes only for groups that are abelian up to finite index.

*Why.* Let `N` be a group that is not abelian and has no abelian factor; abelian factors are split off first. Look at a middle through a microscope at a suitable pair close to the diagonal, where it is not degenerate. It becomes a homomorphism from `N x N` to `N`, and the two factors commute with each other. So the middle splits the group `N` into two parts that commute: in one part it follows the first point, in the other the second. If `N` cannot be split, it follows only one of the two points. Which one cannot change from place to place, because of a conservation law, and by symmetry it can be neither.

**What we do not know.** Is there a finitely generated group that has middles for pairs, but no centres for all finite sets with a common constant? By 2 and 3 it is not nilpotent and not of the form `Z^n x| Z^r`, also not up to finite index. What about polycyclic groups?

**Known before.** Checked 16 December 2026 (web searches, this repository; the papers were read in part). Kim showed that virtually nilpotent groups with a coarse median of finite rank are virtually abelian ([arXiv:2606.02284](https://arxiv.org/abs/2606.02284)), by a comparison of dimensions; finite rank is a standing assumption there. Middles are the *stable barycenters* of Durham, Minsky and Sisto ([arXiv:2009.13647](https://arxiv.org/abs/2009.13647)) with a condition on the diagonal added. The conservation law is a case of the pullback theorem of Kleiner, Mueller and Xie ([arXiv:2004.09271](https://arxiv.org/abs/2004.09271), Theorem 4.2), who use it for maps between products whose differentials are isomorphisms. We found no statement on middles of two points in nilpotent groups.
