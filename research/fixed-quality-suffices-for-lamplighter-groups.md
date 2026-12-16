---
rg: 2
id: fixed-quality-suffices-for-lamplighter-groups
kind: claim
title: If the finite subsets of a lamplighter group over G have unitary matrices that multiply correctly up to the fixed error 1/13, with traces at most 1/13, then G is hyperlinear; so every countable group that is not hyperlinear sits in a group with a finite list whose error floor at weight 1 is above 10^(-9)
distinct_from:
  matrix-scores-fit-a-group-iff-hyperlinear: that asks for arbitrarily small error; here one fixed error is enough, for lamplighter groups.
  list-of-134-elements-has-an-error-floor: that gives an explicit list without a number; this gives a number, the same for all groups, without control over the list.
  matrix-networks-have-an-error-floor: that asks for a short explicit list and an explicit number at the same time; this has a number (a smaller one) but no short list.
---
**Setting.** `G` is a nontrivial countable group, `K` the direct sum of copies `G_k` of `G`, `k` in `Z`, and `Gamma` the lamplighter group (wreath product) of `K` and `Z = <s>`, where `s g_k s^(-1) = g_(k+1)`. `tr` is the normalized trace, `||X||_2 = (tr X*X)^(1/2)`. Fits, their error, and weight 1 (`tr|A|^3 <= 1` for all matrices) are defined in `matrix-scores-fit-a-group-iff-hyperlinear`.

**Statement.**

1. *(A fixed quality is enough.)* Suppose that for every finite subset `S` of `Gamma` that contains 1 there are unitary matrices `u_x`, `x` in `S`, of some size, with `u_1 = 1`,

   `||u_y u_z - u_(yz)||_2 <= 1/13` whenever `y, z, yz` are in `S`, and `|tr(u_y* u_z)| <= 1/13` for different `y, z` in `S`.

   Then `Gamma`, and so `G`, is hyperlinear.
2. *(An absolute floor.)* If `G` is not hyperlinear, then there is a finite subset `S = S^(-1)` of `Gamma` that contains 1 such that every fit of `S` with matrices of weight 1, of every size, has an error above `10^(-9)`.
3. *(Flexible stability.)* Let `M` be a finite von Neumann algebra with separable predual and a faithful normal tracial state `tau`, and let `u: Gamma -> U(M)` satisfy `||u(a)u(b) - u(ab)||_2 <= D` for all `a, b` in `Gamma`, where `D <= 1/13`. Then there are a projection `p` in `M (x) B(l^2)` with `|(tau (x) Tr)(p) - 1| <= 28 D^2`, a homomorphism `pi` from `Gamma` to the unitary group of `p (M (x) B(l^2)) p`, and a contraction `V` from `L^2(M)` to `p(L^2(M) (x) l^2)` that commutes with the right action of `M`, such that `||V* pi(c) V - u(c)||_2 <= 12 D` for all `c` in `Gamma`. (*Flexible*: the honest representation may live in a slightly different size.)

**What it says.** Usually "can be imitated" means: with an error as small as we like. For lamplighter groups it is all or nothing. Either every finite piece can be imitated perfectly in the limit, or some finite piece cannot even be imitated up to 1/13. For networks that score a table by traces of three matrices this gives one number, the same for all groups: whenever a countable group has no matrix imitation, the lamplighter group over it has a finite list of questions on which every such network of weight 1, of every width, is wrong by more than `10^(-9)`.

**The idea.** In a group with many rooms every element can be multiplied by a random far away element, and this costs one relation, however long the element is. Going to infinity in this way turns the approximate rule `u(a)u(b) = u(ab)` into exact rules that depend on a random point `x` at infinity. What depends on `x` lives in a separable Hilbert space, where the shift of the rooms can hide nothing. So the dependence disappears, and an honest representation remains.

**What it does not say.** The list in part 2 is not constructed, and there is no bound for its length: the proof is by contradiction. The numbers `1/13` and `10^(-9)` are not optimised; in part 1 every number below `3^(1/2) - 1 = 0.732...` can stand in place of `1/13`, but not this number itself (`imitation-by-matrices-is-perfect-or-guessing`). We do not know whether a fixed quality is enough for every group. It is enough if all direct powers of the group reach it (`powers-amplify-the-error-of-matrix-imitation`).

**Known before.** Checked 16 December 2026 (web searches, this repository). For amenable groups, uniform approximate representations in finite von Neumann algebras are close to representations (Gowers and Hatami, [arXiv:1510.04085](https://arxiv.org/abs/1510.04085), for finite groups; De Chiffre, Ozawa and Thom, [arXiv:1706.04544](https://arxiv.org/abs/1706.04544)). For lamplighter groups over arbitrary countable groups, Fournier-Facio and Rangarajan ([arXiv:2301.03970](https://arxiv.org/abs/2301.03970)) prove uniform stability for submultiplicative norms on matrices; the normalized Hilbert--Schmidt norm is not submultiplicative. In this norm, and without a change of size, uniform stability fails for finitely generated residually finite groups that are not virtually abelian (Akhtiamov and Dogon, [arXiv:2010.10304](https://arxiv.org/abs/2010.10304)). The vanishing of bounded cohomology of lamplighter groups is due to Monod. The step that removes the dependence on `x` is the untwisting of cocycles of weakly mixing actions of Popa and Furman. We found no version of parts 1 to 3.
