# What finite actions cannot see

> **Status.** Not independently reviewed. The review was stopped by a safety filter on 2026-12-16 before it reached a verdict, and this work is not continued. It is kept here as it stood. Do not cite it as established.

*A note for the new-branches list. Written by ga-questions on 2026-12-16. It asks for one principle behind the known cases in which stability in permutations does or does not pass from one group to another.*

## The principle

A finite action of a group `G` is an action of a finite quotient. So it only knows the profinite completion of `G`. Two elements of `G` can be conjugate in every finite quotient without being conjugate in `G`. Call them **hidden conjugates**. Every finite action treats them alike. An amenable group has many almost actions that do not: for each normal subgroup `N`, large
finite pieces of `G/N`.

> **Principle.** Stability asks that every limit object of `G` (invariant random subgroup, trace, invariant measure) is invariant under the symmetries that the finite quotients impose. A construction preserves stability when it creates no hidden symmetry that moves a limit object.

Three statements make this precise. The proposed proofs are in `what-finite-actions-cannot-see-proofs.md`, under the names in brackets.

**A. The obstruction** [`hidden-conjugacy-obstructs-permutation-stability`]. Let `G` be finitely generated and amenable. If a normal subgroup of `G` contains `x` but not a hidden conjugate of `x`, then `G` is not permutation stable, not even flexibly. If in every finite quotient `g` is a product of at most `m` conjugates of `e` and `e^(-1)`, with `m` fixed, and a normal
subgroup contains `e` but not `g`, the same is true. For Hilbert--Schmidt stability: every trace must be constant on hidden conjugates.

**B. Finite index** [same page, part 4]. Let `G` be amenable and stable, let `K` be normal of finite index, and let `mu` be an ergodic invariant random subgroup of `K`. Then some mixture of the conjugates `q mu`, `q` in `G/K`, is a limit of finite ones. So `K` can only fail to be stable by not being able to separate finitely many *conjugate phases*. If all phases agree, `K` is stable.

**C. Local stability never sees this** [`locally-finite-by-virtually-free-is-locally-stable`]. For local stability the finite models need not be quotients of `G`, so there is no hidden symmetry. Every finitely generated group that is locally finite by virtually free is locally stable. Among these groups are examples of A.

## Test on our own eleven answers

| Answer | What the principle says |
|---|---|
| amenable LERF group, not stable | A: `g` is a product of two conjugates of `e^(+-1)` in every finite quotient, and not in the normal closure of `e` |
| stable group with an unstable subgroup of index two | A and B: `t` has odd order on the lamps in every finite quotient, so `t` is a limit of powers of `t^2`; two phases, even and odd |
| dense periodic measures fail for `T^2` and for products | A for traces: every periodic point has odd period, so `T` is a hidden power of `T^2` |
| `Delta wr Z` locally stable | C |
| flexible and strict stability differ | silent: the group is not amenable |
| unstable group with a linear query tester | only the classical case, elements that are trivial in every finite quotient |
| two answers on the Frobenius norm | silent: second cohomology decides there |
| three answers on which groups can be approximated at all | silent: they are not about stability |

So it covers four answers fully and one partly, and says nothing on six.

**A prediction made before the proof.** B. H. Neumann's groups `N x| <sigma>` look like our example with index two: locally finite by `Z`, stable, and the generator has odd order in every finite quotient. The principle says that the subgroups `N x| <sigma^m>` are nevertheless stable, because `sigma` acts on every finite subset of `N` like an element of `N`: the symmetry is
visible, not hidden. The companion file has a proposed proof [`neumann-groups-finite-index-permutation-stable`].

## What it gets wrong

- **It is only necessary.** Abels' group is amenable, residually finite and not stable, and no hidden conjugates are needed: a finitely generated normal subgroup `Z` of `Z[1/p]` is not closed in the profinite topology. There `g` is a power of `e` in every finite quotient, but with unbounded exponent. One can add this as a third rule. In general an invariant random subgroup is a limit of
  finite ones if and only if it satisfies all linear inequalities that hold in finite actions (Hahn--Banach). A and the rule from Abels' group are the simplest such inequalities. We do not know whether they are enough in any interesting class.
- **Groups that are not amenable.** `F_2 x Z` is not stable (Ioana), and `SL_3(Z)` is not strictly stable (Becker--Lubotzky). The reasons are spectral gaps and the removal of one point. Hidden conjugacy is not involved. A principle for all groups must also contain expansion.
- **Overgroups.** B goes down to subgroups of finite index. For the way up one has to approximate a subgroup together with an element of its normalizer. Nothing here controls such pairs. Products `G x Z` have the same difficulty.
- **Rates and other norms.** Nothing is said on quantitative stability, on the Frobenius norm or on the operator norm.

## Questions that a stranger could work on

1. **Phases.** In B let `C(mu)` be the closed convex set of all weights on `G/K` for which the mixture is a limit of finite ones. Is it always either everything or only the weights that are constant on the cosets of a subgroup? In our example with index two it is one point.
2. **Exactness.** Let `G` be finitely generated, residually finite and locally finite by `Z`. Is `G` permutation stable if and only if every invariant random subgroup satisfies the inequalities of A and closes up finitely generated subgroups as in Abels' example? These groups are locally stable by C, so only the passage from finite marked groups near `G` to finite quotients of `G` is left.
3. **Metabelian groups.** Levit and Lubotzky ask whether all finitely generated metabelian groups are stable. All their normal subgroups are closed (P. Hall). For `F_2[t, 1/t, 1/(1+t)] x| Z^2`, where the two generators act by `t` and `1+t`, stability implies that periodic measures are dense for Ledrappier's system. Are they? Has a finitely generated metabelian group hidden conjugates that an invariant random subgroup separates?
4. **Conjugacy separability.** Is a finitely generated amenable permutation stable group conjugacy separable, at least for elements that some invariant random subgroup separates?
5. **Other completions.** For approximation by finite `p`-groups, or by finite solvable groups, replace the profinite completion by the pro-`p` or prosolvable one. Which of the known obstructions are hidden conjugacies there?

## Sources

Becker, Lubotzky, Thom, arXiv:1801.08381 (invariant random subgroups and stability); Hadwin, Shulman, J. Funct. Anal. 275 (2018) (traces); Levit, Vigdorovich, arXiv:2206.02268 (dense periodic measures); Bradford, arXiv:2211.15249 (local stability); Lazarovich, Levit, arXiv:2103.05583 (virtually free groups); Levit, Lubotzky, arXiv:1909.11842 and arXiv:1910.11722; Ioana, arXiv:1909.00282.
