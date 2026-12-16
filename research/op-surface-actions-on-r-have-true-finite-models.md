---
rg: 2
id: op-surface-actions-on-r-have-true-finite-models
kind: claim
title: Every trace-preserving action of a closed surface group of genus at least two on a hyperfinite finite von Neumann algebra is a restriction of a limit of conjugation actions by true finite-dimensional unitary representations
distinct_from:
  surface-groups-are-flexibly-hs-stable: that is the stability theorem about almost-representations; this applies it to actions on hyperfinite algebras.
  crossed-product-of-r-by-rf-group-not-embeddable: that gives actions of other residually finite groups on the hyperfinite factor for which the crossed product has no matrix models at all; this shows that surface groups have no such actions.
---
**Setting.** `M` is a hyperfinite von Neumann algebra with separable predual and a faithful normal tracial state `τ`, for example the hyperfinite II_1 factor `R` or `L^∞(X,μ)`. `α` is an action of a countable group `G` on `M` that preserves `τ`. The crossed product `M ⋊ G` has the trace `τ(Σ x_g u_g) = τ(x_1)`. `ω` is a free ultrafilter on the natural numbers, and `∏^ω M_(d_k)` is the tracial ultraproduct of matrix algebras. An algebra is *embeddable* if it has a trace-preserving embedding into an ultrapower of `R`.

**Statement.**

1. Let `G` be finitely presented and flexibly Hilbert-Schmidt stable (almost-representations of dimension `n` are close to corners of representations of dimension `d` with `d/n` close to 1, as in `surface-groups-are-flexibly-hs-stable`). If `M ⋊ G` is embeddable, then there are finite-dimensional unitary representations `r_k: G -> U(d_k)` and a trace-preserving embedding `π: M ⋊ G -> ∏^ω M_(d_k)` with `π(u_g) = [r_k(g)]` for all `g` in `G`.
2. If `G` is the fundamental group of a closed orientable surface of genus at least 2, then `M ⋊ G` is always embeddable. So the conclusion of item 1 holds for every such action of `G`.
3. The same holds for every finitely presented flexibly Hilbert-Schmidt stable group `G` that has a subgroup of finite index which is free or such a surface group, for example for the groups in `two-orbifold-groups-are-flexibly-hs-stable`.

**In words.** Let `x_1, ..., x_n` be in `M`, let `S` be a finite subset of `G`, and let `ε > 0`. Then there are a dimension `d`, a true representation `r: G -> U(d)` and matrices `y_1, ..., y_n` in `M_d` such that the matrices `r(g) y_i r(g)^*`, for `i <= n` and `g` in `S`, have the same joint `*`-moments as the elements `α_g(x_i)`, up to `ε` and up to length `1/ε`. The point is that `r` is a representation and not only close to one.

**What it does not say.** For `M = L^∞(X,μ)` this is weaker than what is known: surface groups have property MD (they are limit groups; https://arxiv.org/abs/2507.03195, Theorem 4.4), so measure-preserving actions have finite permutation models. For `M = R` nothing is claimed about the uniqueness of the models, or about finite image of the `r_k`. The stability theorems used in item 2 and for the examples in item 3 have written proofs that were reviewed inside this project only.

**Credit.** That amalgamated products over a hyperfinite algebra stay embeddable is Corollary 4.5 of Brown, Dykema and Jung, https://arxiv.org/abs/math/0609080. That `R ⋊ F_n` is embeddable is noted by Gao, https://arxiv.org/abs/2012.07940, Example 4.3. The embeddability in item 2 is implicit in earlier work: `G` has a free normal subgroup with quotient `Z`, so Gao's Example 4.3 and Remark 3.2 give it; so does Proposition 3.3 of Chakraborty and Flores, https://arxiv.org/abs/2609.40246, since surface groups are treeable. The finite-index step is Gao's Remark 3.1. What is added is that the group acts through true representations. Searches on 2026-12-16 found no statement of this. It is a short consequence of known results and the stability theorems.
