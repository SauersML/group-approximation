---
rg: 2
id: conjugacy-of-amenable-actions-is-not-borel-proof
kind: route
title: "A conjugacy of the lifted actions is an orbit equivalence of the transformations, and its price is bounded before one knows it"
target: conjugacy-of-amenable-actions-is-not-borel
requires: [priced-orbit-equivalence-is-not-classifiable]
---

We use Sections 1 to 6 of `priced-orbit-equivalence-is-not-classifiable-proof`. For every nondecreasing unbounded `ψ` there are transformations `T_A`, one for each tree `A`, and `T_ξ`, one for each sequence `ξ` of zeros and ones. All of them are extensions of the dyadic odometer `O`, the translation by 1 on the 2-adic integers `Z_2`. What we need of them is

- (5.1) and (6.2) there: if `T_A` and `T_B` are `ψ`-integrably orbit equivalent, then `A` and `B` are isomorphic trees; if `T_ξ` and `T_η` are, then the sum of `1/i` over all `i` with `ξ_i != η_i` is finite;
- the converse: if `A` and `B` are isomorphic, or if this sum is finite, then there is an isomorphism of the two transformations that does not change the coordinate `x` in `Z_2`.

Let `Γ` be a countably infinite amenable group. It need not be finitely generated.

**1. An action of `Γ` with the orbits of the odometer.** Take any free ergodic measure-preserving action of `Γ`, for example a Bernoulli shift. By Ornstein and Weiss its orbits are the orbits of one ergodic transformation, and by Dye this transformation has the same orbits as `O` after an isomorphism of the spaces. So there is a free action `θ` of `Γ` on `Z_2` that preserves Haar measure `λ` and has the same orbits as `O`. For almost all `x` and all `g`

    θ(g) x = O^(β(g, x)) x,        O x = θ(c(x)) x,

with measurable `β: Γ × Z_2 -> Z` and `c: Z_2 -> Γ`. We fix `θ`.

**2. The price is chosen after `θ`.** For `n >= 1` choose a finite subset `E_n` of `Γ` with `λ(c not in E_n) <= 2^(-n-1)`, and then integers `r_1 < r_2 < ...` with

    sum over g in E_n of  λ( |β(g, ·)| > r_n )  <=  2^(-n-1).

Let `ψ(t)` be the number of the `n` with `r_n < t`. This function is nondecreasing and unbounded, and it depends only on `θ`.

**3. The actions.** Let `T` be one of the `T_A` or `T_ξ` for this `ψ`, on the space `X`, and let `π: X -> Z_2` be the coordinate `x`. Put

    θ_T(g) p  =  T^(β(g, π(p))) p.

Since `π(T^n p) = O^n π(p)`, the cocycle identity for `β` shows that this is an action of `Γ`. It preserves the measure, and it is free since `θ` is free. We have `T p = θ_T(c(π(p))) p`, since `β(c(x), x) = 1`. So `θ_T` and `T` have the same orbits, and `θ_T` is ergodic. We write `θ_A` and `θ_ξ`. The map `A -> θ_A` is Borel: all `T_A` act on one fixed product space, and for Borel sets `E, F` the measure of `E ∩ θ_A(g)^(-1) F` is the sum over the integers `k` of the measures of `E ∩ {β(g, x) = k} ∩ T_A^(-k) F`. The sets `{β(g, x) = k}` do not depend on `A`, and `A -> T_A^k` is Borel. The same holds for `ξ -> θ_ξ`.

**4. Isomorphic trees give conjugate actions.** An isomorphism `h` of `T` and `T'` with `π'(h(p)) = π(p)` satisfies `h θ_T(g) = θ_T'(g) h`.

**5. Conjugate actions give isomorphic trees.** Let `h: X -> X'` be an isomorphism of the spaces with `h θ_T(g) = θ_T'(g) h` for all `g`. Since `Γ` is countable, we have for almost every `p`

    h(T p)  =  h( θ_T(c(π p)) p )  =  θ_T'(c(π p)) h(p)  =  T'^(a(p)) h(p),      a(p) = β( c(π(p)), π'(h(p)) ).

So `h` maps the orbits of `T` into those of `T'`; the same argument for `h^(-1)` shows that it maps them onto those of `T'`. If `|a(p)| > r_n`, then `c(π(p))` is not in `E_n`, or `|β(g, π'(h(p)))| > r_n` for some `g` in `E_n`. Both `π(p)` and `π'(h(p))` have the law `λ`, whatever `h` is. So

    μ( |a| > r_n )  <=  2^(-n-1) + 2^(-n-1)  =  2^(-n),        ∫ ψ(|a|) dμ  =  sum over n >= 1 of μ( |a| > r_n )  <=  1.

The same holds for `h^(-1)` and `T'`, `T` in place of `T`, `T'`. So `T` and `T'` are `ψ`-integrably orbit equivalent. By (5.1) and (6.2) the trees are isomorphic, or the sum is finite. This proves the theorem. ∎

**6. Not Borel.** Let `(Y, ν)` be a standard atomless probability space. The free ergodic actions of `Γ` on it form a standard Borel space, and conjugacy is an analytic relation on it. `(A, B) -> (θ_A, θ_B)` is a Borel map, and the preimage of conjugacy is the set of the pairs of isomorphic trees. This set is complete analytic, by Section 9 of `priced-orbit-equivalence-is-not-classifiable-proof` (from the theorem of H. Friedman and L. Stanley for graphs). So conjugacy is complete analytic, and not Borel. ∎

**Remark.** No independence of `π(p)` and `π'(h(p))` is used, only the two laws and a sum over the finite set `E_n`. This is the reason why one function `ψ` serves all conjugacies, and why `Γ` need not be finitely generated: we never ask for the price of a generator of `Γ`, only for the price of `T`.

**7. All countably infinite groups.** If `Γ` is amenable, use Step 6. If `Γ` is not amenable, then conjugacy of its free ergodic actions is not Borel by Theorem A of E. Gardella and M. Lupini, arXiv:1708.01327, which we quote. So it is not Borel for any countably infinite group. ∎
