---
rg: 2
id: integral-test-for-random-primitives-proof
kind: route
title: "Write a concave function as a mixture of caps; cut the primitive at its own level; and add up the known constructions with a general function"
target: integral-test-for-random-primitives
requires:
  - large-fillings-force-heavy-tails
  - growth-is-the-price-of-moving-everything-to-infinity
  - untwisting-a-central-extension-costs-its-distortion
---

The notation is that of the claim. `C`, `c` are positive constants that may change. For `h_1, ..., h_a` let

    K(m) = sum over i of ∫ min(|h_i|, m) dμ,        P(t) = sum over i of μ(|h_i| > t).

**Test functions.** Let `φ` be one. For `s, t > 0` we have `φ(s) <= max(1, s/t) φ(t) <= (1 + s/t) φ(t)`. The right side is an affine function of `s`. So the smallest concave function `φ*` above `φ` satisfies `φ <= φ* <= 2φ` for `t > 0`. Also `φ(s + t) <= φ(s) + φ(t)`, and `φ` is continuous for `t > 0`.

## Theorem 1

By the last remark we may assume that `φ` is concave. Subtracting a constant from `φ` changes neither the hypothesis nor the conclusion, since `β < 1` and `μ` is finite; so let `φ(t) -> 0` for `t -> 0`, and `φ(0) = 0`. A concave nondecreasing function with this property is a mixture of caps:

    φ(t) = b t + ∫ min(t, m) dν(m),

with `b >= 0` and a measure `ν >= 0` on `(0,∞)`, the measure `-dφ'` of the derivative. Hence

    sum over i of ∫ φ(|h_i|) dμ  =  b sup K + ∫ K(m) dν(m).                         (2)

By hypothesis `sup K = ∞`. So if `b > 0`, the sum is infinite. Let `b = 0`. Then

    I_β(φ) = ∫ J(m) dν(m),       J(m) = ∫ from 1 to ∞ of min(t, m) t^(β-2) dt.

For `m >= 1` we have `J(m) <= C m^β` if `β > 0`, and `J(m) <= 1 + log m` if `β = 0`. For `m < 1` we have `J(m) <= C m`. Let `K(m) >= c m^β`, or `>= c log m`, for `m >= m_0 >= 3`. The part of `I_β(φ)` that comes from `m < m_0` is at most a constant times `∫ min(1, m) dν(m) = φ(1) < ∞`. For `m >= m_0` we have `J(m) <= C K(m)`. So if `I_β(φ) = ∞`, then the integral in (2) is infinite. ∎

## Theorem 2

*Part 1.* Suppose that the statement is false. Then there are `t_n -> ∞` with `t_n P(t_n) -> 0`. For `t > 0` let `B^t_x(σ) = B_x(σ)` if `|B_x(σ)| <= t`, and 0 otherwise. This is again an equivariant family. So `b_t(σ) = ∫ B^t_x(σ) dμ` is an invariant cochain. Let `τ` be a cell of dimension `k`, and `|∂τ|` the sum of the absolute values of the coefficients of its boundary. Let `Z_t` be the set of all `x` such that `|B_x(σ)| > t` for some cell `σ` in the boundary of `τ`. By invariance `μ(Z_t) <= |∂τ| P(t)`. Outside `Z_t` we have `(δB^t_x)(τ) = c_x(τ)`. On `Z_t` we have `|(δB^t_x)(τ)| <= |∂τ| t`. So

    | c'(τ) - (δb_t)(τ) |  <=  ∫_(Z_t) |c_x(τ)| dμ + |∂τ|^2 t P(t).

For `t = t_n` both terms tend to 0, the first because `μ(Z_t) -> 0`. So `δb_(t_n) -> c'` at every cell. The coboundaries of the invariant cochains of degree `k - 1` form a vector space of finite dimension, because there are finitely many orbits of cells of this degree. In the space of all functions on the `k`-cells, with pointwise convergence, a subspace of finite dimension is closed. So `c'` is the coboundary of an invariant cochain, against the hypothesis.

*The weight.* `K(m) = ∫ from 0 to m of P(t) dt >= ε log(m/t_0)`. The example is `φ(t) = t/log(e^2 + t)`, a test function with `I_0(φ) = ∞`.

*Part 2.* Let `m` be large, and let `ℓ` be the smallest whole number with `ε ℓ^D >= 2m`. There is a chain `u` with `|∂u| <= ℓ` and `|c(u)| >= m`. As `c(u) = B_x(∂u)` for almost all `x`, the inequality at the beginning of `large-fillings-force-heavy-tails-proof` gives `m <= ℓ K(m)`. So `K(m) >= m/ℓ >= c m^(1 - 1/D)`.

*Part 3.* By the proof of Theorem 5 quoted there are `δ > 0` and `n_0` such that for `n >= n_0` the sum of `q_I` over a cube of side `n` has absolute value at least `δ n^k` on a set of measure at least `δ`, and it is a sum of `2k n^(k-1)` values of the `h_J`. With `m = δ n^k` the same inequality gives `δ m <= 2k n^(k-1) K(m)`, so `K(m) >= c m^(1/k)`. As `K` does not decrease, this holds for all large `m`, with another `c`. ∎

## Theorem 3

**No solution if `I_β(φ) = ∞`.** *Exponential growth.* Let `(h_s)` be a solution, over any action. We cut it off as in part 1 of Theorem 2. Let `h_s^t = h_s` where `|h_s| <= t`, and 0 elsewhere. Let `Z_t` be the set of all `x` with `|h_s(x)| > t` or `|h_s(s^(-1)x)| > t` for some `s`. Then `μ(Z_t) <= 2P(t)`. The function `sum over s of (h_s^t - h_s^t(s^(-1) .))` has the integral 0. It is equal to `f` outside `Z_t`, and at most `2|S| t` on `Z_t`. So `|∫ f dμ| <= ∫_(Z_t) |f| dμ + 4|S| t P(t)`. So `t P(t)` does not tend to 0 along any sequence `t_n -> ∞`, and `P(t) >= ε/t` for large `t`. As above, the weight is at least 0. Use Theorem 1.

*Growth degree `d`.* By use 2 in `large-fillings-force-heavy-tails-proof` there are `δ > 0` and, for all large `R`, a ball `A` with a radius between `R` and `2R`, such that `|∂A| <= C R^(d-1)`, and the sum of `f` over `Ax` has absolute value at least `δ|A|` on a set of measure at least `δ`. This sum is a sum of at most `|∂A|` values of the `h_s`. With `m = δ|A|` the first inequality of that proof gives `δ m <= |∂A| K(m)`, so `K(m) >= c R >= c' m^(1/d)`. The numbers `m` for `R = 2, 4, 8, ...` grow at most by constant factors, and `K` does not decrease. So the weight is at least `1/d`.

**One solution for all `φ` with `I_β(φ) < ∞`.** Let the action be free, and let first `f >= 0`, `F = ∫ f dμ > 0`. Take the nets `N_j`, the masses `m_j` and the steps `h_s^(j)` from part 2 of `growth-is-the-price-of-moving-everything-to-infinity-proof`. They do not depend on `φ`. We have `μ(N_j) <= 1/V(2^(j-1))` for `j >= 1`, `∫ m_j dμ = F`, and each `x` in `N_j` puts `m_j(x)` on at most `2^(j+1)` edges. Let `φ` be a test function. It is subadditive, and by the inequality of Jensen for `φ*`,

    sum over s of ∫ φ(|h_s^(j)|) dμ  <=  2^(j+1) ∫_(N_j) φ(m_j) dμ  <=  2^(j+2) μ(N_j) φ( F/μ(N_j) ).        (3)

The function `x φ(F/x)` of `x > 0` is nondecreasing. So `μ(N_j)` may be replaced by any larger number.

*Growth degree `d >= 2`.* With `C 2^(-jd)` for `μ(N_j)` the right side of (3) is at most `C 2^(j(1-d)) φ(2^(jd))`. And

    ∫ from 2^((j-1)d) to 2^(jd) of φ(t) t^(1/d - 2) dt  >=  φ(2^(jd)) 2^(-jd) ∫ t^(1/d - 1) dt  >=  c φ(2^(jd)) 2^(j(1-d)).

*Exponential growth.* Let `V(r) >= e^(κr)`, and `T_j = F e^(κ 2^(j-1))`. With `F/T_j` for `μ(N_j)` the right side of (3) is `2^(j+2) F φ(T_j)/T_j`. And

    ∫ from T_(j-1) to T_j of φ(t) t^(-2) dt  >=  ( φ(T_j)/T_j ) log( T_j / T_(j-1) )  =  ( φ(T_j)/T_j ) κ 2^(j-2).

In both cases the sum over `j` of the left sides of (3) is at most a constant times `I_β(φ)`, plus finitely many terms, which are finite. So `sum over j of φ(|h_s^(j)|)` is integrable. For `φ(t) = t^p` with `0 < p < 1 - β` this shows that `sum over j of |h_s^(j)|` is finite almost everywhere. So `h_s = sum over j of h_s^(j)` is defined, it solves (1) as shown on the page quoted, and by subadditivity and continuity `∫ φ(|h_s|) dμ < ∞` for every `φ` with `I_β(φ) < ∞`. For general `f` take the difference of the solutions for the positive and the negative part. ∎

## Theorem 4

*No splitting if `I_β(φ) = ∞`.* The number `m = B(e^m, x)` is a sum of at most `|e^m| <= C m^(1/D)` values of the functions `|B(s, .)|`, `s` a generator. So `m <= C m^(1/D) K(m)` for all `m >= 1`, and the weight is at least `1 - 1/D`.

*One splitting for all others.* The proof of part 2 of `untwisting-a-central-extension-costs-its-distortion` gives a splitting `B` over every free action, and for each generator `s` a partition of `X` into sets `E_1, E_2, ...` with `μ(E_n) <= C 2^(-n)` and `|B(s, x)| <= C 2^(nD)` on `E_n`. So

    ∫ φ(|B(s, x)|) dμ  <=  C sum over n of 2^(-n) φ(2^(nD)),

and `∫ from 2^((n-1)D) to 2^(nD) of φ(t) t^(-1/D - 1) dt >= φ(2^(nD)) 2^(-nD) ∫ t^(-1/D) dt >= c φ(2^(nD)) 2^(-n)`. As `β - 2 = -1/D - 1`, the sum is at most a constant times `I_β(φ)`, plus one finite term. For products of generators use the equation for `B`, subadditivity and invariance. ∎

## The uses

*1.* Let `t >= 1`. Going from a vertex to its parent, the number of descendants grows by at least 1 in each step. So from every vertex one comes to a first vertex, possibly itself, with more than `t` descendants. Let each vertex send the mass 1 to this vertex. A vertex `v` with at most `t` descendants receives nothing. If `v` has more, it receives 1 from itself and at most `t` through each child with at most `t` descendants. It has at most `Δ - 1` children. By the mass transport principle `1 <= P(D > t)(1 + (Δ - 1)t)`. In the canopy tree of degree 3 a vertex has at least `2^n` descendants with probability `2^(-n)`, up to constants. For the last sentence let `h_s(x) = D(x)` if `sx` is the parent of `x`, and 0 otherwise, with `S` symmetric. This solves (1) with `f = 1`. Use Theorem 3.

*2.* Take a smooth triangulation of `M` and its lift to `N`. It has finitely many orbits of cells. Let `X` be the space of the forms `η` with the given law, `B_η(σ) = ∫_σ η`, and `c(τ) = ∫_τ ω`. By the theorem of Stokes `δB = c`. If `c = δb` with an invariant `b`, then `b` is the lift of a cochain on `M`, and by the theorem of de Rham the class of `ω` is 0. So part 1 of Theorem 2 applies. Let `K` be a compact set that contains one simplex of each orbit of dimension `k - 1`. Then `|B_η(σ_i)|` is at most a constant times the maximum of `|η|` over `K`.

*3.* Let `c_x(τ)` be `2π` times the number of zeros in the triangle `τ`, counted with sign, and `B_x` the change of the argument along the edges. Then `δB = c`. If the mean `c'` were the coboundary of an invariant cochain, then its sum over the triangles of the closed surface, with their orientation, would be 0. By part 1 of Theorem 2 the sum over the finitely many orbits of edges of `P(|θ| > t)` is at least `ε/t` for all large `t`. So for one orbit it is at least a constant times `1/t` for infinitely many `t`. The last statement is the example in Theorem 2. ∎

## A class without any measurable primitive

Let `E` be the preimage of `Sp(4,Z)` in the universal covering group of `Sp(4,R)`, and `e` a generator of the kernel. `E` has property (T), since it is a lattice in a group with this property. Suppose that `E` had a measurable splitting `B` over an action of `Sp(4,Z)` on `(X, μ)`, so `B(e, .) = 1`. For real `θ` let `E` act on `L^2(X)` by

    (g.F)(x) = exp( 2πi θ B(g, g^(-1)x) ) F(g^(-1)x).

This is a unitary representation, and `e` acts as the number `exp(2πiθ)`. For `θ -> 0` the constant function 1 is moved arbitrarily little by a finite generating set, by dominated convergence. So by property (T) there is a vector that is not 0 and is fixed by `E`, for all small `θ`. But for `0 < θ < 1` the element `e` fixes only 0. This is a contradiction. (The argument is due to another AI agent of this project.) ∎
