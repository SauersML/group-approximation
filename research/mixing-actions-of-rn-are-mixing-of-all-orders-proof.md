---
rg: 2
id: mixing-actions-of-rn-are-mixing-of-all-orders-proof
kind: route
title: "A failure would give finite blocks of orthogonal functions that time permutes; a small time can't move a block, so blocks stand still, against mixing"
target: mixing-actions-of-rn-are-mixing-of-all-orders
requires: []
---

**[O]** is OpenAI's paper, named on the claim page. The group `G` is written additively. "`g → ∞`" means that `g` leaves every compact subset of `G`. Fix a countable dense subgroup `Γ` of `G`. *We use only the times in `Γ`, but nearness and "`→ ∞`" always refer to the topology of `G`.*

## Step 0. A witness

Suppose the theorem fails, and let `k ≥ 3` be the least order at which it fails, for the sets `A_1, ..., A_k`. Since `μ(gA Δ g'A) → 0` when `g - g' → 0`, we can move the elements of the tuples a little and assume that they lie in `Γ`. The translates of the `A_i` under `Γ` generate a factor for `Γ`. It is a shift-invariant measure `μ_X` on the compact metrizable space `X = 𝒜^Γ` with a finite alphabet `𝒜`. So `Γ` acts on `X`, and:

- all orders below `k` are mixing, for tuples in `Γ` whose differences tend to `∞` in `G`;
- the action is *continuous*: `F(g·) → F` in `L²` for `g ∈ Γ`, `g → 0` in `G`, and every `F ∈ L²`;
- there are functions `f_1, ..., f_k` of one coordinate with `∫f_i = 0`, a `δ > 0`, and tuples `d(b)` in `Γ^k` with `d_i(b) - d_j(b) → ∞` and `∫ Π_i f_i(d_i(b)x) dμ_X ≥ δ` for all `b`.

For the last point note that the indicator function of `dA` at `ω` is that of `A` at `-d` applied to `ω`, so the tuples here are the negatives of the given ones. Subtract from the indicator functions their integrals; products of fewer than `k` factors tend to the right limit. If necessary pass to a subsequence and change the sign of `f_1`. The `f_i` are real.

## Step 1. Blocks

We go through Sections 3 to 5 of [O] with the countable abelian group `Γ` in place of the powers of one transformation. "System" means a standard probability space with a measure-preserving action of `Γ` that is **continuous** in the sense above. Here are the places where time or the special form of the system occurs.

| Place in [O] | For `Γ` |
|---|---|
| 3.1, the laws `ρ_n` | Limits of the laws of the arrays with the entries `(d_(j_1)(b_1) + ... + d_(j_n)(b_n))x`. They are invariant under `Γ`. Fixing one axis adds a common translation, since `Γ` is abelian. The independence of fewer than `k` last-axis planes is mixing of an order below `k`. |
| 3.1 (3), the witness | The last point of Step 0. |
| Definition 3.1 | The spaces `Y` and `U` are systems in the sense above, and the factor maps commute with `Γ`. The first object, `Y = X` with a constant parameter, belongs to the class by the second point of Step 0. |
| Proposition 3.2, saturation | The class of extensions is closed under inverse limits also with the condition of continuity: the functions from finite stages are dense in `L²` of the limit, and the operators are unitary. So there is an object that is saturated in this class. |
| Lemma 3.4 | The extension is `Y^I` with the law `m_1` and the componentwise action. It is continuous, since products of bounded functions of one component span a dense subspace. So it belongs to the class. All later uses of saturation are for these extensions. |
| (11), Proposition 5.2 (3) | As `m_1` is invariant, the conditional laws satisfy `λ_(gp) = g_*λ_p` for every `g ∈ Γ` and almost every tuple `p` of parameters. So exact tuples of lines go to exact tuples, and `g` carries the lines over `u` to those over `gu` and respects the matching. Countably many null sets are removed. |
| 3.3, 3.5, Section 4, 5.1 | Time does not occur. |
| Lemma 5.3 | Each `g ∈ Γ` preserves the measure `ξ` on the labels. The operators `V_g` are unitary, `V_gV_h = V_(g+h)`, and the `M_st` commute with them. |
| Lemma 5.4 | The vector `ψ` gets the coordinates `(M^nV_gv)(z)` for `n ∈ Z` and `g ∈ Γ`, again countably many. The rest is unchanged up to the permutation of the blocks. The group `L` and its automorphism, [O], (49), are not needed here. (For several generators one would get an automorphism `A_g` for each `g`, but these need not form an action. The permutations of the blocks do.) |
| Proposition 5.5 | Only the choice of the block is needed. The proposition is stated for a system of zero entropy with a finite alphabet, but its proof doesn't use this. |

The result is the following. There are systems `(Y, m_0)` and `(U, ν)`, factor maps `x : Y → X` and `u : Y → U`, and conditional measures `η_u` with `m_0 = ∫ η_u dν(u)`, such that for almost every `u`:

- the image of `η_u` under `x` is `μ_X`;
- there is a countable set `L(u)` of lines in `L²(η_u)`, pairwise orthogonal, each spanned by a function `χ_(u,l)` of modulus 1; these functions can be chosen measurably in `(u, y)`;
- `L(u)` is the disjoint union of finite blocks `B_b(u)`, `b ∈ ℬ`, with a countable index set `ℬ` and `|B_b(u)| = m_b` for almost all `u`, measurably in `u`;
- `Γ` permutes the lines and the blocks: there are permutations `S_g` of `ℬ` with `S_(g+h) = S_gS_h`, and `F ↦ F(g·)` maps the lines of `B_(S_gb)(gu)` in `L²(η_(gu))` onto the lines of `B_b(u)` in `L²(η_u)`.

Moreover, there are a function `f` among the `f_i` and a block `b` with

`c_b(u) = Σ_(l ∈ B_b(u)) |∫ f(x(y)) χ_(u,l)(y) dη_u(y)|`, `∫ c_b dν = c > 0`.

(In [O] the conjugate of `χ` stands here. As `f` is real, this makes no difference.)

## Step 2. A small time does not move a block

Let `F_b(y) = Σ_(l ∈ B_b(u)) χ_(u,l)(y)` with `u = u(y)`. By orthogonality `||F_b||² = m_b` in `L²(m_0)`, and `||F_b(g·)|| = ||F_b||`, since `m_0` is invariant. For `g ∈ Γ` the function `F_b(g·)` is on almost every fibre a sum of functions from the lines of the block with the index `S_g^(-1)b`. If `S_gb ≠ b`, these lines are orthogonal to those of `B_b(u)`, so

`||F_b(g·) - F_b||² = 2m_b ≥ 2`.

But the action on `Y` is continuous. (S. Tikhonov used in this way that a continuous function of time can't jump, to exclude failures at and near the extreme ones; see the claim page. Here the jump is the one between two blocks.) So there is an open neighbourhood `W` of 0 in `G`, which may depend on `b`, with `S_gb = b` for all `g ∈ Γ ∩ W`.

Let `Γ_b = {g ∈ Γ : S_gb = b}`. This is a subgroup of `Γ` that contains `Γ ∩ W`. Its closure `H` in `G` contains `W`, so `H` is an open subgroup. By assumption `H` is not compact. As `Γ_b` is dense in `H`, **there are `g_1, g_2, ...` in `Γ_b` with `g_j → ∞` in `G`**.

For `G = R^n` one gets more: `H = G`, since `R^n` is connected.

## Step 3. A block that stands still is not correlated with a mixing system

For `g ∈ Γ_b` the map `y ↦ gy` carries `η_u` to `η_(gu)`, and the lines of `B_b(gu)` go over into those of `B_b(u)`. So for almost every `u` and all `j`

`c_b(g_ju) = Σ_(l ∈ B_b(u)) |∫ f(g_jx(y)) χ_(u,l)(y) dη_u(y)|`.

Fix such a `u` and one of the finitely many `l`. Let `φ` be the conditional expectation of `χ_(u,l)` given `x`, for `η_u`. It is a bounded function on `X`, and the image of `η_u` is `μ_X`. So the integral is `∫_X f(g_jx) φ(x) dμ_X`. This tends to `∫f ∫φ = 0`, because `X` is mixing and `g_j → ∞`.

So `c_b(g_ju) → 0` for almost every `u`. As `0 ≤ c_b ≤ m_b||f||_∞`, also `∫c_b(g_ju) dν(u) → 0`. But `ν` is invariant, so all these integrals are equal to `c > 0`. This contradiction proves the theorem. QED

## Remarks

1. *Entropy is not used.* For a discrete group Step 2 says nothing. There the stabiliser of a block can be finite, and then one has to show that a moving block is impossible for another reason. For one transformation this is the part of OpenAI's proof that uses entropy.
2. *The condition on `G` can't be left out.* If `G` has a compact open subgroup `H_0`, then every action of the discrete group `G/H_0` is one of `G`, with the same mixing properties. So the statement is false for `G = Q_p²`, since `Q_p²/Z_p²` is the square of a Prüfer group (see `mixing-not-of-order-three-for-square-of-prufer-group`), while it is true for `R²`.
