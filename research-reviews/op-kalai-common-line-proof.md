VERDICT: correct
REVIEWER: op-convex-referee-20
PROVER: op-convex

This review is of the version with the stronger Lemma 8. A fresh reader saw only the statement and the proof, and was given no opinion about them. One round. The remarks on wording at the end are repaired in the present version where they concern Lemma 8 (names of the numbers `P`, `Π`, `c`, `S`; what `θ` does to `N` and `F`). The reader did not see the repaired text. An earlier version, with a weaker Lemma 8, was read by op-convex-referee-18 (verdict: correct; commit bfb9003e8).

I read every sentence of proof.md in order and redid the computations by hand. I found no wrong step and no gap. All cases of the statement, (a), (b), (c) and the two closing consequences, are reached. The remarks at the end are about wording only. No computer check was made ("not run").

# Section 0

- **Components with -1.** `-s` fixes `α` and is `-1` on `α^⊥`. The stabiliser of `α` is a reflection group on `α^⊥` that contains `-1`, so the induction works. The new group has the same fixed line, and the components without `-1` are untouched. The type list is complete (`A_2 = I_2(3)`, `A_3 = D_3`; `B_n`, `D_even`, `E_7`, `E_8`, `F_4`, `H_3`, `H_4`, `I_2(even)` contain `-1`).
- **θ.** `θ = -w_0` maps `P` to `P`, `e` to `-e`, `ω_a` to `ω_σ(a)`. For `D_n`, `n` odd, it is the sign change of the last coordinate; for type `A` it is minus the reversal.
- **(1), (5).** Type `A`: `<ω_{m-l},ω_{m-k}> = min(m-max)/m`, `<ω_{m-l},ω_k> = kl/m`, so `g = min(m-2max)/m`. Type `D_n`: `n/4 - (n-2)/4 = 1/2`. Both positive and symmetric.
- **(2).** Relative interiors of different faces are disjoint, so a centroid determines its face. Hence there is one representative per orbit, and the orbit length is as stated.
- **(3), (4).** Both follow from `<n,s_ab> = <n,b> - 2n_ab_a/|α_a|²`. Checked, including properness in (4) (`0 in P`, so `y` is not constant on `P`).

# Section 1

- **Lemma 1.** Checked. If `x_a < 0`, then `|s_ax| = |x|` and `<z,s_ax> >= <z,x>`, which contradicts uniqueness of the nearest point.
- **Bijection between `Δ` and pairs.** `|x+λy|² = |x|² + 2λ + λ²|y|²` is strictly increasing. Checked.
- **Lemma 2.** `A` and `B` are closed (finitely many components). I checked the four disjointness claims behind the sign of `h`. On `∂Δ` the segment to `G(z)` keeps the coordinate `a` with `z_a = 0` equal to zero, so the homotopy stays in `∂Δ_0`; it avoids `0`, also at `p_±`. The degree argument gives surjectivity. For `|N| = 1` this is the intermediate value theorem.
- **Remark after Lemma 2.** It holds for every nonempty `N`, admissible or not. Lemma 9 needs exactly this.

# Section 2

- **Lemma 3.** `<y,θx> <= <y,x>` gives `2x_0y_0 >= Σ u_iv_ig_i`. Components not in a state give 0 on both sides. Without states `x_0y_0 = 1`. Checked.
- **Lemma 4.** With at most two faces on `U`, connectedness gives `F' ⊂ F`, so one of `<y,x'>`, `<y',x>` is 1. The averages give `a, a' <= 1`, `aa' = 1`, so both are 1 and both products are `-1`. Contradiction. Checked, also for one face only (`F = F'`).
- **(6).** Checked. The faces where `v_0` is maximal or minimal are `W`-invariant, so their centroids are on `L`.

# Section 3

- **Lemma 5(a).** `ξη = 0` because the product is `1 + ξη|ω|² <= 1`. The limits for `λ -> 0` are right, because `y°+ηω` attains its maximum 1 on `Q` at `x°+ξω`. If `x_aY_a = 0`, uniqueness of the nearest point gives `x_T = x°`, `Y_T = y°`. Then `u+u' = ξ+η+λ` contradicts `u <= ξ` (if `u' = 0`) and `u' <= η` (if `u' > 0`). The step for `N' = ∅` is used at the right place, after the last node is added.
- **Lemma 5(b).** The Hausdorff limit `C` is connected and lies in `cl(U)`. If no point of `C ∩ Σ_+` were a limit of points of `C \ Z`, then `C ∩ Σ_+` would be open and closed in `C`; so `z_+` exists, and so does `z_-`. On `C` the components outside `T` contribute 0 to `<y,x>`, so `q(z)` is a pair of `P_T`. Lemma 4 is applied to `U`, as it should be.

# Section 4

- `r >= k+l`, `r-l >= k >= 1`, `r-k >= l >= 1`, so all blocks of neighbours and extended sets are nonempty.
- **`R_i`.** The dichotomy `R_i ⊂ lin F` or `R_i ⊂ lin F^⋄` is right, and exactly one holds since `lin F ⊥ span F^⋄`.
- **Lemma 6.** For `x` in the relative interior and `0 < τ < 1` all nodes of `N^*` are strictly positive. `G` is an `N^{**}`-face with `N ⊂ N^{**} ⊂ N^*`. If `N^{**} = N`, the average of `x'` over `W_{S\N}` is `x`, which would lie in `G`. The general case follows by continuity. Several components may slide at once.
- **Lemma 7.** First slide: the lower entries arrive at time `(b-c)/l`, and `b_1 < a` iff `r(b-c) < l(a-c)`. Second slide: the upper entries arrive at time `(a-b)/k`, and `b_2 > c` iff `r(a-b) < k(a-c)`. The averages of `n` have the stated strict order. In the other components nothing changes. Type `D_n`: `0 < c̄ < a'` since `a' > |b'|` and `n-2 >= 3`. Checked for both signs of `b`.
- **Corollary.** `ω_k` satisfies the first condition (`0 < l(a-c)`), `ω_{m-l}` the second. Checked.

# Section 5

**`δ_j`, `c_i`.** With `p = min(j,m-j)`: `(p(m-p) - p²)/(p(m-p) + p²) = 1 - 2p/m = |1 - 2j/m|`. `D_n`: `(2/4)/((2n-2)/4) = 1/(n-1)`. `δ_j = 0` iff `σ(j) = j`.

**(R1).** Type `A`: `(m-2M)/M`, `M = max(k,l)`, equals `2c/(1-c)` for `c = 1-2M/m`. `D_n`: `2/(n-2)` on both sides.

**(R2).** `2x_0y_0 >= (1-x_0y_0)·2c/(1-c)` gives `x_0y_0 >= c`.

## Lemma 8

**Choice of `i_0`, (7), (7').** (7) is the contrapositive of Lemma 7 for both neighbours, (7') for the neighbour with `Y_{i_0}`: with `x_k = a-b`, `x_{m-l} = b-c` it reads `r x_a >= l(x_a+x_{a'})`. For `D_n`, `x_{n-1} = a-b`, `x_n = a+b`, so `b <= 0` is `x_a >= x_{a'}`.

**Normalisation: every hypothesis is preserved.**
- *Polarity:* by (3) all numbers `c_M` are the same for `P°`, so `c_N = 1`, the vanishing on extended sets and the number of neighbours with `c_M >= 1` stay. `I_x`, `I_y` are exchanged. `δ_j`, `c_i` do not change.
- *θ:* one replaces `N` by `σ(N)` and `F` by `θF`.
  - Blocks `(k,r,l)` become `(l,r,k)`. Extended sets go to extended sets (`{k,k+l,m-l}` to `{l,r,m-k}`, the node "r" of the new triple; and conversely).
  - `{r,r+k}` goes to `{l,k+l}`, which is the `Y` of `(l,r,k)`.
  - `θR_i` is the space `R_i` of `σ(N)`, and `lin θF = θ lin F`, so `i_0 in I_x` survives.
  - `δ_{σ(j)} = δ_j`, and `c_i` is symmetric in `k, l`. So (C1) and (C2) survive.

**The functions `φ`.** They are continuous, semialgebraic, `>= 0`, and vanish exactly where `x_ay_a = 0`. On `O`, (7) gives `m x_k >= (mk/r)(x_k+x_{m-l}) >= x_k+x_{m-l}`, and the same for `m-l`, so both minima are the sum. Equality of the `φ` gives `k y_k = l y_{m-l}`, i.e. (8). For `i_0`: `m x_a >= x_a+x_{a'}` (type `A`), `2x_a >= x_a+x_{a'}` (`D_n`), so `y_a(x_a+x_{a'}) = λx_{a'}y_{a'} <= λ(x_a+x_{a'})y_{a'}`, i.e. (8'). Both pass to the closure.

**(9).** `<ω_k,v>` is the sum of the first `k` entries, so `<y^i,x'^i> = μ(l·ka - k·lc) = μkl(a-c)`. By (7) the upper entries arrive first in the first slide, the lower ones first in the second. After the slide the last `k` entries are `c` and the first `l` are `a` in both cases, so the reversed vector gives `μ(-lkc + kla)`. The case `i in I_y(F)` follows because the reversal is a self-adjoint involution.

Numbers (all with (7) satisfied):

| blocks | `x'^i` | after the slide | `y^i/μ` | both sides of (9), divided by `μ` |
|---|---|---|---|---|
| (1,3,2) | (3/2, 1/2³, -3/2²) | (3/2³, -3/2³) | 2ω_1+ω_4 | 6 = 6 |
| (2,3,1) | (3/2², -1/2³, -3/2) | (3/2³, -3/2³) | ω_2+2ω_5 | 6 = 6 |
| (1,4,3) | (2, 1⁴, -2³) | (2⁴, -2⁴) | 3ω_1+ω_5 | 12 = 12 |
| (1,4,2) | (2, 1/2⁴, -2²) | (2³, -1², -2²) | 2ω_1+ω_5 | 8 = 8 |

`D_n`: the sign change of the first `n-1` (even number) coordinates is in `W_i` and negates the leading vector, whose last coordinate is 0.

**(10), every component.** From `<y^♯,-gx'^♯> <= <y^♯,x'^♯> = 1`:
- line `L`: `-y_0x'_0` on the left, `y_0x'_0` on the right;
- `i in T'`: equal by (9);
- `i_0`: not slid, difference `D(y^{i_0},x'^{i_0})`;
- `i` outside `T`: both vectors are multiples of the same `ω_j`, difference `-κ_jy_jx'_j`.

The sum is (10). `κ_j = |ω_j|²·2δ_j/(1+δ_j)` checked. The argument is symmetric in the two pairs, since (7), (8) hold at both.

**The two ends.** No `i in T'` is in a state, and `i_0` only in the state (S). Lemma 4 applies to the component of `O` that contains `S`. (S1), (S2) checked; all omitted terms are `>= 0`.

**Step 1.** `D(y_2,ω_a) = g(y_2)_{a'} - (|ω_a|² - <ω_a,ω_{σ(a)}>)(y_2)_a >= 0` by (8') and the choice of `λ`.

**Step 2.** `(1-c)/(1+c) = M/(m-M)`. I recomputed the difference:
- `k >= l`: `(1/m)[ζk² + χl(m-k) - ζk² - χk²l/(m-k)] = χl(m-2k)/(m-k)`.
- `k < l`: `(k/(m(m-l)))[ζm(k-l) + χm(m-2l)] = (k/(m-l))((m-2l)χ - (l-k)ζ)`.

The estimate by (7') is right and strict, because `m-2l = (r-l)+k`. Numbers, directly from (1):

| blocks | `c` | difference directly | formula |
|---|---|---|---|
| (1,3,2) | 1/3 | χ/2 - ζ/4 | (1/4)(2χ-ζ) |
| (2,3,1) | 1/3 | χ/2 | χ·1·2/4 |
| (1,4,3) | 1/4 | (2/5)(χ-ζ) | (1/5)(2χ-2ζ) |

(7') says `χ >= 2ζ`, `2χ >= ζ`, `χ >= 3ζ` respectively, so all are positive. `D_n`: `D(ω_n,x_2) = -β >= 0`. The list of cases is complete.

**Step 3, (C1).** Step 1 and (10) force a node `j` with `κ_j > 0`, `(y_2)_j, (x_1)_j > 0`; then `(y_1)_j = 0`, and in the other order the whole sum over `N'` vanishes. So `D(y_1,x_2) <= -2A < 0`, the exceptional case. `2A < (1+A)·2c/(1+c)` gives `A < c`; `A' <= 1`; so `AA' < c`, against (S1), which applies because `y_2^{i_0} = 0`. If no node has `δ_j != 0`, the contradiction comes already from the first inequality.

**Step 4, (C2).** `2A <= (1+A)·2t/(1+t)` gives `A <= t`. So `A' <= δ`, `A <= max(δ,c)`.
- Not in a state at the second pair: `AA' <= max(δ²,δc) < c`, against (S1).
- In a state at both: solving `A <= -Pc/(1-c) + (1+A-P)δ/(1+δ)` gives the factor `c(1+δ)/(1-c) + δ = (c+δ)/(1-c) = η`. `PP' = ss'` checked. `AA' <= (δ-ηq)²` uses that both factors are positive. The lower bound is `1-(1-c)-q²/(1-c)+q² = c(1-q²/(1-c))`; the interval for `s` is right, since `s' = q²/s <= 1-c`, and `s+q²/s` is convex.
- `f'' = -2c/(1-c) - 2η² < 0`, `f(0) = c-δ² > 0`, `f(δ/η) = c(1-δ²(1-c)/(c+δ)²) > 0`. So `f > 0` on the interval, a contradiction. Example `c = 1/3`, `δ = 1/2`: `η = 5/4`, `f(0) = 1/12`, `f(2/5) = 19/75` in both ways of computing. `δ = 0` is treated separately and correctly.

## Lemma 9

- (i): factors `k/j` and `(m-k)/(m-j)` checked. (ii): checked for `p < q` and `p > q`.
- (iii): components of `Z` are semialgebraic, hence path connected. Points without a state have `x_0 = ±t`. On the part between them one state holds throughout, and `x_0` takes all values in `(-t,t)`. The ends `±t` follow by continuity.
- End: the four intersections of intervals are as stated and contain at least two consecutive integers (`k+2l <= m`, `2k+l <= m`, `r >= k, l`). The two equations at `j, j+1` contradict each other. Both alternatives of (iii) are covered, one at `s`, the other at `-s`.

## Proposition

- `s(N) >= 2`: the three cases (extended set in `P_T`; no neighbour in `P_T`; some neighbour in `P_T`) are exhaustive, and Lemma 5(a), the Corollary for `P_T` and Lemma 5(b) apply.
- (i): the two neighbours are different, since `r >= 2k > k`. (ii): Lemma 9 and Lemma 5(b). (iii), (iv): these are (C1), (C2), and Lemma 8 is used only when `c_N = 1` and all extended sets of `N` have `c_M = 0`.

# Section 6

- Type `A`: `e = 2^m-1`, `h = 3^m-3·2^m+3`, `e+h/3 = 3^{m-1}`. Type `D_n`: `e = 3^n-n2^{n-1}`, `h/3 = n2^{n-1}`. `E_6`: indices 27, 27, 72, 216, 216, 720 from stabiliser orders 1920, 1920, 720, 240, 240, 72; sum with 1 is 1279.
- Classes: `r` is the unique largest number of a large triple, so the cross pairs are exactly a third, and the neighbours run through the rest once.
- (12): all three cases checked. An extended set determines `N` (the added node is always the middle one of three); factors `C(r,l)`, `C(r,k) >= r >= 2` and `n-1` checked. Different `(T,κ,N')` give different sets.
- The sum factorises to `3 Π(e_i+h_i/3) >= 3^d`, and with `s(N) >= 2` only, to `2·3^{d-1}`. This is (a).
- **(b).** Failure of (i) gives `m >= 6`; of (ii) a second component `A_n`, `n >= 3`, or `D_n`; of (iii) two more components without `-1`, outside `T`. These are four different components, as in the statement.
- **(c).** `k+l <= m/2 <= 3.5` and `k != l` force `{1,2}`, `m = 6, 7`, `c = 1/3, 3/7`. `A_2` cannot be in `T` (`2 <= 3/2` fails). `A_3` has `k = l = 1`, `c = 1/2`. `δ_j` is `0, 1/3, 1/2`, so `δ_j² <= 1/4 < 1/3`. This is (iv).
- The two closing consequences of the statement follow from (b).
- `d = 1` (no components) gives 3 faces and is consistent.

# Errors and unclear places

**Real errors:** none found.

**Wording only (each repaired above, none changes the proof):**
1. Lemma 8, "So we may assume that the neighbour with `Y_{i_0}` has `c_M = 0`": say that `N`, `F` are replaced by `σ(N)`, `θF`, and that `I_x`, the extended sets, `δ_j` and `c_i` are preserved.
2. Symbols with two meanings in Lemma 8: `P` (polytope and `<y_1,x_2>`; both occur in Step 3), `Π` (number and product), `c` (block value, `c_i`, `c_N`), `a` (node and block value), `S` (nodes, connected set, state (S)), `M` (neighbour and `max(k,l)`). `κ` is a number in (10) and a class in section 6.
3. If `r = k+l`, the nodes `k+l` and `r` coincide and there is one extended set in place of two. The sums run over sets, so nothing changes, but a word would help.
4. Step 3: if no node of `N'` has `δ_j != 0`, the contradiction is immediate; the text covers this only implicitly.
5. Lemma 9(iii): say that components of semialgebraic sets are path connected.
6. (9), "by polarity let `i in I_x(F)`": here only this component is meant, not a new normalisation; it works because `g_i` is an involution.

# What I did not check

- Standard facts that I accepted: Steinberg's theorem on stabilisers, positivity of the inner products of the `ω`'s of an irreducible component, the list of types containing `-1`, finiteness and path connectedness of components of semialgebraic sets, the degree argument for maps of balls.
- No computer check of any example or count: not run.
- Whether the result is new or agrees with the literature.
