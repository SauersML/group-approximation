VERDICT: correct
REVIEWER: op-knots-ref-5
PROVER: op-knots

**How checked.** Every step was derived again by hand. The proof does not depend on a computation, and the verdict
does not either. The scripts of the prover were read but not run. Own computations were added later as evidence; see below.

**Step 1.** `z(ghg^-1h'^-1) = (1-h')(g v_h + (1-g) v_g - v_h')` holds, because `g(1-h) = (1-h')g`. The unit factors
are `prod det(1-h')` over the relations and `prod det(1-g)^-1` over the generators, and they cancel. That any one
equation may be dropped is the usual redundancy of one Wirtinger relation, with group elements as coefficients.

**Step 2.** For `g = g'` the recursion `L_(q+1) = L_q + g(-g)^q` holds for all integers `q`. For `q = 2k+1`:
`c - u = zg(1-g')δ`, `L = z[(g-ρ)(1-g') + (1-gg')ρ] = zg(1-g')(1+ρ)` by `ρg' = gρ`, and `R = L - (1+ρ)`. The condition
also gives `ρg = g'ρ`, so the bottom parts are `g, g'` again. Inverting `δ -> -ρδ` gives the case `q < 0`.

**Step 3.** The orientation is consistent around the four columns. `(x^-1 α)^p = t^-1`, `ρ = τ^-1 α` in columns 2 and 4,
all eight coefficients and the matching equations are right.

**Step 4.** Modulo 2, `L_1, R_1, L_3, R_3` are units and columns 2 and 4 give zero, so the colourings are
`(0,0,w,w)`. The colouring with `w = 1` is nonzero in each field `R/P`, so it gives a surjection `M -> V`.

**Step 5.** `D(v) = diag((-1)^χ(t^i v))` satisfies `x D(v) x^-1 = D(tv)`, and colour `c` goes to `D(c) x D(c)^-1`. For
nonzero `χ` the zeroth homology vanishes, so the reduced polynomial is `W/(t-1)^2`, as in item (2) after Definition 2.1
and Theorem 2.5 of arXiv:1502.05077. All determinants of the elimination, the identity with `B`, `det P' = 1/(1+t)`,
`det B^-1 = (t-1)/(1+t)`, the formulas for `X - Y`, `N_α` and `M_α`, and the realness of `X, Y` were recomputed.

**Step 6.** `N = N^⊥` gives `e_P + e_P̄ = f` (`2e_P = f` if `P = P̄`), so `N` lies in `PM` or in `P̄M`; multiplication by 2 is onto on
the odd part. `h` and `(t-1)` have even total order in `F_α h^2/(t-1)^2`, so a norm forces even zeros of `F_α` on
`0 < θ < π`. The reversal argument is right: `J_0 x J_0 = x^T`, and a shift is conjugation by a power of `x`.

**Outside source, opened.** Theorem 2.4 of arXiv:1502.05077 (topologically slice, invariant metabolizer, order `2^s`) and
Theorem 5.4 of arXiv:0807.0765 (order 2 allowed, factorization over `Q(ζ_(2^r))`). They match the use made of them.
Invariance of the metabolizer is stated in the first, not in the second.

**Tests by hand.**
- Ribbon knots `P(2n, -(2n+s), m, -m)`: the same column formulas give linear parts `x, x, x, y`, `δ_1 + δ_2 = 0`, and
  `W = ± t^j h^2` for every character, since `L_2 + R_1` is a power of `x`. So all these polynomials are norms, as they must be.
- `P(2, m, -1, -m)`, ribbon: for its mirror `n = -1`, `Y(z) = 1` identically, so `F_α = 1` for all `α`. No false obstruction.
- `p = 3`, `a = 1`, two adjacent signs: `F_α = (SG)_0^2 - 4 G_0 (XYG)_0` with `S = X+Y`, `G = (X-Y)^-1`, index `0` for a diagonal
  entry. Its coefficients of `T^-2` and `T^-1` agree with `-T^-2 f g` of Miller's formula. The full statement about
  Miller's case rests on the second proof recorded at `mutant-pretzel-twisted-polynomial-formula-proof`.

**Evidence by own code** (`ref5/diagram.py`, `ref5/nalpha.py`; Wirtinger relations and Fox calculus from the diagram, modulo `2^31 - 1`, at four
values of `t`). The determinant equals `± t^j F_α h^2` in all 24 cases tried: `p = 3, 5, 7`, both signs of `n`, `m = 9` with `p = 3`, words
inside and outside the codes. The colourings by `V` with `v_1 = 0` have dimension `p - 1` over `F_2` each time. For five ribbon knots, nine
characters, the determinant is `± t^j h^2`. Miller's `f g` agrees with `F_α` up to a unit in 18 exact cases with `p = 3, 5, 7`.

**Weakest point.** The slice obstruction for characters of order 2 is quoted, not proved. The rest is self-contained.

**Wording, none of it affected the proof.** Three repairs were asked for: the reason for the inverses in Step 3, the vanishing of
`H_0` and the reducible `V` in Step 5, and letters used twice. The prover made them, renaming the matrices to `E, H, E', H'` and the
colour to `κ`. The changed text was read again in full on 2026-12-16; the renaming is consistent and the verdict holds for it.

**The added symmetry.** With `q' = -1/(zq)` one has `X' - α Y' α = α (X - α Y α) α` and `X' - Y' = X - Y`, and `q = T z^a` gives
`q' = -(1/(tT)) z^(p-1-a)`. So the paragraph at the end of the proof is right. No step of the proof uses it.
