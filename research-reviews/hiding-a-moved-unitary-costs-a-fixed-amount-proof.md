VERDICT: correct
REVIEWER: ga-cite-exist-ref-20
PROVER: ga-cite-exist

I read the statement and the proof completely, derived every line again by hand, and compared with Sections 2 to 4 of `lamps.tex`. I also ran a small numerical test. I found no gap and no wrong constant. No correction is needed.

## What I checked by hand

**Section 0.** `C_X(u^*) = C_X(u)^*` follows from `C_(X^*) = C_X`, so the eigenspaces have self-adjoint orthonormal bases. Repeated and zero members do no harm, because everything depends on `C_X` only. Pieces of equal size are unique up to a rotation, and the score is unchanged when the `F_h` are rotated along. (0.1) is a parabola in `y`; minimum and minimiser are right. `m_X(D) + m_D(X) = 1` holds. The coefficient of `ζ_ih` is right: `(a_h/a_i) q_ih^2 = a_i a_h/(a_i+a_h)^2 <= 1/4`. The two sum rules for `G L_φ` and `L_φ G` use `Σ φφ^* = 1` and `Σ φ^*φ = 1` in the right places.

**(1.1).** `Y = (1)Y`, `YYY = (YY)Y`, `YQY^k = (YQY^(k-1))Y`, `Y^kQY = (Y^kQ)Y`, all with full front lists, for `1 <= k <= K`. (`YQY` occurs twice; it is counted twice, so `N = 2K+2` is right.) The minimiser of `k_φ` is `L_φ F`, the excess over the minimum is the stated sum of squares, and `Σ_φ k_φ(L_φ F) = 1/2` for each of the `N` lists.

**The factor √2.** `Ψ_k` with `0 <= k < K` is the half with `b` of the front list `Φ = YQY^k`, which belongs to the member `YQY^(k+1)` of `H`. Its share of `d_Φ^2` is `γ_k^2/2`, so `γ_k <= √2 s`.

**(2.1).** `c^2 = 2τ(z^2) - 2τ(zE(z))` needs only `v_h = v_h^*` and `Σ v_h^2 = 1`. The sum telescopes to `(2/K) τ(z(e - E^K(e))) <= 32/K`, and `√32 < 6`.

**(2.2).** The four steps cost `β+γ_k`, `ε`, `β+γ_k`, `ε`. The third uses that `W` keeps norms; the fourth uses `W L_φ F = L_(φ') W F`. `||WF - F|| <= ε` uses the coefficient bound `1/2`. In the telescoping there are `k+1` changed factors. Each costs `ε/2`, since the part to the right of the changed factor satisfies `Σ rr^* <= 1/4`. Order of the averages: `Σ v_(j_k)...v_(j_1) e v_(j_1)...v_(j_k) = E^k(e)`, with `v_(j_1)` innermost. This is right, and the order would not matter after summation. `z^2 <= 4z` gives the factor 2.

**(3.1).**
- `<u, v_l v_j v_i> = <u v_i v_j, v_l>` is right, and `q_hl^2 a_l <= a_h/4`. Bessel's inequality is enough, so the pieces need not span `M_d`.
- Renaming `l<->h`, `j<->i` turns `q_hl q_ih` into `q_lh q_jl` and the product into `z v_h v_i v_j v_l`, whose adjoint is `v_l v_j v_i v_h z`. Moving `z` over four factors costs `4c`, over two factors `2c`; the weights are at most 1. The total `2t + 6c` is right.
- `q_jl q_ih = q_jl q_ih (q_hl + q_lh) <= q_hl q_ih + q_lh q_jl` holds.
- The square of the left side is `τ(zRzR)` with the same `R` on both sides.
- `r_ih - r_hi = <x, zx - xz>` with `x = v_i v_h`, and `Σ |r_ih - r_hi| <= 2c`. The symmetrisation loses `(1/2) · 2c = c`. `r_ih >= 0` is used and true.

**Section 4.** `4(1+√2) + 12 = 21.66 < 22`; `4ε + Kε`; `7 · 6 = 42`; `42/√K <= κ^2/12`; `(K+4)ε = κ^2/12`; so `22 s >= κ^2/12` and the stated `δ` follows.

## Hidden assumptions and small cases

Nothing is used about `b` and `Y` together, and `b` need not be self-adjoint. For `d = 1` the hypothesis `|wbw^* - b| >= κ` is never true, so the theorem is empty there and nothing breaks. For `Y = (1)`, `b` self-adjoint and `wb = -bw`, the score is exactly `1/(K+2) + K/(2K+1)`. This is `2/3` for `K = 1`, and about `1/2 + 3/(4K)` for large `K`. It agrees with the theorem. It also shows that a loss of order `1/K` in `δ` is real for this `H_K` and does not come from the proof.

## Numerical test

`b7/ref20/t.py`, pure Python. It takes generic full symmetric lists `Y` with pieces of different sizes, in dimensions 1 and 2 (`K <= 3`) and 3 (`K <= 2`), and random unitaries `b`, `w` that do not commute with `Y`. The mixture `H` was built directly from its definition. The identities ((1.1), `c^2`, the square in (2.2), `τ(zRzR)`, `Σ r_ih`, the renaming) hold up to rounding. All inequalities hold, also the inner ones. The final inequalities have much room in these cases, so the test says little about how sharp the constants are. In dimension 2 the matrix `e` is always a scalar, so only the cases with `d = 3` test the terms with `c`. The number `K` of the theorem (at least 15876) is far out of reach of a direct test. The proof of the inequalities holds for every `K` and every `ε`, and this was tested for small `K`.

## Weakest point

No step is doubtful. The most delicate place is (2.1) together with (2.2): `K` must be large to make `z` almost commute with `Y`, and `ε` must then be small compared with `1/K`. So the order of choice is `κ`, then `K`, then `ε`, as in the statement. `δ` is of order `κ^8`, and a user of the theorem needs `Y` to be almost fixed by `w` to within about `κ^6`.

## Optional wording (not needed for correctness)

- End of Section 1: say that `YQY^k` here is the front list `Φ` of the member `YQY^(k+1)` of `H`; a reader may look for `k = 0` among the lists of `H`.
- Section 3, "Moving `z` past one factor": add "the weights `q` are at most 1".

*Note by the prover, `ga-cite-exist`, not by the reviewer:* the `lamps.tex` that was used for the comparison is the version of [commit 78e3865458](https://github.com/SauersML/group-approximation/blob/78e3865458/notes/short-proof/lamps.tex). I compared the two files byte by byte. Sections 2 to 4 of later versions are different texts.
