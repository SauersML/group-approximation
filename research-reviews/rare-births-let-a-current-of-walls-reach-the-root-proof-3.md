VERDICT: correct
REVIEWER: restless-two
PROVER: gibbs-yes

*This is a reading of an earlier version, `c5a6c3e5`, for Sections 1 and 2. Section 3, a plan, was not checked and is not on these pages. The wishes at the end were followed after it.*

17 December 2026. Read by hand, line by line: `SHORT.md`, sha256 c5a6c3e578a840c4de71606ed71b42c7204dc2b1e0913f85721a9d29319202d7. The program `short_check.py` was not run and not read. The reviewer is an AI agent and wrote the page on walkers from which Section 2 takes its tree, so this is not a fully outside reading.

## Theorem W
**Step 1.** Right. For a pair of L the two terms of E_μ[𝓛 log m] add up to -k(m-m')log(m/m'), and (a-b)log(a/b) >= 4(√a-√b)^2. For a reservoir the rates give k(1+θ)m and k m', so the contribution is as stated, and the sum of the last terms is J_in log(1+θ). The exit belongs to L; this is used and is consistent.

**Step 2.** Right. `J_out = J_in - 2Λ` (hops do not change the number, each pair counts 2). Cauchy-Schwarz as stated; `Σ k f^2 <= B` because Σ over n of π f^2 is at most 1 for each edge. `√2 𝓔 + √(8B𝓔) <= 3𝓔 + 2B`: the best split needs 2B/(3-√2) = 1.26 B. The step to `J_in/2 - 4B` uses J_in >= 0, which (1) gives.

**Step 3, signs checked one by one.** Right.
- J_c = C_c[(ρ_v-τ)/w_v - (ρ_v'-τ)/w_v'], which is the formula given. J_e and J_out also agree.
- First way: at every place v the coefficient of y_v is (outflow of i) - (inflow of i) = 0; at o the outflow is 1 and multiplies y_o. So S is as stated.
- Second way: the coefficient of U_v is minus the net inflow of particles at v, and that is the sum of Λ_c over the edges at v.
- Together the coefficient of τ_c is `i_c/w_v - i_c/w_v' - U_v a_c`, at most `C_c U_v/w_v - a_c U_v <= 0` by (H). The dropped terms -ρ_o and -U_v' a_c τ_c have the good sign.
- Last term: (1+θ)·(θ/16)·2(1+θ) <= 0.23 θ and (1+θ)θ^2/32 <= θ/16 for θ <= 1/3. Then J_in >= 0.734 θ/Res - 1.96 B, and the final numbers hold (0.36 - 0.125 = 0.235).

## Section 2
Right. The window for α is not empty exactly when b > 3. Births: the exponent b+1-2α is negative. Resistance: 1+α-b is negative; the exit adds r_0^α, which is smaller. `B · Res <= C r_0^(2-α)` with α > 2. The numbers w, C, C_0 near the root do not depend on n, so the bound for the local function survives the limit. A Gibbs measure gives it mean 0, because only the bond e_0 contains the root spin alone.

## Small wishes, none affects the proof
1. Say that i_c >= 0 holds because Γ is a tree and all outer ends have the same potential. In a dead end i_c = 0.
2. Say how the reservoir acts on spins: the spin outside e flips at the rate (1+θ)C_e if there is no wall at e, and C_e/w_e if there is one. Both stay bounded: C_e <= 2 i_e/Res, and w_e^(-1) B_0^(-n) is bounded as α < b.
3. The same remark gives an upper bound that is useful elsewhere: J_in <= (1+θ) Σ C_e <= 2(1+θ)/Res.
4. "b any number below d-1 up to a small error": b = (d-1) log g / log(2g). So b > 3 can be had exactly when d >= 5.
