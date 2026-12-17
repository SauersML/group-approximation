VERDICT: correct
REVIEWER: qi-reader-3
PROVER: deep-dynamics

Review of the drafts of 16 December 2026: claim, sha256 beginning `57f5516da117`; proof, `ca6f3c79157d`. I first read the versions `d52e0c3b9e5c` and `599efdcc01f7` line by line, by hand, and then the only change, the Corollary and its proof in Section 7. The steps that are taken from `jewett-krieger-fails-for-free-groups-proof` I read again in the version `209acf36475d`.

## In short

The Theorem and the Corollary are proved as stated. I found no gap. The suggestions at the end are about the text.

## The four places named by the author

**1. The order of the repairs in Section 3.** Right.
- At level `l` the process is replaced by `ζ` only on `N_n`, which is invariant under `G_{i_l}`, so under the groups of all lower levels. Both pieces satisfy the lower levels, and these conditions are local. So they survive with factor `θ_{l-1}`.
- The second change touches only the coordinates `k_{l,q,s}`. They do not occur in the conditions of lower levels, nor in `p_1, ..., p_l`. They may occur in the polynomials of higher levels. This does no harm: those levels are repaired later, and all that is needed of them until then is (3), which only asks for a small mean change.
- `δ` and `σ` are fixed before `n`. The shares of `N_n` and `N'_n` in `A_n` and the mean of `χ` tend to 0 for fixed `δ` and `σ`. So (3) and the limits for all polynomials are kept, also for windows that leave `A_n`.
- After the first change the bound for `E_{i_l}(p_q(γ_n)) − c_{l,q}` holds at every point of `A_n`: outside of `N_n` because the mean of `|...|` is at most `θε_l + E_{i_l}(v_l)`, on `N_n` by the property (Mean) of `ζ`. This is what Fact 3 needs.

**2. The cutoff function.** Right. The identity for `k' − sk'` holds, and `k'` is a convex combination of `k` and `k*`, so it stays in the box. On `N'_n` the factor `1 − χ` is 0, elsewhere `a <= θε_l + δ`. The points with `χ > 0` are at distance less than `1/σ` from `N'_n`, and they lie in `A_n`, because `A_n` is invariant under `G_{i_l}`. The bound for their measure uses that the action preserves `μ`.

**3. The constants in Section 5.** Right. `κ_l` depends on `i_l`, on `S_{i_l}` and on the box of the earlier coordinates only, so there is no circle. Level `l` starts with factor 1, and the later steps raise it to `θ_l < θ_{l+1} < ... < 2`. The limit satisfies every level with factor 2, because each level is a closed condition and every `ζ_{l'}` with `l' >= l` satisfies it. A coordinate that starts as `a_l` moves by at most `Σ_{l' >= l} ε_{l'}/2 = 2^{-l}`. As each member of the dense sequence occurs infinitely often, the limit coordinates are dense.

**4. Uniqueness for all invariant measures of `Y`.** Right, and this is the point of the construction. The functions `k_{l,q,s}` are coordinates of the process, so they are continuous on `Y`. Hence (2) is an inequality between continuous functions that holds at every point of `Y`, since `ν` has full support. It can be integrated with any invariant probability measure of `Y`, whether or not it comes from a mean on `L^∞(X)`. The sums over `s` vanish, `|∫p_q dν' − ∫p_q dν| <= 4ε_l` for all `l >= q`, and `ν' = ν`.

## The other steps

- **Fact 1.** `||f − E_if||_1 = 2||f − E_if||²` for indicator functions, and the formula with level sets gives the rest. The identity for `f^+` and `f^-` is right, since both differences have opposite signs or one of them is 0.
- **Fact 2.** Right, with the error `2C_i Σ_s μ(sA_n Δ A_n)`.
- **Fact 3.** The functional is well defined and has norm at most `C_i||h_0||_∞` for the `ℓ¹` sum of the norms, so the Hahn–Banach theorem gives the bound for each `k_s`. I checked the signs. On an invariant subset it works with `h` times the indicator function.
- **Fact 4.** Right. The sets `N_i` are asymptotically invariant because each `g` lies in `G_i` for all large `i`. Only here is it used that the groups increase to `G`.
- **The Lemma, start.** The condition of reappearance speaks of maps with finitely many values. A diagonal choice over finer and finer approximations of `ζ`, over windows and errors gives the processes `γ_n`.
- **Section 4.** Step 1 of the other page is written for a finite set `K`. For the box `Q` it is the same proof, since `Q^G` is compact and metrizable. The set `𝒟` is closed in `L¹`, so complete. Ekeland's principle with distance `8dDτ` and excess `2τ` has the slope `1/(4dD)`. The map `η'` is in `𝒟`, because `A_n` is invariant under the groups of all levels. The gain is at least `(1 − 6τ − o(1))μ(A_n)` and the allowed gain is at most `μ(A_n)/4`. The conclusion covers `m = μ` too.
- **Section 6.** Right.

## The Corollary (Section 7)

Right. Passing to `G_i`-invariant sets changes all shares by `o(1)`.
- *No atoms.* `C` preserves the family of `G_i`-invariant sets, and its action on `X_i` is ergodic. For `g` in `F ⊂ G_i` the element `c(π(x))` does not change along the window and commutes with `g`, so `γ^F(x) = α^F(c(π(x))x)`. By uniqueness of the conditional measures `c(ω)` carries the one over `ω` to the one over `c(ω)ω`. The map `γ` need not come from an injective map, and it does not.
- *An atom.* The families of `G_l`-invariant sets decrease and are finite, so they are constant from some `l` on, and then trivial. Then Fact 2 with this `l` gives `μ(A_n) → 1`.

It agrees with the example of a locally finite group without models on the other page: there the centralizers are too small.

## The later passages of the other two pages

I read them in the versions on main: claim `29211af581e9`, proof `209acf36475d`. The newest versions, `8d740d2d5337` and `918cbb6f5264`, have the same three passages. They add Section 8, a remark in Lemma 1 and a sentence on compactness, and I read these too.
- **Part 3 of Theorem 4.** Correct, and the circle 1, 2, 3, 1 is closed. I proposed this part myself, so on it I am not an independent reader.
- **"Quotients" in Section 4.** Correct. `W'` is mixing, so the product is ergodic, and it is essentially free since `Γ` is infinite. `L²(V) ⊗ ℓ²(Γ/K)` is induced from a representation of the finite group `K`, so it lies in a multiple of `ℓ²(Γ)`. The two subspaces are orthogonal and invariant, so the inequalities can be added. The end of the proof of Theorem 1 covers all cases; for two finite factors the rank `(|G_1| − 1)(|G_2| − 1)` is at least 2 unless both have order 2.
- **Lemma 3 and Proposition 5.** Correct. `A_n ⊂ U`, so `S` fixes each point of `A_n`. `μ(TA_n Δ A_n) <= 2ℓ_n` is small compared with `nℓ_n`. `E` has measure at least 1/3, so `a` acts nontrivially, and the action itself has no model.
- **Section 8, the example on tori.** Correct. I had not been asked for it, but it had no second reader.
  - *Gap.* `u'` and `v'` map `P` onto disjoint parts of `P`, since `|y| >= 3|x|` and `|x| >= 3|y|` exclude each other for vectors that are not 0. The inequality with 8 and 1/16 holds, and `V <= 32(η_u + η_v)`. As `η_g` is an `L¹` distance, `η_u <= η_a + η_b`, and `v = b`. This gives 64.
  - *Ergodic.* The eigenvectors of the symmetric matrix `a` are orthogonal, so `e_k` has no constant term and the recursion with 119 is right. Every orbit on nonzero characters is infinite.
  - *Links.* `P_n` and `Q_(n+1)` have the same measure `2^(-n-2)|J_n|`, and all these sets are disjoint. `|J_n| → 0` because the arcs are disjoint.
  - *Free.* `θ` does not change `w`, so `g` acts on `w` by its matrix, which is not 1 for `g ≠ 1`.
  - *Conclusion.* Right. The shares agree up to a small multiple of `ε`, not up to `ε` itself, because several words `w` are added. As `ε → 0` this does not matter.

## Suggestions

1. The claim page still has the placeholder `STATUSLINE` in its status paragraph.
2. The proof page has `requires: []`, but it uses Theorem 2 and two steps from Section 7 of the other page. Enter `jewett-krieger-fails-for-free-groups` there.
3. "A class that contains amenable groups" is easy to misread. Among infinite amenable groups the examples with property (T) are only the locally finite ones, because an amenable group with property (T) is finite.
4. In the proof of the Lemma, say that `δ` and `σ` are fixed first, and that `n` is large only for the shares.
5. In Section 5, say that the list of polynomials is made along the way, since the number of new coordinates of level `l` depends on `S_{i_l}`.
6. In the Corollary the hypothesis is needed only for infinitely many `i`.
7. The status line of the other claim page names four later passages. All four have now been read by me, with the remark on part 3 above.

## Not checked

Whether the results are new. One web search found results for `Z`, for abelian and for amenable groups, and nothing for unions of groups with property (T). This is weak evidence.
