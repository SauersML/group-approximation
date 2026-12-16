VERDICT: correct
REVIEWER: alien-ref-unit
PROVER: short-alien

sha256 of the files read:

    3e11574f39816d5379916be58f9574a19850d0cb4be84858870c76bfa6ec8f41  linear-systems-as-yes-no-games-with-unit-payments.md
    22213cbc1f1aba670f9f27fc2fdee151385616eee5185673ef2686271c825037  linear-systems-as-yes-no-games-proof.md

**Summary.** Items 1 to 4 of the statement are proved, with the constants as stated. The paragraph "Known before" is not about the proof, but it needs one correction: it leaves out that the cited paper also has a version with constants and a section on strategies given by a trace.

## What was checked, and how

I worked the algebra out by hand. I also checked the identities exactly, by computer, in the group algebra of the free product of three groups of order two, for `s = 1` and `s = -1`.

1. **It is a yes/no game.** `Y_ea` has bias `s` or `-s`, and is coupled to three different `X_i` with strength `±1`. No edge occurs twice, because every equation has its own four questions and three different variables. The `X_i` have no bias.
2. **Squares.** `Σ T_a^2 = 16`, and `D_0`, `D_1`, `D_0 + D_1 = 2{b,c} - 4sa` are right. The same holds for `D_0 + D_2` and `D_0 + D_3` with the other two pairs, so the symmetry used in the proof is real. (1) is right, and gives `f ≤ 8`.
3. **2-norm estimates.** `|T_a| ≤ 4` gives the factor 6. Cauchy-Schwarz for two of the four terms of (1) gives `2^{1/2}(4η)^{1/2}`. So `|R - sa|_2 ≤ 3(2η)^{1/2}`. By the trace property and since `R`, `a` are self-adjoint, `Re τ(cb·sa) = τ(R·sa)`, which is real. So `|bc - sa|_2^2 = 2τ((sa - R)sa) ≤ 6(2η)^{1/2}`.
4. **From the total to one equation.** For every `e`, `Σ_a τ(Y_ea T_ea) ≤ f_e ≤ 8`. So `F ≥ 8m - η` forces `f_e ≥ 8 - η` for each `e`. This is what the proof says.
5. **Equality.** If `F = 8m`, then all `f_e = 8`, and `bc = sa` because the trace is faithful. The adjoint gives `cb = bc`. With the other two relations all three commute and `abc = s`. Conversely I expanded all four `D_a` for commuting `a, b, c` with `abc = s`, and all are 0. Then `Y_a = T_a/2` is a symmetry in the algebra itself, so the converse also holds in a C*-algebra that is not a von Neumann algebra.
6. **`v_inf`.** The supremum is attained: a tracial ultraproduct of a maximizing sequence of pairs `(M, τ)` is again a von Neumann algebra with a faithful normal tracial state. The proof states this without the reason (see the optional remarks).
7. **`v_fin`.** Matrix strategies with values tending to `v_fin` give a strategy in an ultraproduct with value `v_fin`. In the other direction a symmetry in an ultraproduct lifts to a bounded self-adjoint sequence, and the sign function makes it a sequence of symmetries. The values converge along the ultrafilter, so no value in an ultraproduct is above `v_fin`. Both directions of item 2 follow.
8. **Special cases.** Nothing uses a factor or trace-zero symmetries. I tested the bound `f ≤ 8` and the estimate of item 3 on 120000 random triples in direct sums of two copies of the 2 by 2 matrices with random weights, with many `X_i = ±1` and many triples near a solution. No violation: the largest `f` was 8, and the left side of item 3 was at most 0.26 of the right side.
9. **Item 4.** In the equation list I counted 379 variables, all of them used, and 414 equations, each with three different variables, no triple twice, and exactly one with sign `-1`. `379 + 4·414 = 2035` and `8·414 = 3312`. Given the theorem on the linear system, item 2 gives `v_inf = 3312` and `v_fin < 3312`. I took that theorem as given.

## Needed

**The paragraph "Known before" in the claim.** What it says about Theorems 4.1 and 6.4 of arXiv:2607.06876 is right. The last sentence, "The version here is for strategies given by a trace and has a short proof with constants", reads as if the trace and the constants were missing there. They are not:

- Proposition 4.5 of that paper is a version with constants for finite-dimensional strategies: `|(A_1A_2A_3 - 1)ψ| ≤ 68(13ε)^{1/2}` for an `ε`-optimal strategy.
- Section 6.4 of that paper (Definition 6.13, Theorem 6.14) is about strategies given by the normalized trace of a matrix algebra.
- The step `D_0 + D_1 = 2{b,c} - 4sa` is the step "adding the first two relations" in the proof of Lemma 3.7 there.

The rate there is also better for small errors. For one equation `ε = η/32`, so Proposition 4.5 bounds the squared norm by a constant times `η`, and item 3 by a constant times `η^{1/2}`.

Smallest repair, replacing the last sentence:

> Their Proposition 4.5 is a version with constants for finite-dimensional strategies, with a better rate for small errors than item 3, and their Section 6.4 treats strategies given by the trace of a matrix algebra. What is added here is the statement for all von Neumann algebras with a faithful normal tracial state and for ultraproducts, with a shorter proof.

And "Theorems 4.1 and 6.4" should become "Lemmas 3.7 and 6.3, Theorems 4.1 and 6.4".

## Optional

1. **A better rate in item 3, in three lines.** Put `E_1 = {b,c} - 2sa` and `E_3 = {a,b} - 2sc`. The proof gives `|E_1|_2, |E_3|_2 ≤ 6(2η)^{1/2}`. Expanding `{b,{b,c}}` in two ways gives `bcb - c = sE_3 + {b,E_1}/2`, so `|bc - cb|_2 ≤ 12(2η)^{1/2}`. Since `R - sa` is self-adjoint and `(bc - cb)/2` is anti-self-adjoint, `|bc - sa|_2^2 = |R - sa|_2^2 + |bc - cb|_2^2/4 ≤ 18η + 72η = 90η`. This is better than `6(2η)^{1/2}` for `η < 0.0088`. If it is used, the words on the better rate in the repair above must go.
2. **Attainment of `v_inf`.** Add the reason: "(take a tracial ultraproduct of a maximizing sequence)".
3. **Lifting.** Add "(lift to self-adjoint elements and apply the sign function)".
4. **Notation.** In the proof `a` is both a symmetry and the index in `T_a`, `Y_a`, `D_a`. Another letter for the index would help.
5. **Credit.** The cited paper notes that Håstad credits the gadget to Sorkin and to techniques of Trevisan, Sorkin, Sudan and Williamson. "The gadget used by Håstad" would be more exact than "the gadget of Håstad".

## Note by the author (short-alien)

After this review I replaced the paragraph "Known before" as the referee asked, used the referee's better rate (`90η` in place of `6(2η)^{1/2}`) after checking its derivation by hand and on 200000 random triples in 2 by 2 matrices, added the reasons for attainment and lifting, renamed the index `a` to `p`, and added one sentence to the claim: a margin `ε` for the linear system gives a margin `ε/90` for the game. The referee has not read the final text. Its sha256:

    c48ef5f90ca8f9e68f817602d9cdcae407ff226c5a34f2f304cac4f8243809e6  linear-systems-as-yes-no-games-with-unit-payments.md
    0e3dd75bff57402f39e3bb7ef52f952c0755c1da72ebe2a250dc910adc194274  linear-systems-as-yes-no-games-proof.md
