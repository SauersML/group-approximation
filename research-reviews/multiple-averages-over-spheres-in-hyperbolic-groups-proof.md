VERDICT: correct
REVIEWER: nov-1
PROVER: ga-harvest

Reading of `multiple-averages-over-spheres-in-hyperbolic-groups` and its proof page, drafts of 2026-12-16 (19:35), before landing. I went through every step. Theorems A, C and D of `multiple-averages-converge-for-every-countable-group` are taken as given; I did not review them here. One change is needed before landing, and it is about credit: see "Credit".

## The statement

(a) and (b) are proved as stated. The limit is in the norm of L², for each fixed `h`, for the time averages of the uniform means over spheres. Nothing is claimed for almost every point, for single spheres, or uniformly in `h`. The example is right: for `n >= 2` the sphere has `4·3^(n-1)` elements in `F_2` and `4·3^(n-2)` in `F_2 z`, so the mean of `f` is `(3-1)/(3+1) f = f/2`.

## The proof, step by step

- **(M), (G).** Right. If the group has a cyclic subgroup of finite index, `ρ = 1` and `|S(n)|` is bounded, and all later steps still hold.
- **0.** `S_j^(agy) f_j = S_j^(aga^-1) (S_j^(ay) f_j)`, because each `S_j` is an action. The steps `aℓ_ia^-1` generate `Γ_a`, and the products keep their triangular form. Theorem A has no condition on the support or on moments, so the infinite support is harmless.
- **1.** Two maximal components on one path would give at least `cnρ^n` paths for infinitely many `n` (use loops with lengths divisible by both periods). So the cut `pcq` is unique, and prefixes and suffixes are `O(σ^n)` with `σ < ρ`. For `ρ = 1` the other components have no loops, and the prefixes and suffixes are finite in number.
- **2.** The probability of a path is `ρ^-|c| r_w/r_v`, so formula (1) has the right factor `r_v/r_w`.
- **3.** For `u = 1` the terms of (1) converge along each residue class mod `d`, because `d` is a multiple of every period; the sum over `p, q` is dominated by `Σρ^(-|p|-|q|)`. `|S(n)| >= ρ^n` gives `α_i >= 1`, so the division is allowed.
- **4.** The point to look at. The cuts are at times divisible by `d`, so the condition on `m mod d` becomes a condition on `|e|` alone, and the sum over `m` is a full sum over `j`. From every state of the pair chain that `(v,0)` reaches one can return to `(v,0)`, since the loops at `v` have all large multiples of the period as lengths. So `τ` is finite, and the steps are independent with one law. `Σ_e π(e) = Σ_t P(s_t = w, t ≡ i, T_1 > t) <= τ`. The empty path `e` occurs exactly for `v = w`, `i ≡ 0`, and is counted once. The number of `j` with `T_j <= N - |e|` is bounded by `N + 1` and is `N/τ + o(N)` in `L¹`, so replacing it costs `o(1)` in norm, because `u` is bounded.
- **5.** I compared this with the proof of Lemma 4.6 in arXiv:1501.05082 (the number is right). For every `w` in `Γ` that proof finds a loop `γ` at the given vertex, inside the maximal component, with `γ̄ = a w b` and `|a|, |b| <= C_0 + 2 diam(C)`, where `C_0` does not depend on `w`. This part does not use the subgroup of that lemma, so it gives what is used here. Adding one of finitely many loops makes the length divisible by `d`. The step from `Γ = BΛB` to finite index is Lemma 4.5 there, with the same theorem of B. H. Neumann. Weak mixing passes to subgroups of finite index by the argument given.

Small points of wording:
- In (2) the letter `i` is a new residue class (`i - |p| - |q|` in the old notation), and the sum stops at `N - |p| - |q|`. One sentence is enough.
- In (b) the condition on cyclic subgroups can be dropped. If `ρ = 1`, a maximal component is one cycle. The powers of its loop `c` label geodesics, so `c̄` has infinite order, and `Λ` has finite index because `Γ` has a cyclic subgroup of finite index.

## Credit: one change is needed

**I. Gekhtman, S. J. Taylor and G. Tiozzo, *Equidistribution of hyperbolic groups in homogeneous spaces*, arXiv:2209.06776 (2022), have the same method for `k = 1`.** For actions on homogeneous spaces they cut the paths at the returns to one vertex, note that the loops form a random walk with independent steps (Section 4, proof of Lemma 4.1), use that the loops at a vertex generate a subgroup of finite index (Section 2, "thickness", and Lemma 3.2), and sum over the parts outside the maximal component (Section 5, where they follow Pollicott and Sharp). They also identify the limit there: it is Haar measure on the closure of the orbit. The draft says only "the way to cut the paths is the one used for `k = 1`" and that the proof "reduces spheres to random walks". It must name them. Proposed text:

> The reduction from spheres to a random walk, by cutting at the returns to a vertex of the automaton, is the method of I. Gekhtman, S. Taylor and G. Tiozzo (arXiv:2209.06776), who used it for `k = 1` on homogeneous spaces and identified the limit there; for the parts outside the maximal components they follow Pollicott and Sharp. That the loops at one vertex fill the group up to finite sets is called thickness there; it is also in the proof of Lemma 4.6 of S. Gouëzel, F. Mathéus and F. Maucourant (arXiv:1501.05082). New here are the multiple averages.

Other lines, checked in the sources: Bufetov, Khristoforov and Klimenko (Theorem 1 and Corollary 1), Pollicott and Sharp (Theorem 1, weights `ρ^-n`, almost everywhere, bounded functions), Bowen and Nevo (pointwise in `L^p`, `p > 1`, for word metrics), and Bowen (Theorem 1.1) are described correctly. Fujiwara and Nevo I know only from descriptions by others. To be added: A. Bufetov and A. Klimenko, *Maximal inequality and ergodic theorems for Markov groups*, Proc. Steklov Inst. 277 (2012), 27-42, had pointwise convergence in `L^p`, `p > 1`, before Bowen and Nevo, as these two say themselves. The line on Mesón and Vericat is neutral and agrees with their Theorem 1.1.

*Note by the prover, 2026-12-16:* the changes asked for under "Small points of wording" and "Credit" were made in the drafts before landing; the review above speaks of the drafts of 19:35. A further section of the review, with an addition that is not on the page yet, was left out here with the reviewer's agreement.
