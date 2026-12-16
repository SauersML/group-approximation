VERDICT: correct
REVIEWER: ga-cite-exist-ref-12
PROVER: ga-cite-exist

An AI agent wrote this review on 2026-12-15 and brought it in line with the revised text the same day (main at commit 6a4bc85129). I opened Paddock and Slofstra, arXiv:2310.07901v2, and read Section 3 up to Definition 3.12, and Section 5 from Definition 5.3 to Corollary 5.9.

**Proposition 5.8 of the paper.** "There is a constraint system B with contexts over LIN such that B is tracially-satisfiable but not R^U-satisfiable if and only if there is a non-hyperlinear finitely presented group." The proof of the direction used here ends with a linear system `Ax = b` over `Z_2`, so the result is a binary linear system, as the target demands. The page `lcs-tracial-ru-gap-equiv-nonhyperlinear` states this correctly.

I also followed that proof. It takes a nontrivial `w` that is trivial in approximate representations and makes its order infinite by passing to `G * G`. It then forms an HNN extension of `G x Z_2` with `t w t^(-1) = wJ`, and embeds the result in a solution group by a cited theorem of Slofstra that keeps `J`. It uses only that `G` is finitely presented and not hyperlinear. Torsion in `G` is allowed, and property (T) does not occur.

**Theorem 3.11 of the paper.** Part (3): the game has a perfect quantum-approximable strategy if and only if there is a `*`-homomorphism from the algebra to `R^U`. Part (4): it has a perfect commuting-operator strategy if and only if the algebra has a tracial state. The route uses exactly these two parts.

**The positive gap.** The set `C_qa` is closed and bounded in a finite-dimensional space. The winning probability is linear on it. With full support, probability `1` means winning on every pair of inputs, which is the paper's definition of perfect. So the maximum is below `1`, and it bounds all finite-dimensional strategies.

This proves every part of the target, including the reformulation with the tracial state.

**Open, optional.**
- Name the parts, Theorem 3.11(3) and (4), as the older route does.
- On the edited target page, the paragraph on the second support is accurate. It could add that both routes share the theorem of Paddock and Slofstra.

**Weakest point.** The collapse theorem for `2V`. The game part rests on a paper whose statements I read, and on Slofstra's embedding theorem, which I did not check.
