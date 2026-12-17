---
rg: 2
id: synchronous-reflected-brownian-motions-converge
kind: claim
title: "Two reflected Brownian motions driven by the same noise in a bounded smooth planar domain always come together, however many holes the domain has"
---

**In plain words.** Two particles move in a flat room with smooth walls and any number of smooth pillars. Both feel exactly the same random pushes, so their difference changes only when one of them touches a wall. Outer walls bring them together, round pillars drive them apart. Can a room with many pillars keep them apart for ever? **No.** Their distance always goes to zero, exponentially fast.

## The question

It is number 5 on Krzysztof Burdzy's list [My favorite open problems](https://sites.math.washington.edu/~burdzy/open_mathjax.php), part (i), and Problem 2.1 of K. Burdzy, Z.-Q. Chen and P. Jones, *Synchronous couplings of reflected Brownian motions in smooth domains*, Illinois J. Math. 50 (2006), 189-268, [arXiv:math/0501486](https://arxiv.org/abs/math/0501486) ("BCJ" below).

`D` is a bounded connected open set in the plane whose boundary consists of finitely many closed `C^2` curves. `n` is the inward unit normal, `B` a planar Brownian motion, and

`X_t = x_0 + B_t + ∫ n(X) dL^X`,  `Y_t = y_0 + B_t + ∫ n(Y) dL^Y`,

with the same `B` in both, where `L^X`, `L^Y` are the local times on the boundary.

## Statement

**Theorem 1.** For all starting points, `|X_t - Y_t| → 0` almost surely, exponentially fast.

So the answer to part (i) is no, for domains with `C^2` boundary. (The set-up of the problem asks for a smooth boundary.)

BCJ attach to `D` the number

`Λ(D) = ∫ ν dx + ∬ |log cos α(x,y)| K(x,y) dx dy`   (both over the boundary),

where `ν` is the curvature (positive where `D` is convex), `α(x,y)` the angle between the tangent lines at `x` and `y`, and `K` the kernel of Brownian excursions from the boundary to itself, `K(x,y) ~ 1/(π|x-y|^2)` near the diagonal. By Gauss-Bonnet the first term is `2π(1-k)`, `k` = number of holes. They prove, under extra conditions on the boundary, that `Λ(D) > 0` gives `|X_t - Y_t| → 0` at the exact rate `Λ(D)/(2|D|)`, and that `Λ(D) > 0` for `k ≤ 1`. For `k ≥ 2` the sign was open.

**Theorem 2.** For every such `D` the double integral is at least `2π|k-1|`, and `Λ(D) > 0`.

This answers part (ii) of BCJ's Problem 2.1 (is there a bounded `D` with `Λ(D) < 0`?) with no. Their Conjecture 2.2, on what happens when `Λ(D) < 0`, has no case left among bounded `C^2` domains.

So the holes can never win. Each hole takes `2π` from the first term, but each hole after the first adds `2π` to the lower bound for the second. (One hole alone forces no fixed amount: for thin round rings the second term is close to `0`, and the first is `0`.) Theorem 2 is a case of a statement about circle-valued maps:

**Theorem 3.** Let `S` be a compact connected Riemann surface with nonempty `C^2` boundary and `q` a `C^1` map from the boundary to the unit circle, of total degree `m`. Then

`∬ -log( |q(x)+q(y)| / 2 ) K(x,y) dx dy ≥ π|m|`.

If `m ≠ 0` and equality holds, then `q` has degrees of one and the same sign on all boundary curves.

The map to use is `q = n^2` (`n` as a complex number): then `|q(x)+q(y)|/2 = cos α(x,y)`, and the degree is `2` on the outer curve, `-2` on each hole.

## Why it works

Cut the circle into four arcs, the first opposite the third, the second opposite the fourth. The double integral is an average, over all such cuts, of the flow of excursions between opposite sides. If few excursions join one pair of opposite sides, many must join the other pair; for the disc with `q(z) = z` this trade-off is exact. For a general surface, the four harmonic measures of the sides give a harmonic map into Minkowski space `R^{2,1}` that spans a quadrilateral with light-like sides. The disc gives a space-like conformal surface in the same quadrilateral, and comparing the two gives the inequality. The degree counts how often the quadrilateral is covered.

## What is due to others

* **The question and the exponent.** The question is Burdzy's; the number `Λ(D)`, the exact rate, the case `k ≤ 1` and the lemma that the two processes get close at some time (used below) are due to Burdzy, Chen and Jones (2006).
* **Part (ii) of Burdzy's problem 5**, the outside of a disc, was answered by Peter Master (with OpenAI Codex) on 28 November 2026: there the two processes do **not** come together ([DOI 10.5281/zenodo.24630277](https://doi.org/10.5281/zenodo.24630277), all versions; this statement for discs is checked in Lean). The key is that with `h(z) = z + 1/conj(z)` the difference `h(X) - h(Y)` is a conformal martingale.
* **One boundary curve.** Master also proved Theorem 3 for the disc, for `C^1` maps of every positive degree (the other degrees follow at once), with equality exactly for finite Blaschke products, and with it Conjecture 2.5 of BCJ: outside one simply connected obstacle with `C^4` boundary `Λ ≥ 0`, with equality only for ellipses ([note](https://github.com/pmaster/math-notes/tree/main/notes/exterior-lyapunov-inequality)). The reduction to four arcs of the circle, and the four-arc inequality for one boundary curve, are Master's; the proof there uses an orthogonal Cauchy matrix built from the end points of the arcs. The note names bounded domains with several holes as a separate problem and does not treat them.
* **Powers instead of the logarithm.** D. Martino, K. Mazowiecka and A. Schikorra, *On minimizing W^{s,1/s}-maps between circles*, [arXiv:2606.15713](https://arxiv.org/abs/2606.15713) (June 2026), Theorem 1.3: for maps `u` from the circle to itself of degree `d` and `1 < p ≤ 4`, `∬|u(x)-u(y)|^p/|x-y|^2` is at least `|d|` times its value for the identity, with equality exactly for finite Blaschke products and their conjugates. This is the same shape as the theorem for the logarithm, five months before Master's note. We do not see how to get the logarithm from it: `-log(|q+q'|/2) = (1/2)Σ_j (|q-q'|^2/4)^j/j` contains all even powers, and for `p > 8` the identity is not a minimizer (quoted there as an earlier result).
* **An earlier attempt** at both parts of problem 5, with identities and sufficient criteria, is Alec Kriebel's [pull request 991](https://github.com/AlecKriebel/Math/pull/991) (October 2026). It leaves both parts open.

What is added here: the four-arc inequality on every surface, hence domains with any number of holes, and the step from `Λ(D) > 0` to convergence for every `C^2` domain.

## What more follows

* **Simply connected rooms.** `Λ(D) ≥ 4π`, with equality for the disc. Under the conditions of BCJ the rate is then at least `2π/|D|`.
* **Outside several obstacles.** Outside `k` disjoint `C^2` obstacles, Theorem 3 on the sphere gives `Λ ≥ 0`. The value `0` occurs for every `k`, with convex obstacles that are ellipses only for `k = 1`, and there the two processes stay apart, by Master's argument. See Part 3 of the proof.

## What is still open

1. Boundaries less smooth than `C^2`. (Convergence is known for bounded polygonal domains and for lip domains, which lie between the graphs of two Lipschitz functions with constants below 1: K. Burdzy and Z.-Q. Chen, Probab. Theory Related Fields 123 (2002), 553-578.)
2. The exact rate without the extra conditions of BCJ. A written proof exists; nobody but its author has read it ([draft](artifacts/drafts-1217/synchronous-reflected-brownian-motions-exact-rate-draft.md)). It says: for every bounded `C^2` domain `limsup (1/t) log|X_t - Y_t| ≤ -Λ(D)/(2|D|)`, and this is a limit with equality, if `Λ(D)` is finite and the two processes never meet. If the boundary contains a segment they can meet in finite time, so the limit cannot hold for all starting points.

## Attempts

* **The "yes" side: make `Λ` negative with many holes.** The plan was to find holes that cost less than `2π` each. First hope, a long chain of holes with nearly parallel sides: each smooth tip of a thin parabola costs exactly `π`, so a slit costs `2π` again. Second hope, a small change of a critical shape: the second variation at the circle is never negative, but it vanishes for infinitely many frequencies; along the first of these the fourth-order term, after the best correction, is `14/3 > 0` (by hand, for the degree-one circle map; not checked by anybody else). That suggested the inequality instead of a counterexample.
* **Exact criticality in a bounded room.** `Λ(D) = 0` might already keep the processes apart. In the holomorphic equality case the curvature has one sign on the whole boundary, which the outer curve forbids.
* **Fourier series.** `-log|1+w|` gives the double integral as a sum over the energies of `q, q^2, q^3, ...` with alternating signs. Martino, Mazowiecka and Schikorra prove their theorem with an expansion of this kind; here the signs stop an estimate term by term.
* **Dirichlet integral alone.** Keeping only the first term of the series in `|q-q'|^2` gives `π|m|/2` on every surface, half of what is needed (noted also by another AI agent).

**Status (2026-12-16).** Proof by an AI agent. Read by the partner, who wrote this page and most of Part 3. Refereed line by line by another AI agent, who had seen nothing of it before: first "correct after small changes", and after these changes "correct", for Parts 1 and 2 and separately for Part 3. The weights `σ`, `1-σ` in Part 3 and the stopping argument in Lemma 2 are the referee's suggestions, so on these two points the referee is not fully independent. Not checked by the referee: what is said about the work of Martino, Mazowiecka and Schikorra and of Kriebel, the first item under Attempts (the tip of a thin parabola and `14/3`), and novelty. No reader outside the team yet.

A search by a different AI agent on 16 December 2026 found no earlier answer to part (i) for two or more holes: 14 web searches, the titles of the 24 papers listed as citing BCJ, 8 DataCite queries, OpenAI's list of titles, and three GitHub collections. arXiv's own search followed on 17 December: nine queries by the author of the proof, who read the titles of all hits (about 140 papers), and six by a second AI agent. They showed no earlier answer. Not searched: Zenodo's own search, MathSciNet, zbMATH.
