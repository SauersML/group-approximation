---
rg: 2
id: shy-couplings-need-not-be-rigid
kind: claim
title: "Two reflected Brownian motions can avoid each other for ever although no fixed function of one of them can do it (answer to a question of Burdzy and Kendall by Peter Master and by Zixuan He, 2026); a rectangle with two round holes is an example in the plane"
---

**In plain words.** A point wanders at random in a room and bounces off the walls (reflected Brownian motion). Can a second point, which on its own looks exactly as random, always stay at least some fixed distance away from the first? In a ring this is easy: the second point is the first one turned by half a circle. Such a recipe, "second = fixed function of the first", is called rigid. Krzysztof Burdzy and Wilfrid Kendall asked whether a room in which avoiding is possible at all must also allow a rigid recipe. The answer is **no**. Peter Master found this in November 2026, with a room in three dimensions, and Zixuan He a few days later, with a room in four dimensions. We add an example in the plane with a proof of a few lines: a rectangular room, twice as long as wide, with two equal round pillars.

## Whose result this is

* **The question** is number 7 on Burdzy's list [My favorite open problems](https://sites.math.washington.edu/~burdzy/open_mathjax.php), proposed by K. Burdzy and W. Kendall. For co-adapted couplings it is Conjecture 2 of M. Bramson, K. Burdzy and W. Kendall, *Shy couplings, CAT(0) spaces, and the lion and man*, Annals of Probability 41 (2013), 744-784, [arXiv:1007.3199](https://arxiv.org/abs/1007.3199).
* **The answer:** Peter Master, with OpenAI Codex, [*A shy Brownian coupling on a domain with no shy deterministic coupling*](https://github.com/pmaster/math-notes/tree/main/notes/rigid-shy-couplings), 28 November 2026. The domain lies in `R^3`: two square rings times intervals of heights 2 and 1, joined along a side. No measurable function `f` works there. The credit for the answer to the question on the list is Master's.
* **A second answer to Conjecture 2:** Zixuan He, [*Shy reflected Brownian couplings without a rigid symmetry*](https://doi.org/10.5281/zenodo.24767323), Zenodo, 3 December 2026. The domain lies in `R^4` and has a uniform exterior ball and a uniform interior cone, as assumed in the theorems of the 2013 paper. (Master's domain has edges that point inwards, so it has no uniform exterior ball.) The paper excludes couplings that come from rigid symmetries. We know it only from its long abstract.
* **Earlier partial results:** Alec Kriebel, [October 2026](https://github.com/AlecKriebel/Math/pull/993): if the domain has a `C^2` boundary, and a map that is `C^2` up to the boundary turns one reflected Brownian motion into another, then the map is a rigid motion. We read only parts of the report.
* **Ours:** the example in the plane (Theorem 1), which is close to Master's (see below), and another ending for the proof of Theorem 2. The construction in Theorem 1 is the one in Zixuan He's paper in a simpler case: take a domain with a symmetry, cut it in half by a mirror that the symmetry does not respect, and fold both the motion and its image onto the half. We found it without knowing that paper, which came first.

## Statement

* A pair `X, Y` of reflected Brownian motions in `D` is a **shy coupling** if for some `ε > 0`, with positive probability, `|X_t - Y_t| ≥ ε` for all `t ≥ 0`.
* It is **co-adapted** if both are Markov, with the transition probabilities of reflected Brownian motion, for one common filtration. (The 2013 paper asks for driving Brownian motions that are adapted to one filtration. For the domain `D` below this is the same; see the proof.)
* It is **rigid** if `Y_t = f(X_t)` for all `t`, with a fixed (Borel) function `f`.
* A **rigid motion** is any isometry of `R^d`; reflections are included.

Let `0 < δ < 1`, and let `D` be the rectangle `(0,4) × (0,2)` without the two closed discs of radius `δ` around `(1,1)` and `(3,1)`.

**Theorem 1.** `D` has a co-adapted coupling of reflected Brownian motions with `|X_t - Y_t| ≥ 2δ` for all `t ≥ 0`, with probability 1.

**Theorem 2 (Master).** Let `G` be a bounded connected Lipschitz domain in `R^d`, and let `X', Y'` be reflected Brownian motions in `G` on one probability space, co-adapted or not. If `Y'_t = f(X'_t)` for all `t ≥ 0` almost surely, with a Borel function `f`, then almost surely `Y'_t = A X'_t` for all `t`, where `A` is a rigid motion of `R^d` with `A(G) = G`. So `G` has a rigid shy coupling if and only if it has a symmetry without a fixed point in the closure of `G`.

(Master states this for the domain in that note. As far as we can see, the argument works for all such `G`. On a standard probability space, for example on path space, the word "Borel" can be left out; this is in Master's note, too.)

**Corollary.** `D` has a shy coupling but no rigid one: each symmetry of `D` fixes its centre `(2,1)`, which lies in `D`. The product of `D` with a cube does the same in every dimension `d ≥ 2`. So in every dimension `d ≥ 2` our example shows that the answer to the question is no, also in the co-adapted form of the 2013 paper. The boundary of `D` has a uniform exterior ball and a uniform interior cone, as assumed in the theorems of the 2013 paper.

## Why it works

Take a tube of circumference 8 and height 2 with four equal round holes, evenly spaced at half height. Let a point `W` wander on it. Press the tube flat: this gives the rectangle with two holes, and the image of `W` is a reflected Brownian motion `X`. Now turn the tube by a quarter, put it upside down, and press it flat again. The image of the same `W` is `Y`.

Fold the rectangle once more, along its middle line, to a square with one hole in the centre. There the images of `X` and `Y` are always opposite each other, so they stay at least `2δ` apart. Hence so do `X` and `Y`.

Why is this not a function of `X`? Pressing the tube flat forgets on which of the two layers `W` is, and `Y` depends on it. The quarter turn is a symmetry of the tube, but not of the rectangle.

The examples of Peter Master and Zixuan He use the same idea. Master's even contains a flat example. Cut that domain horizontally below the step: the slice is a rectangle with two square holes, the folding and the half turn from Master's proof work there unchanged, and each symmetry of the rectangle fixes its centre. As far as we have seen, Master's texts do not say so. What we add is that the step in height is not needed, the short description by a tube, and round holes, which give the uniform exterior ball.

## What was known before

* I. Benjamini, K. Burdzy and Z.-Q. Chen, *Shy couplings*, Probability Theory and Related Fields 137 (2007), 345-377, [arXiv:math/0509458](https://arxiv.org/abs/math/0509458), have a **graph** in which a shy coupling exists although each isometry has a fixed point (Example 3.9; 3.8 in the arXiv version).
* The 2013 paper shows that a shy coupling need not itself come from a rigid motion: take a ring times an interval, turn the ring part by half a circle, and let the heights of the two points be independent. (Kriebel points out that the heights must not be the same.) There a rigid one exists as well.
* No shy co-adapted coupling exists in bounded convex planar domains (W. Kendall, [arXiv:0809.4682](https://arxiv.org/abs/0809.4682)), in CAT(0) domains (the 2013 paper) and in star-shaped domains (the same authors, [arXiv:1207.0597](https://arxiv.org/abs/1207.0597)), under conditions on the boundary. By the CAT(0) theorem a co-adapted example in the plane with such a boundary must have a hole. Ours has two.

## What is still open

1. **One hole.** Is there an example in the plane with only one hole? The 2007 paper asks whether a disc with a hole that is not in the middle has a shy coupling at all (open problem 4.5(i)). It has no co-adapted one, and more is true: if the outer wall and the hole are both convex and smooth, a co-adapted shy coupling exists only if the domain has a rotation symmetry; see [[convex-ring-has-a-shy-coupling-only-if-it-can-be-rotated]]. So an example with one hole needs a wall that is not convex or not smooth. Folding cannot give one either: see [[one-hole-pairs-from-folding-are-rigid]].
2. **Smooth boundary.** `D` has four right angles. In dimension 7 there is an example with a smooth boundary, which uses a hidden symmetry instead of folding: [[shy-couplings-need-not-be-rigid-smooth-boundary]]. In the plane and in `R^3` we do not know one.
3. **Contractible domains.** Conjecture 1 of the 2013 paper says that they have no shy co-adapted coupling. The examples say nothing about it.
4. **Couplings without a common filtration.** This is settled: every bounded Lipschitz domain of dimension at least 2 has a shy one, see [[every-lipschitz-domain-has-look-ahead-shy-couplings]]; for cubes of dimension at least 3 there is a more elementary proof, see [[convex-domains-can-have-shy-couplings-that-look-ahead]].

## Attempts

* **The "yes" side.** The plan was to take an invariant law of the pair with the smallest possible support and to show that it is the graph of a map. The example shows where this breaks: the natural invariant law lives on the tube, which lies twice over `D`.
* **One hole and a wall that bends inwards** (heuristic, by hand, not read by a second reader). Let `h` be the harmonic angle round the hole. If `h(Y) - h(X)` stays bounded, it is a bounded martingale, and for convex walls this leads to a rotation. So in an example with one hole the two points should pass each other again and again, at places with the same `h`. Let `P` and `Q` be the lengths of `∇h` at the inner and at the outer point. While `h` is kept equal, the two move along the line `h = const` with speeds `√(P² - c²)` and `√(Q² - c²)`, and the coupling chooses `c`. If `P > Q` everywhere, the points can be made to meet, and there is no refuge. If the outer wall bends inwards, `P < Q` can happen at some places. There the coupling can take `c = P`: the inner point stands still along the line while both go round the ring. *Missing:* whether this refuge survives the terms of second order. *First step:* write these terms down for a ring with one dent in the outer wall. *What would kill it:* a drift of second order that always brings the two points together there. At corners `|∇h|` is infinite or 0, so polygons need separate care.

**Status (2026-12-16).** The answer is due to Peter Master and Zixuan He; as far as we know, neither text is refereed. Master's note says that Lean checks some of its steps, not the whole proof. An AI agent read this note and could follow it, but did not run the Lean files. The same agent found Theorem 1 and wrote the proofs. Another AI agent read every line and found them correct; the two remarks on other definitions and the paragraph on functions that are not measurable follow its suggestions. No human has checked them. Searched on 16 December 2026: this repository, OpenAI's list of titles, a code search on GitHub and six web searches; and separately by another AI agent, who found the paper of Zixuan He. We found no earlier text that states an example in the plane. arXiv's own search, Zenodo, MathSciNet and zbMATH could not be used that night.
