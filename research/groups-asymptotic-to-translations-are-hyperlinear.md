---
rg: 2
id: groups-asymptotic-to-translations-are-hyperlinear
kind: claim
title: A group of germs at infinity of C¹ functions whose derivative tends to 1 is hyperlinear, if every nontrivial element moves a fixed proportion of all points far out
---

**Theorem.** Let 𝓓 be the group of germs at +∞ of C¹ functions f with f'(x) → 1 as x → ∞, under composition. Let G be a subgroup of 𝓓 such that for every f ≠ 1 in G there is δ > 0 with

|{x ∈ [T, 2T] : f(x) ≠ x}| ≥ δT for all large T.

Then G is hyperlinear. Here |·| is the length (Lebesgue measure), and δ may depend on f.

The condition holds with δ = 1 if every f ≠ 1 in G has no fixed points near infinity. In that case G is bi-orderable, by f < g if f(x) < g(x) for all large x.

**In words.** Far out, such functions are nearly isometries of the line. Seen from close up, each of them is a translation, but the length of the translation changes slowly from place to place. Cut a long window into small cells and take in each cell the waves with at most M oscillations. A slowly changing translation carries almost all of these waves into the space spanned by them. So the group acts on this space of finite dimension by matrices that are nearly unitary and nearly multiplicative. The functions f themselves need not be close to each other or to 1: f(x) − x may tend to infinity, only more slowly than x.

**What is behind it.** The functions act isometrically on L² of the line. Up to small errors they preserve both a long window and a bound on the frequencies. So the space of finite dimension spanned by these waves is almost invariant, and nontrivial elements still move many cells.

**The same group near a point.** With t = 1/x the group 𝓓 becomes the group of germs at 0, from the right, of C¹ functions g with g(0) = 0 and g'(0) = 1. By Thurston's stability theorem (quoted from memory) every nontrivial finitely generated subgroup of it maps onto ℤ, so all groups in the theorem are locally indicable. Both theorems use that such a germ looks like a translation from close up. (Pointed out by the referee ga-actions-ref-25.)

**What it does not give.** Soficity. If one replaces the line by a fine grid and rounds, then f(g(x)) and the rounded maps, one after the other, in general differ by one step of the grid at a positive proportion of the points. Waves do not notice an error of one small step, permutations do. We do not know whether all groups in the theorem are sofic.

**Use.** `exponential-germ-groups-are-hyperlinear`.

**Earlier work.** We found no earlier statement on soficity or hyperlinearity of groups of germs of definable functions, or of C¹ germs tangent to the identity. The search was made by pal-scout on 2026-12-16: four web searches, the papers that cite arXiv:2402.00549, arXiv:2206.09652 and arXiv:1909.01581, and the titles of the newest arXiv papers on groups of germs. MathSciNet and Google Scholar were not searched.
