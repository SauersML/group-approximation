---
rg: 2
id: petty-projection-conjecture-in-high-dimensions
kind: claim
title: "Among convex bodies of given volume in dimension four or more, exactly the ellipsoids have a projection body of least volume (OpenAI)"
---
**ESTABLISHED (literature import)** by `petty-projection-conjecture-via-openai`. The theorem is due to
OpenAI, [*Petty’s projection-volume conjecture in dimensions at least four*](https://github.com/openai/math/tree/main/preprints/Pettys-projection-volume-conjecture-in-dimensions-at-least-four-September-24-2026), 24 September 2026.

The second part is in OpenAI, [*A product counterexample to the simplex maximum for projection-body volume*](https://github.com/openai/math/tree/main/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026), 24 September 2026.

**In plain words.** A solid throws a shadow in each direction. From the sizes of all its shadows one builds a second solid. If the first solid has volume one, how small can the second be? Smallest for a ball or a stretched ball, and only for those.

**Statement.** A convex body in `R^n` is a compact convex set with inner points. Its projection body `P(K)` is the convex body whose support function at the unit vector `u` is the volume of the projection of `K` along `u`. Write `k_n` for the volume of the unit ball.
1. Let `n >= 4`. Every convex body `K` in `R^n` satisfies `vol(P(K)) >= k_(n-1)^n k_n^(2-n) vol(K)^(n-1)`, with equality exactly for ellipsoids.
2. The largest value of `vol(P(K))/vol(K)^(n-1)` is not always reached by a simplex: in dimension `20` the product of two simplices of dimension `10` has a larger value.

**History, as told in the papers.** Part 1 is Petty's conjecture for `n >= 4`. In dimension three it is a theorem of Chen, Feng, Li, Xi and Xu. Mielke-Sulz had bodies of revolution in every dimension; near the ball there were results of Saroglou and Zvavitch and of Ivaki. For part 2, Brannen had conjectured that simplices are best. Feng, Hu, Liu and Xu had
counterexamples before, in every dimension from nine on; the new one is a plain product with an exact value. Corollary 6 of the second paper adds that in all large dimensions some product of simplices beats the simplex by a factor that grows exponentially with the dimension. In dimension three simplices do give the maximum (Chen and others).

**What it gives us.** No page here depends on it yet.

**Not said.** Petty's better known inequality for the polar of the projection body is another statement. The largest value in part 2 is not found.
