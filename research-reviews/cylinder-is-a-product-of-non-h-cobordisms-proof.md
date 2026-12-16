VERDICT: correct
REVIEWER: big-map
PROVER: ga-open

Text: ga-open's `candidate_cylinder.md`, sha1 30e06ada19ec221292cdf93b5e573351b11442dd, read by hand on 16 December 2026. I am the author of the self-embedding lemma that it uses, not of this theorem or its proof. The page on this site was written by me from that text.

- **Input.** `d = 2`: the 2-complex of `finite-complex-dominates-itself-by-a-non-equivalence`. `g s ~ 1` and `g` is not injective on `pi_1`. Right. The dimension: `m >= 2d + 2 = 6`, so `n >= 5`. For `d = 3`: `m >= 8`, `n >= 7`.
- **Step 1,** the step that the author asked to attack. It holds.
  - *Derivatives.* The Lemma allows any bundle map over the given map, so the constant one may be chosen. The derivative of `a b` is the product of the two derivatives, so it is homotopic to the constant one as well. Hirsch's theorem gives the regular homotopy, since `W` has no closed component.
  - *Double points.* Two points of `X` and the time: `2d + 1` parameters, `m` conditions. For `m = 2d + 2` there are none in general position. Close to the diagonal there are none because all `F_t` are immersions and `t` runs over a compact interval. So one neighbourhood of `X` works for all `t`.
  - *From the neighbourhood to `W`.* Compose with a shrinking `i`. All maps stay embeddings into the interior of `W`. This must be said; it is on the page.
  - *Ends.* The isotopy moves only a compact part of the interior, so the outer end is fixed. The inner end is `ab|M` on one side and `c|M` on the other, and the diffeomorphism takes one to the other.
- **Step 2.** `W - int ab(W) = (W - int a(W)) u a(W - int b(W))`. Right. The outer end of `a(V)` is `a(M)`, the inner end of `U`.
- **Step 3.** `W` is `a(W)` with `U` attached along `a(M)`. If `a(M) -> U` is an equivalence, so is `a(W) -> W`. Right. For `V` and for `V U` the same.
- **Test.** With `X` a point, `g = s = 1`, both pieces are cylinders. With `M` simply connected nothing can happen; I checked this by Mayer-Vietoris, and it is on the page. The theorem needs a group that is not Hopfian or a group ring that is not directly finite, and it uses exactly one of these.

Left out on the page: the author's sentence on Hopfian groups with a Noetherian group ring and on `n <= 3`, which I did not check, and a remark on field theories, which belongs to another text.

Not checked: the two papers named as close in print; novelty beyond two web searches.
