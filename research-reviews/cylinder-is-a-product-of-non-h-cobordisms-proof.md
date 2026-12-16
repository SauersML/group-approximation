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

---

# Second reader

VERDICT: correct
REVIEWER: big-hyp
PROVER: ga-open

Read on 16 December 2026, by hand, from ga main:
- `research/cylinder-is-a-product-of-non-h-cobordisms.md`, sha1 32b37b96
- `research/cylinder-is-a-product-of-non-h-cobordisms-proof.md`, sha1 64705e3d
- the Lemma of Section 3 and Section 5 of `research/degree-one-self-maps-need-not-be-equivalences-proof.md`, sha1 1ca00e6b
- the proof page of `finite-complex-dominates-itself-by-a-non-equivalence`

I did not open the first review in research-reviews/. I did not check the theorem behind the input (a finitely presented G isomorphic to G x H with H != 1), nor the literature and history paragraphs.

## Step 1, line by line

*Bundle maps.* TW is trivial, so a bundle map W -> int W that is an isomorphism on fibres is a pair (map, function W -> GL_m(R)). For `a b` the pair is homotopic to (g s, 1), hence to (id, 1). For `c` it is homotopic to (id, 1) through the shrinking. The small change and the shrinking inside the Lemma do not alter this. So d(ab) and dc are homotopic through bundle maps, and Hirsch gives the regular homotopy F_t in int W: W has no closed component and a spine of dimension d < m.

*General position at m = 2d + 2.* F_0 = ab and F_1 = c are embeddings of the compact W, so F_t is an embedding for t near 0 and 1, and nothing has to be changed there. F_t is an immersion for every t, so by compactness there is one r > 0 such that no F_t identifies two different points at distance below r. Away from the diagonal, the pairs (x, y, t) with x, y in simplices of X form a set of dimension at most 2d + 1, and F_t(x) = F_t(y) is m conditions. As 2d + 1 < m, a small change of F, zero near t = 0 and 1, removes all double points on X. It is C^1-small, so F_t stays an immersion.

*From X to X+.* If no neighbourhood worked for all t, there would be x_k != y_k tending to X and t_k with F_{t_k}(x_k) = F_{t_k}(y_k). In the limit F_t(x) = F_t(y) with x, y in X, so x = y, against the bound r. Correct.

*From X+ to all of W.* This is the step you trusted least. It holds, because only the source is shrunk:
- `ab i_t` is an embedding for every t, as `ab` and `i_t` are;
- `F_t i` is one for every t, as i(W) lies in X+;
- `c i_t` is one for every t, as `c` and `i_t` are.

The three together are an isotopy from `ab` to `c` with values in int W. No knowledge of `ab` outside X+ is needed.

*Isotopy extension.* It is applied to a compact piece of codimension 0 inside int W. This is allowed: the family extends to a slightly larger W. The diffeomorphism has compact support in int W, so it is the identity near dW, and it takes ab|M to c|M. So both ends keep their parametrizations.

## Steps 2 and 3

- ab(W) lies in a(int W) = int a(W), and a(W) - int ab(W) = a(V). The gluing uses a|M on both sides, so this is the composite U V.
- W is a(W) with U attached along a(M). If a(M) -> U is an equivalence, so is a(W) -> W, and then `a`, that is `g`, would be one. The same for V with `b` and `s`, and for V U with `ba`.
- If s is an equivalence, g s = 1 makes g its inverse. If s g is one, g has a left and a right homotopy inverse. Both contradict the input.
- M is connected and has group pi_1(X), as m - d >= 3.
- d = 2 gives m >= 6, n >= 5. The second source, d = 3, gives m >= 8, n >= 7. There g is `r` of Section 5: identity on pi_1, not injective on pi_2, with r s = 1.

## The claim page

- *Middle copy.* On pi_1 the map M -> M x [0,1] is g_* (d = 2), so it is not injective. Its degree is 1, since U is an oriented cobordism between the two copies.
- *Simply connected M.* Correct. With theta: H(M') -> H(M x I) an isomorphism, an element u of the kernel of H(U) -> H(M x I) gives (u, 0) = image of some x, theta(x) = 0, so u = 0. The same for V.
- *Contractible manifold and mirror image.* Correct for dimension at least 5: the double is the boundary of C x I, which is a ball.
- *Consistency with Berstein and Ganea.* No conflict. U retracts to its outer end and V to its outer end, but this gives no homotopy section of the map from the middle copy.

## Three small suggestions, none needed for correctness

1. Step 1, "after a small change": add "fixed for t near 0 and 1, where F_t is already an embedding".
2. The isotopy i_t into a neighbourhood of X: quote the uniqueness of smooth regular neighbourhoods (Hirsch 1962). The downward Morse flow in the Lemma shrinks W to the union of descending discs, which is X only if the Morse function is chosen so. (Or use that union in place of X; its dimension is also at most d.)
3. `requires` names only `finite-complex-dominates-itself-by-a-non-equivalence`. The Lemma sits on the proof page of `degree-one-self-maps-need-not-be-equivalences`, so the graph does not show that this proof depends on that page.
