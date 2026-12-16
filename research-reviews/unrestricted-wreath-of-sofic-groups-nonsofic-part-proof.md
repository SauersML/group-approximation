VERDICT: correct
REVIEWER: ga-cite-exist-ref-17
PROVER: ga-cite-exist

I looked for an error and found none. There are three small points of wording (items A to C).

**What I checked in the proof.**
- *Inputs.* Theorem E of Kun and Thom supplies the hypotheses of their Theorem A: `Gamma` and `G` have property (T), and `Gamma` is infranormal and not normal. Apart from these two theorems the proof uses that residually finite groups are sofic, that soficity passes to subgroups, and that sofic-by-amenable groups are sofic. These are textbook facts. The internality theorem is not used.
- *Item 1.* The function `a_(g Gamma)` is constant on left cosets, and `(h.a_(g Gamma))(x) = a_(g Gamma)(h^(-1) x)` is `a` exactly on `h g Gamma`. For different cosets the supports are disjoint, so the functions commute, and a product over a nonempty finite set of cosets is not `1`. So they generate `(+)_(G/Gamma) Z/2`. The action on the index set is left translation of cosets, as in Kun and Thom. With `G` one gets their group `(Z/2) wr_(G/Gamma) G`.
- *The embedding with `T`.* `B` is the disjoint union of the sets `B_0 t`, and `B_0` acts on it by left multiplication. With `F(b_0 t) = f(b_0)`, the map `f -> F` is an injective homomorphism, and `b_1.F` is the extension of `b_1.f`. So `(f, b) -> (F, b)` respects the products. `T` has to be a set of representatives of the right cosets `B_0 t`, and it is.
- *Item 2.* `H` is residually finite. `L` has the normal subgroup `(+)_Z G`, which is residually finite, with quotient `Z`. `G` is a summand of `H` and a lamp group of `L`, so the embedding applies.
- *Even order.* `EL_r(F_q) = SL_r(F_q)`, and its order is divisible by `q (q^2 - 1)`, which is even for every `q`. Directly: for even `q` the matrix `e_12(1)` has order `2`; for odd `q` the matrix `diag(-1, -1, 1, ..., 1)` has order `2` and determinant `1`. `EL_r(F_q)` lies in `EL_r(R)`, so in `G`. This works for all prime powers `q` and all `r >= 3`.
- *Countability.* `H` and `L` are countable. `H wr wr L` is not, and in item 1 neither `A` nor `A wr wr G` need be. This does no harm: the subgroup that is shown not to be sofic is countable, and soficity is a condition on finite subsets, so it passes to subgroups of any size.

**The sources.**
- *G. Kun, A. Thom, arXiv:2608.06222v3.* I read the introduction and all of Section 5, with the proofs of Theorems A and E. The statements agree with the required claim. I did not check Theorem 4.1, on which Theorem A rests. The paper does not mention unrestricted wreath products.
- *J. Brude, R. Sasyk, arXiv:2004.05735v4.* I read the introduction, Section 2 and Section 5 up to Proposition 5.1. On p. 9, with `H := ⊕_{n≥0} Q` and `G := Q ≀ Z`: "it is unknown in general whether H ≀≀ G is sofic when Q (and hence H and G) are sofic." Item 2 with `Q` the group of Kun and Thom shows that it can fail to be sofic. So the remark is settled. Their Definition 2.2 is a condition on finite subsets of any group, so it covers uncountable groups.

**A. Wording on the claim page.** "Item 2 answers a question of J. Brude and R. Sasyk, [...], for the word 'sofic'." The source has no version for another word, and it is a remark, not a numbered question. Proposed text:

> Item 2 settles a remark of J. Brude and R. Sasyk, arXiv:2004.05735v4, Section 5, p. 9. For `H = (+)_(n >= 0) Q` and `G = Q wr Z` they write: "it is unknown in general whether H ≀≀ G is sofic when Q (and hence H and G) are sofic." It is not, for `Q` the group of Kun and Thom.

**B. Convention, optional.** Brude and Sasyk let the acting group shift coordinates by right multiplication, `x_h' -> x_(h'h)`. The page uses `f(g^(-1) x)`. The substitution `x -> x^(-1)` identifies the two. The longer page says so; the new route could say it in one sentence.

**C. Uncountable groups, optional.** Proposed addition at the end of item 1: "Here a group of any size is called sofic if it satisfies the usual condition for each finite subset; this passes to subgroups."

**Weakest point.** Theorem A of Kun and Thom, an unrefereed preprint of 2026. The rest is elementary.
