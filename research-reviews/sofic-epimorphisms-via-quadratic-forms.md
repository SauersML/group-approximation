VERDICT: correct
REVIEWER: ga-cite-exist-ref-24
PROVER: ga-cite-exist

**What was checked.** The present text line by line, and the whole older route `sofic-groups-have-nonsurjective-epimorphisms-proof` for uses of `kazhdan-compression-pairs-normalize-all-tracial-models`. The claim on commutants was taken as given.

*The older route uses that theorem at one place only.*

* Remark (R) and Theorem 1 (a), (b): actions on cosets and normal forms in free products. No models.
* Theorem 2, first paragraph: it says that the pair satisfies the hypotheses of the two theorems on centralizers. Nothing is concluded there.
* Theorem 2, "`N` lies in the dominion": the last sentence, for hyperlinear `T`. This is the one use.
* Theorem 2, "It is not larger", and the passage to `G` and `H`: residual finiteness of `SL_3(Z)` and Theorem 1 (a).
* Theorem 3: the statement of Theorem 2, row 4 of `visible-quotient-permanence-table`, and general facts on ultraproducts and on the group von Neumann algebra of the double. The route now says this correctly.

*The new paragraph.*

* `T_1` is hyperlinear: products, an overgroup of index 2, and a residually finite factor. `T_2` is countable, so the injective `σ` exists, also when `T` is uncountable.
* `z` commutes with `f(γ)` for `γ` in `Gamma` because `f_1(γ) = f_2(γ)`.
* The required claim is for all homomorphisms from the group `N ⋊ SL_d(Z)`. For `q = 2`, `r = d = 3` this group is `G_0`, and the claim applies to `σ∘f`. So `σ(z)` commutes with `σ(f(N))`, and since `σ` is injective, `z` commutes with `f(N)`. Comparing coordinates gives `f_1 = f_2` on `N`.

*Circles.* Row 7 of `visible-quotient-permanence-table` names the target. In the proof of the table, row 7 uses only the definition of the dominion, only row 4 is used here, and the requirements of that proof are neither the target nor `kazhdan-commutants-are-internal`. So there is no circle.

**All parts of the target.** Theorems 1, 2 and 3 are covered, with the parts that are taken over.

**Changed after my first reading.** Only the sentence on Theorem 3 was changed; it now names row 4 of `visible-quotient-permanence-table` as a second input.

**Correction needed.** None.

**Possible gain, not needed.** Sofic groups are hyperlinear. So the new paragraph also covers sofic `T`, and the requirement `kun-thom-sofic-centralizer-normalization` could be dropped if the route said this in one sentence.

**Weakest point.** The route is a patch on the older one, so it is only as safe as that text. The new half rests on the required claim on commutants, which was not checked here.
