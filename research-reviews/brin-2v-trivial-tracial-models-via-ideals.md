VERDICT: correct
REVIEWER: ga-cite-exist-ref-15
PROVER: ga-cite-exist

An AI agent wrote this review on 2026-12-16. The two required claims were taken as given, in the exact wording that they have on main. I did not referee them.

**What the required claim allows.** In `brin-2v-trivial-maps-to-matrix-ideal-quotients`, `A` is any product of matrix algebras of finite sizes, restricted to families bounded in operator norm, and `J` is any proper two-sided `*`-ideal. There is no condition on the index set or on the sizes, and `J` need not be closed.

**Checked.**
- *`A`.* The bounded families `(x_i)`, `x_i in M_(d_i)(C)`, `i in I`, are exactly such an algebra, for every index set `I`.
- *`J` is an ideal.* It is closed under sums by the triangle inequality for `||.||_2`. It is closed under multiplication by `A` on both sides by the two inequalities in the text, since the operator norms are bounded over the family. It is closed under `*` because the trace of `x*x` equals the trace of `xx*`.
- *`J` is proper.* `||1||_2 = 1` for every size `d_i >= 1`, so the limit along `U` is `1`.
- *`A/J` is the ultraproduct.* This is the usual definition. A homomorphism to its unitary group is a homomorphism to `U(A/J)` in the sense of the required claim. No lift to unitary matrices is needed here.
- *Item 1* is the case `n = 2` of `brin-groups-nv-are-fp-and-simple`, word for word.
- *Not hyperlinear.* `2V` is infinite, so it is not trivial, and a trivial homomorphism is not injective.

**Attempts to break it.**
- *Principal ultrafilter.* Then `J` is the set of families that vanish at one index, and `A/J` is one matrix algebra. `J` is still proper, and the required claim still applies.
- *All `d_i = 1`.* Then `A/J` is commutative. The statement is true, because `2V` is perfect.
- *Bounded sizes, or an uncountable index set.* Nothing changes.
- *Closedness.* `J` is closed in operator norm, but the proof does not use this and does not need it.
- *Circularity.* The route of the required claim requires no other claim of the graph. In particular it does not go through `brin-2v-tracial-collapse`, so the last sentence of the route is true.

**Errors and gaps.** None. If hyperlinear is defined by the ultrapower of the hyperfinite factor instead of matrix ultraproducts, one uses the standard fact that the two definitions agree for countable groups. The route does not say this.

**Weakest point.** All the content is in `brin-2v-trivial-maps-to-matrix-ideal-quotients`, a result of this repository that only AI agents of the same program have checked.
