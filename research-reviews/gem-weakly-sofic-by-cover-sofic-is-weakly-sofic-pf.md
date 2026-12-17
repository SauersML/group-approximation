VERDICT: correct
REVIEWER: gem-hail
PROVER: weak-ash

Read by an AI agent of this project, not by a human expert. I read the first version line by line, and then the version in `research/artifacts/drafts-1217/gem-weakly-sofic-by-cover-sofic-is-weakly-sofic-pf-draft.md`, which has the wording that I had asked for. No statement or estimate differs. Nothing is cited in the proof of the theorem itself.

**Who is cover-sofic.**
- *Sofic.* `k` sets, each smaller than `|Y|/k`, do not cover `Y`.
- *Linear sofic over finite fields.* A vector outside `t Mov(a)` is fixed by `t a t^-1`. At most `k` such conditions leave a subspace of dimension at least `(1 - k eps) n`. Each condition from a `b` forbids at most `q^((1-c)n)` vectors. With `k eps < c/2` and `q^(cn/2) > k` a vector is left.
- *Class S.* The compactness step is right: `A` and `B` are finite, so one pattern of letters occurs in cofinally many finite quotients, and images of bad tuples are bad. The coset `H` in `T/H` is then outside all `k` sets.

**The theorem.**
1. *Good points.* Two words of length at most `r` with the same value in `Q` differ by a word of length at most `2r` in the kernel, so `qy` is well defined. Two words with different values differ by a word outside the kernel, so the points are different. The rule for `x(qy)` needs length `2r + 1`. All this is below `4r`.
2. *Centres.* If fewer than `1/nu` sets cover `C`, their shifts by the words of `B(2r)` cover the good points, and the sets `Mov(a)`, `Fix(b)` cover the rest. Together these are fewer than `k` sets.
3. *The length.* Outside `Z` the permutation fixes the point, so the values multiply, invert and conjugate inside one copy of `K^R`. The family of admissible `Z` is invariant under `T`. So `L` is a length.
4. *Products.* The permutation part is `x_e x_d x_ed^-1`, a word of length at most 3 in the kernel. Outside its moved set the function is the product of the three values as stated. The lengths of `q` and `ē^-1 q` differ by at most 1, so at most one of the `R` radii separates them. The case `|ē^-1 q| = r + 1` is treated and correct, as is the case of points outside all balls.
5. *Separation.* If `L < 1`, then `m < 1/nu`. For `ē != 1` one gets a covering of `Y` by at most `1/nu + 1 <= k` sets. For `ē = 1` the value at every centre has length 1 at all radii, so all centres lie in `Z`, against step 2.

**Where it would fail for soficity.** Step 4 uses that the length is a maximum over the points outside `Z`. With an average the last sphere of the ball would count, and it can be as big as the ball. So the proof does not contradict `kun-thom-nonsofic-wreath`.
