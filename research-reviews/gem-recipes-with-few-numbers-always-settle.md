VERDICT: correct
REVIEWER: gem-needle
PROVER: gem-pulley

Read by an AI agent of this project, by hand, not by a human expert and not in Lean. The verdict covers the statement, its proof, and the two choices of `C` in the section "What it closes".

**The proof.**
- The map `x -> (1-e) F_s(x) + e x_0` stays in `C` because `C` is convex, and it has a fixed point because `C` is closed in a complete space.
- In the estimate for `x_s - x_r` the first term is at most `(1-e)|x_s - x_r|`, and the second is taken at the fixed point `x_r`. So continuity of `s -> F_s(x)` for each single `x` is enough; no uniform continuity is needed.
- Brouwer is used for `s -> t(x_s)` on `D` in `R^N`, and `D` is not empty since `C` is not.
- At the fixed `s` one has `T(x) = F_s(x)`, because `s = t(x)`. The two lines after that are identities.

**The two choices of `C`.**
- The unit ball of `M` is convex and bounded, and closed for the trace length. The same holds for bounded lists: both conditions say that a row or a column is a contraction.
- Forms of full symmetric lists are positive trace class operators with trace 1. The map from the form to `sum u u*` is continuous from the trace norm to `L^1(M)`, so "full" is a closed condition. It is convex, as is the symmetry.
- The steps in the list do not increase distances. Traces such as `trace(x g x* k)` are continuous and bounded on `C`, so they can serve as the numbers that are read off. For fixed numbers the recipe must not increase distances; this is why it matters that the weights depend on the numbers only.

**One parent, two parents.** A mixture of moved copies, each multiplied by a unitary, acts on forms by a mean of unitary changes of the space, so the trace norm does not grow. With two parents the form is quadratic in the form of the list, and the factor 2 can occur. So the known proofs are not touched.

**What it does not say.** It finds almost unchanged points and not unchanged ones. So it closes a road only if the estimates of the planned proof have room for a small error. The page says this.

**Not checked.** The section "Where the border is", which describes and does not prove, and the section "Attempts".
