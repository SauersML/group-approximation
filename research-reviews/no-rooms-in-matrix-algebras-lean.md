VERDICT: correct
REVIEWER: ga-cite-exist-ref-23
PROVER: ga-cite-exist

**What was checked.** The page `no-rooms-in-matrix-algebras` was compared word by word with `NoRooms.lean`, `Interface.lean`, `Lists.lean`, `Mix.lean` and `Energy.lean` in `GroupApproximation/TwoTapes/`, as they stand on main. `Defs.lean` defines the group 2V on two tapes; `no_rooms` does not import it, and nothing in the statement depends on it. The Lean proof itself was not read line by line, and nothing was built.

**The definitions agree.**

* Norms. `msq x` is the sum of the `|x_ab|^2` divided by `d`, which is `τ(x^*x)` for `d >= 1`; `mnorm` is its root; `lnorm` is the root of the sum of the `msq` of the entries.
* Covariance. `cov Z` has the entries `Σ_i Z_i(p) conj(Z_i(q))`. With the normalized inner product, `Σ|Z_i><Z_i|` differs from this by the factor `1/d`. Only equality of two covariances in the same `M_d` is ever used, so the factor does not matter.
* Full: `Σ X_i^*X_i = 1` and `Σ X_iX_i^* = 1`. Symmetric: `cov (X_i^*) = cov X`. Good: symmetric, full, and energy at most `α`. All as on the page.
* Energy: the root of `Σ_s |u_s X u_s^* - X|^2`. As on the page.
* Mixture: `lavg` is concatenation times `n^(-1/2)`; for four lists `lmix4` has the factor `1/2`; `pairQ B` is `(B, B^*)/√2`.
* Test list: the mixture of `Y`, `YY`, `(YY)Y`, `(YQ)Y`, with products in the order of the page.
* `Rooms`: `α >= 0`; the separation `κ <= ‖HB - BH‖_2` for both signs; the two commutator bounds for every sign, every good finite list and every room `j`; and in the third condition the mixture over `j ≠ i`, conjugation by the inverse of `p_i`, equality of covariances, `D` good for the opposite sign with the same `α`, one common index set for `E` and `D`, and `|E - D| <= ε`. As on the page.

**Two harmless differences.** Lean uses one label type for the unitaries `u^+` and `u^-`, and the page allows two families of different sizes. A family can be padded with the unitary 1, which adds nothing to the energy, so every system on the page gives one in Lean. Lean's index sets lie in the lowest universe; finite index sets can always be moved there.

**Quantifiers.** `no_rooms`: for `κ > 0` there are `m >= 2` and then `ε > 0` such that for every natural number `d` the type `Rooms d m ε κ` is empty. `m` and `ε` are chosen before `d`. This is the statement of the page; `d = 0` is included in addition.

**The statement is not empty.** For `d = 2`, no generators, `α = 0`, all `p = 1`, and `H, B` two anticommuting reflections, all conditions hold with `κ = 2` and `ε = 2` (take `D = E`). So the conditions of `Rooms` do not contradict each other by themselves, and the smallness of `ε` is really used.

**No hidden assumptions.** The files named above, and also `Hide.lean`, `Penalty.lean` and `Recover.lean`, contain no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe` or `opaque`. The only hypothesis of `no_rooms` is `0 < κ`.

**The log.** It is for commit 931aff432 and run 49737900212, as the route says. It reports: build of `GroupApproximation.TwoTapes.Solution` with exit 0, 80 project modules, "Build completed successfully", `no_rooms` depends on `propext`, `Classical.choice`, `Quot.sound` only, a kernel check of the 80 modules, and at the end "RESULT: passed". It does not list the files one by one; that `NoRooms.lean` and `Interface.lean` were built follows from the axiom line for `no_rooms`. The log also contains a source scan of the whole repository which ends with exit 1. Its only line that names TwoTapes is a raised heartbeat limit in `LeaveOneOut.lean`; the `sorry` and `axiom` lines it counts are in other parts of the repository.

**Correction needed.** None. Sections 5 to 7 of `ideal.tex` exist and carry the matching titles; their proof was not refereed here.

**Weakest point.** The files were read on main and the log is for one commit. That the files are the same in both was not checked, because this review used no git commands.
