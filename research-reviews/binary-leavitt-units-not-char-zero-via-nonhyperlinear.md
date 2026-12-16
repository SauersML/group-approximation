VERDICT: correct
REVIEWER: ga-cite-exist-ref-16
PROVER: ga-cite-exist

I looked for an error and found none in the proof. There is one point of wording in two neighbouring pages (item A), and one simplification (item B).

**What I checked in the proof.**
- *The ring.* `R = L_(F_2)(1,2)` is countable, associative and unital, and `2 = 0`. These are the standing hypotheses of `rings-over-nonhyperlinear-groups-lack-rank-models`.
- *Condition 1.* `t_0 s_0 = 1` and `1 - s_0 t_0 = s_1 t_1`. Then `t_1 (s_1 t_1) s_1 = (t_1 s_1)(t_1 s_1) = 1`, so the two-sided ideal is `R`.
- *The isomorphism with `M_3(R)`.* Write `S = (s_0, s_1 s_0, s_1 s_1)` and `T = (t_0, t_0 t_1, t_1 t_1)`. I computed all nine products `T_i S_j`: they are `delta_ij`. Also `sum S_i T_i = s_0 t_0 + s_1 (s_0 t_0 + s_1 t_1) t_1 = 1`. So `r -> (T_i r S_j)` is a unital ring isomorphism `R -> M_3(R)`, with inverse `(a_ij) -> sum S_i a_ij T_j`. Units go to units, so `H = R^x` is isomorphic to `GL_3(R)`.
- *`GL_3(R) = EL_3(R)` and perfectness.* `leavitt-gl-equals-el-and-perfect-unit-group` states both, for every rank `n >= 2` and every field.
- *Finite generation.* `R` is generated as a ring by `s_0, s_1, t_0, t_1` and `1`. The Ershov--Jaikin-Zapirain theorem asks for a finitely generated associative ring with `1` and `n >= 3`, nothing more. A discrete group with property (T) is finitely generated.
- *Condition 2.* `H` is a subgroup of `R^x` (all of it), finitely generated, perfect, and not hyperlinear by `binary-leavitt-unit-group-is-not-hyperlinear`.
- *Conclusion.* The required claim covers every field of characteristic zero, as the target asks.
- *No circle.* `binary-leavitt-unit-group-is-not-hyperlinear` and what it needs do not use the target.

I also read the proof of the required claim and of the embedding it uses, `full-defect-char-two-rings-host-el-over-f-q-proof`, and recomputed the matrix identities. I found no error.

**The paragraph "What this route saves" is true.**
- *The older route does use Thom's preprint.* The chain is `full-defect-el-groups-not-char-zero-linear-sofic`, `full-defect-rings-have-full-hyperlinear-radical`, `cohn-rank-four-has-full-hyperlinear-radical`, `kazhdan-compression-pairs-normalize-all-tracial-models`. The last one is established through `all-trace-normalization-via-thom-no-drift`, which is Theorem 1.2 of the preprint. The title given there is the title of arXiv:2609.27795.
- *`leavitt-nonhyperlinear-from-internal-commutants` does not.* I read the route and Sections 1 to 3 of its main artifact. It uses internality twice, property (T), and a finite-dimensional "central height" lemma. That lemma is proved in an artifact dated 2026-09-08, before the preprint (14 September 2026), and it does not mention it. The normalization argument that needs Thom is Section 4 of the main artifact. It is given there as an alternative and is not used.
- *`kazhdan-commutants-are-internal` does not.* One route cites Theorem B of Alekseev--Liu--Thom, arXiv:2609.37761v2. I searched the full text of that paper for every citation of Thom's preprint (its reference 27). It is cited in the introduction, and in Section 6 for the statement of the centralizer problem and for Corollaries C and D. Theorem B is proved as "The lifts of Corollary 5.1 satisfy the hypotheses of Theorem 5.2. This proves Theorem B." No step of Sections 2 to 5 cites it. In the other route I followed the two parts with written proofs on the blocks and on the exhaustion by corners; both say that Thom's theorem is not used.
- *Both routes use Elek's step.* True, through `full-defect-el-not-char-zero-linear-sofic-proof` and `rings-over-nonhyperlinear-groups-lack-rank-models-proof`.

**The changed sentences in the three other pages.**
- `binary-leavitt-units-not-char-zero-linear-sofic`: correct as it stands.
- `non-linear-sofic-group`, last paragraph on `F = C`: correct. The last witness, the unit group of `L (x) L`, contains the unit group of `L` through `x -> x (x) 1`, so it is not linear sofic over `C` as soon as the internality theorem and Elek's step hold.
- `non-linear-sofic-group`, second row of the table, and `some-group-is-linear-sofic-over-no-field`: see item A.

**A. Wording, minor.** The table now says "the internality theorem alone". What takes the place of Thom's preprint is an argument of this repository (bounded Poincare defects and the central height lemma), checked by AI agents only. A reader of the table would think that nothing takes its place. The next row of the same table does say this about the theorem on `2V`. Proposed text for the cell:

> the internality theorem, by an argument of this repository, checked by AI agents only, that does not use Thom's preprint (`leavitt-nonhyperlinear-from-internal-commutants`, then `binary-leavitt-units-not-char-zero-via-nonhyperlinear`)

Proposed text for `some-group-is-linear-sofic-over-no-field`:

> The route `some-group-is-linear-sofic-over-no-field-proof` needs `kazhdan-commutants-are-internal` (Liu; Alekseev--Liu--Thom, arXiv:2609.37761), preprints of 2026, and the deduction from it, made in this repository, that the binary Leavitt unit group is not hyperlinear (`leavitt-nonhyperlinear-from-internal-commutants`).

**B. Simplification, optional.** Property (T) is not needed for finite generation. For `n >= 3` the relation `[e_ik(a), e_kj(b)] = e_ij(ab)` shows that `EL_n(R)` is generated by the `e_ij(x)` with `x` in a finite generating set of the ring that contains `1`. With this sentence `elementary-groups-over-fg-rings-have-property-t` can leave the list `requires`.

**Not checked.** The central-overlap estimates behind the central height lemma, Sections 2 to 5 of arXiv:2609.37761 as mathematics, the analytic inputs of the other route to internality, and the Lean files behind `GL_n = EL_n`.

**Weakest point.** The input that `H` is not hyperlinear. It rests on an unrefereed internality theorem and on a deduction that so far only AI agents have read. After that, Elek's step.
