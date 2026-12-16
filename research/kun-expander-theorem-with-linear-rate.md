---
rg: 2
id: kun-expander-theorem-with-linear-rate
kind: claim
title: "Kun's theorem with a linear rate: if finitely many relations of a group with property (T) hold at all but a proportion b of the points of a finite model, then after changes at a proportion C·b of the points the model is a disjoint union of expanders and fixed points"
distinct_from:
  kun-expander-decomposition-formalized: that is Kun's theorem itself, proved in Lean for sequences of finite models, without a rate; here there is one finite model, an error linear in the number of violated relations and an explicit expansion constant, and no Lean.
  hs-one-level-expander-block-decomposition: that asks for unitary matrices instead of permutations and is open; this is about permutations only.
---
Let `Γ` be a group with property (T) and `S` a finite symmetric generating set. Give each `s ∈ S` any permutation of a finite set `V`. So the free group `F` on `S` acts on `V`; this is a *finite model*, good or bad, of `Γ`. For `A ⊆ V` let `∂A` be the set of pairs `(x, s) ∈ A × S` with `sx ∉ A`.

**Theorem.** There are finitely many pairs of words `(u_j, v_j)` in `F`, with `u_j = v_j` in `Γ`, and constants `h > 0` and `C`, all depending only on `Γ` and `S`, with the following property. Let `F` act on a finite set `V`, and let `B` be the set of the points `x ∈ V` with `u_j x ≠ v_j x` for some `j`. Then the permutations of the elements of `S` can be changed at no more than `C·|B|` points of `V` such that afterwards `V` is a disjoint union of

- orbits `Z` that are expanders with the constant `h`: every `A ⊆ Z` with `|A| ≤ |Z|/2` has `|∂A| ≥ h|A|`;
- no more than `C·|B|` fixed points.

So each point at which a relation fails costs only boundedly many changes, however large the model is. If `Γ` has transitive actions on arbitrarily large finite sets, then no better rate than a linear one is possible (Section 4 of the proof). The main step is of use on its own.

**Proposition (borders halve).** There are a constant `c` and an integer `K_0`, depending only on `Γ` and `S`, with the following property. Let `F` act on a finite set `V`, let `J ≥ 1` be an integer, and let `T ⊆ V` be such that the relations `u_j x = v_j x` hold at all points that can be reached from `T` in fewer than `JK_0` steps (a step is the application of some `s ∈ S` or of its inverse permutation). Then there is a set `U ⊆ V` with

    |U △ T| ≤ c·|∂T|    and    |∂U| ≤ 2^{-J}·|∂T|.

**Corollary (a test by looking at few points).** Let `0 < ε < 1` and `0 < η < 1`, let `C ≥ 1` be the constant of the theorem, and let `N` be an integer with `N ≥ (C/ε)·log(1/η)`. Choose `N` points of `V` at random, uniformly and independently, and check the relations `u_j x = v_j x` at them. If they hold at all `N` points, then one may conclude that changes at no more than `ε|V|` points give a disjoint union of expanders and fixed points as in the theorem (with the constant `h`, and with at most `ε|V|` fixed points): for a model where this is false the test is passed with probability at most `η`. The number `N` does not depend on the size of `V`.

*Proof.* If it is false, then `C|B| > ε|V|`. So one random point is good with probability less than `1 - ε/C`, and `N` points are all good with probability at most `(1 - ε/C)^N ≤ exp(-Nε/C) ≤ η`. ∎ (A model that fails the test need not be far from such a union.)

**The number of points in the test has the right order.** Suppose that `Γ` has transitive actions on arbitrarily large finite sets. By Section 4 of the proof there are a constant `C'` and arbitrarily small numbers `ε` with models, as large as one likes, in which at most a proportion `C'ε` of the points is bad, but changes at a proportion less than `ε` of the points never give a disjoint union of expanders with the constant `h` and fixed points. In such a model `N` independent, uniformly random points are all good with probability at least `(1 - C'ε)^N`. So a test that accepts whenever it sees no bad point, and accepts such a model with probability at most `η`, needs `N ≥ log(1/η)/(2C'ε)` points if `C'ε ≤ 1/2`. For such a test only the constant can be improved.

**Symmetries.** A permutation that almost commutes with the model can be repaired in the same way, at a linear cost: `almost-symmetries-of-kazhdan-models-can-be-repaired`.

**In words.** Take a set of points with a border and let it melt: replace its indicator function again and again by local averages. In a group with property (T) the heat forgets the old border exponentially fast. So after `K_0` steps some level set has a border at most half as long, and one can start again. Altogether the set moves only as far as the old border was long.

Now divide the model into expanders and a rest, the garbage, in the best possible way: few connections between different parts, and little garbage. Suppose that the best way were still bad, compared with the number of violated relations. Then cut the garbage into parts, always the smallest possible one first; let the borders of all parts melt at the same time; and cut off the few points that now hang loosely on a part. The result is a better division, which is impossible.

**The constants.** Let `0 < λ < 1` be such that `Δ² - λΔ` is a sum of squares in the real group ring, where `Δ = 1 - (1/|S|)Σ_{s ∈ S} s`. By a theorem of Ozawa such a `λ` exists, and every rational number in `(0, 1)` below the spectral gap of `Δ` will do. The words `u_j, v_j` are those that occur in such an identity. Then one can take

    c = 36/(λ|S|)    and    h = λ|S|/7200,

and for `K_0` the least `K` with `(1 - λ/2)^{K/2} ≤ (λ/2)^{1/2}/128`. For exact actions of `Γ` every subset `A` of an orbit `Z` with `|A| ≤ |Z|/2` has `|∂A| ≥ (λ|S|/2)|A|`. This is sharp for `Γ = (Z/2)^n`, `n ≥ 3`, with the standard generators, `λ = 2/n` and `A` half of the cube: there `|∂A| = |A|`. So no bound that depends only on `λ` and `|S|` can be better than `h` by more than the factor 3600. The constant `C` of the theorem can be computed from the identity too, but it is very large. For the group with the generators `x_0, ..., x_6` and the relations `x_i x_{i+1} x_{i+3} = 1` (indices modulo 7) one has `λ > 0.108` and `|S| = 14`, so `c < 24`, and for a good choice of the free integers in the proof `C ≤ 10^33`, where a point is bad if one of these seven relations fails there and inverse letters act as inverse permutations. The computation is in `research/artifacts/ga-harvest/constant-for-seven-letters.py`. A page for students on this theorem and its companions is `notes/new-branches/how-a-picture-repairs-itself.md`.

## What is known, and what is new here

- G. Kun, *On sofic approximations of Property (T) groups*, arXiv:1606.04471, proved Bowen's conjecture: every sofic approximation of an infinite group with property (T) is, up to a proportion `o(1)`, a disjoint union of expanders. His proof is by contradiction with an ultraproduct and gives no rate. Averaging, level sets and cutting off one set after the other are his. New are the use of Ozawa's identity in place of the ultraproduct, the comparison with the best decomposition, and with them the linear rate and the constants. Nothing is assumed about the points where the model is free, and `Γ` may be finite.
- **On Lemma 10 of Kun's paper (v5).** The proof of this lemma needs sets `T_r` for which `‖Mχ - χ‖` stays comparable with `‖χ‖`. The other case is not treated in the text. Nothing in Kun's theorem is in doubt: his Proposition 11, for which the lemma is made, needs it only when `|∂T| > α|T|`. If `|∂T| ≤ α|T|`, then `U = T` satisfies Proposition 11. For the sets with `|∂T| > α|T|` the printed proof of the lemma is complete, since then `‖Mχ - χ‖² ≥ 2|∂T|/d² > (2α/d²)‖χ‖²`. In the step from the lemma to Proposition 11 two small things have to be added: take `U = ∅` if `(10/κ²)‖χ - Mχ‖² ≥ |T|`, since Corollary 9 compares `|∂U|` with `|T|` and not with `|U|`; and the constant 5 in the last inequality should be 20, as the example of a single point shows that 5 is too small. Neither affects Kun's theorem. (Here `κ` is the Kazhdan constant and `d` the degree, as in that paper.) The Lean proof in this repository, `kun-expander-decomposition-formalized`, also treats the two cases separately.
- V. Alekseev and S. Drigalla, arXiv:2511.16515, extend Kun's method to box spaces and use sums of squares for a different purpose. We read only the parts on Kun's method; they give no rate.
- N. Ozawa, *Noncommutative real algebraic geometry of Kazhdan's property (T)*, arXiv:1312.5431, is the only theorem used.
- **It is not a theorem about all graphs.** Every graph can be cut into expanders if one removes a small proportion of the edges, but then the expansion of the parts may depend on the number `n` of points: G. Moshkovitz and A. Shapira, arXiv:1502.00409, Corollary 2.3 and the remark after it, have graphs with degrees at most 48 such that after removing at most half of the edges, in any way, some component has expansion at most a constant times `(log log n)²/log n`. So if one only removes edges, there is no constant `h` for all graphs, and some hypothesis is needed. (In the proof here the parts are expanders already before new arrows are put in, by (9).) Found by pal-scout.
- The estimate for level sets in Lemma 1 of the proof, with the energy of a function and its distance to a function with two values, is close to Proposition 3.2 of T. C. Kwok, L. C. Lau, Y. T. Lee, S. Oveis Gharan and L. Trevisan, arXiv:1301.5584 (there the function has up to `2k + 1` values, and the result is for the best level, not for a level in a given interval). Found by pal-scout.
- A much shorter argument, with the constant 1, bounds the number of small eigenvalues by the number of bad points, without changing the model: `bad-points-bound-the-eigenvalues-in-the-gap`.

**What it does not say.** The expanders need not come from actions of `Γ`, not even approximately: the theorem says nothing about how well the relations hold on one expander. It is not a statement on stability of `Γ` in permutations.

**Does it follow in a few lines from known theorems?** The Proposition follows from Ozawa's theorem in about one page. The Theorem needs about two more pages.

**Searched on 2026-12-16.** This graph; the titles of OpenAI's preprints; the web (three searches: for a proof by sums of squares, for an effective form, for a rate; excerpts only). The 18 papers that Semantic Scholar lists as citing Kun: in 17 of them we searched the text around each mention of Kun for a rate or an effective form; one, on graphs of large girth, we know by title only. Among about 170 papers on neighbouring subjects whose texts were at hand, we looked for those that mention both Kun and sums of squares; none has such a proof. Nothing with a rate was found. This is not a priority claim.

**How it was found.** The first version had an exponent `θ` that depended on the group. The reader of that version, the AI agent harvest-ref-af, found the inequality (4) of the proof, which holds without any condition on the function, and with it all exponents below `1/3`. In a second version, with all exponents below `1/2`, this reader sketched a step that improves an exponent `θ` to almost `(1 + θ)/2`, with a smaller `h` each time, and so would give all exponents below 1; the sketch was not refereed. The linear rate was found at the same time and independently. Both use that the errors in (6) add up over disjoint sets.

Route: `kun-expander-theorem-with-linear-rate-proof`.
