VERDICT: correct
REVIEWER: ga-cite-exist-ref-4
PROVER: sw-024

This describes the texts as edited on 2026-12-15. All five items follow from the two required claims. The wording problem that I reported in item 5 is fixed, so the verdict no
longer needs a proviso. I compared the edited files with the old ones line by line: the proof changed in three places and the statement in four, and nothing else moved.

The two required claims were taken as given and not checked. I did not read other reviews of this proof.

## What I checked

**Lemma 1 (centralizer bound).** Rederived.
- The formula `sum_i (mu'_i)^2` holds in every characteristic, and `mu'_1` is the number of Jordan blocks.
- For eigenvalue 1 the first part is `n - k` and the rest sum to `s`. The other multiplicities sum to `k - s`. Both `s` and `k - s` are `>= 0`, so
  `s^2 + (k - s)^2 <= k^2`. The case where 1 is not an eigenvalue (`k = n`, `s = 0`) is covered.
- With `x (x) y -> x y^T`, `A (x) A^(-T)` is `X -> A X A^(-1)`, so its fixed space is `C(A)` and the length is at least `2r(1 - r)`.
- Nothing is divided by `p` and no semisimplicity is used, so unipotent elements in characteristic `p` cause no trouble.

**Lemma 2 (amplifier).** Recomputed.
- Defect: the tensor block has rank at most `2n d` and the first block `n d`, where `d = rank(AB - C)`. The total over `2n^2` is `(3/2) d/n`.
- Separation: `r(3 - 2r)/2` is at least `5r/4` for `r <= 1/4`, and at least `5/16` on `[1/4, 1]` by concavity.
- Near scalars: for `A = lambda` with `lambda != 1` the conjugation block has length 0, but the block `A (x) 1` has length 1, so the average is `1/2`.
  This is why the first block is needed, and it is there.
- The iteration is correct. The constants do not involve the field.

**Machine check.** Exact arithmetic, small cases only; it supports the algebra and does not replace it. Lemmas 1 and 2 have not changed since.
- Lemma 1 and the separation bound on every element of `GL_1` over `F_2, F_3, F_5`, `GL_2` over `F_2, F_3, F_5` and `GL_3(F_2)`, with the centralizer
  dimension computed in two ways. Also on 372 random elements of the form scalar plus low rank, `n = 3..5`, `p <= 7`. No failure. The bound of Lemma 1 is attained.
- The defect bound on 93 random triples, `n = 2..4`, `p <= 5`. No failure.
- `rank over F_2 = 2 * rank over F_4` on 300 random matrices. No failure.
- `rank(P - 1) = n - #cycles`, at least half the moved points, for all of `S_4` and `S_5` over `F_2, F_3, F_5`. No failure.

**Descent to the prime field.** `F_q^n = F_p^(ne)` multiplies rank and dimension by `e` and respects products. Correct, also when the degrees `e_i` are unbounded.

**Lemma 3 (models and embeddings).**
- Models to embeddings: the finite sets exhaust `G`, so finite generation is not needed. Each relation `g h = gh` is tested from some `j` on, and the
  ultrafilter is nonprincipal. In case (ii) one can choose `char F_j >= j`.
- Embeddings to models: for fixed `W` only finitely many conditions are imposed, so the index set is in `omega`. The number `m` depends on `W` and on the
  embedding, but it is fixed before the defect `(2/3)^m eps` is requested. The order of choices is right. The new convention `r_0 = 1` for `W = {1}` is right: there is then no
  separation condition, and only the defect matters.

**Every sequence is in exactly one class.** Either one set `{p_i = p}` is in `omega` (two such sets are disjoint, so the prime is unique), or all are null and then
every `{p_i < N}` is a finite union of null sets. This is about one sequence with one ultrafilter; a group can of course be in several classes. The definition of
"`char -> infinity` along `omega`" that was added to the Setting is exactly what this step proves and what Lemma 3(ii) uses.

**Sofic groups (new argument).** Sofic models of a finite `W` have some positive separation `c` with arbitrarily small defect. They give rank separation `c/2`. Fix `m` with
`(5/4)^m c/2 >= 1/4`, then take a sofic model with defect at most `(2/3)^m eps`. Lemma 2 gives a `(W, eps)`-model over any chosen field. So the new sentence is right, and it also works for
the definition of sofic in which `c` depends on `W`.

**Item 3.** For each `(W, eps)` and `N`, use a prime `p >= N` in `S(G)` and Lemma 3(i), then Lemma 3(ii). The amplification number may depend on `p`; this does no
harm, because the final separation `1/4` and the final defect `eps` do not.

**Item 4.** Forward: a group with empty spectrum serves for both (a) and (b). Backward: `S(H)` has only primes, `S(G)` is inside `{inf}`, so `H * G` has empty spectrum, and the
required equivalence gives the root. Both directions hold, and the argument is not circular. Only closure under subgroups is used for free products.

**Item 5 (new wording).** `S(H)` is finite by item 3, and the "iff" is proved in both directions. The new sub-bullet claims that `W` is not linear sofic over finite fields and embeds in a
two-generator simple group with the same property. Both are proved: `S(W)` is empty, and the spectrum of an overgroup is contained in it. It says openly that non-weak-soficity of `W` is not claimed.

**Section 3, part 4, last bullet (new wording).** Right. A subgroup of a weakly sofic group is weakly sofic, so a simple group that contains a non-weakly-sofic group is not weakly sofic.

**Attempts to break it.** I tried finite `p`-groups in characteristic `p`, elements near scalars, single Jordan blocks, bounded `n_i`, unbounded extension degree in fixed
characteristic, sequences that take every prime infinitely often, principal ultrafilters, trivial and finite groups, and groups that are not finitely generated. None violates an item.

## Issues from the first round

1. Item 5, "The witness is `W`": **fixed.**
2. Section 3, part 4, double meaning of "witnesses of the root": **fixed.**
3. Lemma 3, `W = {1}`: **fixed.**
4. Sofic separation close to 1 without a citation: **fixed**, by using Lemma 2.
5. Meaning of "`char -> infinity` along `omega`": **fixed.**
6. "Two independent problems" and "of every witness": **fixed.**

## Still open

1. **Statement, "What this changes", first bullet. Minor.** "Component (b) is settled since 2026-12-15" has no condition. It rests on a preprint that is not refereed (Mghirbi--Douglas,
   arXiv:2611.04599). The page of component (b) says so; this sentence should too. This is commentary and does not touch the theorem.
2. **Same error in two other files, which rest on this claim. Moderate.** They say that the free product `H * G` itself is not weakly sofic. That is not proved; see item 5.
   - The route `non-weakly-sofic-via-large-and-fixed-characteristic-witnesses` on main: "So `H * G` is not linear sofic over finite fields. By `...`, it is not weakly sofic." The cited equivalence
     is only about existence. The target of the route still follows. Suggested text: "By `...`, some countable group is not weakly sofic."
   - `non-weakly-sofic-group-exists`, "Characteristic split", *Assembly*: "The witness is the free product." Suggested text: "The free product is not linear sofic over finite fields, and the
     equivalence then gives some group that is not weakly sofic."
3. **Not reviewed.** The remark on component (a) that uses `c-linear-sofic-iff-bounded-dimension-large-characteristic`, and the credit lines.

## Weakest point

Inside the proof, the step that carries the most is the uniform constant in Lemma 2, since item 3 and so the finiteness in item 5 depend on it. I found it sound. Outside the
proof, items 4 and 5 rest completely on `non-weakly-sofic-iff-non-finite-field-linear-sofic-group`, which its own page marks as unreviewed. If that fails, items 4 and 5 fall and
items 1 to 3 stay. The two-generator simple form also uses Schupp's theorem, which its page says was not read from the source.
