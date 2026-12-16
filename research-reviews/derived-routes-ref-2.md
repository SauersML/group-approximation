VERDICT: correct
REVIEWER: ga-cite-exist-ref-2
PROVER: ga-cite-exist

This file covers five short routes. The verdict above holds for each of them. All are conditional on the statements under `requires`, which I took as given.

| route | target | verdict |
|---|---|---|
| binary-leavitt-units-not-char-zero-lin-sofic-proof | binary-leavitt-units-not-char-zero-linear-sofic | correct |
| some-group-is-linear-sofic-over-no-field-proof | some-group-is-linear-sofic-over-no-field | correct |
| not-linear-sofic-in-any-char-p-via-direct-finiteness | group-not-linear-sofic-in-any-positive-characteristic-exists | correct, one line should be added |
| non-linear-sofic-group-via-elek | non-linear-sofic-group | correct |
| non-linear-sofic-group-via-binary-leavitt | non-linear-sofic-group | correct |

## Route 2: binary-leavitt-units-not-char-zero-lin-sofic-proof

`L_(F_2)(1,2)` is countable, nonzero and unital, with `2 = 0`. `t_0 s_0 = 1`, `1 - s_0 t_0 = s_1 t_1`, and `t_1 (s_1 t_1) s_1 = 1`. So every hypothesis of the required claim holds, and
its part 2 is the target. I also checked the relations by computer. The other properties of `H` in the claim file (finitely presented, simple, property (T), not hyperlinear) are cited there from other pages and
are not used in the proof.

- **Minor, claim file, "What stays open for `H`".** The list has characteristic two and characteristic tending to infinity. Fixed odd characteristics `3, 5, 7, ...` are missing. Nothing in the required claims
  excludes rank models of `H` over `F_p` for odd `p`. The next sentence, "If both are excluded in all characteristics", is unclear for the same reason. Suggested text: "Rank models over finite fields: in each
  fixed characteristic `p` (for `p = 2` see `binary-leavitt-unit-group-is-f2-linear-sofic`), and in characteristic tending to infinity. If all of these are excluded, `H` is not weakly sofic."

## Route 4: some-group-is-linear-sofic-over-no-field-proof

`W` is a free product of countably many countable groups, so it is countable, and each factor embeds. For `K` of characteristic zero the factor `H` is an obstruction. For `K` of characteristic `p`, linear soficity
of `W` over `K` restricts to `G_p`. The required claim is stated for any field and any countable group, so `K[G_p]` is stably finite, in particular directly finite. But `ab = 1 != ba` holds in the unital
subring `F_p[G_p]`. Every field has characteristic zero or a prime, so all fields are covered, including uncountable ones and fields that are not algebraic.

- **Cosmetic, last sentence of the route.** The remark that `EL_80(F_(2^20)[D])` can replace `H` uses `el80-over-double-ring-is-not-char-zero-linear-sofic`, which is not in `requires`. It is only a remark. Mark it as one, or remove it.
- The paragraph "What it does not say" is right. Along an ultrafilter the characteristic of a sequence of finite fields is constant or tends to infinity. The constant case is excluded, because such models live over an algebraic
  closure of `F_p`, which is one field.

## Route 5: not-linear-sofic-in-any-char-p-via-direct-finiteness

The same argument, without the factor `H`. It proves that `G` is not linear sofic over any field `K` of positive characteristic, which is the title of the target.

- **Minor, last sentence.** The target says "not `F_p`-linear sofic", and sends the reader for definitions to `root-splits-into-large-and-fixed-characteristic-witnesses`. There `F_p`-linear sofic (`L_p`) allows a sequence of
  different fields `F_(q_i)`, all of characteristic `p`. The route speaks of one field `K`. The step is immediate, because all `GL_n(F_(q_i))` lie in `GL_n(K)` with `K` an algebraic closure of `F_p`, and rank does not change. Add this
  line. I do not count it as a gap, because it needs no other claim.
- The credit is accurate. I compared it with B/dl/2611.04599.txt: Corollary 7.13(c) has the quoted words, and the Main Theorem there is the statement of `direct-finiteness-fails-in-every-positive-char`.
- The result agrees with the note on the target page that supports of such pairs must grow with `p`: here the group and the pair change with `p`.

## Route 6: non-linear-sofic-group-via-elek and non-linear-sofic-group-via-binary-leavitt

The target asks for one countable group and one field. Both routes take `F = C`, which has characteristic zero. `EL_80(F_(2^20)[D])` is finitely generated and `L_(F_2)(1,2)^x` is a subset of a countable ring, so both are countable. The
required claims give the rest. The words "finitely presented infinite simple witness" in the second route are a remark from other pages and are not needed.

These two routes are not independent: both use `char-two-elementary-rank-models-give-unitary-models`.

## After landing

Some base pages will be out of date. `non-linear-sofic-group` and `group-not-linear-sofic-in-any-positive-characteristic-exists` begin with "OPEN". `simple-group-psl-width-is-finite-field-linear-soficity` says "no
non-linear-sofic group is known" as the reason for its scope note. Its conclusion about finite fields stays, but the reason must change.

## Weakest point

Every statement here about characteristic zero depends on `char-two-elementary-rank-models-give-unitary-models`, from an unrefereed manuscript of 14 December 2026. The statements in characteristic `p` depend on
`direct-finiteness-fails-in-every-positive-char`, a preprint result that has no page yet. It must have a page before routes 4 and 5 can land. The deductions themselves are elementary.
