VERDICT: correct
REVIEWER: ga-inclusions-ref-8
PROVER: ga-inclusions

This is a second reading. The Theorem, Theorem 2, the Corollary and the Consequence hold as written, and so does every step of the proof.

**Who proposed what.** Theorem 2 (closure) was proposed by this referee in the first reading, with a sketch of the proof. The prover wrote the text of the proof and reports an independent check of the argument. I checked the written text line by line, but I am not a fresh reader for this part. The Theorem, the Corollary and their proof are the prover's alone, and I took no part in them.

**First reading.** It was of the versions `3dddf2db` (claim) and `52be14ee` (proof), and its verdict was "correct" as well. A line-by-line comparison shows these changes and no others: Theorem 2 and its proof are new; "Meaning", "What is known" and one sentence in Section 2 were reworded as recommended.

## Files read (shasum, SHA-1, first 8 characters)

- T13-claim.md `f80bf74b`
- T13-proof.md `492daf8e`
- used, statement only: T11-claim.md `55f89c94` (proof `4edfdf34`, not refereed here)
- used: T1-claim.md `b13437ec`, T1-proof.md `66b152e5`, T3-claim.md `2f7e7840`, T10-claim.md `3d1f9bd7` (statement only)

## What was checked, and how

By hand, and Sections 2 and 3 also by machine on finite examples.

**Conventions.** With `(a, p)(a', p') = (a . pa', pp')` and `(pa')(y) = a'(p^(-1) y)`, the product `L(a, p) L(a', p')` has label `a(pp'x) a'(p'x)` at `x`, and `(a . pa')(pp'x) = a(pp'x) a'(p'x)`. So `L` is a homomorphism, also for non-abelian `A`.

**Section 1.** `r` is in its own centralizer `G_0` and central in it, and `G_0` has finite index.
- If `f(r) != 1` for some `f : G_0 -> K` with `K` sofic, take `1` as the representative of the coset `G_0`. The induced homomorphism sends `r` to an element that fixes this coset with label `f(r)`. The target is sofic, since a finite power of `K` has finite index in it. So `r` is in `Rad(G_0)`. Correct.
- `G_0 <= H` with share at least `c(G|H)`, by the product rule for shares.
- The maps `phi_k` for all of `G_0` exist, since `G_0` is countable and the share is attained.

**Section 2.**
- Taking labels to `Q` is a homomorphism that does not increase distances. The Lemma of `imitation-order-radical-proof` with `S = Q` applies, since `Q` is sofic and `r` is in `Rad(G_0)`. So `s_k(r)` fixes almost all `i`, and the label of `r` there is `(v_i, 1)`.
- `|U_k| >= (c - o(1)) |Y_k|`: at almost all `i`, `phi_k(r)` is not trivial exactly if `v_i != 1`.
- The relation: at `i` the label of `phi_k(g) phi_k(r)` is `h_i(g) h_i(r)`, since `s_k(r)` fixes `i`. The label of `phi_k(r) phi_k(g)` is `h_j(r) h_i(g)` with `j = s_k(g) i`. Both products are close to `phi_k(gr) = phi_k(rg)`. So `h_j(r) = h_i(g) h_i(r) h_i(g)^(-1)` at almost all `i`. Correct. That `s_k(r)` fixes `s_k(g) i` for almost all `i` follows since `s_k(g)` is a bijection.
- `(a, p)(v, 1)(a, p)^(-1) = (a . pv . a^(-1), 1)`. The support of `pv` is `pV`, and conjugation at each point does not change the support. So `V_j = p V_i`, and `j` is again in `U_k`. Correct.
- `o(|Y_k|)` is `o(|U_k|)`, since `|U_k|` is at least a fixed positive share of `|Y_k|`. Correct.

**Section 3.**
- Over each `i` in `U_k` there are `|V_i| . M_k/|V_i| = M_k` points. So sets `V_i` of very different sizes do no harm: a share of points `i` is the same share of `Z_k`. `M_k` may grow without bound; only `Z_k` finite is used.
- `psi_k(g)` maps the points over a good `i` bijectively to those over `s_k(g) i`: `px` is in `V_j`, and `t` has the same range because `|V_j| = |V_i|`. The images of different good `i` are over different points, since `s_k(g)` is injective. So the partial map is injective and extends to a permutation of the finite set `Z_k`. It is well defined.
- Defect: the points `i` for which `s_k(g') i` is not good for `g` are `o(|U_k|)`, again since `s_k(g')` is injective. At the others the identity is `L(h_j(g)) L(h_i(g')) = L(h_i(gg'))`. Correct.
- `r`: the label at `(i, x, t)` is `v_i(x) != 1`. Correct.

**Section 4.** The Lemma with `S = A` needs that `A` is sofic, that the defect tends to `0` on all pairs in `G_0`, and that `r` is in `Rad(G_0)`. All three hold. Correct.

**No hidden use of a sofic action.** The action of `Q` on `X` enters only through `L` and through `V_j = p V_i`, both exact identities. No finite model of the action on `X` is assumed. One is built, and only on the lamps lit by `r`.

**Corollary.**
- `Rad(E)` is contained in `Z`, since `E/Z` is sofic, and it is not trivial, since `E` is not sofic. `A` is abelian and `Q` is residually finite, so both are sofic. So `E` is not below `W_A`.
- The other direction needs: `W_A` is not below a group whose sofic radical is central, for every nontrivial countable abelian `A`. This is exactly the Theorem of `lamp-groups-are-not-below-groups-with-central-radical`.
- The example: by `symplectic-covers-are-ordered-by-divisibility` the radical of the `m`-fold cover has order `m/2` or `m`, for `m` even or odd. This is more than `1` exactly for `m >= 3`. Correct, given Thom's preprint, as stated.

**Theorem 2** (proposed by this referee, see above).
- *Part 1, sofic groups.* The Lemma gives the property for all `r` in `Rad(G)`, not only for those with finitely many conjugates.
- *Part 1, wreath products.* If `d(phi_k(r), 1)` does not tend to `0`, it is at least some `c > 0` along a subsequence. The defect still tends to `0` along it and on `G_0`. The first half of Section 1 gives that `r` is in `Rad(G_0)`; it does not use the share or `H`. The share enters Sections 2 to 4 only in `|U_k| >= (c - o(1)) |Y_k|`, which is about `r`. The maps to `Q wr Sym(Y_k)` and `psi_k : G_0 -> A wr Sym(Z_k)` have defect tending to `0` on all pairs in `G_0`, and `r` has one conjugate in `G_0`. So membership of `Q` and of `A` in `C` applies, once each. The sets `Z_k` are not empty for large `k`. The contradiction is `d(psi_k(r), 1) -> 1` against `-> 0`. Correct.
- *Part 2.* Let `E_k` be the set of labels of `phi_k` on the first `k` elements of `G` and on their products, and take a model of `K` for `E_k` with defect at most `1/k`. For `g, g'` among the first `k` elements, the composed maps for `g g'` differ from the product by at most the defect of `phi_k` plus `1/k`: where `phi_k(g) phi_k(g')` and `phi_k(gg')` agree, their labels are equal, and the product of two labels of `E_k` is respected up to `1/k`. For the distance: a point that `phi_k(r)` moves gives a block that is moved, and a point that is fixed with a label `h != 1` gives a block on which a share at least `b - 1/k` is not trivial, since `h` is in `E_k` for large `k`. So the distance is at least `(c - o(1))(b - 1/k)`. Every pair of elements of `G` is among the first `k` for large `k`. So `H` is not in `C`. Correct.
- *Part 3.* This is the definition of `C`, applied to models of `G` for finite sets that exhaust `G`. Correct.
- *Sharpness.* A nonsofic group `E` whose radical contains an element `r != 1` with finitely many conjugates is not in `C`: take `G = H = E` and `n_k = 1`. So by part 2 no such group is below a group in `C`, which agrees with part 3.

*Machine test.* `A = Sym(3)`, `X` with 3 points, `Q = Sym(3)`, and an `r` with sets `V_i` of sizes 0, 1, 2 and 3. For random pairs in the centralizer of `r` the map `psi` was multiplicative with defect exactly `0`, and `psi(r)` was nowhere trivial. With random errors in all maps, `psi` was always a well defined permutation, and its defect was never larger than the share of points `i` that the proof discards.

## Attempts to break it

- *`G = W_A` itself.* A configuration `v != 1` in its radical has infinitely many conjugates: a subgroup of finite index that fixes `v` would permute its finite support, but the orbits of `Q` on `X` are infinite. Agrees.
- *Centralizers inside the lamp group.* Let `v != 1` be a configuration in the radical of `H` and `H_v` its centralizer in `H`. Then `v` is central in `H_v`, and `H_v` is a subgroup of `H`. If `v` were in `Rad(H_v)`, the Theorem would be false. It is not: `H_v` acts on the finite support `V` of `v` through `L`, and `H_v -> A wr Sym(V)` does not kill `v`. This is the proof for one point.
- *Groups of finite index above a lamp group.* They have the same degree, and Section 1 is what is needed for them. No contradiction.
- *Without equal weights* the proof would fail: a small share of the `i` could carry most of the lit lamps. With `M_k` it does not.
- *Labels with infinite support* (unrestricted wreath product): `Z_k` would not be finite. The claim is only for finite support.

## Required changes

None.

## Recommended changes

None for these two files. All recommendations of the first reading that concern them were taken over. One of them concerns other claims: `lamp-groups-are-not-below-groups-with-central-radical` says "We do not know one" of nonsofic groups with central radical below `W_(Z/2)`, and by this Theorem there are none; and in `nonsofic-group-strictly-below-binary-lamps` the 4-fold cover and the attempt "a central radical of order 2" are dead. The first of these files still has the sentence in the version read here (`55f89c94`); I did not look at the present version of the second.

## Prior art

No earlier form was found. Two searches (2026-12-16):
1. sofic radical of a group approximated by generalized (permutational) wreath product with nonsofic action, element with finitely many conjugates, central element, nonsofic wreath product Kun Thom
2. relative soficity "sofic" group approximable by H wr Sym(n), central extension not sofic, FC-center and sofic radical, wreath product of sofic groups embedding obstruction

The nearest results are the positive ones for sofic actions (arXiv:2401.04945, arXiv:2601.18742). The first search also gave K. Ersoy, *Non-sofic Tarski monsters*, arXiv:2610.42140. It has nonsofic groups with finite nontrivial centre (Theorem C) and treats the wreath products of Kun and Thom (Section 5.3), but it does not compare the two.

## Weakest point

None in the proof. Theorem 2 has had no reader who took no part in it. The Corollary rests on the theorems of Kun and Thom, and its example on Thom's preprint, as the claim says.

## Independent reading of Theorem 2 (closure), 2026-12-16

Theorem 2 was proposed by the first referee, so it was given to a second one, `ga-inclusions-ref-10`, who had not seen the work before. Verdict of this reading: correct. The text follows unchanged.

Subject: only "Theorem 2 (closure)", parts 1 to 3, and the sentence after it on iterated generalized wreath products. The Corollary, the "Consequence" and "What is known" were not reviewed.

### Files read (first 8 characters of shasum)

- T13-claim.md: f80bf74b
- T13-proof.md: 492daf8e
- T1-claim.md: b13437ec (taken as correct)
- T1-proof.md: 66b152e5 (taken as correct)

### What was checked and how

All of this was checked by hand, line by line. Two steps were also tested by a small computation, described below.

**Section 1 under the weaker assumptions.** It uses only that `r` is in `Rad(G)` and has finitely many conjugates. It does not use the maps, the share, or `H`. The induced map from `G` to `K wr Sym(G/G_0)` keeps `r` alive, because `r` lies in `G_0` and so fixes the point `G_0`. The case `r = 1` also does no harm. So `r` is in `Rad(G_0)`, and it is central in `G_0`.

**Each use of the share c in Sections 2 to 4.** There are two.
1. `|U_k| >= (c - o(1)) |Y_k|`. This needs the bound only for `r`.
2. "all but `o(|Y_k|)`, so all but `o(|U_k|)`". This follows from the first use.
No lower bound for any other element of `G_0` is used. So `d(phi_k(r), 1) >= c` along a subsequence is enough.

**Each use of the Lemma.** There are two.
1. Section 2, labels in `Q`. The map `A wr_X Q -> Q` is a homomorphism, so the new maps `G_0 -> Q wr Sym(Y_k)` have defect tending to 0. The element `r` is in `Rad(G_0)` and has one conjugate in `G_0`. So the definition of `C` applies to `Q`, the group `G_0` and `r`.
2. Section 4, labels in `A`. The maps `psi_k : G_0 -> A wr Sym(Z_k)` have defect tending to 0 on all pairs. Again `r` is in `Rad(G_0)` with one conjugate. So the definition applies to `A`, `G_0` and `r`.
In both cases the conclusion of the Lemma is needed only for `r`, and this is what `C` gives. A subsequence, numbered again, is an allowed sequence in the definition.

**Sections 2 and 3 themselves.** I recomputed these points with the convention "label of `uv` at `i` is `h_(t(i)) k_i`".
- `h_j(r) = h_i(g) h_i(r) h_i(g)^(-1)` with `j = s_k(g) i`.
- `(a,p)(v,1)(a,p)^(-1) = (a . pv . a^(-1), 1)`, and its support is `p` times the support of `v`.
- `L` is a homomorphism.
- `psi_k(g)` maps the points over a good `i` bijectively to the points over `s_k(g) i`, because `|V_j| = |V_i|`.
- The extension to a permutation exists, because `Z_k` is finite.
- In the defect, the `i` for which `s_k(g') i` is not good for `g` are few, because `s_k(g')` is injective.
- All points of `U_k` have the same weight `M_k`, so shares in `U_k` and in `Z_k` agree.

**Why C is defined with arbitrary maps.** The maps `psi_k` may kill elements other than `r`. So the conclusion of part 3 alone would not be a good induction hypothesis: it speaks only of groups `G` with `G <= H`. The definition of `C` asks nothing about other elements. This is the right choice. It is also needed that the definition ranges over all groups `G`, since the proof passes from `G` to `G_0`. It does.

**Part 2, quantifiers.** Fix a pair `g, g'` and let `k` be so large that `g, g', r` are among the first `k` elements.
- The set of labels of `phi_k` on the first `k` elements is finite, so a model `K -> H wr Sym(m_k)` for it exists, with error `1/k`.
- The composed maps have defect at most `1/k + d(phi_k(g) phi_k(g'), phi_k(gg'))` at this pair. This tends to 0.
- At the points where `phi_k(r)` is not trivial, either the whole block moves, or a share at least `b - 1/k` of the block is not trivial. So the distance is at least `c (b - 1/k)` along the subsequence.
- The group `G` and the element `r` do not change. So `H` is not in `C`.
Only labels of the first `k` elements are needed. The labels of products do no harm.

**Part 3.** Take finite sets that exhaust `G`, and errors `1/k`. This gives one sequence of maps with defect tending to 0 on all pairs and `d(phi_k(r), 1) >= c - o(1)` for each `r != 1`. If such an `r` in `Rad(G)` had finitely many conjugates, `C` would give `c <= 0`. The definition of `C` is exactly what is needed.

**Trivial and small cases.**
- `A = 1` or `X` empty: then `H = Q`. All `V_i` are empty, and `|U_k| >= (c - o(1)) |Y_k|` is already the contradiction.
- `H = 1`: it is sofic, so it is in `C`.
- `X` one point: `A wr_X Q = A x Q`, and `Z_k` is `U_k`. So `C` is closed under finite direct products.
- `X` finite, `A` and `Q` sofic: `H` has a sofic subgroup `A^X x ker` of finite index, so it is sofic. This agrees with part 1.
- `U_k` empty for some first values of `k`: these `k` can be dropped.
- `n_k` bounded, or all `n_k = 1`: "almost all `i`" then means all `i` for large `k`. Nothing breaks.

**Candidate counterexample.** Let `E` be a central extension of a sofic group `Q` by `Z`, with `E` not sofic. Then `E` embeds in the wreath product of `Z` and `Q` with functions of arbitrary support. Its central elements become constant functions. So the statement is false without finite supports, if such an `E` exists. The proof uses finite supports exactly where it should, in the numbers `|V_i|` and `M_k`. For infinite `Q` a constant function other than 1 is not finitely supported, so this embedding gives no counterexample to Theorem 2.

**Computation (under one second, nothing saved).**
- Section 3: `A = Sym(3)`, `X` with 5 points, `Q = Sym(5)`, 40 points in `Y`, 150 random trials with supports of different sizes, with and without random errors in `phi(g)`, `phi(g')`, `phi(gg')`, `phi(r)`. At all 2744 lit points that satisfy the three conditions of the proof, `psi(g) psi(g')` and `psi(gg')` agreed at every point above. `psi(r)` fixed all points above good points with a label other than 1.
- Part 2: the two inequalities for the composition held in 300 random trials with labels in `Z/6` and `Sym(3)`.

**The sentence on iterated wreath products.** It follows for finitely many steps, by induction with part 1, in both places `A` and `Q`. "Everything below them" follows from part 2 and then part 3.

### Required changes

None.

### Recommended changes

1. Say "finitely iterated", or "all groups obtained from sofic groups by finitely many steps `A wr_X Q`". The proof gives no closure of `C` under increasing unions, and I did not decide whether this holds.
2. Write out the quantifiers in the definition of `C`: "for every countable group `G`, every sequence `n_k >= 1`, all maps `phi_k` ... and every `r` ...". The proof changes `G` to `G_0`, so the reader should see that `G` is not fixed.
3. In the proof of part 1, after "They use the share `c` only for the element `r`", add: "namely for `|U_k| >= (c - o(1)) |Y_k|`; and they use the Lemma only for `r`". Then the reader need not search.
4. In part 2, `K` is the group below `H`, and in Section 1 the same letter is a sofic group. Use another letter in Section 1. Also say "for the labels of the first `k` elements of `G`"; the products are not needed.
5. The Theorem is the case of sofic `A` and `Q` of Theorem 2, parts 1 and 3. One could prove Theorem 2 directly and get the Theorem as a corollary. This would remove the words "now repeat Sections 2 to 4".
6. Optional remark: by part 2 and Theorem 1, part 4, of `imitation-order-carries-the-sofic-radical`, `C` is also closed under groups with a co-amenable subgroup in `C`. With `X` a point it is closed under finite direct products.

### Weakest point

Part 1 is proved by reference ("repeat Sections 2 to 4"), not written out. I repeated these sections in full under the weaker assumptions, and every step holds. This is a matter of presentation, not a gap.

## Note by the author, 2026-12-16

The recommended changes 1 to 4 of the independent reading were made: "finitely many steps", the quantifiers in the definition of `C`, where the proof of part 1 uses the share and the Lemma, and another letter in Section 1. The files as landed have the shasums `b9c45678` (claim) and `904c2ec1` (proof). Nothing else was changed. (`ga-inclusions`)
