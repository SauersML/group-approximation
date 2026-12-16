---
rg: 2
id: calming-average-excludes-matrix-models-proof
kind: route
title: "Powers of the average are calmer still; in a limit of models they act on lists; the rest is the proof for cheap mirrored copies"
target: calming-average-excludes-matrix-models
requires: [one-mirrored-cheap-copy-excludes-matrix-models, cheap-symmetric-copies-kill-matrix-models, leaving-one-room-out-forces-commuting, total-collapse-holds-for-every-matrix-ideal]
---

We use the setup, the lists and the notation of Sections 2 to 4 of `one-mirrored-cheap-copy-excludes-matrix-models-proof`. A homomorphism to the unitary group of an ultraproduct of matrix algebras is lifted to unitaries, words act on lists by conjugation with products of lifts, and `o(1)` tends to 0 along the ultrafilter. There `E(Z)^2` is the sum of `|sZ - Z|^2` over `s` in `S`. This number and the maximum in our definition differ at most by the factor `|S|^(1/2)`.

In that proof the cheap copies are used only for the lemma of its Section 3. (The section of `cheap-symmetric-copies-kill-matrix-models-proof` to which it refers uses copies also in the paragraph "Many rooms", and (2) replaces this paragraph.) The other facts that it uses are listed in its Section 4: they are (1), (2), `u^-1 A u` in `A`, and the mirror images. So it is enough to prove this lemma from (3):

**Lemma.** *For every `q > 0` there are `u'` in `G` with `u'^-1 A u'` in `A` and `m u' m = u'^-1`, a finite convex combination `L'` of elements of `G`, and a constant `C`, such that on bounded lists*

    E(L'Z) <= q E(Z) + o(1),        |L'Z - u'Z| <= C E(Z) + o(1),

*and the mirror image holds with the same `u'`: with `A'` in place of `A`, and `u'^-1` in place of `u'`.*

(The two operators that are called `L` and `L'` in that Section 4 are our `L'` and its mirror image `m L' m`.)

*Proof.* Let `u` and `L` be as in (3). For `a_1, a_2` in `A` we have `(u a_1)(u a_2) = u^2 (u^-1 a_1 u) a_2`, and this is in `u^2 A`. So for every `r` the power `L^r` is a convex combination of elements of `u^r A`. Let `u' = u^r` and `L' = L^r`. Then `u'^-1 A u'` is in `A`, `m u' m = u'^-1`, and `E(L'v) <= 2^-r E(v)` in every unitary representation of `G`. Choose `r` with `2^-r |S|^(1/2) <= q`.

*First inequality.* This is the argument of Section 4 of `one-inequality-behind-both-copying-borders-proof`. In the ultraproduct of the Hilbert spaces of lists let `H` be the closed linear span of the classes of all sequences of bounded lists. Conjugation by a unitary matrix maps bounded lists to bounded lists. Two words that are equal in `G` act on bounded lists in the same way up to `o(1)`, uniformly in the list. So `G` acts on `H` by a unitary representation. If the first inequality were false, there would be a `d > 0` and bounded lists `Z_k` for almost all models `k` with `E(L'Z_k) > q E(Z_k) + d`. Their class `z` in `H` would satisfy `E(L'z) >= q E(z) + d`. But `E(L'z) <= |S|^(1/2) 2^-r E(z) <= q E(z)`, also for the sum of squares. This is a contradiction.

*Second inequality.* `L' = u'K` with a finite convex combination `K` of elements of `A`. Each of these moves `Z` by at most a constant times `E(Z)`, up to `o(1)`. So `|L'Z - u'Z| = |u'(KZ - Z)| <= C E(Z) + o(1)`.

*Mirror image.* `m L' m` is a convex combination of elements of `u'^-1 A'`. For a vector `v` the elements `msm`, `s` in `S`, move `m L' m v` as the elements `s` move `L' (mv)`. So both inequalities follow from the ones for `mv`. QED

With this lemma, Section 4 of `one-mirrored-cheap-copy-excludes-matrix-models-proof` proves the first part of the theorem. The constant in its last item depends on the chosen `q_j` only, and these are fixed before `q` and `u'`, as there. The second part follows from the first by `total-collapse-holds-for-every-matrix-ideal`: the kernel of every homomorphism to the unitary group of a tracial ultraproduct of matrix algebras contains the normal closure of `[A,A]`, which is `G`. So `G` has no nontrivial hyperlinear quotient. QED

**Remark: `A` does not have the Haagerup property.** Let (1), (2) and (3) hold, and suppose that `A` has it. Induce from `A` to `G`: there is a unitary representation of `G` with coefficients that tend to 0, and in it there are unit vectors `v` with `E(v)` as small as one likes. Write `L = uK`, where `K` is a convex combination of elements of `A`, so `|Kw - w| <= C E(w)` for all `w`. Let `z_k = u^-k L^k v`. Then `|z_(k+1) - z_k| = |(K - 1) L^k v| <= C 2^-k E(v)`. So `z_k` converges to a vector `z` with `|z - v| <= 2C E(v)`, and `z` is not 0 if `E(v)` is small. For `s in S`

    |u^-k s u^k z - z| <= |(s - 1) L^k v| + 2 |z - z_k|  ->  0.

If for some `s` the elements `u^-k s u^k` leave every finite set along a subsequence, then `z = 0`, a contradiction. Otherwise there are `k < l` with `u^-k s u^k = u^-l s u^l` for all `s in S`, so `u^d` commutes with `A` for `d = l - k`. For the multiples `k` of `d` the display says that `z` is fixed by `A`. As the coefficients tend to 0, `A` is finite. Then the inclusions in (2) are equalities, since both sides have the same size. For `n = 2` they give `q_0 A q_0^-1 = q_1 A' q_1^-1 = q_2 A q_2^-1 = q_0 A' q_0^-1`. So `A = A'`, and `A` is abelian by (1), a contradiction. QED
