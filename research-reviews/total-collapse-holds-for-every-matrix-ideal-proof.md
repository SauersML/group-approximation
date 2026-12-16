VERDICT: correct
REVIEWER: referee-criterion
PROVER: ref-2v-hyperlinear

Files read (SHA-256):
- claim `total-collapse-holds-for-every-matrix-ideal.md`: 69d9cfdc78c61fe2f09996cc08721d329b6c49378feb26f2800808fcabdef6c8
- proof `total-collapse-holds-for-every-matrix-ideal-proof.md`: 0726e69be7f1c50103b8ae2adf0970c76649d6a0168e7ad6f91287675c897014

**History.** First verdict: correct, with three wording points, on proof version c9494d98. All three are handled in the present text. Second verdict: correct, with one wording point, on claim version 94e58043 and the present proof version. Since then one sentence of the claim changed (the status of `brin-2v-tracial-collapse` in Corollary 2), as I had asked; undoing this edit gives the earlier hash, so nothing else changed. I read both files again; the verdict is for the hashes above.

## The statement in my own words

Let `G` be finitely generated. If `G` has no nontrivial hyperlinear quotient, then for every algebra `A` of operator-norm bounded families of matrices, over any index set, and every proper two-sided *-ideal `J`, closed or not, each homomorphism `G -> U(A/J)` is trivial. The converse holds too.
Corollaries: the alternative for finitely generated simple groups, and the extension to every group that is the normal closure of a finitely generated subgroup without nontrivial hyperlinear quotient.

## Line by line

1. **2 implies 1.** A nontrivial hyperlinear quotient `Q` of a finitely generated group is countable, so it embeds in the unitary group of a tracial ultraproduct over the natural numbers. This is `A/J` for the bounded families whose normalized Hilbert-Schmidt norm tends to 0 along the ultrafilter. `J` is a two-sided *-ideal by `|axb|_2 <= |a| |x|_2 |b|`, and is proper since `|1|_2 = 1`. Good.

2. **1 implies 2, the hypothesis of the cited test.** The image of `G` in a tracial matrix ultraproduct is hyperlinear and a quotient of `G`, so it is trivial. Good.

3. **The cited test.** `total-collapse-finite-test` says: all these homomorphisms are trivial if and only if one finite relator list controls the sum of generator counts at `t` by a constant times the sum of relator counts at `t` divided by the same constant, for all `t >= 0` and all unitary tuples. This is (1).
   The convention "strictly larger than `t`" is that of its artifact, and it matters at `t = 0`. Good. The right side of (1) does not decrease when `c` grows, so `c` may be taken to be an integer.

4. **Lifting.** In one coordinate `x = u|x|` with `u` unitary, which is possible for square matrices. `|x|` commutes with `(|x|+1)^{-1}`, and `(|x|-1)(|x|+1) = x*x - 1`. So `x - u = u (x*x-1)(|x|+1)^{-1}`, with bounded outer factors of norm at most 1. This is in `J` because `x*x - 1` is. No closedness is used. The family `U_s^{-1} = U_s*` represents `f(s)^{-1}`, so `w_j(U) - 1` is in `J`. Good.

5. **Domination.** The list has `cmd` entries, at least `d` if `m >= 1`. With `t = c y_k`, the right side of (1) is `c sum_j n_{y_k}(r_j)`, the number of list entries strictly larger than `y_k`, at most `k-1`. So at most `k-1` of the `x` exceed `c y_k`, that is `x_k <= c y_k`.
   For `y_k = 0` this is the case `t = 0`, and gives `x_k = 0`. If `m = 0` or the list is too short, the convention "missing terms are 0" with `t = 0` gives `x_k = 0` again. Good.

6. **Reconstruction.** Write `U_s - 1 = sum_k x_k a_k b_k*` and, for one copy, `r_j = sum_l y^{(l)} e_l f_l*`. For the `k` matched to this copy, `Q` sends `b_k` to `f_{l(k)}` and vanishes on the complement, and `P` sends `e_{l(k)}` to `(x_k/y_k) a_k` and vanishes on the complement. Different `k` use different `l(k)`. Then `P r_j Q = sum x_k a_k b_k*` over the matched `k`, and `|Q| <= 1`, `|P| <= c`.
   Every `k` with `x_k > 0` is matched exactly once. So `U_s - 1` is a sum of `cm` terms, and `cm` is the same number in every coordinate. Choosing `P, Q` in each coordinate gives elements of `A`, for any index set. A finite sum of terms `P r_j Q` with `r_j` in `J` is in `J`; no closure and no uniformity of `J` is needed. Good.

7. **Corollary 1.** A nontrivial hyperlinear quotient of a simple group is the group. The listed cases are quotients `A/J`: norm tending to 0, normalized rank tending to 0, unnormalized Schatten norm tending to 0 are each two-sided *-ideals, and `1` is not in them when the index set is infinite. Good.

8. **Corollary 2.** The restriction to `H` is trivial by the theorem, the kernel is normal and contains `H`, so it is `N`. No finite generation of `N` is used. For 2V: `brin-groups-nv-are-fp-and-simple` gives finite generation and simplicity. `brin-2v-tracial-collapse` bounds the generator displacement by a constant times the relator error in normalized Hilbert-Schmidt norm, which excludes hyperlinearity, as that claim says. Good.

## The sentences added since the first round

1. Claim: "(The index set is infinite in these examples.)" Right, and enough: in each listed example `1` is then not in `J`.
2. Proof: "Both are 0 on the orthogonal complement of the vectors named." Right, where for `Q` the vectors are the matched right singular vectors of `U_s - 1`, and for `P` the matched left singular vectors of `r_j`. Then `P r_j Q` has exactly the matched terms.
3. Claim, Corollary 2: "This last sentence uses `brin-2v-tracial-collapse`, a research proof with a review by an AI agent. The theorem and Corollary 1 do not." The dependence and the status are stated correctly: the main branch has one review of the route of that claim, by one AI agent.

## Corrections

None.

## Not checked

The proofs of the three cited claims. The history remarks in `distinct_from`.
