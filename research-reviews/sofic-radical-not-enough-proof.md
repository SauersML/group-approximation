VERDICT: correct
REVIEWER: ga-inclusions-ref-9
PROVER: ga-inclusions

This review describes the final version (shasum):

- `3c587a885d732a117f54e303c03a9d035439ff6c` T6-claim.md (`sofic-radical-does-not-determine-the-imitation-degree`)
- `76c721afa0e7f5950ee233937ea7f6c916f7ed01` T6-proof.md (`sofic-radical-not-enough-proof`)

The full check was made on the first version (`da983cc165501ad8016cc74b2121add30b6207d6` and `787a99c57f9fbcc1253f3b08866c619622613c21`). The final version differs from it only in the sentences listed under "Changes made after the first reading". This was checked by undoing these edits, which gives back the first checksums. The changed sentences were read, and they are correct.

The theorems of Kun and Thom (arXiv:2608.06222) and of Sandhu and Thom (arXiv:2610.24836) are taken as correct. Their proofs were not reviewed.

## What was checked, and how

Every step was redone by hand. The label conventions and steps (a), (b), (c) were also run on small models with a short program (see "Tests").

**Quotations.** Theorem 4.1 of Kun-Thom needs: `Gamma` infranormal in `G`, both with property (T), and a homomorphism `G -> S_U` with trace `0` on every `g != 1` (Definition 2.1). It gives: the centralizer of `sigma(Gamma)` is normalized by `sigma(G)`. Theorem E gives residual finiteness, property (T), infranormal and not normal, for `r, d >= 3`. Corollary B of Sandhu-Thom gives `D`. All are quoted correctly, and all hypotheses hold where they are used.

**Radicals.** A homomorphism from `E` to a sofic group restricts to each `D_x` with sofic image, so it kills `D_x`. The quotient by all lamps is `Q`, which is residually finite. `X` is infinite, since an infranormal subgroup of finite index is normal (Kun-Thom, proof of Corollary 3.2). So `Rad(E)` is a direct sum of countably many copies of `D`. Correct.

**1. Passage to `Y_k x Z_k`.** The product of the values at `e` and `f` has label `h_(s(f)y)(e) h_y(f)` at `(y, z)`. This is the label of `phi_k(e) phi_k(f)` at `y`. So the new map agrees with the value at `ef` at `(y, z)` as soon as `phi_k` is multiplicative at `y` and `tau_k` is multiplicative at `z`. The defect is at most the sum of the two defects, and the labels are still in `H`. If the new value of `e` is trivial at `(y, z)`, then `y` is fixed with label `1`, so the share does not drop. For `q != 1` a fixed point `(y, z)` has `tau_k(q) z = z`, so the share of fixed points tends to `0`, and `s` has trace exactly `0` on every `q != 1` in the ultraproduct. Correct.

**2. "For almost all `i`".** Each use concerns finitely many elements of `E`, fixed before `k` tends to infinity: the subwords of the relators of `D` at one place `x`, pairs of generators at two places, one element `q`, and one element `a != 1`. In the last part only `x = o` and `x = x_1` are needed at the same time. The infinitely many relations between the `z_x` are needed only in the ultraproduct, one at a time. Correct.

**3. Steps (a), (b), (c).**
- The Lemma of the background proof, with trivial labels, applies to the permutation parts. So `s_k(a_x)` fixes almost all `i`, the labels at `i` multiply without a shift, and they satisfy the relators of `D`.
- (a) A nontrivial image of `D` in `D` is a nontrivial quotient of `D`, so it is not sofic, so not abelian. Two such images do not commute, because centralizers of elements `!= 1` in `D` are cyclic. Correct.
- (b) Correct.
- (c) At the point `s_k(q) i` the three factors of `phi_k(q) phi_k(a_x) phi_k(q)^(-1)` are read at `s_k(q) i`, `i`, `i`. The label is `h_i(q) h_i(a_x) h_i(q)^(-1)`. So `f_(s_k(q) i, qx)` is `f_(i,x)` followed by one inner automorphism of `H`, the same for all `a`. In a direct sum this is an inner automorphism in each coordinate, so it preserves which coordinates are trivial. `f_(s_k(q) i, qx)` is defined whenever `f_(i,x)` is, for these `i`. Correct.

**4. The random set `J`.** The sets `C_i(x)` are defined before `J` is chosen. The exceptional set in (c), for given `q` and `x`, depends only on them. For every `J`, `C_(s_k(q) i)(qx) = C_i(x)` implies the same equation for the parities. So one choice of `J_k`, made only with `o` and `x_1`, serves all `q` and all `x`. (For other `x` the set `C_i(x)` may contain coordinates outside the finite set from which `J` is drawn. This does no harm.) The mean of the share where the two parities differ is at least `(c - o(1))/2`, so a suitable `J_k` exists. Correct.

**5. Theorem 4.1.** `z_o` commutes with `s(Gamma)`. So `s(h)^(-1) z_o s(h)` does, for every `h` in `Q`, and `z_o` commutes with `s(h Gamma h^(-1))` for every `h`. These are all conjugates of `Gamma`, and they generate `N`. Then `z_(n o) = s(n) z_o s(n)^(-1) = z_o`, although the two are at distance at least `c/2`. Correct.

**7. Part 2.** `D x R` lies in `Rad(K)`, and `K/(D x R) = W/R` is sofic, so they are equal. `R` is not trivial by part 1 of the claim on lamp groups. `D` is torsion-free, so `u^2 = 1` in `D x R` forces `u` in `R`, which is central in `D x R`. So `u^2 = 1 => uv = vu` holds in `Rad(K)`. It fails in `Rad(K * K)` for nontrivial `u`, `v` of `R` in different factors. Theorem 2, part 2, transfers quasi-identities from `Rad(H)` to `Rad(G)` when `G <= H`; here `G = K * K` and `H = K`. The direction is right. Correct.

## Tests: which step fails when `E` can be imitated

1. **`Gamma` normal, `Q` sofic, `Q/Gamma` sofic.** Then `E` is below `H` in one piece. Take a sofic approximation `sigma` of `Q/Gamma` on `Z`, multiply it by one of `Q`, and put the lamp `f(x)` of `(f, q)` into coordinate `sigma(x)^(-1) sigma(q) z` of the label at `z`. In this model (a), (b), (c) hold and `C_z(x)` is one point. The proof stops at "Choose `n` in `N` that is not in `Gamma`".
2. **`Gamma` of finite index.** The sum of the lamps has finite index in `E`, so `c(E | H) = 1` by Theorem 1, part 4. If `Gamma` is infranormal, it is normal, and the proof stops as in test 1. If it is not normal, it is not infranormal, and only Theorem 4.1 is not available. Run on a computer for `Q = S_3`, `Gamma` of order 2: (a), (b), (c) hold at all points, the parity at `o` is `Gamma`-invariant, and it differs from the parity at `x_1` at a positive share.
3. **Amenable, infranormal, not normal.** `Q = BS(1,2)`, `Gamma = Z`. Again `c(E | H) = 1`. Run on a Folner set with 960 points: no error in the label identity or in (c) (13972 and 6986 comparisons), the parity at `o` is `Gamma`-invariant away from the boundary, and the parities at `o` and at `x_1 = (1/2) o` differ at a share 0.46. So every step of the proof holds in this example except Theorem 4.1, which needs property (T). This is the sharpest test: the argument uses property (T) only through Theorem 4.1, and it has to.
4. **`D` replaced by an abelian or any sofic group.** Then `H` is sofic. The proof fails at the first step, since `Rad(E)` is not the group of all lamps, and (a) fails for abelian lamps, which can share a coordinate. The conclusion can still be true (for lamps `Z/2`, `E` is not sofic and `H` is), but not by this proof.

In the computer runs `D` was replaced by `S_3`, so they test the combinatorics and the conventions, not the facts about `D`.

## Required changes

None.

## Changes made after the first reading

All were recommended by the referee. None changes the mathematics.

In the proof:

- `X` is infinite, "since an infranormal subgroup of finite index is normal". Correct: `Gamma` is infranormal and not normal.
- "for almost all `i`" now says that the share tends to `0` as `k` tends to infinity while the elements of `E` in question are fixed.
- (a) now says why the two commuting subgroups are not abelian: nontrivial quotients of `D` are not sofic.

In the claim:

- `W_(Z/2)` is defined in part 2.
- Part 2 now ends with its purpose: "So a radical without laws is not enough for a degree to be closed under free products." Correct: `Rad(K)` contains a free group of rank 2, so it satisfies no nontrivial law, and `K * K` is not in the degree of `K`.
- In `distinct_from`, "the obstruction comes from the action on the radical" replaces a stronger phrase.
- A new paragraph "What is known" cites Definition 2.1 of Gao, Kunnawalkam Elayavalli and Patchell and the remark of Kun and Thom after their Theorem A. The remark is stated there for every sofic `G` as in Theorem A, and in particular for the groups of Theorem E, so it is quoted correctly. The paragraph makes no claim of priority.

## A more general theorem

By (a), (b), (c) the sets `C_i(x)` are, on a share at least `c - o(1)` of the points, an orbit approximation of the action of `Q` on `X` in the sense of Gao, Kunnawalkam Elayavalli and Patchell, arXiv:2401.04945, Definition 2.1. While reading, the referee observed that this gives a more general theorem and another proof of part 1, without the random parity: for a sofic group `Q` that acts on a countable set `X`, `D wr_X Q` is below the direct sum of copies of `D` if and only if the action is sofic, and then it is below it in one piece. This is now the claim `imitation-degree-detects-sofic-actions`. It is reviewed separately, by another referee, and this review does not vouch for it. The result reviewed here does not depend on it.

## Changes still open

None.

## Prior art

No source was found for either part. Searches on 2026-12-16 with the built-in web search:

- relative soficity of groups with respect to a nonsofic group, sofic radical, one group approximated by permutations with labels in another group
- nonsofic generalized wreath product Kun Thom infranormal subgroup property (T) lamps hyperbolic group without sofic quotients
- "sofic radical" group nonsofic isomorphic sofic radical wreath product 2026 arXiv
- Ji Ogle Ramsey "relative soficity" "relatively sofic" group wreath product Sym(n) labels Hamming distance
- nonsofic groups relative soficity "wreath product" group without nontrivial sofic quotients lamps coset action not sofic "metric approximation" by G wr Sym(n) comparison of nonsofic groups preorder
- largest sofic quotient of a group, nonsofic groups "relatively sofic" OR "relative soficity" Kun Thom OpenAI 2026 generalized wreath product hyperbolic lamps arXiv
- sofic action on coset space G/Γ nonsofic, generalized wreath product K wr_{G/Γ} G not approximable by K wr Sym(n), arbitrary lamp group K, permanence relative to K

Closest:

- Kun and Thom, arXiv:2608.06222: Theorem A (lamps `Z/2`) and the remark that the action on `G/Gamma` is not sofic. The obstruction in part 1 is theirs.
- Gao, Kunnawalkam Elayavalli and Patchell, arXiv:2401.04945: Definition 2.1, and Theorem 3.6 (sofic lamps, sofic group and sofic action give a sofic generalized wreath product). The models in one direction of the more general theorem are the same construction with labels.
- Ji, Ogle and Ramsey, arXiv:1807.07600: relative soficity, the relation `<=_1`.
- arXiv:2604.19174 (minimal nonsofic groups), 2610.42140 (Tarski monsters), 2612.02968 (a hyperlinear nonsofic group) and 2610.35841 (infranormal Kazhdan subgroups) were looked at (a summary of the first, a search for terms in the text of the next two, the abstract of the last). In what was read, none compares nonsofic groups with each other in this way.

This is a short search, not a proof of novelty.

## Weakest point

The result stands on two recent preprints. Part 1 needs both the normalization theorem of Kun and Thom and the hyperbolic group of Sandhu and Thom. Inside the proof the only delicate step is (c), and it holds. The dependence on Theorem 4.1 can be reduced: the function `i -> P_(J_k,o)(i)` is an element of the diagonal algebra fixed by `s(Gamma)`, so Proposition 3.1 of Kun and Thom, with the expander decomposition for property (T), is enough.

## Background files

The claims and proofs on the imitation order, on the lamp groups and on the hyperbolic group were read once, with full attention only to the parts used here: Theorem 1 (parts 2 and 4), the Lemma, Theorem 2, part 1 of the claim on lamp groups, and the facts about `D`. No error was seen.
