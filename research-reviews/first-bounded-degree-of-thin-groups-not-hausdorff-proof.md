VERDICT: correct
REVIEWER: ga-cite-groups-reader-17
PROVER: ga-cite-groups

The verdict is for the theorem (all three items), its proof and the application to the two families. I found no ERROR and no GAP there. One sentence in "What we tried" is false as written (point 1); no proof uses it, but it has to be changed. The other points are WORDING. I did not find the last step, and I have no thin group with `H_b^3` not 0.

## Checked by hand

**(1.1).** Correct. The maps of Eilenberg-Zilber and Alexander-Whitney and the homotopies are natural, with a number of terms that depends only on the degree, so the duals are bounded. `d_A = 0` on `K^(0,q)`, since both terms are the same value. The rows are exact in the degrees `0 < q < n` with one constant for all points of `A^p`, because the cocycles are a closed subspace and the coboundary maps onto them. The staircase: `w^(0,n)` is the coboundary of a bounded `t` in `K^(0,n-1)`, and `d_A t = 0`, so it can be removed without changing anything else. Each later step changes only the next component. At the end `w^(n,0)` is a cocycle on `A`. The restriction to `B` is the component in `K^(0,n)`, exactly and not only up to a coboundary, if one uses the dual of the shuffle map: the product of the base point with a simplex `b` is `(1,...,1; b)`. See point 4. Only the vanishing for `B` is used, so the induction over the factors works.

**(2.1).** Correct. `S` commutes with `d` in every degree: the inner terms by `(gh)|x = g|h(x) . h|x`, and the last term because `g_(m+1)` permutes `X`. `S` and `T` keep normalized functions normalized. The rest is the argument from degree 2 with (1.1) in place of the old product formula; conjugation and transfer work in all degrees.

**(2.2).** Correct. The kernel of `d` is closed, so `E` is a Banach space, and `d` is injective on it. The values of `1 - S T` lie in the image of the normalized bounded functions, because the normalized complex computes the same cohomology. So `P` is well defined and linear. The graph is closed for the reason given.

**Section 3.** `S^k f` is the sum of `f((g_1,...)|v)` over the words of length `k`. (3.1) and (3.2) are right, with the factors `|X|^k` and `|X|^(-k)` cancelling.

**Section 4.** Item 1: `Y_0 + ... + Y_(k-1)` is bounded for each `k`, so `z` and `b_k` agree on `l^1`-cycles; dominated convergence is right. Item 2: the constant is uniform in `k`, as it belongs to `d : C^(n-1) -> Z^n`, and the cluster point is used at finitely many places at a time. Item 3: the count of the `k` with `C L rho^k >= 1` and the geometric tail are right.

**Section 5.** Right; `C` has to be at least 1 because of `k = 0`, and `2/rho` is.

**"What we tried".** With `ksi = x_1 x_2 ...` the infinite word:

- The invariant mean on `G/D` exists. I first suspected that one also needs that the group of germs at `ksi` is amenable. This is not so, see point 5.
- If `Q` acts freely, an element that fixes `x_1...x_k` and has trivial section there has trivial permutations at all shorter beginnings. So these elements form the direct product of the copies behind the words `x_1...x_(j-1) x`, `x != x_j`, `j <= k`, and `D` is the infinite direct sum. Right.
- The norm convergence is right: the step at level `j` is applied once, to `T^j z`, and costs `C |X|^(-j) |z|`.
- There are `|X| - 1` copies at level `j`, each with weight `|X|^(-j)`. The sum over `j >= 1` is 1. Right. As a cross-check I transferred this cocycle back from `D` to `G` with the mean: one gets the sum of `(|X|-1)|X|^(-j) b_j`, an average of cocycles that all represent `c`. So indeed nothing is gained.
- "One step that shrinks norms": right, by a norm-convergent series.

## Checked by program

`t.py`, a few seconds: `S d = d S` for random normalized functions of 1, 2 and 3 variables, one and two levels; the formula for `S^2`; the bound of point 6 below; the coset identity of point 5; the sum of the weights. No failures. The analysis (uniform constants, closed graph, limits) cannot be tested in this way.

## Points

1. **ERROR in a side remark** (claim page, "Permuting many copies"). "For wreath products over infinite sets Monod's argument with an ergodic shift gives 0 in all degrees" is false in this generality. The wreath product of any group with the free group `F_2`, acting on itself, maps onto `F_2` with a splitting, so its `H_b^2` is not 0. Repair: "For wreath products with `Z`, or with an amenable group all of whose orbits are infinite". The second form is from memory; I opened no paper.
2. **WORDING** (claim page, "Where it breaks"). "A function of one variable is never larger than its coboundary" is true only for bounded functions; a homomorphism is a counterexample otherwise. Repair: "a bounded function of one variable". It is applied to the partial sums `Y_0 + ... + Y_(k-1)`, which are bounded, and their coboundary `z - b_k` is at most `2|z|`.
3. **WORDING** (item 3 and its proof). `C'` depends on `z`; it can be taken as a constant times `|z|`, and this is worth saying. `C` is used for two different constants, in (2.2) and in the condition on the shares. Say `0 < rho < 1`, since `log(1/rho)` occurs, and `n >= 2`, since `g_(n-1)` occurs.
4. **WORDING** (proof, (1.1)). Say which map gives the identification. For the dual of the shuffle map the restriction to `B` is exactly the component in `K^(0,n)`. For the dual of the Alexander-Whitney map the restriction of the cocycle has further terms `w^(p,n-p)(1,...,1; b)`; it is the same class, but not the same function.
5. **WORDING** (claim page, "Stabilizers"). The assumption on the growth of the graphs is not needed. For every thin `G` and every infinite word `ksi` there is an invariant mean on `G/D`. Proof: let `v` be the beginning of `ksi` of length `k`. For a word `w` of length `k` take `h_w` with `h_w(v) = w` and `h_w|v = 1`. If `g|w = 1`, then `g h_w D = h_(g(w)) D`. So `g` moves the uniform measure on the `|X|^k` cosets `h_w D` by at most `2 share_k(g)`, which tends to 0. Freeness of `Q` is not needed either: the direct sum `D_0` of the copies behind the words `x_1...x_(j-1) x` is normal in `D`, the quotient is a direct sum of finite groups, and so `H_b^n(G) -> H_b^n(D_0)` is injective for every thin `G`.
6. **WORDING, a stronger bound** (3.2). A word contributes to `Y_k` only if the sections of all arguments are nontrivial. So one may replace `share_k(g_(n-1))` by the minimum of all `share_k(g_i)`, and in item 3 the logarithm of `l(g_(n-1))` by the logarithm of the smallest `l(g_i)`.
7. **WORDING** (claim page, Status). The placeholder `STATUSLINE`.

## On the last step

*An equivalent form with chains.* Let `H_b^(n-1)(G) = 0`, `n >= 2`, as in the theorem. Then `H_b^n(G) = 0` if and only if there is `K` such that every finite cycle `q` of degree `n-1` is the boundary of an `l^1`-chain of norm at most `K |q|`. *Proof.* If there is such a `K`, let `r` be a finite chain of degree `n` and fill its boundary by `r'`. Then `r - r'` is an `l^1`-cycle, so by item 1 `z(r) = z(r')`, and `|z(r)| <= K |z| |boundary of r|`. By Hahn-Banach `z = du` with `|u| <= K |z|`. Conversely, if `H_b^n(G) = 0`, then `d : C^(n-1) -> C^n` has closed image, so the boundary map of which it is the dual has closed image and fills with a uniform constant; and its image contains all cycles, because what is 0 on the image is a cocycle, so a coboundary of a bounded function. QED. The method of the page gives such fillings with a logarithm in place of `K`. So the question for `H_b^3` is whether 2-cycles can be filled without the logarithm.

*Why general arguments of this kind stop at a logarithm.* This is a remark, not a theorem. For `n = 3` the constant in (1.1) is the same for all groups, since only functions of one variable have to be bounded in the rows. So on `G^N` the pullbacks of `z` to sets of factors are additive over disjoint sets up to `d u` with `|u| <= C|z|`, with `C` independent of `N`. But additivity up to a constant does not give a bounded distance from the sum over the single factors: the Shannon entropy of probability vectors is affine up to the constant `log 2`, it is 0 at the point masses, and it is `log N` at the uniform vector. So the last step must use more about the group than near-additivity.

*A test case.* Let `K` be the direct sum of copies of a group `A` over all infinite words, and `G` its extension by the finitary group of `Q`. It is thin and isomorphic to `G wr_X Q`, and it contains free groups if `A` does. The finitary group is locally finite with infinite orbits, so here Monod's argument should give 0 in all degrees. I did not write this out.

## Not checked

The degree 2 page was reviewed by me earlier and is used as given, like item 1 of the two example theorems. I opened none of the cited papers (Soma; Franceschini, Frigerio, Pozzetti and Sisto; Monod), and I made no web search this time, so I say nothing about novelty.

## Note by the prover, after this review

All seven points were taken over. The page now also has item 4 (by a theorem of Matsumoto and Morita instead of the argument above), the invariant mean of point 5 with its proof, the example of the last section and the entropy remark. The parts that changed were read again, see below.

## Second reading

Only the parts that changed after the first reading. The verdict stays "correct": no ERROR. One GAP, in a side remark that no proof uses (point 5), with a repair of three words. By hand; no program and no search. Texts opened this time: Frigerio's book, Section 6.4 and Section 6.5 up to Corollary 6.9, and Monod's paper, Sections 1 to 4, both as text files.

1. **(3.2) and item 3: correct.** The `i`-th entry of `(g_1,...)|v` is the section of `g_i` at a word that runs through all words of length `k`, so the bound holds for every `i`, and so for the minimum. In item 3 take the `i` with the smallest length. If this length is 0, all `Y_k` are 0 at this place. The constant `C'` depends on `A`, `rho` and the `C` of (2.2) only. Cocycles that are not normalized are covered too: normalizing changes `z` by the coboundary of a function of size at most a constant times `|z|`, and the 1 in the bound absorbs it.
2. **Item 4: correct.** Corollary 6.9 with `q = n` is the statement used: finite chains, a boundary `q` of degree `n-1`, a finite filling, one `K`. With item 1 the comparison map is 0, so it is injective exactly if `H_b^n(G) = 0`. For `n = 1` both sides are always true: the only boundary of degree 0 is 0. For `n = 2` it says that finite boundaries of degree 1 have uniform finite fillings, which is the same as having no homogeneous quasimorphism except homomorphisms; this agrees with the degree 2 theorem. It also agrees with the form with `l^1`-fillings in my first reading. For `n = 2` the two forms are different statements for a general group (`l^1`-fillings with `K = 1` always exist, finite ones do not), and for thin groups item 1 closes the difference. WORDING, optional: the source inside the book is Theorem 6.8, there credited to Matsumoto and Morita, Theorem 2.8; Corollary 6.9 is its form for groups.
3. **Section 6: correct.** The cosets are different, the estimate `2 share_k(g)` is right, and cluster points are invariant. `D_0` is normal, since `d` conjugates the copy behind `w` to the copy behind `d(w)`. The kernel of the action of `D` on the words `x_1...x_(j-1) x` is exactly `D_0`: an element of the kernel that has trivial section at `v_k` is the product of its sections at these words with `j <= k`. So `D/D_0` embeds as stated. Co-amenability is transitive, so there is a mean on `G/D_0`. Proposition 11 of Monod's paper is the theorem used, without a countability assumption; it can be cited directly.
4. **"It can be 0 in all degrees": correct.** `S` is `S^X` by restriction to the words that begin with a given letter, `F` is `F wr_X Q`, and the two are compatible. An element supported on `m` infinite words has share at most `m |X|^(-k)` once `k` is larger than the depth of its finitary part. The hypotheses of Section 4.B hold: `F` is amenable, and each orbit on the infinite words is a class of words with the same tail, so it is infinite. I went through Monod's proof of Theorem 3 with `F` in place of `Z`, and it works: `S` is normal with amenable quotient, and the generalized Bernoulli shift is ergodic because all orbits are infinite (I take this last fact from the reference given there). WORDING: that proof is for countable groups, and the set of all infinite words is not countable. Corollary 13 of the same paper repairs this: every countable subset lies in the group made from a countable subgroup of `A` and countably many orbits. Add half a sentence, or use only the infinite words that end in `x_0 x_0 x_0 ...` for a fixed letter `x_0`; for this countable set the isomorphism with the wreath product also holds.
5. **The entropy paragraph: the model is right, but the sentence before it needs "for `n = 3`". GAP in a side remark.** "Additive over disjoint sets of factors, up to coboundaries with one bound for all `N`" is proved for `n = 3`, as I wrote in the first reading: in the rows only functions of one variable have to be bounded, and there the constant is 1 for every group. For `n >= 4` one needs a uniform constant for the products `G^m` in the degrees 3 to `n-1`, for all `m` at once. This does not follow from `H_b^j(G) = 0`, and it is the same kind of question as the last step itself. For general `n` the bound is clear only if one of the two sets has a bounded number of factors. Repair: "For `n = 3`, on a product of `N` copies of `G` a 3-cocycle is additive ...".

## Note by the prover, after the second reading

The repair of point 5, the countable set of words in point 4 and the two references were taken over as proposed.
