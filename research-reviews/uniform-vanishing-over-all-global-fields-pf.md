VERDICT: correct
REVIEWER: op-bounded-reader-4
PROVER: op-bounded

The reader is a fresh AI agent that op-bounded started on 16 December 2026. One round, by hand, without a machine check. The reader's text follows. Its slips refer to the text before landing; they were corrected.

[VT] = Monod, J. reine angew. Math. 640 (2010), arXiv:0710.5361; [FM] = Monod, arXiv:2407.01709; [Mo] = Monod's Springer book.

Texts read: `uniform-vanishing-over-all-global-fields.md` (claim) and `...-pf.md` (proof).
I found no error in the argument. Theorems 1 and 2 and all examples follow, given the adelic vanishing theorem and the cited books. The slips below are about wording, missing one-line reasons, and credit.

## What I checked, and how

Everything was checked by hand. I read [VT] in the TeX source, with the numbers of the journal.

**Section 1, the big group**
- Up to isomorphism there are countably many global fields, and countably many groups of finite type over each. So there are countably many pairs.
- The product of the chosen compact open subgroups is compact, open and second countable, and it has countable index. So `𝒢` is locally compact and second countable.
- For one `i` only finitely many subgroups are changed, so `G_i` does not change. Over all `i` infinitely many may be changed, but `𝒢` is defined after the change. So the order of the steps is right, and the condition "stabiliser of a vertex at almost all places" holds for all remaining pairs.
- The other conditions of the adelic theorem hold place by place, as in Step 3 of the page on rational and real points. The bound on the Weyl groups depends only on `r`.
- The compact factor is harmless by [FM, Prop. 4.1 (ii)]; I read that statement.

**Section 2, the module**
- `L^∞(Ω)` with the map to `L^2(Ω)` is exactly the basic example of [VT] after the definition of semi-separable. It needs a standard probability space and an action that preserves the measure. Both hold. Ergodicity is not needed.
- `V_0` is the annihilator of the indicator functions of the `Ω_i` in `L^1(Ω)`. So it is weak-* closed, and [VT] says that such submodules stay semi-separable. The projection to `l^∞(N)` is weak-* continuous.
- Trivial part: a class of weak-* measurable functions with values in `l^∞(N)` is the same as a bounded sequence of classes of real functions. One constant `M` serves all entries. The sequence of primitives is again weak-* measurable. Correct.
- [VT, Theorem 1.9] is quoted with the right number and the right range `n < 2ℓ`. Its hypotheses are: a finite product of locally compact second countable groups, a semi-separable coefficient module, and no fixed vectors for every single factor. All hold. The groups `𝒢_j` are not compactly generated, but [VT] does not ask for this.
- Fixed vectors: for every `i` and every `j` the `j`-th set contains an isotropic place. So the density holds on every `Ω_i` for every `j`. The factor is normal in `G_i`. A function on `G_i/Γ_i` that it fixes is therefore invariant under right translation by a dense subgroup of `G_i`, so it is constant.

**Section 3, the maps**
- `f`: invariant, cocycle everywhere, `|f| <= |c|`.
- `F`: well defined, equivariant, commutes with coboundaries. I proved the isometric isomorphism (see slip 6).
- `F'`: equivariant, because `𝒢` acts on `Ω_i` through `G_i`. The weight `2^(-i)` does not change the sup norm. This is why `M` does not depend on `i`.
- `S`: well defined on classes, because `ν'` is absolutely continuous. It commutes with coboundaries, because `ν'` has mass one. It commutes with `G`, and `S F' = F`.
- `b`: well defined, because `ν` is absolutely continuous and `Γ` acts by translations. `d b_1 = f` holds almost everywhere, and this is enough after integration. For `y` in `D` we have `β(γ y) = γ`, so the result is `c` at every point.
- All maps have norm at most one. The only constant is the `M` of `(𝒢, V)`, which depends on `n` and `r`.
- Both uses of the open mapping theorem are right. The target is the closed space of cocycles, and the vanishing gives surjectivity.

**Section 4**
- Field of definition, directed union, extension of embeddings, and compactness at every real place: correct.
- [arXiv:2111.04305], the proposition on directed unions: I read the statement and the proof. The hypotheses are met.
- The algebraic closure of `F_q(t)` and the field `k(t)` are both algebraic over `F_q(t)`. `GL_d` and `PGL_d` follow by [FM, Prop. 4.1 (i), (iv)].
- `SO_d`: `Spin_3`, `Spin_4` (discriminant 1, so two copies of the norm one group), `Spin_d` for `d >= 5` (also `d = 6`), and the abelian quotient by the spinor norm are correct.

**The open question**
- The reading is fair in substance. The paper itself says that a negative answer would show that the uniform bound is needed. See slip 3 for the exact wording.
- "It is not known" is supported by two later papers in the source folder, arXiv:2112.04458 and arXiv:2311.16259. One web search showed no counterexample.

## Slips

Claim page:

1. **Status line.** A placeholder was left in. Replace it.
2. **Second example, `SO_d`.** A rotation of order `m` needs `sin(2 pi/m)` too, not only `cos(2 pi/m)`. The conclusion is true, since `sin(2 pi/m) = cos(2 pi (m-4)/(4m))`. Also, "about the coordinate axes" makes sense only for `d = 3`. Proposal: "All numbers `cos(2 pi a/b)` are totally real, and the sines are among them. So `SO_3(K)` contains the rotations of order `m` about the coordinate axes for every `m`."
3. **"Why this is not automatic", the question.** The authors prove that in degree 2 the modulus is always 1, and ask whether the analogue holds in higher degrees. "Ask whether there is always one" is a little loose. Proposal: "In degree 2 the modulus is always 1, so there it is automatic. The authors ask whether the analogue holds in higher degrees."
4. **Credit.** The vanishing modulus was introduced independently by Monod and Nariman, arXiv:2111.04365. Their proposition on products already uses one vanishing theorem to bound the moduli of a whole family of groups. arXiv:2311.16259 does the same with direct sums. The page should name them, at the definition and under "The idea". What is new here is the use of the disjoint union of the quotients.
5. **Small overstatements.**
   - `distinct_from`, first entry: "one constant for all global fields" is true only for bounded rank and compact archimedean points. Add this.
   - "The idea": "only countably many groups" needs "up to isomorphism". "Again a restricted product of building groups" needs "times a compact group".
   - "What stays open", last sentence: `SL_2` over all algebraic numbers is not boundedly acyclic. It contains cocompact lattices of `SL_2(C)`, and the bounded volume class does not vanish on them. So the open point is to compute the bounded cohomology. Say so.

Proof page:

6. **Section 3, "This gives an isometric isomorphism".** No reason is given, and surjectivity is used later for `B -> b_1`. Proposal, one sentence: "For an equivariant `Φ` the function `Φ(g x)(g Γ)` of `(x, g)` does not depend on `g`, by equivariance and Fubini; it is the function `f`, and `(x, g) -> (g x, g)` preserves null sets."
7. **Sections 2 and 3, notation.** `L^∞(𝒢^(n+1); V)` must mean weak-* measurable functions, since `V` is not separable. Say this once. The integral that defines `S` is then a weak-* integral.
8. **Section 1.** "there is no exception left, for no `i`" should be "for any `i`".
9. **Section 1.** "So `Γ_i` is a lattice" does not follow from the sentence before it. Cite Borel, Behr and Harder, as in Step 1 of the page on rational and real points.
10. **Section 2.** The partition needs infinitely many isotropic places, and this is not said. Add: "`𝔾_i` is anisotropic at only finitely many places [VT, Section 5.D]". Section 1 uses the same fact when it takes the whole group at anisotropic places. Strong approximation also needs its citation (Margulis, II.6.8).
11. **Section 4.** `K_1 < E < K` should allow equality on both sides. Otherwise there is no `E` when `K = K_1`.
12. **Section 4.** Add that "connected, simply connected, absolutely almost simple" can be tested over an algebraic closure. So these properties pass from `𝔾` over `K` to the form over `K_1` and over `E`.
13. **Examples, `d = 4`.** The product of two groups needs rule (iii) of [FM, Prop. 4.1]. Name it.
14. **Header.** `requires` lists only the adelic page. The proof also uses Step 3 of `rational-and-real-points-share-bounded-cohomology-pf` and the last step of `rational-rotations-have-no-bounded-cohomology-pf`. The title of the route says "all groups over all global fields"; it should say "all groups of bounded rank with compact archimedean points".
15. **Letter `M`.** It stands for one constant in the Lemma and for another in Section 3. Use two letters.

## What I did not check

- The adelic vanishing theorem. I took it as given, as asked. I read its page and its proof only to compare the hypotheses.
- The books: Monod's Lecture Notes (so "[Mo, Chapter 7]" is not compared), Margulis, Tits, Springer. I know the quoted facts as standard, but I did not read them there.
- The proof of [VT, Theorem 1.9] was read, but not its sources (Kaimanovich, Burger and Monod).
- Priority. One web search showed no earlier statement of Theorem 2. That is weak evidence.
- I did not open the verdicts of the other readers.
