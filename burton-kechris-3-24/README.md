# An action that its co-induced action does not weakly contain

**State of the build.** On 16 December 2026 this package was compiled with Lean and Mathlib 4.37.0 on GitHub Actions, without
errors (run 49859684072, commit `63e4528c5`; the Lean files have not changed since). `sorry` occurs only in the Challenge, where
the theorem is stated without its proof. `problem_3_24` depends on `propext`, `Classical.choice` and `Quot.sound` only. This run did
not yet contain the comparison of the two statements and the second check in Lean's kernel that "Checking it" describes.
The build was made when the package had a branch of its own. It has been moved into the folder `burton-kechris-3-24` of the branch
`palomar-packages` since.

Let a countable group `Δ` act on a probability space `X`, and let `Γ` be a subgroup of `Δ`. Forget all of `Δ` except `Γ`,
and then build an action of `Δ` again, with one copy of `X` for each coset of `Γ`: this is the *co-induced action*, on
the product space `X^(Δ/Γ)`. An action is *weakly contained* in another one if finitely many measurable sets, together
with their translates by finitely many group elements, can be imitated in the other space with an arbitrarily small error.
If `Δ` moves the cosets of `Γ` in an amenable way, does the co-induced action always weakly contain the action one began with?
A. S. Kechris asked this in an article printed in 2012; it was known by May 2011, and probably dates from 2009.
True for the trivial action and for some shifts (Kechris, in the same article), for Gaussian actions, and, if `Γ` is normal of infinite
index with amenable quotient, for ergodic actions that are not strongly ergodic (Bowen and Tucker-Drob, arXiv:1105.0648, Theorem 1.3
and Corollary 5.3); false in general. In the example of this package `Γ` is a normal
subgroup, and the quotient `Δ/Γ` is the group of integers. The containment also fails for a free group `F₂` inside `F₂ × ℤ`; that
example is proved on the page of the result (linked below), not in this package.

## What this builds on

This section names, for the question, for the definitions and for every step of the proof below, whose idea it is and where it is
printed. The works were opened, except where it says otherwise.

* **The question** is A. S. Kechris's. L. Bowen quotes it in May 2011 as Problem A.4 of an article that was still to appear
  (arXiv:1105.0648v1, 3 May 2011, page 3); the author's copy of the article has the file date 27 April 2009, and it was printed in 2012.
  P. Burton and A. S. Kechris call it an open problem in their survey, from version 1 (2016) to version 5 (2019).
* **The definitions** of weak containment, of the co-induced action and of an amenable action on a set are taken from the survey.
  Weak containment of actions was introduced by Kechris, as Bowen and Tucker-Drob write on page 2: *Global aspects of ergodic group
  actions*, American Mathematical Society, 2010 (not opened). Step 1 uses that the co-induced action becomes `(δz)(c) = δ z(δ⁻¹c)` in
  the coordinates `z(c) = σ(c) y(c)`. This is Proposition A.3 of Kechris's article of 2012 (author's copy, pages 43–44).
* **What was known** is due to Kechris, for the trivial action and some shifts, and to Bowen and Tucker-Drob; for actions that are
  ergodic but not strongly ergodic they use a theorem of M. Abért and B. Weiss (arXiv:1103.1063, not opened for this text). See
  "Earlier work" below.
* **Steps 1 and 2** are standard Fourier analysis with the characters of compact abelian groups.
* **Step 3** uses the same idea as an argument of M. Burger: the plane is divided into regions that a few elementary matrices move into each other
  (*Kazhdan constants for SL(3, Z)*, J. reine angew. Math. 413 (1991), 36–67, §4; not opened, cited as in the next paper). Y. Shalom
  simplified the argument and extended it to polynomial rings, where a valuation defines the regions and the matrices contain the
  variable (*Bounded generation and Kazhdan's property (T)*, Publ. Math. IHÉS 90 (1999), 145–168, Lemmas 2.2 and 3.3). Step 3 is an
  argument of this kind for `𝔽₂[t]`, with the degree in place of the valuation and sums of squares in place of a measure. M. Kassabov
  extended Shalom's argument to noncommutative polynomial rings (*Universal lattices and unbounded rank expanders*,
  arXiv:math/0502237, pages 11–16, Theorem 2.2 and Lemmas 2.5 and 2.7). There too the regions are defined by comparing the degrees of two
  coordinates, and elementary matrices move parts of them into disjoint sets.
* **Step 4** is close to the Fourier proof for the linearity test of M. Blum, M. Luby and R. Rubinfeld, in which a sum of products of
  three coefficients is also bounded by the largest coefficient: M. Bellare, D. Coppersmith, J. Håstad, M. Kiwi and M. Sudan, *Linearity
  testing in characteristic two*, IEEE Trans. Inform. Theory 42 (1996), 1781–1795 (opened in the conference version of 1995,
  Section 2). The same estimate, that the sum of the cubes of the coefficients is at most the largest one, is in R. O'Donnell, *Analysis of
  Boolean Functions*, arXiv:2105.10386, page 32, proof of Theorem 1.30. Both treat one function; step 4 has three functions, whose
  coefficients lie on three lines. The article of Blum, Luby and Rubinfeld was not opened.
* **Step 5** and the invariant mean on the integers are elementary and classical; we did not trace them to their first sources.
* **The combination** of these steps for this question was found by AI agents, first for the action of `SL_n(ℤ)` on the torus. The
  searches below found no earlier use of it for this question.
* **Lean 4 and Mathlib,** with the work of all their contributors.

We claim no approval by anybody cited here.

## The question

P. Burton and A. S. Kechris, *Weak containment of measure preserving group actions*, Ergodic Theory Dynam. Systems 40 (2020),
2681–2733, read as arXiv:1611.07921v5 (2019), page 20, Problem 3.24:

> Let Γ ≤ Δ and assume that the action of Δ on Δ/Γ is amenable. Is it true that for any a ∈ A(Δ, X, μ),
> a ≼ CIND^Δ_Γ(a|Γ)?

The question was first asked by A. S. Kechris, *Weak containment in the space of actions of a free group*, Israel J. Math.
189 (2012), 461–507, Problem A.4. It was read in the [author's copy](http://www.math.caltech.edu/papers/weakcontainment02.pdf),
page 44, with the same wording; the journal was not opened. The number 3.24 is that of version 5 of the survey.

**Finite index.** The printed question also allows subgroups of finite index, and there the answer "no" takes a few lines. Let
`Γ` be a countable group that is not amenable, let `Δ = Γ × ℤ/2`, and let `Δ` act on `Y × {0, 1}`, where `Γ` acts on `Y` by the
Bernoulli shift and `ℤ/2` flips `{0, 1}`. The co-induced action is on pairs of points, and `ℤ/2` exchanges the two points of a
pair. The set `E` of all pairs with both flags `0` is invariant and has measure `1/4`, and `Γ` acts on `E` as a Bernoulli shift,
so strongly ergodically. Weak containment would give sets that are almost invariant under `Γ` and that `ℤ/2` moves almost to their
complements. Such a set would have to fill almost nothing or almost all of `E`, but also about half of `E`. This example is
not in the Lean files. What is true for finite index is in Bowen and Tucker-Drob (Remark 3, page 9): `a` is a factor of the product of
the co-induced action with the action of `Δ` on `Δ/Γ`.

**Infinite index.** This is the case that needs work, and the theorem of this package is about it: `Γ` is a normal subgroup
of infinite index, and the containment fails for every choice of representatives of the cosets. L. Bowen and R. Tucker-Drob call a
positive answer "a relative version of the Rohlin lemma". For `Γ = {1}` it is the classical Rokhlin lemma for amenable groups.

## Earlier work

* A. S. Kechris writes after the question (author's copy, page 45) that by extending arguments of Kechris and Tsankov "we can show that A.4 has
  a positive answer in certain cases". Kechris names the trivial action and the shift of `Δ` on `X^(Δ/H)`, for any subgroup `H` of `Δ`, and adds that
  the general case remains open.
* L. Bowen and R. Tucker-Drob, *On a co-induction question of Kechris*, Israel J. Math. 194 (2013), 209–224, read as
  arXiv:1105.0648v3 (2011), prove the containment in special cases: for every Gaussian action, whenever `Δ` acts amenably on `Δ/Γ`
  (Theorem 1.3); and, for normal `Γ` of infinite index with amenable quotient, for an action `a` that is ergodic but not strongly ergodic, or for which `a` or `a|Γ` is universal
  (Corollary 5.3). For every action `a`, and again for normal `Γ` of infinite index with amenable quotient, they prove that `a` is weakly
  contained in the product of the co-induced action with any free action of the quotient (Theorem 1.1). The example here shows that this extra
  factor cannot be left out in general. For orthogonal representations in place of actions the corresponding statement is true, whenever
  `Δ` acts amenably on `Δ/Γ` (Lemma 7.3).

  *Why the Gaussian case does not contradict the example.* In a Gaussian space one can average with small weights. If `F` is a set
  of `n` cosets, then `n^(-1/2) Σ_(c ∈ F) σ(c) y(c)` has the same distribution as one point `x`, and if `Δ` hardly moves `F`, this map from
  the co-induced space almost commutes with `Δ`. This is their Remark 4 (page 13), an alternative proof of Theorem 1.3. The points of the
  space in our example are additive maps to `ℤ/2`. They can be added, but there are no small weights, and the sum over a finite nonempty set of cosets is changed by the shift. By Theorem 1.3 and the theorem of
  this package, the action of the example is not isomorphic to a Gaussian action.
* L. Gohla and A. Thom, *High-dimensional expansion and soficity of groups*, arXiv:2403.09582, page 16, write that Bowen and
  Tucker-Drob solved Problem A.4. The theorems printed in arXiv:1105.0648 give the special cases listed above only, and the survey
  of 2019, by Burton and Kechris, lists the problem as open. By our reading, Theorem 3.9 of Gohla and Thom needs less: Theorem 1.1 of
  Bowen and Tucker-Drob, or their Remark 3 for finite index, can be used in place of Problem A.4.

On 16 December 2026 two searches were made by different AI agents. The first covered the web, the lists of arXiv, and the papers that
cite the survey (30), Bowen and Tucker-Drob (11) or Kechris's article of 2012 (31), by title and abstract, nine of them by full text. The agent of the second search had no part in the work. It made eleven web searches and six searches of arXiv, went
through the same three lists and the papers that cite Gohla and Thom (7) by title, and asked zbMATH once and the DataCite register twice.
Neither search found an earlier answer. Zenodo was searched only by titles and abstracts, through DataCite; MathOverflow, MathSciNet and
Google Scholar were not searched. The answer is short, and an expert may know it without having printed it. A search can miss work, and no
claim of priority is made.

## The statement

[`BurtonKechris324/Challenge.lean`](BurtonKechris324/Challenge.lean) states the result using only Mathlib and the definitions
in that file. `problem_3_24` has two halves.

1. `¬ Problem324`: the printed statement is false. `Problem324` says: for every countable group `Δ`, every measurable action
   of `Δ` on a standard Borel space `X` that preserves a probability measure `μ` in which every point has measure `0`, every infinite
   subgroup `Γ` and every choice `σ` of representatives, if `Δ` acts amenably on `Δ/Γ`, then the action is weakly contained in the
   action that is co-induced from its restriction to `Γ`.
2. `CounterexampleOfInfiniteIndex`: there are such `Δ`, `X`, `μ` and `Γ` with `Γ` normal and of infinite index, with `Δ` acting
   amenably on `Δ/Γ`, for which the containment fails for every choice of representatives.

The definitions follow the article:

* *weakly contained* is Definition 2.1 on page 7: for measurable sets `A 1, …, A n`, a finite set `F` of group elements and `ε > 0`
  there are measurable sets `B 1, …, B n` in the other space with `|μ(γ(A i) ∩ A j) - ν(γ(B i) ∩ B j)| < ε` for all `γ ∈ F` and all `i, j`;
* the *co-induced action* is `(δy)(c) = (σ(c)⁻¹ δ σ(δ⁻¹c)) y(δ⁻¹c)` on `X^(Δ/Γ)` with the product measure;
* the action of `Δ` on the set `Δ/Γ` is *amenable* if there is an invariant finitely additive probability measure on all
  subsets of `Δ/Γ`.

From page 13 on the article assumes that groups are countably infinite and that standard probability spaces have no atoms; this
is where the conditions on `Γ` and `μ` come from. In the article an action is a homomorphism into the automorphisms of `(X, μ)` up to
null sets; the Lean statement uses actions in the usual sense, and the counterexample is one. The header of the Challenge explains
each choice.

An AI agent read the definitions without the article, and a second one compared the file with page 20 of the article. Both found
no mistake.

## The proof

Let `R = 𝔽₂[t]` be the ring of polynomials over the field with two elements, and `A = R³`. The group is `Δ = SL₃(R) × ℤ`, and `Γ` is the first factor.
`Δ` acts on `A` by matrices, and `ℤ` acts trivially. `X` is the compact group of all additive maps `x : A → ℤ/2` with its Haar measure, and
`Δ` acts on it by `(δx)(v) = x(δ⁻¹v)`. For `v ∈ A` the character `χ_v(x) = (-1)^(x(v))` has the values `1` and `-1`.

1. **Characters of the co-induced space** (`Dual.lean`, `Induced.lean`). For a function `k : Δ/Γ → A` with finite support let `ψ_k(y)` be the
   product of `χ_(k(c))(σ(c) y(c))` over all cosets `c`. Then `ψ_k ψ_l = ψ_(k+l)`, the integral of `ψ_k` is `0` unless `k = 0`, and the co-induced
   action permutes these functions by `(δk)(c) = δ k(δ⁻¹c)`, for every choice of representatives `σ`.
2. **From sets to coefficients** (`Walsh.lean`, `Trig.lean`). Take the sets where `χ_v = 1` for `v = e₁, e₂, e₁ + e₂`. If the action were weakly contained
   in the co-induced one, there would be functions `f₁, f₂, f₃` with the values `1` and `-1` on the co-induced space that imitate these
   three characters. They can be taken to be finite sums `Σ c_i(k) ψ_k` with `Σ c_i(k)² = 1`. The integral of `f₁` is almost `0`, and
   the integral of `f₁ f₂ f₃` is almost `1`.
3. **Ping-pong** (`Counting.lean`, `PingPong.lean`). The matrices that fix `e₁` hardly change the coefficients of `f₁`. Among them are the shears
   that add `t` or `t²` times one of the last two coordinates to the other. They map the functions `k` with some value off the line `R e₁` in a
   ping-pong between two sets, according to which of the two coordinates has the larger degree. So almost all of `Σ c_1(k)²`
   belongs to functions `k` with values in the line `R e₁`. In the same way `f₂` and `f₃` belong to the lines of `e₂` and `e₁ + e₂`.
4. **One large coefficient** (`Walsh.lean`). These three lines meet pairwise only in `0`. So in the integral of `f₁ f₂ f₃`, which is a sum of
   products of three coefficients, one index determines the other two, and since the integral is almost `1`, some coefficient
   `c_1(p)` is larger than `9/10` in absolute value.
5. **The shift** (`Main.lean`). The generator of `ℤ` acts trivially on `X`, so it hardly changes `f₁`. Two different coefficients cannot both be that large,
   so `p` is invariant under the shift of `Δ/Γ = ℤ`. But `p` has finite support, so `p = 0`. Then `c_1(0)` is large, but this is the integral of `f₁`, which is
   almost `0`. This is a contradiction.

`IntMean.lean` proves that `Δ` acts amenably on `Δ/Γ`: an invariant mean on the integers is a limit, along an ultrafilter, of the
proportions of a set among `0, …, n - 1`.

The [page of the result](https://github.com/SauersML/group-approximation/blob/main/research/relative-rokhlin-lemma-fails-for-co-induced-actions.md) and the
[page of the proof](https://github.com/SauersML/group-approximation/blob/main/research/relative-rokhlin-lemma-fails-for-co-induced-actions-proof.md)
have more: a second family of examples, in which `Γ` is any countable group with a homomorphism onto `SL_n(ℤ)`, `n ≥ 3`, for instance a free
group on two generators, and a case in which the containment holds. The proof above is Section 5 of that page. The rest of the page is not in
this package.

**What this does not answer.** Nothing is said about subgroups of infinite index that are not normal, and nothing about which actions of a given group
are weakly contained in their co-induced actions.

## Checking it

The Challenge is not imported by any other file, because its theorem is not proved there. `BurtonKechris324/Statement.lean` repeats its
definitions word for word, and the proof files use this copy. `Main.lean` proves the second half, and `Solution.lean` states and proves the
compared theorem `problem_3_24`.

`comparator-burton-kechris-3-24.json` names the compared theorem. The workflow `Palomar package` of the branch `palomar-packages` runs when
the message of a commit asks for it. It builds the package, prints the axioms of the theorem (only `propext`, `Classical.choice` and
`Quot.sound` are allowed), compares the statement in the Challenge with the one in the Solution, with the same tool as the registry, and
checks every module except the Challenge again in Lean's kernel with `leanchecker`; Mathlib itself is not checked again. On commits marked
`[preflight burton-kechris-3-24]` it also runs the complete Palomar preflight. `BurtonKechris324/ModelTests.lean` tries every
definition on known examples and is not part of the statement.

## How it was made

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text, this file included. The AI systems used are
not named here. A first counterexample of infinite index was committed to
[SauersML/group-approximation](https://github.com/SauersML/group-approximation) on 16 December 2026 at 09:55 UTC (commit `2def3c610`), the proof above
at 12:40 UTC (commit `2843ada47`), and the Lean proof for Lean 4.32.0 at 12:54 UTC (commit `00b98d18d`). A separate AI agent derived every step of
the written proof again and found it correct after small repairs. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
