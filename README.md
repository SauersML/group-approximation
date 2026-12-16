# A finitely presented group that is testable by local statistics but not stable

This package answers a question of O. Becker, A. Lubotzky and J. Mosheiff and a question of H. Bradford
about testing equations between permutations, with proofs checked by Lean 4.

Fix a set E of words in letters s_1, …, s_k and their inverses, and let Γ be the group
with these generators and the relators E. Given k permutations of {1, …, n}, how can one tell from a few
random points whether they are close to permutations that satisfy all words of E? If E is finite and the
group is *stable*, it is enough to pick random words of E and random points and to check them. The *Local
Statistics Matcher* is a more powerful test: it looks at random points, notes which words of a finite set P
fix each of them, and compares the statistics with those of exact solutions. If one finite set P works for
all distances ε > 0, then E is called *fixed radius BS-rigid*. Every finite set E whose group is stable has
this property.

## The questions

O. Becker, A. Lubotzky and J. Mosheiff, *Testability in group theory*, Israel J. Math. 256 (2023),
[arXiv:2204.04539](https://arxiv.org/abs/2204.04539), Problem 7, Section 2.4, p. 14 of the arXiv version:

> Is there an instable FR-BS-rigid finitely-generated group?

H. Bradford, *Groups with arbitrarily poor permutation stability*,
[arXiv:2604.14903v1](https://arxiv.org/abs/2604.14903v1), Question 5.3, p. 28:

> Does there exist a finitely generated group which is not stable but which is polynomially testable? Does
> there exist a finitely presented example?

Bradford writes that the complexity of testing may be read in two ways: as that of the most efficient
algorithm, or as that of the Local Statistics Matcher.

**The answer** to both is yes. The proofs use the same finitely presented group. The two formal statements
do not name it; they say that a group exists.

## Relation to known results

The answers follow in a few lines from published theorems, and we have found nobody who says so.

- *A finitely generated group.* K. Juschenko and N. Monod, *Cantor systems, piecewise translations and simple
  amenable groups* ([arXiv:1204.2132](https://arxiv.org/abs/1204.2132)), Corollary B, give infinite, finitely
  generated, simple, amenable groups. Such a group acts on finite sets only trivially, so the one solution is
  the tuple of identities, and the generators are the test words. By Theorem 1.14(2) of Becker, Lubotzky and
  Mosheiff the group is not stable.
- *A finitely presented group.* A stable sofic group is residually finite (G. Arzhantseva and L. Păunescu,
  [arXiv:1410.2626](https://arxiv.org/abs/1410.2626), Theorem 4.3). So it is enough to have a finitely presented
  sofic group with very few finite quotients. Baumslag's group is one: it is an HNN extension of the
  Baumslag–Solitar group BS(1, 2) over infinite cyclic subgroups, and such extensions are sofic. Since October
  2026 it is known that Thompson's group V is another
  ([arXiv:2610.25415](https://arxiv.org/abs/2610.25415)).

So the point is to look at groups with few finite quotients. The proof in this package uses none of these
theorems. It is elementary and complete in Lean.

## The statement

[`UnstableRigid/Challenge.lean`](UnstableRigid/Challenge.lean) states the results using only Mathlib and
the definitions in that file.

- `UnstableRigid.becker_lubotzky_mosheiff_problem_7`: there is a finitely presented group that is not
  stable, such that every set of defining relators on every finite generating tuple is fixed radius
  BS-rigid.
- `UnstableRigid.bradford_question_5_3`: there is a finitely presented group that is not stable, such that
  for every set of defining relators on every finite generating tuple the Local Statistics Matcher
  succeeds with a number of queries that is at most polynomial in 1/ε and does not depend on n.

[`UnstableRigid/ModelTests.lean`](UnstableRigid/ModelTests.lean) tries the definitions on small examples.

## The proof

The group is Γ = ⟨a, b | (b a b⁻¹) a (b a b⁻¹)⁻¹ = a²⟩. G. Baumslag introduced it in *A non-cyclic
one-relator group all of whose finite quotients are cyclic*, J. Austral. Math. Soc. 10 (1969), 497–498.

- *In a finite group the relation forces a = 1.* Let a have order m. Then c = b a b⁻¹ has order m too, and
  a = c^m a c^(−m) = a^(2^m), so m divides 2^m − 1. Let p be the smallest prime factor of m > 1. The order
  of 2 modulo p divides m and is at most p − 1, so it is 1 and p divides 1, which is impossible.
- *Γ is not stable.* Let M be odd. On ℤ/M × ℤ/M let A(x, y) = (x + 1, y), C(x, y) = (2x, y + 1) and
  B(x, y) = (2^x y, x), where the exponent x is taken in {0, …, M − 1}. Then C A C⁻¹ = A², and B A agrees
  with C B except where x = M − 1. So (A, B) violates the relation on a proportion of at most 2/M of the
  points. But A moves every point, and in every exact solution a acts as the identity.
- *Test words.* By the first step every homomorphism h from Γ to a finite group is g ↦ h(b)^e(g), where
  e : Γ → ℤ sends a to 0 and b to 1. Let s_1, …, s_k generate Γ and let u be a word with value b. Put
  p_i = s_i⁻¹ u^e(s_i). Exact solutions satisfy every p_i. For any k permutations σ_1, …, σ_k, the powers
  u(σ)^e(s_i) form an exact solution, and p_i(σ) moves exactly the proportion of points on which σ_i and
  this solution differ. So if σ has distance at least ε from all solutions, then some p_i(σ) moves a
  proportion of at least ε/(k + 1) of the points.
- *Conclusion.* With P = {p_1, …, p_k} the statistics of an exact solution are concentrated at one value,
  and those of a tuple at distance at least ε are not. This gives fixed radius BS-rigidity, and a
  test with about 99(k + 1)/ε sample points.

## What is not claimed

- The example has very few finite quotients, and this is why it can be tested. It is not residually
  finite. For residually finite groups we do not answer the questions.
- The first paper defines fixed radius BS-rigidity for a set of words and then speaks of an FR-BS-rigid
  group. We prove the strongest reading, for every presentation on finitely many generators.
- Bradford gives no formal definition of "polynomially testable". Our theorem is about the Local Statistics
  Matcher. Since it is one of the algorithms that are allowed, this also answers the reading with the most
  efficient algorithm. That last remark is not formalized.
- The second theorem bounds the number of queries. It says nothing about the running time of the matcher,
  which the first paper warns can be larger.
- An answer with this group was first committed to the repository
  [SauersML/group-approximation](https://github.com/SauersML/group-approximation) on 16 December 2026
  (04:30 UTC). The simpler permutations A, B, C used here were found later on the same day.
- Searches of arXiv, Zenodo, Semantic Scholar and the web on 15 and 16 December 2026 found nobody who answers
  the questions. MathSciNet, zbMATH, Google Scholar and MathOverflow were not searched. No claim of priority
  is made.

## Checking it

`comparator-unstable-rigid.json` names the compared theorems. The workflow `Palomar package` builds the
package, prints the axioms of both theorems (only `propext`, `Classical.choice` and `Quot.sound` are
allowed) and, when the commit message asks for it, runs the complete Palomar preflight.

## How it was made

Claude (Anthropic) found the argument, wrote the Lean proof and wrote all text, under the author's
direction. Another AI agent compared the statements with the two papers. No human expert has reviewed this
work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
