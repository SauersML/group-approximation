# Every free group of finite rank at least two is P P⁻¹ P for a finitely generated proper subsemigroup P

**State of the build.** GitHub Actions
[run 49879190513](https://github.com/SauersML/group-approximation/actions/runs/49879190513) built commit
`2a46461c0e3230c6085acb9ea56c1c47e4e8a6cb` on 16 December 2026 under Lean 4.37.0 with Mathlib 4.37.0, without errors.
`sorry` stands only in the Challenge file, the proofs use only the three standard axioms of Lean, and Lean's kernel
accepted all proofs of this package a second time (Mathlib was not checked again). Later commits change only this file and `formalization.yaml`.
The build was made when the package had a branch of its own. It has been moved into this folder since, and no Lean file was
changed.

**Who made it.** AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text. No human expert
has reviewed it.

Let `P` be a finitely generated subsemigroup of a free group `F` of finite rank at least two. If every element of `F`
is a fraction `f g⁻¹` with `f` and `g` in `P` or equal to `1`, then `P` is all of `F`; this is a theorem of Kielak. Do
longer products `f_1 f_2⁻¹ f_3 ⋯` also force `P` to be everything? No: three factors are already enough for a
semigroup `P` that is not `F`.

The question is from 2014. In the version of December 2025 its authors conjecture the opposite answer. The proof is one
elementary page.

## The question

B. Deroin, A. Navas and C. Rivas, *Groups, Orders, and Dynamics*, arXiv:1408.5805, version 3, page 93, Question 2.2.45. After a proof of
Kielak's theorem they write that it "still leaves open the following question, for which we conjecture a negative
answer":

> Do there exist k > 2 and a finitely-generated, proper subsemigroup P of F_n such that every element of F_n can be
> written in the form f_1 f_2^{-1} f_3 ⋯ f_k^{(-1)^{k+1}}, with all f_1, …, f_k belonging to P ∪ {id}?

The book does not write a condition on `n` in the question. For `n = 1` the answer is yes at once, with the positive
integers in `ℤ`, and Kielak's theorem needs `n ≥ 2`. So the question is about `n ≥ 2`.

**When it was asked.** The question is already in the first arXiv version of the book, of 25 August 2014 (there Question
2.2.34), and in the second, of 4 October 2016 (Question 2.2.38). The conjecture that the answer is no was added in the
third version, of 18 December 2025. We do not know an older source.

## What this builds on

**The question and its notions.**

* The question is due to B. Deroin, A. Navas and C. Rivas, in the book quoted above.
* It begins where a theorem of D. Kielak ends: *Groups with infinitely many ends are not fraction groups*, Groups Geom.
  Dyn. 9 (2015), 317–323, [arXiv:1303.1656](https://arxiv.org/abs/1303.1656), Theorem 2.3. Two factors are never enough,
  for free groups and for all finitely generated groups with infinitely many ends. According to that paper it answers a
  question of Navas, who had conjectured it for free groups. We do not use the theorem; it shows that three is the best
  number.
* Products of the same kind, `a_1 a_2⁻¹ a_3 ⋯` with factors from a monoid, are studied by P. Dehornoy, *Multifraction
  reduction I*, J. Comb. Algebra 1 (2017), 185–228, [arXiv:1606.08991](https://arxiv.org/abs/1606.08991), and its sequels,
  with the number of factors that an element needs as its *depth*. They do not treat this question, and we use nothing
  from them.
* The subject behind it is the theory of left orders on groups. The positive elements of a left order form a semigroup
  `P`, and every element of the group is then a fraction of two elements of `P` or `1`. That a left order on a free group
  of rank at least two has no finitely generated `P` goes back, according to the papers of Kielak and Šunić, to work of
  S. H. McCleary (*Free lattice-ordered groups represented as o-2 transitive l-permutation groups*, Trans. Amer. Math.
  Soc. 290 (1985)), A. Navas (*On the dynamics of (left) orderable groups*, Ann. Inst. Fourier 60 (2010)) and C. Rivas
  (*Left-orderings on free products of groups*, J. Algebra 350 (2012)).
* For groups without free subsemigroups two factors always suffice. Kielak calls this folklore; the book proves it as
  Proposition 2.2.42, by making a product `f_1 g_1⁻¹ f_2 g_2⁻¹ ⋯` shorter step by step. This is the opposite of what
  happens here.

**The proof.**

* *Pairs of neighbouring letters.* Z. Šunić, *Explicit left orders on free groups extending the lexicographic order on free
  monoids*, C. R. Math. 351 (2013), 507–511, [arXiv:1304.0837](https://arxiv.org/abs/1304.0837), decides whether a reduced
  word is positive by counting certain pairs of neighbouring letters; *Orders on free groups induced by oriented words*,
  [arXiv:1309.6070](https://arxiv.org/abs/1309.6070), goes on with this and also counts pairs of the same sign. Our semigroup
  is similar in that it is read off from such pairs. It looks only at the first and the last pair of the word, and it does
  not come from a left order of the whole group.
* *Ends.* The semigroup was found as a set of elements that map a certain set of ends of the tree of `F` into itself. The
  proof of Kielak, and its version in the book, also work with the ends of the group. The Lean proof does not mention ends.
* *Reduced words and cancellation* are used as in Mathlib's files on free groups, by Kenny Lau, with the theorem of Church
  and Rosser for reductions, which is also called Newman's diamond lemma.
* *Finite generation* and *three factors* are short direct arguments with reduced words. We know no source for them.

**Lean 4 and Mathlib,** with the work of all their contributors.

**What we opened.** The three arXiv versions of the book, in the part around the question; Kielak's paper; Šunić's two
papers, the second only in part; Dehornoy's paper. The works of McCleary, Navas (2010) and Rivas (2012) were not opened; they are cited from
the papers of Kielak and Šunić. We claim no approval by anybody cited here.

## The statement

[`FreeGroupThreeSteps/Challenge.lean`](FreeGroupThreeSteps/Challenge.lean) states two theorems, using only Mathlib and
the definitions in that file.

1. `question_2_2_45`: for every `n ≥ 2` there are `k > 2` and a subsemigroup `P` of `F_n`, generated by a finite set and
   not the whole group, such that every element of `F_n` is a product `f_1 f_2⁻¹ f_3 ⋯` of exactly `k` factors, where
   each `f_i` lies in `P` or is `1`.
2. `three_factors`, a stronger form: for every `n ≥ 2` there is a finitely generated subsemigroup `P` of `F_n` that
   contains `1`, contains no other element together with its inverse, and satisfies `F_n = P P⁻¹ P`.

`ModelTests.lean` tests the definitions: one factor is never enough for a proper subsemigroup, and for `n = 1` the
answer is yes too.

## The proof

A *letter* is a free generator or the inverse of one. Fix one generator `b`. A pair of neighbouring letters in a
reduced word is *up* if both have the same sign and, in addition, are different or both equal to `b` or `b⁻¹`. All other
pairs are *down*. A pair is up exactly when the inverse pair is up. An element is *good* if its reduced word begins with
an up pair and ends with a down pair. `P` consists of `1` and the good elements.

1. **`P` is a semigroup** (`begins_mul`, `good_mul`). In a product of two good elements at most one letter of each word
   cancels, because a down pair is never the inverse of an up pair. So the first and the last pair stay as they are.
2. **`P` is finitely generated** (`exists_split`). Between two neighbouring letters `x z` one can insert `c c⁻¹` so that
   `x c` is down and `c⁻¹ z` is up, except possibly when `x` is `b` or `b⁻¹` and `z` is not. In a good element of length at least
   five the place after the second or the third letter works. So it is a product of two shorter good elements, and
   those of length at most four generate all of them.
3. **Three factors are enough** (`exists_three`). Given `g`, choose a letter `x` such that `g x` is reduced, and a letter
   `y` of the other sign over another generator. Put `s = x y x⁻¹` and `u = x⁻¹ y x`. Then `s⁻¹` and `u` are good. If
   `g s` begins with an up pair, then `g s u` is good and `g = (g s u) u⁻¹ s⁻¹`. If it begins with a down pair, then
   `q = (g s)⁻¹` is good, so `q u` is good, and `g = u (q u)⁻¹ s⁻¹`.

`P` is not the whole group, because it contains no element of length one.

The [proof on paper](https://github.com/SauersML/group-approximation/blob/main/research/free-group-p-pinverse-p-fg-semigroup-proof.md)
uses the same semigroup in rank two. In rank three and higher its rule for up pairs, and so its semigroup, is a different
one; the proof in Lean uses one rule for all ranks.

## What is not proved here

* Kielak's theorem, by which two factors are never enough. It explains why the question starts at `k > 2`. The proof does not use it.
* Anything about free groups of infinite rank or about other groups.

## Earlier work

On 16 December 2026 we found no earlier answer, in two searches by different AI agents. The question is in all three arXiv versions
of the book, first in August 2014; the third version, of December 2025, adds the conjecture. For two factors the answer is
Kielak's theorem. Dehornoy studies products of this kind over a monoid, but not this question. zbMATH, arXiv and the
DataCite registry, which contains Zenodo, were searched; MathSciNet was not. We have no complete list of the papers that
cite Kielak's. A search can miss work, and no claim of priority is made.

## Files

| File | Content |
|---|---|
| `Challenge.lean` | the two theorems to be proved, with all definitions |
| `Statement.lean` | the same definitions, for the proof files |
| `Words.lean` | pairs of letters in reduced words, and cancellation |
| `Semigroup.lean` | the good elements, finite generation, three factors |
| `Main.lean` | the two theorems |
| `Solution.lean` | the two theorems in the words of the Challenge |
| `ModelTests.lean` | tests of the definitions |

## Who did this

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text. The AI systems used are not named
here. Other AI agents read the proof on paper and compared the formal statement with the printed question. No human
expert has reviewed this work.
