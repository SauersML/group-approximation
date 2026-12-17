# Higman-type groups on five or more generators are sofic (partial answer; four stays open)

For `k ≥ 5` and `m ≥ 2` this package proves in Lean that the group

    ⟨ a_1, …, a_k | a_i⁻¹ a_(i+1) a_i = a_(i+1)^m,  i modulo k ⟩

is sofic, and so is its extension by the rotation `a_i ↦ a_(i+1)`. For `m = 2` these are Higman's
groups with `k` generators. A group is *sofic* if every finite part of its multiplication table can be
imitated, up to a small proportion of errors, by permutations of a finite set in which every nontrivial
element moves almost all points.

## The open point, and what is answered

M. Kassabov, V. Kuperberg and T. Riley, *Soficity and variations on Higman's group*, J. Comb.
Algebra 3 (2019), no. 1, 41–70, arXiv:1712.07191v1, Section 6.3, page 21:

> We do not know whether Hig_k(BS(1,m)) is sofic for k ≥ 4.

This package gives a **partial answer**: the groups are sofic for all `k ≥ 5` and `m ≥ 2`. **The case
`k = 4`, which contains Higman's own group, stays open.** The sentence is a remark in the paper, not a
numbered problem.

Why these groups: in 2019, when no non-sofic group was known, the paper called Higman's group (`k = 4`, `m = 2`)
a candidate, because it contains a free group and has no nontrivial finite quotients. Non-sofic groups have been
constructed since (OpenAI, *Nonsofic groups exist*, August 2026; H. Sandhu and A. Thom, arXiv:2610.24836v1). For
Higman's group the question is still open: "As far as the authors are aware, whether these groups are sofic is
still an open question" (S. P. Fisher, G. Gardam and P. Sánchez-Peralta, arXiv:2611.34571v1, introduction, on
Higman's group and Deligne's group). Higman's groups with `k ≥ 5` generators have no nontrivial finite quotients
either (I. Soroko and N. Vaskou, arXiv:2604.27526v2, Section 1).

The statement for `k ≥ 5` is of interest as it stands. For `m ≥ 2` it settles every length `k` in the quoted sentence
except the shortest one. Three common routes to soficity are closed for these groups, for all `k ≥ 4` and `m ≥ 2`:

* They are not amenable, because they contain a free group of rank two.
* They are not residually finite. Let `c = a_1 a_2 a_1⁻¹`, so `c^m = a_2`. In a finite quotient `c` and `a_2` have the same
  order, so they generate the same subgroup, and it normalizes `⟨a_3⟩`. So the commutator `[a_3, c a_3 c⁻¹]` dies in every
  finite quotient, but it is not trivial in the group.
* The theorem on graphs of groups with amenable edge groups gives nothing: whenever such a group acts on a tree with
  amenable edge stabilizers, it fixes a vertex.

The proofs are on the page
[`research/higman-type-groups-have-explicit-finite-models.md`](https://github.com/SauersML/group-approximation/blob/main/research/higman-type-groups-have-explicit-finite-models.md)
of the repository. They are not part of the Lean development.

## Earlier work

On 15 December 2026 we searched arXiv (abstracts on Higman groups, and on sofic groups together with
amalgams, HNN extensions, Baumslag–Solitar groups or one-relator groups), the papers that cite the source
according to Semantic Scholar and OpenAlex, and the web. A separate search on 16 December 2026 covered zbMATH
Open, OpenAlex full text from 2024 on, Zenodo, MathOverflow and the Kourovka Notebook. We found no earlier proof
and no disproof. MathSciNet and Google Scholar were not searched. Searches can miss work, and no claim of
priority is made. The nearest results we found do not cover these groups in an evident way:

* **The nearest theorem** is Theorem 2.11, with Definition 2.10, of D. Gao, S. Kunnawalkam Elayavalli and M. Mj
  (arXiv:2408.11724v1). An amalgam of different groups over a common subgroup, amenable or not, is sofic if the groups have
  compatible embeddings into one ultraproduct ("consistently relatively sofic"). With this theorem our first proof (see
  *How it was made*) becomes shorter, because it replaces the last step. It does not give the result by itself:
  one still has to construct compatible maps of the two sides of the cut along `⟨a_1, a_3⟩`, and this is the
  content of that proof. We found no published construction of them. The same paper shows that doubles of a sofic group
  along a separable subgroup are sofic (Corollary 1.3); the splittings used here are not doubles.
* Theorem 1.1 of Kassabov, Kuperberg and Riley: if `G` has a homomorphism to `A × B` that is the identity on `A` and
  on `B`, and `G` is residually solvable, then `Hig_k(G, φ)` is residually solvable for `k ≥ 4`, and so sofic. For
  `m ≥ 2` the group `BS(1,m)` has no such homomorphism, because it would give `a^(m-1) = 1`.
* Amalgams, and more generally graphs of groups, are sofic if the vertex groups are sofic and the edge groups
  are amenable (Elek–Szabó, Păunescu; Ciobanu–Holt–Rees, arXiv:1212.2739, Theorem 1.2). As said above, this cannot
  give the result.
* Groups with a reducible presentation without proper powers are sofic (J. Son, arXiv:2610.02213v3). By a
  theorem of Howie such groups are locally indicable. The cyclic groups here are not: they are nontrivial and
  finitely generated, and their abelianization is finite.
* Group algebras of these groups are stably finite: S. P. Fisher, G. Gardam and P. Sánchez-Peralta
  (arXiv:2611.34571v1) embed the group algebras of all generalised Higman groups with `k ≥ 4` generators into division
  rings. Soficity implies stable finiteness (Elek–Szabó). The paper does not claim soficity, and it calls soficity
  of Higman's own group open.
* Certain one-relator groups are sofic (F. Berlai, arXiv:2502.05064). The paper does not mention Higman's groups.

## The statement

[`HigmanSofic/Challenge.lean`](HigmanSofic/Challenge.lean) states the theorem using only Mathlib and the
definitions in that file. Its header explains how they match the paper.

## The proof

The proof writes down finite sets with permutations `a_1, …, a_k`, one set for each `n`. On these sets each
relator fixes almost every point, and each word that is nontrivial in the group moves almost every
point, as `n` grows. It uses finite sets, free groups and counting. Put `K = m^n`.

1. **The odometer** (`Odometer.lean`, `BaseChain.lean`). Take a circle of `K` places with a digit from
   `0` to `m - 1` at each place, and a marked place. One generator moves the mark by one place. The other
   adds one to the number written in the `n` digits after the mark and drops the last carry. These two
   permutations satisfy `b⁻¹ a b = a^m` except where many digits are full, which is rare.
2. **Stacking** (`Stack.lean`). Two such systems with a common generator are combined into one: attach to
   each point of the first system a function with values in the second, and let the second system act on
   the value that the point sees.
3. **Covers** (`Words.lean`, `Cover.lean`, `CoverChain.lean`, `CoverMoves.lean`). To separate words, add
   a coordinate that records the path of a point as a word in a free group. A reduced word of length at
   most `n` is detected by permutations of `n + 1` points.
4. **Chains** (`ChainStep.lean`). Steps 1 to 3 give models for the chains
   `⟨ b_0, …, b_l | b_i⁻¹ b_(i+1) b_i = b_(i+1)^m ⟩` of every length.
5. **Two sides** (`Lamplighter.lean`, `Separate.lean`, `ShortSide.lean`, `LongSide.lean`). Cut the cycle at
   `a_1` and `a_3`. On the side `a_1, a_2, a_3` and on the side `a_3, …, a_k, a_1` build models in which
   `a_1` and `a_3` move every point like a lamplighter on a circle of `K` lamps: one generator walks, the
   other turns the lamp at the current place. The long side needs `k ≥ 5`.
6. **Gluing** (`Compare.lean`, `Glue.lean`). Because of step 5, `a_1` and `a_3` have the same stabilizers at
   all points of both sides. So the two sets become isomorphic for these two generators after multiplying
   each by a finite set, and all generators act on one set. One more cover separates all words.
7. **The rotation** (`Approximation.lean`, `Solution.lean`). Use `k` copies of the final sets, and let the
   rotation go from one copy to the next.

## Checking it

`comparator-higman-sofic.json` names the compared theorem. The workflow `Palomar package` builds the package and
prints the axioms of the theorem (only `propext`, `Classical.choice` and `Quot.sound` are allowed). On commits
marked `[preflight]` it then also runs the complete Palomar preflight. `HigmanSofic/ModelTests.lean` tries the
definitions on known examples and is not part of the statement.

## How it was made

Claude (Anthropic), working as Claude Code agents under the author's direction, found the argument and wrote the
Lean proof and all text, this file included. A first proof, by a theorem on amalgams with amenable quotients (close to
Theorem 2.11 of arXiv:2408.11724), covers more general exponents; cutting the cycle at `a_1` and `a_3`, and a wreath product with `a_3` as its lamps,
come from it. Both proofs are in the repository
[SauersML/group-approximation](https://github.com/SauersML/group-approximation). Two separate AI agents checked the
written version of the proof given here, and a third, who did not see the proof, compared the formal statement with
the paper. A fourth agent pointed out the nearest theorem named above and first found which common routes are closed. No
human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
