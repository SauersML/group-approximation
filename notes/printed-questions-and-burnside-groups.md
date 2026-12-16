# Ten printed questions, and what free Burnside groups say about them

B(m, n) is the free Burnside group of rank m ≥ 2 and large odd exponent n. A(m, n) is Adian's torsion-free group: its center is infinite cyclic and the quotient by the center is B(m, n). Both are nonamenable and have no nonabelian free subgroup. We asked of each question below whether B(m, n) or A(m, n) decides it in half a page.

**Result.** Burnside groups decide none of the ten questions completely. They show that one assumption is needed (number 4). Number 2 has a short answer of another kind; we found no earlier one. Numbers 1 and 3 were already answered by others, and number 8 in part. Every question was read in the cited source, on 2026-12-16.

| | Question | Source | Answer |
|---|---|---|---|
| 1 | Is there a central extension 1 → Z → E → G → 1 with Z undistorted in E that is not quasi-isometrically trivial? | Frigerio–Sisto, arXiv 2003.01146, Question 1.9 | Answered: no. B. Tao, arXiv 2511.21306, Lemma 3.3, after Neumann and Reeves. A short proof and more: `undistorted-central-subgroup-splits-off-coarsely` |
| 2 | Are bounded (weakly bounded) real classes real combinations of bounded (weakly bounded) integral classes? | same paper, Question 1.16 | **No**, already in degree 2 for a finitely generated group: `bounded-class-outside-the-span-of-integral-classes`. For bounded classes also no for a finitely presented group: `simplicial-volumes-of-one-group-accumulate-at-zero`. For weakly bounded classes of finitely presented groups it is open. |
| 3 | Is the class of a quasi-isometrically trivial central extension bounded? | Neumann–Reeves; same paper, Question 1.1 | Answered there: no. Whether B(m, n) also gives an example: see below. |
| 4 | Let G be finitely generated, not a torsion group, of cost > 1. Is its Tarski number at most 5? | Ershov–Golan–Sapir, arXiv 1401.2202, Problem 5.7(b) | Not decided. But A(m, n) shows that the assumption on the cost is needed: it is torsion-free with Tarski number between 6 and 14. `torsion-free-groups-have-all-tarski-numbers` |
| 5 | What is the smallest Tarski number of a group in which all m-generated subgroups are finite? | same paper, Problem 5.6 | Not decided. For m = 1 it is 6. B(m, n) has infinite 2-generated subgroups, so it says nothing for m ≥ 2. |
| 6 | Is there a sequence of finitely generated nonamenable groups, each a quotient of the one before, with Tarski numbers tending to infinity? | same paper, Problem 4.7 | Not decided. The groups B(m, n) for fixed odd n ≥ 665 all have Tarski number at most 14. |
| 7 | Is having a nonabelian free subgroup invariant under quasi-isometry? | Farb; same paper, Remark 1.4 | Not decided. B(m, n) and A(m, n) are on the same side. |
| 8 | Is every unitarisable group amenable? (Dixmier) Are free Burnside groups unitarisable? (Pisier) | Monod–Ozawa, arXiv 0902.4585 | Dixmier's question is not decided. B(m, np) is not unitarisable for odd n ≥ 3 and odd p ≥ 665 (their theorem on Burnside groups). They call this a partial answer to Pisier's question. |
| 9 | For which properties P are there uncountably many quasi-isometric, pairwise non-isomorphic groups with P? | Vankov, arXiv 2511.14277 | Not decided for P = "no nonabelian free subgroup". See below. |
| 10 | Is every left-orderable group without nonabelian free subgroups locally indicable? | Conjecture of Linnell, quoted in arXiv 2006.14048, introduction | Not decided, and A(m, n) cannot help: it is not left-orderable. See below. |

**Numbers 3 and 9: what is missing.** By Adian and Atabekyan ([arXiv 1811.07167](https://arxiv.org/abs/1811.07167), Corollary 1), for odd n ≥ 665 the group F/[F, Fⁿ] has a free abelian center of countable rank, with the relators A_jⁿ as a basis. So every function on the set of relators defines a homomorphism q : Fⁿ → ℤ that is trivial on [F, Fⁿ], and with it a central extension of B(m, n) by ℤ. By `undistorted-central-subgroup-splits-off-coarsely` this extension is quasi-isometrically trivial exactly when |q(w)| ≤ K|w| for all w in Fⁿ, with a constant K. For bounded functions it would be enough to know that a word of length x in Fⁿ is a product of at most Cx conjugates of relators and their inverses. The best printed bound that we found is (2/n)x^{19/12}, for odd n ≥ 2^48 or n ≥ 2^48 divisible by 2^9 and a slightly different set of relators (Grigorchuk and Ivanov, [arXiv 0902.1358](https://arxiv.org/abs/0902.1358), Theorem 1.10). *Question: is there a linear bound?* It would imply that ⟨d⟩ is undistorted in the corresponding torsion-free group.

**Number 10: a lemma.** *Let E be a left-orderable group in which every element has a central power xⁿ, n ≥ 1. Then E is abelian.*

*Proof.* Let < be a left order. If x > 1, then xⁿ > 1 for all n ≥ 1, and if x < 1, then xⁿ < 1. Let x > 1 and y in E, and let xⁿ be central, n ≥ 1. Then (y⁻¹xy)ⁿ = xⁿ > 1, so y⁻¹xy > 1. So < is also a right order. Suppose now that xy ≠ yx. Then y⁻¹xy < x or y⁻¹xy > x. In a two-sided order u < v implies uⁿ < vⁿ. So (y⁻¹xy)ⁿ ≠ xⁿ, a contradiction. ∎

All n-th powers in A(m, n) are central, and A(m, n) is not abelian. So it is not left-orderable, although it is torsion-free. We did not search for the lemma in the literature; it is probably known.

**How the list was made.** We read the sources in their arXiv versions (for numbers 1 to 3 also the journal version). Whether the questions were answered later was checked only for numbers 1 and 2; for number 1 our own search missed the answer and the referee found it.
