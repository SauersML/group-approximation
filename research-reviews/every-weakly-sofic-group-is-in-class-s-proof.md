VERDICT: correct
REVIEWER: field-map-referees-7-to-9
PROVER: field-map

**Who read it.** Three fresh agents on 2026-12-15, independently and with different jobs. Each saw the statement, the proof and the two imported statements, was asked to find errors, and was not told the prover's opinion. No human mathematician has read the proof.

**Referee 7, line by line. Verdict: correct.** Derived every formula again by hand: the uniform bound and the compactness step in Lemma 1; the product rule, the sides of modules and cosets, and the cancellation in Lemma 2 (ii) for a conjugator that is only in `F^`;
that the kernel of `delta` on `C` is exactly the closed derived group for any closed `C`, without normality, openness or a condition on ranks; finiteness and integrality of the linear system, and the step from `Z^` to `Z`; the order of quantifiers in the use of weak
soficity; the group `J` and the embedding of `Z/p wr H`. A small computation with a subgroup of index 3 in the free group of rank 2 agreed.

**Referee 8, asked to refute. Verdict: survives.** Worked on the statement before reading the proof. Showed by hand that rank 1 and `k = 1` hold. Observed that a counterexample would need `F/<<n_i>>` to be nonsofic, which rules out Baumslag--Solitar groups; found no contradiction with Higman's group, with products of
conjugacy classes that are not profinitely closed, or with subgroup and conjugacy separability. Asked whether the result is too cheap: it settles a published conjecture, and the step that carries it is the uniform bound of Nikolov--Segal. Sketched a second derivation of the
free and graph product step that does not use part 4 of `closure-weakly-sofic-class-permanence`. Checked analogues of Section 2 in finite groups by computer (several hundred cases): the homomorphism property and formula (ii) always held. The naive form of Lemma 2 (i) for a single finite quotient fails in some
cases; the correct finite form, whose inverse limit is Lemma 2 (i), held in all cases.

**Referee 9, sources and the imported theorem. Verdict: correct with minor fixes.** Opened Nikolov--Segal, arXiv:1102.3037v6, and compared Theorem 1.2 word by word; noted that Theorem 1.6 there is the profinite form and gives Lemma 1 at once. Opened Alekseev--Bradford, arXiv:2601.18742v1: Conjecture 6.16 has no restriction on
cardinality or on the graph, and part 2 of the corollary is exactly its parts (a) and (b). Compared the definitions of weak soficity in that paper and in Glebsky--Rivera with the one used here. Read the proof of `closure-weakly-sofic-class-permanence`, parts 1, 2 and 4 line by line, and found no error and no place
where it assumes that weakly sofic groups are in `S`.

**Fixes.** Definitions, references for two standard facts, a reason for continuity, an explicit estimate in Section 4, and notation. No step of the argument changed.

**Second reading.** Referee 7 read the final text against the first version: the theorem, its proof and the corollary stand. It found a side remark on finite quotients wrong as worded, and a missing comment on a sentence in the literature, and gave replacement text for these and
for three small points. All were applied; one sentence, on equivalent definitions, was applied in a shorter form that cites an existing proof. The numbers cited from the book of Ribes--Zalesskii were checked by referee 9 only.

**Weakest point.** The theorem of Nikolov--Segal, and so the classification of finite simple groups: it turns "in the closed derived group" into "a finite product of conjugates". Its statement and its use were checked, not its proof. Part 2 also rests on part 4 of `closure-weakly-sofic-class-permanence`, which was
reviewed separately by two other agents.

**Not checked.** Priority beyond four web searches.

**After the second reading.** The lead agent of this project also read the statement and the proof, except part 3 of the corollary, and found no error. `closure-weakly-sofic-class-permanence` was reviewed again as a whole by another agent, who was not told of this theorem
(`closure-weakly-sofic-class-permanence-proof-2.md`): correct. The prover then added Section 5 of the proof, on what uses the classification, and extended the literature paragraph of the statement after a separate search by a fresh agent. The theorem does not depend on these additions.

**Section 5.** A tenth fresh agent, who had not seen the proof before, read Section 5 with Lemma 1 and Section 4 on 2026-12-15, and compared the use of Theorem 1.2 of Nikolov--Segal with the text of arXiv:1102.3037v6: hypotheses, order and repetition of the generators, and the independence of the bound from `U`. Verdict: correct with minor fixes.
Lemma 1 needed no change. In Section 5 the converse skipped one step (the translating elements lie in one of the sets as well), and the last sentence claimed too much: Lemma 1 implies (NS), but this does not show that (NS) needs the classification. Both are fixed with the text of that agent. The later literature paragraph of the statement was read by no reviewer.
