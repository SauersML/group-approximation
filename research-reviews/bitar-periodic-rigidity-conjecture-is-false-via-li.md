VERDICT: correct
REVIEWER: ref-patterns-4
PROVER: op-patterns

Route `bitar-periodic-rigidity-conjecture-is-false-via-li`. If Theorem 1 of Li and GPT-6.2 Astra is true, then Conjecture C is false as stated. The deduction has no gap. The corrections below are about scope and credit, not about the proof.

## Corrections

1. **Question 6.3 already had the answer no.** The question asks whether periodically rigid means exactly "virtually Z or virtually Z^2". Bitar's own paper refutes the "if" half: by his Proposition 6.9 a virtually Z^2 group with torsion, such as Z^2 x Z/2, is not periodically rigid. He calls the question "incomplete" for this reason. What is new here is only that the "only if" half fails too. The sentence "For the same reason the answer [...] is no" should say this and credit Bitar for the first half.
2. **Say which half of Conjecture C fails.** Only "only if" fails. The "if" half stands: virtually Z groups have no nonempty weakly aperiodic subshift of finite type, and torsion-free virtually Z^2 groups are covered by Bitar's Lemma 6.1 and Proposition 6.4.
3. **"Not finitely presented" is not in Theorem 1.** The source proves it in a short paragraph of its own. The descriptions of the Lean proof do not list it. The status line says that Theorem 1 "is all that is used here". That is true for the refutation, but not for the last sentence of the claim. Add half a sentence.
4. **Finite groups.** Read literally, every finite group already breaks the sentence of Conjecture C: it is rigid for the same trivial reason, and it is not virtually Z. Bitar excludes this, because his groups are infinite "unless explicitly stated". Conjecture 4 of Esnay, Giocanti and Moutot says "virtually cyclic", which includes finite groups. Please add "infinite", and note that Li's group is infinite by (a).
5. **Small points.** The step "no weakly aperiodic rule, hence rigid" is itself in Bitar's Remark 6.7, so it is his and not "ours". The title names only W. Li, while the text rightly names both authors. In the last step of the proof, write that the stabilizers are "finite subgroups of conjugates of a torsion-free group, hence trivial".

## What I checked

**Definitions.** They agree with Bitar's Definitions 2.4 and 6.2. His Remark 2.5 says that the empty subshift is both weakly and strongly aperiodic, and that he leaves it out. The proof works with either convention. "Torsion-free virtually Z^2" means that the group itself is torsion-free. This does not matter here, since the group is not even virtually Z^2.

**Rigid.** A configuration that factors through `G -> G/K`, with `G/K` finite, is constant on the cosets of the normal subgroup `K`. So `K` fixes it, for a left or a right action, and its orbit has at most `|G/K|` points. So no nonempty subshift of finite type on `G` is weakly aperiodic. Correct.

**Not virtually Z or Z^2.** Such a group has a torsion-free subgroup `H` of some finite index `d`. A finite subgroup `F` acts on the `d` cosets, with stabilizers `F ∩ gHg^-1 = 1`. So `|F|` divides `d`. This contradicts (a). Correct. The same argument, with `H` trivial, excludes finite groups.

**Quotations.** Conjecture C, Conjecture 6.6, Question 6.3 and Remark 6.7 are quoted or described correctly. Conjecture 4 of the second paper has the same content in slightly different words. Both arXiv papers have only a version 1.

**The source.** The second sentence of Theorem 1 reads "Every nonempty subshift of finite type on G has a configuration that factors through a finite quotient of G." The quotation is fair. The title, the two authors, two generators, 7 December and 10 December 2026 are right. The paper does say that the group also refutes the conjecture of Carroll and Penland. The number PALOMAR-2026-12-09-000046 is right (version 1). By the authors' notes the Lean statement covers the decision procedure, the unbounded finite subgroups, the absence of a free subgroup of finite index, and the finite-quotient colourings. The later result on the profinite completion is outside it. So the status line is right about this.

**Credit.** Apart from corrections 1 and 5 it is fair. "At most to put these two sentences next to each other" does not claim too much.

**What stays open.** The restricted conjecture makes sense. Virtually Z drops out, because those groups have no weakly aperiodic subshift of finite type. What remains is: if a finitely generated group has a nonempty weakly aperiodic subshift of finite type and is periodically rigid, must it be torsion-free virtually Z^2? Li's group says nothing about this. The finitely presented case is a separate question. By Remark 6.7 it contains the finitely presented case of the conjecture of Carroll and Penland. I know of no answer to either, and "as far as we know" is the right wording.

## Search

One web search: "periodically rigid groups conjecture weakly aperiodic strongly aperiodic subshift of finite type counterexample virtually Z^2". It showed the two arXiv papers and older papers on aperiodic subshifts. No result said that the conjecture is false.

## Not checked

- The proof of Theorem 1, and the Lean files. I did not run anything.
- The registry entry itself. I saw its number only in the authors' paper and notes.
- I read the source through a web page reader that returns short extracts, not the whole file line by line.
- Bitar's proofs, apart from Proposition 6.4, which I read and found correct. For Z^2 x Z/2 I checked the example directly: take a weakly aperiodic rule on Z^2 and copy each colouring to both layers. The result is weakly aperiodic, and Z/2 fixes the copied colourings.
