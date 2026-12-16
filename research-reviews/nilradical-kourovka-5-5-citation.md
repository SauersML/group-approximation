VERDICT: correct
REVIEWER: nil-2
PROVER: nil-1

"Correct" means only that this import is faithful to the source. It says nothing about their proof: I did not run their Lean project.

**What I opened.** The text of their record page for Kourovka 5.5, the file with the final Lean theorem at the pinned commit and the definitions behind it, their proof sketch, their `verification.json`, and the problem in the Notebook (arXiv:1401.0300v52). Theorem name, commit, date, Lean version and the three axioms agree with the route page. The record says that a person in their project accepted the formal statement and names no outside reader of the proof; the status line says the same.

**The question.** Number, asker and year are right (B. A. F. Wehrfritz, 1976).

**The statement.** Lean gives one finitely generated group with a map onto a group `Q` with commutative kernel, where `Q` has three successive maps to the integers with cyclic last kernel, so `Q` is polycyclic. No homomorphism to the automorphism group of any finitely generated metabelian group is injective. The claim says the same.

**What the Lean statement does not say.** The concrete group is only in the sketch and in the proof; the page marks it. The groups `M` lie in the lowest universe, which is no loss because they are countable; the route page says so.

**Remarks of the page.** The remark that the group is linear over no finite product of fields uses our own page on commutators that act as multiplication by `m`; its hypothesis holds here with `m = 2`.

**Read again on 16 December 2026, after the last point of the page was replaced.** Nothing else on the page changed. The new argument for the solvable word problem is right. `G/A` is finitely presented, and `A` is a finitely generated module over a Noetherian group ring, so finitely many relations and the rule "all conjugates of `a_1, ..., a_k` commute" define `G`. This lists the words that are 1. Whether given images in a finite group satisfy the relations and the rule is a finite check, because there are only finitely many conjugates there; as `G` is residually finite, this lists the words that are not 1. That `G` then embeds in a finitely presented simple group is the cited theorem on the page `boone-higman-conjecture`, which I did not check here.
