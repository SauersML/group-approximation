---
rg: 2
id: no-universal-lef-group-has-listable-rules
kind: claim
title: "Some LEF group contains every finitely presented residually finite group, but no LEF group whose relations can be listed by a program does; the missing group can be chosen solvable of derived length at most three"
distinct_from:
  no-decidable-group-contains-every-fp-rf-group: "That excludes hosts with solvable word problem, of any kind. This excludes LEF hosts whose relations can be listed, also when their word problem is unsolvable. Neither contains the other."
  recursive-lef-growth-hosts-miss-some-fp-rf-group: "That excludes LEF hosts whose finite models have recursively bounded size. This needs no bound on the models, but a list of the relations."
  simple-kazhdan-lef-host-for-recursive-lef-groups: "That builds one finitely generated LEF group containing all recursively presented finitely generated LEF groups. This shows that the relations of such a host can never be listed by a program."
  lef-of-finite-presentations-is-pi2-complete: "That says how hard it is to recognize LEF groups from finite presentations. This is about groups that contain all of them, and does not follow from the degree alone."
---

> **Note of 16 December 2026: repair in progress.** The proof uses `pumped-halting-clocked-minsky-group-is-residually-finite`, and the proof of that claim uses part 3 of `kms-group-with-stop-relations-simulates-all-words`, which rests on a published lemma that is false as stated. A repair is written and is being reviewed; until then please do not cite this page as proved.

**The question.** Higman found one finitely presented group that contains every finitely presented group. For torsion-free groups there is such a group too, and it is torsion-free (Belegradek; Chiodo, arXiv:1107.1489, Theorem 3.10). What about groups that can be imitated by finite groups? A group is *LEF* if each of its finite pieces of multiplication table occurs in a finite group. A finitely presented group is LEF if and only if it is residually finite.

One finitely generated LEF group containing all recursively presented finitely generated LEF groups does exist (`simple-kazhdan-lef-host-for-recursive-lef-groups`). Can one write down rules for it?

A group is *recursively presented* if it has a presentation, with finitely or countably many generators, whose relations can be listed by a program.

**Theorem.** Let `U` be a recursively presented LEF group. Then there is a finitely presented residually finite group, solvable of derived length at most three, that does not embed in `U`. A finite presentation of such a group can be computed from a program that lists the relations of `U`.

**Corollary.** No program lists recursively presented LEF groups in such a way that every finitely presented residually finite group embeds in a group on the list.

(The direct sum of the groups on the list would be a recursively presented LEF group.)

**What it means.** All finitely presented residually finite groups live together in one LEF group, but nobody can write rules for such a group, not even an infinite list produced by a program. This is the opposite of the situation for all groups and for torsion-free groups. The known obstruction from word problems does not settle this. It excludes only hosts with solvable word problem (`no-decidable-group-contains-every-fp-rf-group`), and recursively presented residually finite groups can have an unsolvable one (Meskin; Dyson).

**The idea.** Build a finitely presented group `G` around a machine. The group contains special elements `x_0, x_1, x_2, ...`, all different from 1. The machine controls whether they can be *seen*: if the machine waited forever at stage `n`, the element `x_n` would be trivial in every finite quotient of `G`. If the machine never waits forever, then `G` is residually finite and all `x_n` can be seen. Now let the machine watch `U`. Whenever it finds a new homomorphism `G -> U`, it stops at its present stage `n` and waits until it sees that this homomorphism kills `x_n`. That must happen: if the machine waited forever, `x_n` would be invisible to finite groups, and `U`, being LEF, could not see it either. So every wait ends, `G` is residually finite, and every homomorphism to `U` has killed a nontrivial element.

**Prior work.** Chiodo and McKenzie (arXiv:1610.00313, Theorem 3.8): if a class of groups is defined by a recursively enumerable set of universal Horn sentences, it contains a recursively presented group in which all recursively presented groups of the class embed. So by the theorem the class of LEF groups has no such set of axioms; this also follows from Slobodskoi's theorem on the universal theory of finite groups (1981). Rauzy (arXiv:2111.01190v2, Proposition "RF not CE"): the finitely presented residually finite groups cannot be listed. The corollary says that they cannot be listed even if each may be replaced by a larger LEF group. Rauzy (arXiv:2002.02540): some finitely generated residually finite group with solvable word problem embeds in no finitely presented residually finite group. The machine groups are those of Kharlampovich, Myasnikov and Sapir (arXiv:1204.6506), in the pumped form of `residual-finiteness-of-finite-presentations-is-pi2-complete`.

Searched on 2026-12-16: this repository, and the web (built-in search, three queries on universal residually finite, LEF and recursively presented groups; excerpts only). We found no earlier statement of the theorem.

**Who can use this.** Anyone who looks for a universal object in a class of groups: it shows that "exists" and "can be described" can come apart, and gives a method (let the machine inside the group watch the host).

**Open.** Is there a recursively presented *sofic* group that contains all finitely presented residually finite groups, or all recursively presented sofic groups? See `sofic-higman-embedding-theorem`.
