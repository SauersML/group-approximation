---
rg: 2
id: quillen-conjecture-on-p-subgroup-complexes
kind: claim
title: "If a finite group has no nontrivial normal p-subgroup, then its complex of elementary abelian p-subgroups has nonzero rational homology (OpenAI)"
---
**ESTABLISHED (literature import)** by `quillen-conjecture-on-p-subgroup-complexes-via-openai`. The theorem is due to
OpenAI, [*Rational homology and Quillen's conjecture*](https://github.com/openai/math/tree/main/preprints/Rational-homology-and-Quillens-conjecture-September-24-2026), 24 September 2026.

**In plain words.** Take a finite group and a prime `p`, and look at the nontrivial subgroups in which all
elements commute and have order `1` or `p`. Build a space with one corner for each of them, joined when one lies in the other. Quillen asked whether this space can be shrunk to a point only for the obvious reason, a
normal `p`-subgroup. The answer is yes.

**Statement.** Let `G` be a finite group, `p` a prime, `A_p(G)` the poset of nontrivial elementary abelian `p`-subgroups of `G`
and `O_p(G)` the largest normal `p`-subgroup. If `O_p(G) = 1`, then the reduced rational homology of the order complex of
`A_p(G)` is not zero. (For the empty complex the homology in degree `-1` is counted, so it is not zero either.)

Quillen had shown the easy converse: if `O_p(G)` is not trivial, the complex is contractible. So for every finite `G` the
following are equivalent: `O_p(G) = 1`; the complex is not contractible; it is not acyclic over the rationals.

**History, as told in the paper.** Quillen, 1978, with proofs for solvable groups and some others. For odd `p` the statement was
known before this paper: Aschbacher and Smith (`p > 5`) and Piterman and Smith (all odd `p`) reduced it to a statement about unitary
groups, and Diaz Ramos proved that statement. The new case is `p = 2`, where Piterman and Smith, and Piterman, had narrowed down what
a smallest counterexample can look like.

**What it gives us.** No page here depends on it yet. The same holds for the poset of all nontrivial `p`-subgroups, because
Quillen showed that the two complexes are homotopy equivalent.
