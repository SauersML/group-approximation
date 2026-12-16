---
rg: 2
id: finite-rank-graphs-satisfy-strong-tits-alternative
kind: claim
root: true
title: "For a locally finite graph of finite rank every subgroup of the pure mapping class group is virtually abelian or contains a nonabelian free group"
distinct_from:
  infinite-graphs-finite-type-or-everything: "That page is about graphs of infinite type and about which countable groups embed; this one is about the subgroups in the finite rank case, where the pure group is residually finite."
---

`X` is a connected locally finite graph and `PMap(X)` its pure mapping class group: proper homotopy equivalences that fix every end, up to proper homotopy. A group satisfies the *strong Tits alternative* if every subgroup, finitely generated or not, contains a nonabelian free group or is virtually abelian.

**Theorem.** If `X` has finite rank, then `PMap(X)` satisfies the strong Tits alternative.

**The question that this answers.** Domat, Hoganson and Kwak, *Generating sets and algebraic properties of pure mapping class groups of infinite graphs*, Ann. H. Lebesgue 8 (2025), [arXiv:2309.07885](https://arxiv.org/abs/2309.07885), Question 6.8 (page 34 of version 1), the last question of the paper: *"If Gamma is a locally finite graph of finite rank, does PMap(Gamma) satisfy the strong Tits alternative?"* **Yes.** They prove the Tits alternative with "virtually solvable" for finite rank, the strong form for the normal subgroup `R`, and that both forms fail for infinite rank. For finitely many ends the answer follows quickly from the theorem of Bestvina, Feighn and Handel, because then `PMap(X)` embeds in some `Out(F_N)`; the new part is the case of infinitely many ends, where the group is not finitely generated (unless the rank is 0). The proof is short: it uses this theorem and the semidirect product of Algom-Kfir and Bestvina. So `PMap(X)` satisfies the strong Tits alternative exactly if `X` has finite rank.

**In plain words.** The group is made of `Aut(F_n)` and of a second group that may be infinitely generated: for every end a word in `F_n`, where nearby ends get the same word. The only danger is an infinite commuting family of such words that is mixed up by the rest of the subgroup, as in the lamplighter group. This cannot happen: at each end the commuting words are powers of one word, and an automorphism that preserves them can only keep this word or invert it. So the squares do not mix anything.

**What we searched** (16 December 2026): this repository, the web, arXiv and Zenodo with the words strong Tits alternative, pure mapping class group, locally finite graph, finite rank; full text of the later papers arXiv:2407.07976, 2410.06531, 2410.20877, 2506.06538v3, 2508.21264, 2512.12033. The question appears in none of them as solved. We found no earlier answer.

**Status.** Proved in `finite-rank-graphs-satisfy-strong-tits-alternative-proof`, from published results, and read by one fresh AI agent, no human referee.
