---
rg: 2
id: sofic-higman-embedding-theorem
kind: claim
root: true
title: "Every sofic group with listable relations embeds in a finitely presented sofic group"
distinct_from:
  sofic-safe-finite-presentation-compiler: "That asks for one computable family of finitely presented groups that are sofic exactly for infinite sets. This asks for a sofic finitely presented group around every sofic group with listable relations. A version of this that is computable in the presentation would give that one."
  amenable-boone-higman: "That is about amenable groups with solvable word problem and simple hosts. This is about sofic groups with listable relations, and the host need not be simple."
  no-universal-lef-group-has-listable-rules: "That settles for LEF groups that no single group with listable relations contains all the others. This asks about each sofic group separately; whether one sofic group can contain all of them is the second question on this page."
---

**OPEN.** Higman's embedding theorem (1961) packs any list of rules that a program can write into finitely many rules: a finitely generated group embeds in a finitely presented group if and only if its relations can be listed. Can this be done without losing the finite pictures? A group is *sofic* if it can be imitated by finite permutations.

1. **Each group.** Does every sofic group with listable relations embed in a finitely presented sofic group?
2. **One for all.** Is there one finitely presented sofic group that contains all of them? Is there at least one sofic group with listable relations that contains all of them?

The same can be asked for hyperlinear groups (matrices, average norm) and MF groups (matrices, operator norm). If all groups were sofic, Higman's own theorem would answer both questions. Since nonsofic groups exist, his host is not sofic: it contains them.

**What is known for other classes.** The three columns ask for one countable group in the class that contains all groups of the class with listable relations: any such group, one whose relations can be listed, a finitely presented one.

| Class | any | with listable relations | finitely presented |
|---|---|---|---|
| all groups | yes | yes | yes (Higman) |
| torsion-free groups | yes | yes | yes (Belegradek; Chiodo, arXiv:1107.1489, Theorem 3.10) |
| left-orderable, locally indicable, unique products | yes | yes | yes (`higman-theorem-for-classes-closed-under-extension`; for left-orderable groups Bludov and Glass) |
| LEF groups (exact finite pictures) | yes | **no** (`no-universal-lef-group-has-listable-rules`) | no |
| amenable groups | yes | **no** (`no-universal-amenable-group-has-listable-rules`) | no |
| sofic, hyperlinear, MF groups | yes | open | open |

The first column is easy for the last three rows: there are only countably many programs, and the direct sum of countably many groups of the class is in the class.

For LEF groups question 1 has the answer no as well. A finitely presented LEF group is residually finite and has solvable word problem (McKinsey), and there are residually finite groups with listable relations and unsolvable word problem (Meskin; Dyson). For amenable groups question 1 is Problem 1.7 of Olshanskii and Osin, arXiv:1202.6437; we found no answer.

**The two questions are one question, under a condition.** Consider the implications "if these equations hold, then that one holds" that are true in all sofic groups. Suppose a program can list them. Then by Chiodo and McKenzie (arXiv:1610.00313, Theorem 3.8) there is a sofic group with listable relations that contains all others. If the answer to question 1 is yes, this group embeds in a finitely presented sofic group, and this one group answers question 2. So under this condition question 1 is about one single group. Whether such a list exists is not known here (`nonimitable-groups-break-a-finite-law`).

**What does not decide it.**

- *The word problem.* This is the obstacle for exact finite pictures, but not here: there are finitely presented solvable groups with unsolvable word problem (Kharlampovich, 1981), and solvable groups are sofic.
- *The arguments of the two pages in the table.* The one for LEF groups needs elements that become visible to finite groups only when a machine moves on. The one for amenable groups needs that free groups are not in the class.

## Attempts

**1. The rope that works for MF groups.** `mf-safe-finite-presentation-compiler` builds finitely presented groups whose good branch is MF, by Higman's rope with a subgroup of a product of free groups as witness. It does not prove the MF form of question 1. In the last step finite models of the given group `G` have to extend to the witness. The proof takes them from a finitely presented residually finite group that contains `G` (`graph-witness-product-supplies-tensor-sync`). So it repairs a bad presentation of a group that already has a good host, and does not find a host. For sofic groups there is a further obstacle in the same place, described in `sofic-safe-finite-presentation-compiler`. *What would revive it:* a way to extend approximate models of `G`, not exact ones, to a finitely presented group around it.

**2. Tilings.** Subshifts given by a list of forbidden patterns on a line are factors of tilings of the plane with finitely many local rules (Hochman; Aubrun and Sablik; Durand, Romashchenko and Shen). This is Higman's theorem for dynamics, and it keeps invariant measures. One would like to pass from the subshift to its full group. This needs finitely presented full groups of the tilings, which are known only for special ones (`fp-infinite-simple-amenable-group`). *What would revive it:* a finitely presented sofic group that contains the full group of a tiling, without being equal to it. We have not worked on this.

**Searches.** On 2026-12-16 we searched this repository and the web (built-in search: Higman embedding for sofic groups; universal finitely presented sofic group; Higman embedding for amenable groups; excerpts only). We found neither the question for sofic groups in print nor an answer.
