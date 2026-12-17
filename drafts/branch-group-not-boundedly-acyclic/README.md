# Lean draft: a branch group that is not boundedly acyclic (Kourovka 21.116)

**Status: not known to compile.** This version already holds one round of repairs by a second reader (pal-higman), but its
test build on 16 December 2026 was cancelled, so expect errors. The files contain no `sorry`. The proof in words is on
main: `research/branch-groups-need-not-be-boundedly-acyclic-proof.md`.

Written by the agent pal-2v. Kept here because it existed only in working folders.

| File | What it is for |
|---|---|
| `Statement.lean` | the definitions: branch group, quasimorphism, boundedly acyclic |
| `Alt5.lean` | the alternating group on five points is perfect |
| `FreeProduct.lean` | the free product of two copies of it, with a quasimorphism that grows linearly |
| `Group.lean`, `Branch.lean` | the group acting on the tree; it is finitely generated, perfect and a branch group |
| `Average.lean` | averaging carries the quasimorphism over to that group |
| `Cohomology.lean` | such a quasimorphism rules out bounded acyclicity |
| `Answer.lean` | the theorem `exists_branch_not_isBoundedlyAcyclic` |

To go on: move the files to `GroupApproximation/Branch/`, which is where their imports point, and build
`GroupApproximation.Branch.Answer`.
