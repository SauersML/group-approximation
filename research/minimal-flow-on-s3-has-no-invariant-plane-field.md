---
rg: 2
id: minimal-flow-on-s3-has-no-invariant-plane-field
kind: claim
title: "A smooth flow on the three-sphere in which every orbit is dense leaves no smooth plane field invariant"
---

**Theorem.** A smooth minimal flow on `S^3` leaves no smooth plane field invariant. In detail:

**1. The plane field contains the flow.** Let `X` be a `C^1` vector field without zeros on `S^3`, and `E` a `C^1` plane field that contains `X` and is invariant under its flow. Then there is a compact surface that is invariant under the flow of `X`. So the flow is not minimal.

**2. The plane field is transverse to the flow.** Let `X` be a smooth vector field on `S^3`, and `E` a smooth plane field that contains `X` at no point and is invariant under its flow. Then the flow is not minimal: it has a closed orbit, or a closed invariant set that is neither empty nor everything.

**3. All other cases.** If `E` contains `X` at some points but not at all, these points form a closed invariant set, so the flow is not minimal either.

**In words.** Horocycle flows and nilflows are minimal and leave a plane field as in part 1 invariant. On the three-sphere a minimal flow, if there is one, must look different.

**What it uses.** For part 1 Frobenius' theorem, and the theorem that every foliation of the three-sphere by surfaces has a compact leaf: S. P. Novikov for smooth foliations, V. V. Solodov for topological ones (*Components of topological foliations*, Mat. Sb. 119(161) (1982), 340-354; English in Math. USSR-Sb. 47 (1984), 329-343). *We have seen the abstract of Solodov's paper and quotations from it, not the paper.* For part 2 the theorem that every contact form on the three-sphere has a closed Reeb orbit: H. Hofer, *Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three*, Invent. Math. 114 (1993). *(From memory.)*

**What it does not say.** Nothing about flows that leave no plane field invariant, and nothing about plane fields that are only continuous. For those that contain the flow see `minimal-flow-with-invariant-planes-aspherical` (smooth flows) and `minimal-flows-on-s3-and-continuous-plane-fields` (flows of class `C^1`).

**Use.** `three-sphere-has-a-minimal-flow`.

**Status.** Part 1 was proved by hand by an AI agent and read by another one. The argument for part 2 comes from the answer of an AI search tool, which called it unverified and named no source; one AI agent checked it, filled in a step and wrote it out, and two others read it. Both are short consequences of the theorems named, and may well be known. No human expert has read it. No search for earlier sources was made, and nothing is claimed about novelty.
