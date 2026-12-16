---
rg: 2
id: amenable-groups-are-good-in-dimension-four
kind: claim
title: "Reported: every amenable group is good in the sense of Freedman and Quinn, so the topological disc embedding theorem holds for it (Peng)"
distinct_from:
  good-groups-have-no-persistent-finite-cohomology: there "good" is Serre's condition on cohomology with finite coefficients; here it is the condition of Freedman and Quinn on discs in four-manifolds. The two have nothing to do with each other.
---
**Source.** Contributed by Xuyang Peng: *Amenable groups are good in four-dimensional topology*, <https://hexagonmath.org/abs/2612.02362v1>, 15 December 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, no Lean. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the source names GPT-6.3 Astra as the author of proofs and text.

**What we checked** (16 December 2026). We read Theorem 1.1, Section 1.1 and the finite alternative (Theorem 2.1). We did not check the proof.

## Statement

Every discrete amenable group `Γ` is good: in every disc-like capped grope of height 3/2, and for every homomorphism from its fundamental group to `Γ`, there is a properly immersed disc with the same framed boundary whose double point loops all lie in the kernel (Theorem 1.1). `Γ` need not be finitely generated.

By the paper, the topological disc embedding theorem, topological surgery in dimension four and the s-cobordism theorem in dimension five then hold for all amenable fundamental groups. It names Problem 4.46(8) of the K3 problem list as the question that it answers.

**Known before,** as cited there: elementary amenable groups (Freedman; Freedman-Quinn), groups of subexponential growth (Freedman-Teichner; Krushkal-Quinn), and closure under subgroups, quotients, extensions and directed colimits.

## The idea

Either one can choose one cap for each branch so that no two chosen caps meet, or there is a walk with trivial label through the double points that changes caps at every turn; it need not be closed, its ends may lie on different branches. For groups of subexponential growth such a walk is found by counting. Here a Følner set replaces the count: the graph of double points is lifted over a finite set that is almost invariant, and the length of the walk is at most the size of this set.

## What it gives us

- An example of how a Følner set replaces a growth estimate in a finite combinatorial argument.
- OpenAI proved that the free group `F_2` is not good (*A boundary-only obstruction to four-dimensional disk embedding*, 24 September 2026; `free-groups-are-not-good-for-disk-embedding`). Goodness passes to subgroups, so no group with a nonabelian free subgroup is good. Together with this report only nonamenable groups without free subgroups are left. The paper calls it a separate question whether every good group is amenable.
- See also `four-dimensional-surgery-fails-for-free-groups`.
