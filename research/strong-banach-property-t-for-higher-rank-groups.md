---
rg: 2
id: strong-banach-property-t-for-higher-rank-groups
kind: claim
title: "Reported: simple Lie groups of real rank at least two and their lattices have strong property (T) for Banach spaces of nontrivial type, Sp_4 included (Ryan)"
---
**Source.** Contributed by Jack Ryan: *A Conjugacy-Circle Estimate on SU(2) and Strong Banach Property (T) for Real Higher Rank Groups of Type B_2 and BC_2*, <https://hexagonmath.org/abs/2611.01167v1>, 27 November 2026.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed. Hexagon marks it "A mix of human-written and AI-generated text. Human understanding: some parts"; the source says that Ryan directed and reviewed the work of several AI models. The source says that the core of Sections 3 to 5 is verified in Lean 4 under explicit hypotheses, among them the Fourier estimate that Section 2 proves on paper, and that the other sections, among them the proof of Theorem B, are on paper only. We have not looked at the Lean files.

**What we checked** (16 December 2026). We read Theorems A to C and the introduction. We did not check the proof.

## Statement

Let `G` be a connected real Lie group whose Lie algebra is simple and of real rank at least two, with any center, and let `Γ` be a lattice in `G`. Then `G` and `Γ` have strong Banach property (T) with respect to every class of complex Banach spaces of uniformly nontrivial type. The same holds for finite products of such groups and for their lattices (Theorem B).

The new cases are the groups of restricted root type `B_2` and `BC_2`, among them `Sp_4(R)`, its universal cover, `SO_0(2, n)` for `n ≥ 3`, and lattices such as `Sp_4(Z)`. For groups whose Lie algebra contains `sl_3(R)` the source credits Yao, arXiv:2611.30842 (a preprint), together with a theorem of de la Salle, and does not claim that part. The new tool is an estimate for averages over conjugacy circles in `SU(2)`, for functions with values in such Banach spaces (Theorem A).

**The question.** By the source, de la Salle called the real case for all spaces of nontrivial type "the main open problem on the subject".

## What it gives us

- For groups of real rank one, or for spaces of trivial type, it says nothing.
