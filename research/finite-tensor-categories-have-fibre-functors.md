---
rg: 2
id: finite-tensor-categories-have-fibre-functors
kind: claim
title: "In characteristic p every finite symmetric tensor category has an exact tensor functor to a higher Verlinde category (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Fiber functors for finite symmetric tensor categories in positive characteristic*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Fiber-functors-for-finite-symmetric-tensor-categories-in-positive-characteristic-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Let `k` be an algebraically closed field of characteristic `p > 0` and `C` a finite symmetric tensor category over `k`, for example the finite-dimensional representations over `k` of a finite group. For some `n >= 1` there is a `k`-linear exact faithful symmetric tensor functor from `C` to
the higher Verlinde category `Ver_{p^n}(k)` of Benson, Etingof and Ostrik. These categories take the place of vector spaces: `Ver_2` is the category of vector spaces, `Ver_3` that of super vector spaces, and for each `p` they form a tower `Ver_p ⊂ Ver_{p^2} ⊂ ...`.

**The question it answers.** The finite case of a conjecture of Benson, Etingof and Ostrik. In characteristic zero Deligne's theorem gives functors to super vector spaces. For semisimple categories in characteristic `p` the target `Ver_p` is enough (Ostrik).

**Another proof.** Kevin Coulembier and Johannes Flake, [*The Benson-Etingof-Ostrik conjecture for finite tensor categories*](https://arxiv.org/abs/2610.04096), arXiv 2610.04096v3, 10 November 2026, Theorem B, prove the same theorem with the higher Frobenius functors of an earlier paper of theirs. Version 1 is of 2 October 2026. They write that four days later a commercial AI company, which they do not name, released a proof of the same conjectures, with a very different proof of the one on elementary abelian p-groups. They also write that the main ideas of their proofs were obtained with GPT-6 Astra from a formula that they had found by numerical experiments with the help of Claude Opus. Not refereed; we read the statements only.

**What it gives us.** By Corollary 8.3 every such `C` is equivalent to a category `Rep(G, φ)`: here `G` is an affine group scheme inside some `V = Ver_{p^n}`, `φ` is a homomorphism from the fundamental group of `V` to `G`, and `Rep(G, φ)` consists of the representations of `G` in `V` on which the fundamental group acts, through `φ`, in its
canonical way. So in positive characteristic the finite symmetric tensor categories are again categories of representations of groups, if "group" is read in the Verlinde categories and this condition is added, as in Deligne's theorem on super groups.

**What it leaves open.** Categories that are not finite, but of moderate growth; the paper says so.
