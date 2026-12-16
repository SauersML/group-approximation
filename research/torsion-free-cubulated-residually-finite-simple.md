---
rg: 2
id: torsion-free-cubulated-residually-finite-simple
kind: claim
title: "Every torsion-free non-elementary virtually special hyperbolic group is fully residually finite simple, with simple quotients that contain any given alternating group; finitely many such groups have common ones"
---

Let `𝒞` be the class of torsion-free, non-elementary, virtually special word hyperbolic groups, as in `common-quotients-of-cubulated-hyperbolic-groups`.

**Theorem.** Let `G_1,...,G_k ∈ 𝒞`, let `M_i ⊂ G_i` be finite sets and `n ∈ N`. Then there are a finite simple group `S` that contains a copy of `Alt(n)` and epimorphisms `ρ_i: G_i -> S` such that `ρ_i` is injective on `M_i` for every `i`.

**What this answers.** P.-E. Caprace, arXiv:1709.05949, Problem 5.19(i): "Is every non-elementary virtually special hyperbolic group `G` with `E_G(G) = {1}` fully residually finite simple? Fully residually alternating?" For torsion-free `G` (then `E_G(G) = {1}` holds automatically) the answer to the first question is yes, and the conclusions of Corollaries 5.9–5.11 and 5.17 there, which are stated under the hypothesis that all hyperbolic groups are residually finite, hold for these `G` without
any hypothesis (for 5.10 note that a finite group `E` embeds in `Alt(|E|+2)`). This matters because hyperbolic groups that are not residually finite have been announced (arXiv:2612.02155). For groups with torsion see `virtually-special-groups-residually-finite-simple`. Not answered: whether `S` can be an alternating group.

**Known before.** The survey lists as fully residually finite simple, among others: free groups, limit groups, free products of residually finite groups, closed 3-manifold groups contained in `SL_2` of the algebraic numbers (Long–Reid), and `Out(F_n)`, `n ≥ 3`. Since groups in `𝒞` are linear, strong approximation (Matthews–Vaserstein–Weisfeiler, Nori, Weisfeiler) gives many finite simple quotients of bounded rank for subgroups of finite index, and for `G` itself when it is Zariski-dense in a connected simple group. The
theorem is about `G` itself, without such a hypothesis, and gives simple quotients of unbounded rank. The class `𝒞` contains for instance all non-cyclic torsion-free finitely presented `C'(1/6)` groups (Wise, *Cubulating small cancellation groups*). We found no earlier answer to the quoted question (search of 2026-12-16).

**Consequences.** 1. Every group in `𝒞`, with any finite generating tuple, is a limit of non-abelian finite simple groups in the space of marked groups. 2. So are all limits of groups in `𝒞`, in particular the torsion-free Tarski monsters of `sofic-torsion-free-tarski-monsters-exist`.
