---
rg: 2
id: kadison-similarity-holds
kind: claim
title: "Every bounded unital homomorphism from a C*-algebra to the operators on a Hilbert space is similar to a *-homomorphism (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Kadison's similarity theorem through uniform derivation estimates*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Kadisons-similarity-theorem-through-uniform-derivation-estimates-September-23-2026/paper.pdf), 23 September 2026, Theorems 1.1 and 1.2 and Corollary 1.3.

**Statement.** 1. Let `A` be a unital complex C*-algebra, `H` a complex Hilbert space, and `π : A -> B(H)` a bounded unital algebra homomorphism. Then there is a
   bounded invertible `S` such that `a -> S π(a) S^{-1}` is a `*`-homomorphism. Separability or nuclearity is not assumed. `S` depends on `π`, and part 1 gives no bound for `||S|| ||S^{-1}||`.
2. There is an absolute constant `C` such that for every von Neumann algebra `P` on a Hilbert space `K`, every `Y` in `B(K)`, every `h >= 1` and every `X` in `M_h(P)`,
   `||[Y ⊕ ... ⊕ Y, X]|| <= C ||X|| sup{ ||Ya - aY|| : a in P, ||a|| <= 1 }`.
3. Every von Neumann algebra `M` on every Hilbert space is hyperreflexive with constant at most `2C`:
   `dist(T, M) <= 2C sup{ ||(1-e)Te|| : e a projection in M' }` for every `T` in `B(H)`.

**The question it answers.** Kadison's similarity problem of 1955. It was known for nuclear algebras, for algebras without tracial states and for cyclic representations, among others.

**What it gives us.**
-  A representation of a group `G` that is bounded on the whole algebra `C*(G)` is as good as a unitary one. So the difference between bounded and unitary representations of groups lies entirely
  in representations that do not extend to `C*(G)`. Such representations exist for every non-amenable discrete `G` (`unitarizable-groups-are-amenable`): they extend to bounded unital homomorphisms on `ℓ^1(G)`, but not to `C*(G)`.
- Part 2 gives one such constant for every von Neumann algebra. The attempts on `stw99-problem-xcix-z-stability-kadison-kastler` use a constant of this kind, but there it already
  follows from the hypothesis that `A` is Z-stable. So part 2 does not remove the obstacle named on that page.
