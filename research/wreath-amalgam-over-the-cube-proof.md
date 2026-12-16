---
rg: 2
id: wreath-amalgam-over-the-cube-proof
kind: route
title: "The two wreath products supply the flip and the triangle"
target: wreath-amalgam-over-the-cube-is-not-hyperlinear
requires:
  - branching-kazhdan-pairs-are-not-hyperlinear
  - branching-kazhdan-pairs-are-not-mf
  - residually-finite-kazhdan-group-containing-its-square
---

Both maps from `Γ^3` are injective, so `K_2`, `K_3` and `Γ^3` embed in `G`. For `i = 1,2,3` let `Γ_i ≤ G` be the `i`-th
factor of `Γ^3`. In `K_2 ≤ G` put

```text
A = Γ × 1,     D = 1 × Γ .
```

They commute, they are isomorphic to `Γ`, so they are Kazhdan and not abelian. By the choice of the maps, `D = Γ_1` and
`Γ_2, Γ_3 ≤ A`.

- `A^σ = D` and `σ = σ^(-1)`. So `σ in Y`.
- With the numbering in which `c Γ_i c^(-1) = Γ_(i+1)`: `D^c = Γ_2 ≤ A` and `D^(c^-1) = Γ_3 ≤ A`. So `c, c^2 in X`. With
  `x_1 = c`, `x_2 = c^2` also `x_1^(-1) x_2 = c in X`.

So `(A,D)` is a branching pair. By the first two required claims every homomorphism in item 1 kills `[A,A]` and `[D,D]`, hence
also their conjugates `[Γ_i,Γ_i]`. As `[A,A] ≠ 1`, `G` is not hyperlinear, not sofic and not MF.

Item 2: `Γ^2` and `Γ^3` are Kazhdan, and `K_2`, `K_3` contain them with finite index. A finite extension of a residually finite group by a
finite group of automorphisms, `N ⋊ F`, is residually finite when `N` is finitely generated and residually finite.
Item 3: `Γ^3 ≠ K_3`, and `Γ^3 ≠ K_2` since `σ` is not in the image. So the Bass--Serre tree has no global fixed point, and Kazhdan
groups acting on trees without inversion have fixed points. Item 4: an amalgam of finitely presented groups over a finitely generated
subgroup is finitely presented. ∎
