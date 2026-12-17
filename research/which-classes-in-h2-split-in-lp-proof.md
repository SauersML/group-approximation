---
rg: 2
id: which-classes-in-h2-split-in-lp-proof
kind: route
title: "Diagonal actions; averages; a free lattice of the same Lie group; and a theorem on relative property (T) for central extensions"
target: which-classes-in-h2-split-in-lp
requires:
  - untwisting-a-central-extension-costs-its-distortion
---

The notation is that of the claim. Choose for each `g` in `Γ` a lift `s(g)` in `E_c`, with `s(g) s(g') = s(gg') e^(c(g, g'))`. If `B` is an untwisting of `E_c` over an action of `Γ`, then `β_g(x) = B(s(g), x)` satisfies the equation of the claim. If `β` satisfies it, then `B(s(g) e^k, x) = β_g(x) + k` is an untwisting. The two are in the same `L^p`.

**Part 1.** Another cocycle of the same class differs from `c` by the coboundary of a function `η: Γ -> Z`. Then `β_g + η(g)` or `β_g - η(g)` solves the new equation, and it is in the same `L^p`. If `c` splits over `X` and `c'` over `X'`, then `c + c'` splits over the product `X × X'` with the diagonal action, by the sum of the two solutions, and `-c` splits by `-β`. If `kc = 0` in `H^2(Γ; Z)`, `k >= 1`, then `kc` is the coboundary of some `η: Γ -> Z`, and the constants `η(g)/k`, up to sign, split `c`. On a probability space `L^q` lies in `L^p` for `p < q`. For a subgroup restrict the action and the functions.

Let `β_g` be in `L^1` for all `g`. The numbers `b(g) = ∫ β_g dμ` satisfy `b(g) + b(g') - b(gg') = c(g, g')`. So `c` is 0 in `H^2(Γ; R)`. The kernel of the map from `H^2(Γ; Z)` to `H^2(Γ; R)` is the image of `Hom(Γ, R/Z)`, on which `Hom(Γ, R)` goes to 0. Since `Γ` is finitely generated, the quotient is finite. So `c` is a torsion class.

**Part 2.** The first sentence is part 1 of the claim quoted above. Let the restriction of `c` to a subgroup `<a, b> = Z^2` be not 0. Then lifts of `a` and `b` in `E_c` have the commutator `e^k` with `k ≠ 0`, and the commutator of their `n`-th powers is `e^(k n^2)`. So `|e^(|k| n^2)| <= C n`, and `D = 2`.

**Part 3.** `E_c` is virtually nilpotent. So `|e^k|` lies between two multiples of `|k|^(1/D)` for a whole number `D >= 1`: this follows from the length formula of D. Osin (2001) in torsion-free nilpotent groups, applied to a subgroup of finite index. If `c` is a torsion class, it splits by constants, so `|k| <= C |e^k|` and `D = 1`. If `D = 1`, there is a homomorphism from `E_c` to `R` with the value 1 at `e`, by the page quoted above, so `c` is 0 in `H^2(Γ; R)` and is a torsion class. If `D < 1/p`, then `c` splits in `L^p` over every free action, by part 2 of the claim quoted above. If `D >= 1/p > 1`, then it does not split in `L^(1/D)`, so not in `L^p`.

**Part 4.** For `p = 1` use part 1; `H^2(Γ; Z) = Z` has no torsion.

*The extension.* Let `G = PSL(2, R)`, let `G~` be its universal cover, and `ζ` a generator of the centre of `G~`. Embed `Γ` in `G` as a cocompact lattice, and let `E` be its preimage in `G~`. This is a central extension by `<ζ>`, whose class is the Euler class, up to sign `2 - 2·genus` times a generator of `H^2(Γ; Z)`, so not 0. A multiple of any class `c`, by a number that is not 0, is a multiple of this one. So, as in part 1, it is enough to split this class, with the bound on the tail.

*The space.* Let `Λ` be a torsion-free lattice in `G` that is not cocompact. It is a free group, so its preimage `Λ~` in `G~` is the product of `<ζ>` and a free group. So there is a homomorphism `φ: Λ~ -> Z` with `φ(ζ) = 1`. Let `X = G/Λ = G~/Λ~` with the invariant probability measure, and let `σ: X -> G~` be a measurable choice of representatives. Put

```text
B(g, x)  =  φ( σ(gx)^-1 g σ(x) )      for g in E.
```

The element in the bracket lies in `Λ~`, and `B` satisfies the first equation of an untwisting. Since `ζ` is central and acts trivially, `B(ζ, x) = φ(ζ) = 1`.

*The choice of `σ`.* `G` acts on the hyperbolic plane; let `o` be the point fixed by the rotations. Choose a fundamental domain `F` of `Λ` in the plane that is the union of a bounded set and of one strip in a horoball for each class of cusps of `Λ`, between two lines that end in the cusp. So two points of `F` that are deep in horoballs of one orbit of `Λ` lie in the same horoball. Choose `σ(x)` such that `σ(x)^-1 o` lies in `F`, and such that the rotation part of `σ(x)^-1`, in the decomposition of `G~` into the horocyclic translations of the cusp, the translations along a geodesic to the cusp and the rotations, lies in a fixed bounded interval. For the bounded part of `F` this means that `σ(x)^-1` stays in a compact set.

*The tail.* Fix `g` in `E`. Put `λ = σ(gx)^-1 g σ(x)`. It carries the point `q = σ(x)^-1 g^-1 o` to `σ(gx)^-1 o`, a point of `F`, and the distance of `q` from `p = σ(x)^-1 o` is a constant `r`. If `p` is not deeper than `r + 1` in one of the horoballs, then `σ(x)^-1` and `σ(gx)^-1` lie in a compact subset of `G~`, so `λ` lies in a finite set, and `B(g, x)` is bounded. Let `p` lie in a horoball at depth `t > r + 1`. Then `q` lies in the same horoball, and so does its image in `F`. So `λ = u^n ζ^k`, where `u` is the lift of the generator of the stabilizer of the cusp in `Λ` to a horocyclic translation. At depth `t` this generator moves points by about `e^(-t)`. The point `p` lies in the strip and `q` has distance `r` from it, so `|n| <= C e^t`. Now `σ(gx)^-1 = u^n ζ^k σ(x)^-1 g^-1`. For a rotation `κ` in `G~` the rotation part of `κ g^-1` differs from `κ` by an amount that is continuous in `κ` and does not change if `κ` is multiplied by `ζ`, so it is bounded. The two other factors of `σ(x)^-1` and the power of `u` do not change the rotation part. Since the rotation parts of `σ(x)^-1` and `σ(gx)^-1` lie in a fixed interval, `k` is bounded. Together

```text
|B(g, x)|  <=  C_g e^t.
```

Under the map from `x` to `p` the measure `μ` becomes the area divided by the area of `F`. The points of `F` at depth larger than `t` have an area of at most a constant times `e^(-t)`. So `μ(|B(g, .)| > m) <= C'_g / m`. In particular `B(g, .)` is in `L^p` for all `p < 1`.

**Part 5.** Let `E = E_c`, let `z` be the generator of the central subgroup of the integers that is called `e` elsewhere, and let `A~` be the preimage of `A` in `E`.

*A class that splits.* Let `B` be an untwisting of `E` over the action on `X`. For a real number `τ` let `E` act on `L^2(X)` by

```text
(π_τ(g) φ)(gx)  =  exp(iτ B(g, x)) φ(x).
```

By the first equation for `B` this is a unitary representation, and `π_τ(z^j)` is the number `exp(ijτ)`. If `τ` tends to 0, the constant function 1 is moved less and less by each `g`, by dominated convergence. So for every sequence `τ_n -> 0` the direct sum of the `π_(τ_n)` has almost invariant vectors.

*A class that is not torsion on `A`.* Suppose that the restriction of `c` to `A` is not a torsion class. Then `z` has finite order in the abelian quotient of the finitely generated group `A~`. Otherwise there would be a homomorphism from `A~` to the integers with a value `m ≠ 0` at `z`, and `m` times the restriction of `c` would be 0. So `z^j` lies in the commutator subgroup `[A~, A~]` for some `j >= 1`. The group `<z>` is central in `A~` and normal in `E`, and the pair of the quotients, `(Γ, A)`, has relative property (T). By Corollary 1.6 of Chatterji, Witte Morris and Shah (2018; see the claim) the pair `(E, [A~, A~])` has relative property (T).

*Both together.* Choose `τ_n -> 0` with `0 < jτ_n < 2π`. The direct sum of the `π_(τ_n)` has a vector that is not 0 and is invariant under `[A~, A~]`, so under `z^j`. But `z^j` acts on the summand with the number `n` as `exp(ijτ_n)`, which is not 1. Contradiction.

*The examples.* If `Γ` has property (T), take `A = Γ`. The group `Sp(2n, Z)`, `n >= 2`, has property (T), and so has its preimage in the universal cover of `Sp(2n, R)` (B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Remark 3.5.5 and Corollary 3.5.6, as cited by Ioana, Spaas and Wiersma). So the preimage of `Sp(2n, Z)` has a finite abelian quotient, and the class of this extension is not a torsion class. For the semidirect product of `Z^2` with a free group of rank at least 2 in `SL(2, Z)`, the pair with `Z^2` has relative property (T) by M. Burger (1991), and `H^2(Z^2; Z) = Z` has no torsion. QED
