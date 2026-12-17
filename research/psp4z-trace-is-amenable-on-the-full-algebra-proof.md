---
rg: 2
id: psp4z-trace-is-amenable-on-the-full-algebra-proof
kind: route
title: "Congruence quotients give finite-dimensional representations whose traces converge to the canonical one"
target: psp4z-trace-is-amenable-on-the-full-algebra
requires: []
---

**Definition used.** A tracial state `τ` on a separable unital C*-algebra `A` is amenable if there are unital completely positive maps `φ_k : A → M_(n_k)` with `||φ_k(ab) - φ_k(a) φ_k(b)||_2 → 0` and `tr(φ_k(a)) → τ(a)` for all `a, b` in `A`. Here `tr` is the normalized trace and `||x||_2² = tr(x*x)`. This is one of the equivalent forms in N. Brown, *Invariant means and finite representation theory of C*-algebras*.

**1. Finite quotients.** Let `g` be a matrix in `Sp_4(Z)`, different from `1` and `-1`. Then `g - 1` and `g + 1` each have an entry that is not 0. If `N` is larger than the absolute values of all entries of both matrices, `g` is neither `1` nor `-1` modulo `N`. So the image of `g` in the finite group `Q_N = Sp_4(Z/N)/{1, -1}` is not 1. Hence for each `g ≠ 1` in `G = PSp_4(Z)` the image in `Q_N` is not 1 for all large `N`.

**2. The maps.** Let `φ_N` be the homomorphism from `C*(G)` to the matrices of size `|Q_N|` that comes from `G → Q_N` and the left regular representation of `Q_N`. It exists because `C*(G)` is the full algebra. It is a homomorphism, so the first condition holds exactly. For `g ≠ 1` we have `tr(φ_N(g)) = 0` for all large `N`, by step 1, and `tr(φ_N(1)) = 1`. So `tr ∘ φ_N` converges to `τ` on the group ring. The group ring is dense and all these functionals have norm 1, so they converge on all of `C*(G)`. QED
