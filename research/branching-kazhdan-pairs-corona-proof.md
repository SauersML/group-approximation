---
rg: 2
id: branching-kazhdan-pairs-corona-proof
kind: route
title: "Kazhdan projections of the two subgroups have equal ranks, in the corona and in its conjugation representation"
target: branching-kazhdan-pairs-are-not-mf
requires: []
---

**Conventions.** `B^g = g B g^(-1)`. Here `(A,D)` is called a pair with elements `x_1, x_2, y` if `[A,D] = 1`, `D^x ≤ A` for
`x in {x_1, x_2, x_1^(-1)x_2}`, and `A^y ≤ D`. For an infinite set `K` of
natural numbers and `r_k ≥ 1` (`k in K`) put `Q(r) = prod_(k in K) M_(r_k) / ⊕_(k in K) M_(r_k)`, where `⊕` is the ideal of sequences with norm tending to 0. `‖·‖_2` is the
normalized Hilbert--Schmidt norm on `M_r`. A unitary of `Q(r)` lifts to a sequence of unitaries, and a projection lifts to a sequence of projections.

**Property (T).** Let `B` be a (discrete) Kazhdan group. It is finitely generated. Let `S` be a finite generating set. There is a projection `p_B in C^*(B)`, the full group C*-algebra, that maps
to the projection onto the invariant vectors in every unitary representation. So `b p_B = p_B` for `b in B`. There is a constant `c > 0` with

```text
(1)     1 − p_B ≤ c Σ_(s in S) (1−s)^*(1−s)     in C^*(B).
```

For a homomorphism `θ` from a group containing `B` to `U(Q(r))` let `P_B^θ in Q(r)` be the image of `p_B` under the *-homomorphism
`C^*(B) → Q(r)` that extends `θ|_B`. If `B ≤ C` are Kazhdan subgroups, then `P_C^θ ≤ P_B^θ`, since `C`-invariant vectors are `B`-invariant.
Also `P_(B^g)^θ = θ(g) P_B^θ θ(g)^*`.

**Step 1. The projections of a pair coincide.** Let `(A,D)` be a pair of Kazhdan subgroups in `G` with elements `x_1, x_2, y`, and
`θ : G → U(Q(r))` a homomorphism. Then `P_A = P_D`, and this projection commutes with `θ(x_1), θ(x_2), θ(y)`.

*Proof.* For a projection `P` with lift `(P_k)` the rank of `P_k` is determined for all large `k`, and unitarily equivalent projections have equal ranks
for large `k`. If `P ≤ P'`, then `‖(1−P'_k)P_k‖ < 1` and `rank P_k ≤ rank P'_k` for large `k`. If `P ≤ P'` and the ranks agree for large `k`, then `P = P'`: `‖(1−P'_k)P_k‖ → 0`, and for equal finite ranks
`‖P_k − P'_k‖ = ‖(1−P'_k)P_k‖` once this is less than 1. For `x` as above, `D^x ≤ A` gives `P_A ≤ θ(x)P_Dθ(x)^*`, so
`rank P_A ≤ rank P_D`. `A^y ≤ D` gives `P_D ≤ θ(y)P_Aθ(y)^*`, so `rank P_D ≤ rank P_A`. So the ranks agree, and

```text
P_A = θ(x) P_D θ(x)^*   for x in {x_1, x_2, x_1^(-1)x_2},       P_D = θ(y) P_A θ(y)^* .
```

So `P_A = θ(x_1)^* [θ(x_2) P_D θ(x_2)^*] θ(x_1) = θ(x_1)^* P_A θ(x_1) = P_D`. ∎

**Step 2. In 2-norm, `[D,D]` dies.** Let `(A,D)` be a pair of Kazhdan subgroups in a group `H` with elements `x_1, x_2, y in H`, and let `σ : H → U(Q(r))` be a homomorphism, with unitary
lifts `v_k(h)` of `σ(h)`. Then `‖v_k(h) − 1‖_2 → 0` for every `h in [D,D]`.

*Proof.* The unitaries `v_k(h) ⊗ conj(v_k(h))` define a homomorphism `θ : H → U(Q(r^2))`. We identify `C^r ⊗ conj(C^r)` with `M_r` with the norm `‖·‖_2`. Then
`v ⊗ conj(v)` is the map `m ↦ v m v^*`. Let `P = P_A^θ = P_D^θ` (Step 1), with lift `(P_k)`. Let `d in D`, and let `ξ_k = v_k(d)`, a unit vector of `M_(r_k)`. For
`a in A`, `‖v_k(a) v_k(d) v_k(a)^* − v_k(d)‖ → 0` since `a` and `d` commute. So by (1) for `A`, applied in `Q(r^2)` and lifted,

```text
‖(1−P_k)ξ_k‖_2^2 ≤ c Σ_(s in S_A) ‖v_k(s) ξ_k v_k(s)^* − ξ_k‖_2^2 + o(1) → 0 .
```

Let `d' in D`. Since `P = P_D^θ`, we have `θ(d')P = P`. So `‖v_k(d') v_k(d) v_k(d')^* − v_k(d)‖_2 → 0`. So `‖v_k([d',d]) − 1‖_2 → 0`. Elements whose
lifts tend to 1 in `‖·‖_2` form a normal subgroup of `H`. ∎

**Step 3. Conclusion.** Let `π : G → U(Q)` be as in the target. Put `A' = [A,A]`, `D' = [D,D]`. The abelianization of a Kazhdan group is finite, so `A'` and `D'` have finite
index in `A` and `D` and are Kazhdan. If `D^x ≤ A`, then `(D')^x ≤ A'`, and similarly for `y`. So `(A',D')` is a pair with the same
elements `x_1, x_2, y`. By Step 1, `P := P_(A') = P_(D')` commutes with the images of `x_1, x_2, y`. It commutes with `π(A)` and `π(D)`, since `A'` is normal in
`A` and `D'` in `D`. So it commutes with `π(H)`, where `H = ⟨A, D, x_1, x_2, y⟩`.

Suppose `P ≠ 1`. Let `(R_k)` be a lift of `1 − P` to projections, and `K` the set of `k` with `r_k = rank R_k ≥ 1`. `K` is infinite, and `(1−P)Q(1−P) ≅ Q(r)`. Let
`σ : H → U(Q(r))` be `h ↦ π(h)(1−P)`. Let `S` be a finite generating set of `D'`. By (1) for `D'`, and since `p_(D')` maps to
`P(1−P) = 0` in `Q(r)`,

```text
1 ≤ c Σ_(s in S) (1−σ(s))^*(1−σ(s))     in Q(r).
```

Take lifts and the normalized trace: `1 ≤ c Σ_s ‖1 − v_k(s)‖_2^2 + o(1)`. By Step 2 the right side tends to 0. This is a contradiction. So `P = 1`. Since
`b p_B = p_B`, both `A'` and `D'` act trivially, that is, `π([A,A]) = π([D,D]) = 1`. ∎

For errors that are small only in `‖·‖_2`, Step 2 fails: (1) and `P_A = P_D` then hold in `M_(r^2)` only up to errors that are small in its normalized 2-norm, and these do not control `P_k ξ_k` for the single vector `ξ_k`. That case is `branching-kazhdan-pairs-are-not-hyperlinear`, and it needs more.
