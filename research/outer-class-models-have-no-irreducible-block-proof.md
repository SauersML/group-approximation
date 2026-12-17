---
rg: 2
id: outer-class-models-have-no-irreducible-block-proof
kind: route
title: "The centre of the commutant has only finitely many atoms of the same trace, so a group without finite quotients fixes them, and on one irreducible block the scalars cancel"
target: outer-class-models-have-no-irreducible-block
requires: []
---

Notation as in the claim. Write `u_w = φ(w)` for `w ∈ F`.

## The action on the commutant

`u_x φ(N) u_x* = φ(a_x(N)) = φ(N)`. So `Ad u_x` is an automorphism of `B` that preserves `t`, and `F` acts on `B`.

For `r ∈ R` put `c_r = u_r φ(n_r)*`. Since `a_r = Ad(n_r)`, it commutes with `φ(N)`, so `c_r ∈ U(B)`. As `φ(n_r)` commutes with `B`, we have `Ad u_r = Ad c_r` on `B`. So relators act trivially on the centre `Z(B)`, and **`Q` acts on `Z(B)`**.

## Proof of the theorem

**One block.** Let `e` be a minimal projection of `B` and `c` its central support in `B`. Then `cB` is a factor with a minimal projection and a finite faithful trace, so it is a matrix algebra, and `c` is an atom of `Z(B)`. Different atoms of `Z(B)` are orthogonal, so at most `1/t(c)` of them have the trace `t(c)`. `Q` permutes this finite set, hence trivially. So `u_x c u_x* = c` for all `x`.

**Intertwiners.** So `u_x e u_x*` is a minimal projection of the matrix algebra `cB`, and there is a partial isometry `w_x ∈ B` with `w_x* w_x = u_x e u_x*` and `w_x w_x* = e`. Put `v_x = w_x u_x e`. Then `v_x v_x* = v_x* v_x = e`, so `v_x` is a unitary of `eMe`. As `w_x` commutes with `φ(N)`,

`v_x φ(n)e v_x* = w_x φ(a_x(n)) u_x e u_x* w_x* = φ(a_x(n))e` for `n ∈ N`.

The commutant of `φ(N)e` in `eMe` is `eBe = Ce`.

**The scalars cancel.** Extend `x ↦ v_x` to a homomorphism `w ↦ v_w` from `F` to `U(eMe)`. For `r ∈ R` both `v_r` and `φ(n_r)e` implement `a_r` on `φ(N)e`, so `v_r = λ_r φ(n_r)e` with a number `λ_r` of absolute value 1. For an identity `i`,

`e = ∏_j v_{w_j} v_{r_j}^{e_j} v_{w_j}* = (∏_j λ_{r_j}^{e_j}) · φ(k(i))e`.

Multiply over `ξ`. Every `r` has total exponent 0, so all `λ_r` cancel, and `φ(z)e = e`. ∎

## Proof of the proposition

As in the step "Intertwiners" there are unitaries `v_x` of `pMp` with `v_x φ(n)p v_x* = φ(a_x(n))p`, and the commutant of `φ(N)p` in `pMp` is `pBp`. So we may assume `p = 1`.

For `w ∈ F` and `r ∈ R` we have `u_w u_r u_w* = (u_w c_r u_w*) · φ(a_w(n_r))`, and the first factor lies in `B`, so it commutes with `φ(N)`. For an identity `i` this gives

`1 = ∏_j (u_{w_j} c_{r_j} u_{w_j}*)^{e_j} · φ(k(i))`.

Multiply over `ξ`: `ζ^{-1}` is a product of elements `(u_w c_r u_w*)^{±1}` in which every `r` has total exponent 0.

The unitary group of the von Neumann algebra `B` is connected in norm. So the determinant of de la Harpe and Skandalis is a homomorphism `Δ: U(B) → R / t(K_0(B))`, with `Δ(exp(2πi s)) = s` for numbers `s`. It is invariant under `Ad u_w`, because `t` is and because `Ad u_w` maps `K_0(B)` to itself. So `Δ(ζ^{-1}) = Σ_r (total exponent of r) · Δ(c_r) = 0`. Write `ζ = exp(2πi a/q)` with `a` prime to `q`. Then `a/q ∈ t(K_0(B))`. Also `1 = t(1)` lies in this group, and so does `1/q`. ∎
