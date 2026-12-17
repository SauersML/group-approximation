---
rg: 2
id: mf-groups-have-models-containing-the-regular-one-proof
kind: route
title: "Take an eigenvector for each group element, add the trivial and the conjugate model, and raise to a tensor power before letting the error go to 0"
target: mf-groups-have-models-containing-the-regular-one
requires: []
---

**What I am least sure of.** No step; the proof uses only the spectral theorem for one matrix, and Hulanicki's theorem (for an amenable group the full and the reduced C*-norm agree) in part 2.

**1. One finite set.** Let `φ_k : G → U(n_k)` be a model with `liminf ||φ_k(g) - 1|| > 0` for `g ≠ 1`. We may assume `φ_k(1) = 1`. Let `F` be a finite subset of `G \ {1}` and `d > 0`. There is `c` in `(0, 2]` with `||φ_k(h) - 1|| ≥ c` for all `h` in `F` and all large `k`.

For such `k` and `h` in `F` let `x_h` be a unit eigenvector of `φ_k(h)` with an eigenvalue `z_h` for which `|z_h - 1| = ||φ_k(h) - 1|| ≥ c`. Let `r = 1 ⊕ φ_k ⊕ conj(φ_k)` and `y_h = (1, x_h, conj(x_h))/√3`. Then

    p_h(g) := <r(g) y_h, y_h> = (1 + 2 Re <φ_k(g) x_h, x_h>)/3

lies in `[-1/3, 1]` for every `g`. As `2 Re z = 2 - |z - 1|^2` for `|z| = 1`, we get `p_h(h) = 1 - |z_h - 1|^2/3 ≤ 1 - c^2/3`. So `|p_h(h)| ≤ q` with `q = max(1/3, 1 - c^2/3) < 1`, and `q` doesn't depend on `k`.

For `m ≥ 1` let `ψ` be the tensor power of `r` with exponent `m|F|`, and `v` the tensor product over `h` in `F` of `m` copies of `y_h`. Then

    <ψ(g) v, v> = product over h in F of p_h(g)^m .

All factors have absolute value at most 1. For `g` in `F` the factor with `h = g` is at most `q^m`. So `|<ψ(g) v, v>| ≤ q^m` for all `g` in `F`.

If `||φ_k(g)φ_k(h) - φ_k(gh)|| ≤ e`, the same bound holds for `r`, and a telescoping sum gives the bound `m|F|e` for `ψ`. Choose `m` with `q^m < d` first. Only then choose `k` so large that all errors of `ψ` for pairs from `F ∪ {1}` are below `d`.

**2. All of `G`.** Take an increasing sequence of finite sets that exhausts `G \ {1}` and `d → 0`. This gives the model `ψ_j` and the vectors `v_j` of the theorem.

**3. The norm.** Let `x, y` be in `C[G]`, `y ≠ 0`, and let `τ` be the coefficient at 1. The numbers `||ψ_j(y) v_j||^2` tend to `τ(y* y) > 0`, and `||ψ_j(x) ψ_j(y) v_j||^2` tends to `τ(y* x* x y)`, because `ψ_j` is asymptotically multiplicative and unitary, so also compatible with `*` in the limit. So

    liminf ||ψ_j(x)||^2 ≥ τ(y* x* x y)/τ(y* y) = ||λ_G(x) y||^2/||y||^2 .

`C[G]` is dense in `ℓ^2(G)`, so the supremum over `y` is `||λ_G(x)||^2`. This is statement 1.

**4. Amenable subgroups.** Let `x` be in `C[H]`. The restriction of `λ_G` to `H` is a multiple of `λ_H`, so `||λ_G(x)|| = ||λ_H(x)||`, and this is the norm of `x` in `C*(H)` because `H` is amenable. On the other side, `g → (ψ_j(g))_j` modulo sequences that tend to 0 is a unitary representation of `H`, so `limsup ||ψ_j(x)||` is at most this norm. QED
