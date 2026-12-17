---
rg: 2
id: a-positive-average-of-worlds-contains-a-world-proof
kind: route
title: Proof that a reflection positive functional on closed diagrams is an average of functors to Hilbert spaces
target: a-positive-average-of-worlds-contains-a-world
requires: []
---

Notation as in the claim. For `f : X -> X` let `tr f` in `R` be the closed diagram; `tr(fg) = tr(gf)`, and `tr(f^†) = (tr f)^†`.

**1. The measure.** By (P) with `X = 1`, `Z(r^† r) >= 0` on `R`. Choose countably many self-adjoint generators `r_1, r_2, ...` as in (G). Then `R` is a quotient of `C[t_1, t_2, ...]`, and `Z` lifts to a positive functional `L`. For each `k`,
Nussbaum's theorem (Ark. Mat. 6, 1966; Carleman's condition in each variable) gives a unique measure `m_k` on `R^k` with the moments of `L`. By uniqueness the `m_k` are consistent, so Kolmogorov's theorem gives a probability measure `m` on real sequences. If `p` lies in the
kernel of `C[t] -> R`, then `∫ |p|^2 dm = L(p^* p) = 0`, so `p = 0` almost everywhere. The kernel has countable dimension. So almost every point is a `*`-character of `R`, and `Z(r) = ∫ χ(r) dm`.

**2. Positivity passes to almost every character.** Let `f : 1 -> X` and `F = f^† f`, a self-adjoint element of `R`. For `p` in `R`, `p^† p F = (pf)^†(pf)`, so `∫ |p|^2 F dm >= 0` by (P). We show `F >= 0` almost everywhere. Take `k` so large that `F` is a polynomial in
`r_1, ..., r_k`, and let `n = (1+F^2) m_k`. For a generator `r` put `s_j = (∫ r^(2j) dm)^(1/(2j))`, a nondecreasing sequence (if some `s_j = 0`, then `r = 0` almost everywhere and there is nothing to do). By Cauchy-Schwarz `∫ r^(2j) dn <= K s_(2j)^(2j)` with `K` independent of `j`, hence
`(∫ r^(2j) dn)^(-1/(2j)) >= K^(-1/(2j)) / s_(2j)`. As `s_j` is nondecreasing and `sum 1/s_j` diverges, `sum 1/s_(2j)` diverges. So `n` satisfies Carleman's condition in each variable, and polynomials are dense in `L^2(n)` (de Jeu, Ann. Probab. 31, 2003). Let `E = {F < 0}`. Its indicator is
in `L^2(n)`; choose polynomials `p` that converge to it. As `|F| <= 1+F^2`, `∫ |p|^2 F dm` converges to `∫_E F dm`. So `∫_E F dm >= 0`, and `m(E) = 0`.

Apply this to all combinations, with coefficients in `Q(i)`, of a countable basis of each `Hom(1,X)`. For almost every `χ` we get `χ(f^† f) >= 0` for all of these, and by continuity on finite-dimensional subspaces for all `f : 1 -> X` and all `X`. Fix such a `χ`.

**3. The quotient.** On `Hom(X,Y)` put `<f,g> = χ(tr(f^† g))`. Bending the leg `X` turns `f` into `f' : 1 -> X* ⊗ Y` with `<f,g> = χ(f'^† g')`. So the form is positive semidefinite. Let `N(X,Y)` be its null space. From `<hf,g> = <f,h^† g>`, cyclicity of the trace, and
`<f ⊗ id_W, g> = <f, partial trace of g over W>` it follows that `N` is an ideal for composition and tensor product, and it is closed under the dagger. Let `B_χ = B/N`. It is again dagger compact, and its trace forms are positive definite. As `<r,s> = conj(χ(r)) χ(s)` on `R`, `End(1) = C` in `B_χ`.

**4. Dimensions are whole numbers.** Let `d = χ(tr id_X) >= 0`. The symmetric group acts on `X^(⊗n)` by unitaries, and a permutation `s` has trace `d^(number of cycles of s)`. The antisymmetrizer `e_n` satisfies `e_n = e_n^† = e_n^2`, so
`χ(tr e_n) = <e_n, e_n> >= 0`. But `χ(tr e_n) = d(d-1)...(d-n+1)/n!`. If `d` is not a whole number, this is negative for `n = ⌈d⌉ + 1`. So `d` is in `{0, 1, 2, ...}`.

**5. Hom spaces are finite-dimensional.** Let `v_1, ..., v_M` in `Hom(1,Y)` be orthonormal in `B_χ`, that is `v_i^† v_j = δ_ij`. Then `p = sum v_i v_i^†` is a projection with trace `M`, and `1-p` is a projection. So `d_Y - M = <1-p, 1-p> >= 0`. Hence `dim Hom(1,Y) <= d_Y`, and
`dim Hom(X,Y) <= d_X d_Y`.

**6. The functor.** Adjoin finite direct sums; the trace forms stay positive definite. Each `End(Y)` is a finite-dimensional `*`-algebra with a faithful positive trace. It acts faithfully by left multiplication on itself, a Hilbert space for `<,>`, and this is a `*`-representation. So it is a
C*-algebra, and `B_χ` with direct sums and subobjects is a rigid symmetric C*-tensor category with `End(1) = C`. For every object `coev` and `coev^† ∘ (symmetry)` satisfy the snake identities, so all twists are trivial. Drop the objects of dimension 0, on which `F_χ` is 0, and pass to an equivalent strict category. By the theorem of Doplicher and Roberts (Invent. Math. 98, 1989) this
category is equivalent, as a symmetric C*-tensor category, to the finite-dimensional unitary representations of a compact group. Compose `B -> B_χ` with the functor that forgets the group action. This is `F_χ`, and `F_χ = χ` on `R`.

**7. Uniqueness.** Let `F` be any such functor with `F = χ` on `R`. Then `Tr(F(f)^* F(f)) = <f,f>`. So `F` kills exactly `N` and gives a faithful symmetric dagger functor on `B_χ`, which extends to direct sums and subobjects. Such functors to Hilbert spaces, with unitary coherence maps, are unique up to unitary monoidal isomorphism: Müger's appendix to
Halvorson, Theorem B.2 (https://arxiv.org/abs/math-ph/0602036).

**8. Converse and addition.** If `Z = ∫ χ dm` and `F_χ` exists almost everywhere, then `Z(f^† f) = ∫ |F_χ(f)|^2 dm >= 0`. If this is 0, then `F_χ(f) = 0` almost everywhere. By step 4 `dim F_χ(X) = χ(tr id_X)`, with mean `Z(tr id_X)`; a random number `>= 0` with mean 0 is 0 almost surely. ∎
