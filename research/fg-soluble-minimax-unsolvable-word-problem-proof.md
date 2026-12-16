---
rg: 2
id: fg-soluble-minimax-unsolvable-word-problem-proof
kind: route
title: Two Heisenberg groups over Z[1/p] glued along a line of slope u in their centre: the word problem reads off the digits of u
target: fg-soluble-minimax-groups-can-have-unsolvable-word-problem
requires:
  - simple-envelope-forces-solvable-word-problem
---

The proof of points 1 to 3 was written by an earlier agent of this repository. Point 4 was added on 2026-12-16, and so were the reasons for the derived length and for `K_u ≠ K_(u')`. Notation as in the target:
`R = Z[1/p]`, `P = (H(R) × H(R)) ⋊ ⟨t⟩`, `G_u = P/K_u`. In factor `i` write `a_i(α) = (α,0,0)`, `b_i(β) = (0,β,0)`, `c_i(γ) = (0,0,γ)`, and `a_i = a_i(1)`, `b_i = b_i(1)`.
Then `[a_i(α), b_i(β)] = c_i(αβ)`.

## 1. The group

- **Finitely generated.** `t^k a_i t^(-k) = a_i(p^(-k))` and `t^(-k) b_i t^k = b_i(p^(-k))`, and commutators give the centre. So `t, a_1, b_1, a_2, b_2` generate `P`.
- **`K_u` is normal,** because it is central in `H(R) × H(R)` and `t` fixes the centre `R^2`.
- **The quotient of the centre.** The map `(x, y) ↦ x − uy mod Z_p` sends `R^2` onto `Q_p/Z_p`, because `x ↦ x mod Z_p` already sends `R` onto it. Its kernel is `K_u`. So `R^2/K_u ≅ C_(p^∞)`.
- **Minimax.** `G_u` has a finite series whose factors are cyclic or quasicyclic: refine `R ⊃ Z` in each coordinate.
- **Derived length exactly 3.** Let `V = (H(R) × H(R))/K_u`. Then `G_u' ≤ V` and `V' ≤ R^2/K_u`, so `G_u''' = 1`. On the other hand `[t, a_i(α)] = a_i((1/p − 1)α)` and `[t, b_i(β)] = b_i((p − 1)β)` lie in `G_u'`,
  so `G_u''` contains the image of `c_1((p − 1)^2 R)`. Since `p − 1` is a unit of `Z_p`, this image is all of `R^2/K_u`. So `G_u'' = R^2/K_u ≠ 1`.
- **The finite residual is `R^2/K_u`.** A quasicyclic group has no proper subgroup of finite index, so `R^2/K_u` lies in the finite residual. The quotient `G_u/(R^2/K_u) = R^4 ⋊ ⟨t⟩` is finitely generated and linear over `Q`, so it is
  residually finite (Malcev).

## 2. The word problem

- A word in the generators can be evaluated in `P` by exact arithmetic in `R`. It is trivial in `G_u` if and only if its `t`-exponent and all its coordinates `α, β` vanish and its central coordinate `(x, y)` satisfies
  `x − uy ∈ Z_p`. With `y = p^(-n) y_0` and `y_0 ∈ Z`, this can be checked from `u mod p^n`. So `G_u` has solvable word problem if `u` is computable.
- Conversely, `w_n(c) = [a_1(p^(-n)), b_1(c)]·[a_2(p^(-n)), b_2(1)]` is the central element `(p^(-n)c, p^(-n))`. It lies in `K_u` if and only if `p^(-n)(c − u) ∈ Z_p`, that is, `c ≡ u mod p^n`. With an algorithm for the word problem,
  testing `c = 0, …, p^n − 1` gives `u mod p^n` for every `n`. So `u` is computable.

## 3. Consequences for overgroups

If a finitely generated group has solvable word problem, so has each of its finitely generated subgroups. So for non-computable `u`, `G_u` lies in no finitely generated group with solvable word problem. Finitely generated subgroups of finitely presented simple groups
have solvable word problem (`simple-envelope-forces-solvable-word-problem`), so `G_u` lies in no finitely presented simple group either. The hosts `(𝐀_n(O_K[1/m]) · Δ)/e_1n(L)` of `partial-torus-abels-quotients-are-isolated`, with computable corner lattice `L`,
have solvable word problem: evaluate the matrix, check that it is the identity outside the corner, and test whether the corner entry lies in `L`.

## 4. Finitely presented overgroups

- If `u` is computable, `G_u` has solvable word problem by 2. So it is recursively presented, and it embeds in a finitely presented group by Higman's embedding theorem.
- Conversely, let `G_u` lie in a finitely presented group. Then the words that are trivial in `G_u` can be enumerated. By 2, for each `n` exactly one of the words `w_n(c)` with `0 ≤ c < p^n` is trivial, the one with `c ≡ u mod p^n`. The enumeration
  finds it. So `u` is computable.

## 5. How many groups

- **The `K_u` are pairwise distinct.** Let `u ≠ u'`. Choose `n` with `u ≢ u' mod p^n` and an integer `c ≡ u mod p^n`. Then `(p^(-n)c, p^(-n))` lies in `K_u` and not in `K_(u')`.
- For a fixed finitely generated group `Γ` there are only countably many homomorphisms `P → Γ`, so only countably many normal subgroups `K` with `P/K ≅ Γ`. So the `G_u` fall into `2^(ℵ_0)` isomorphism classes. Only countably many `u` are computable, so
  `2^(ℵ_0)` of these classes have unsolvable word problem. ∎
