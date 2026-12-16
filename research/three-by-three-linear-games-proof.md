---
rg: 2
id: three-by-three-linear-games-proof
kind: route
title: "Commutators with a loop are central, and a characteristic vector compresses the table to the magic square"
target: three-by-three-linear-games-need-only-two-qubits
requires: [three-by-four-questions-capture-synchronous-games]
---

Indices of rows and columns run over `{1,2,3}`. For operators with square 1 write `[x,y] = x y x y`. It is `1` if and only if `x` and `y` commute, and `[y,x] = [x,y]^{-1}`.

## 1. Linear rules as relations

Let `V_ij` be the space of linear functions `W_ij -> F_2`. Given a solution by operators, let `x_ij(v) = sum_w (-1)^{v(w)} (projection of the value w)` for `v` in `V_ij`. These are symmetries, `x_ij(v + v') = x_ij(v) x_ij(v')`, and they determine the measurement. If a row or a column has no allowed filling, there is no solution on a nonzero space, and nothing to prove. So all allowed sets are nonempty from now on. Let `D_i` be the space of all triples `v = (v_1, v_2, v_3)`, `v_j` in `V_ij`, such that `v_1(w_1) + v_2(w_2) + v_3(w_3)` is constant on the allowed fillings of row `i`, and let `ε_i(v)` be
this constant. `ε_i` is linear on `D_i`. An affine subspace is the set of all points at which these functions have these values. So the rule of row `i` says exactly that

`x_i1(v_1) x_i2(v_2) x_i3(v_3) = (-1)^{ε_i(v)}` for all `v` in `D_i`.  (R)

In the same way let `D^j` and `ε^j` describe the rule (C) of column `j`. So a solution by operators is the same as a family of homomorphisms `x_ij` from `V_ij` to symmetries that commute along rows and along columns and satisfy (R) and (C). A *classical* solution is the same with values `x_ij(v) = (-1)^{κ_ij(v)}`, `κ_ij` linear.

**Loops.** A *loop* is a family `p = (p_ij)`, `p_ij` in `V_ij`, all of whose rows are in the `D_i` and all of whose columns are in the `D^j`. Loops form a space `𝓛`. Put `σ(p) = sum_i ε_i(row i of p) + sum_j ε^j(column j of p)`, a linear function on `𝓛`.

**Lemma 1.** Let `D_i, D^j` be fixed and let `ε_i, ε^j` be any linear functions on them. There are linear `κ_ij` with `κ_i1(v_1) + κ_i2(v_2) + κ_i3(v_3) = ε_i(v)` on `D_i` and the same for all columns, if and only if `σ = 0` on `𝓛`.

*Proof.* This is a system of linear equations for the `κ_ij`. It is solvable if and only if each linear dependence between the left sides holds for the right sides. A dependence is a choice of `d_i` in `D_i` and `d^j` in `D^j` with `sum_i d_i + sum_j d^j = 0` in the direct sum of all `V_ij`. Then `p = sum_i d_i = sum_j d^j` is a loop with rows `d_i` and columns `d^j`, and the condition is `σ(p) = 0`. QED

## 2. Commutators with a loop

Let a solution by operators be given. For a loop `p`, a cell `(i,j)`, `v` in `V_ij`, and `k != i`, `l != j` consider `[x_ij(v), x_kl(p_kl)]`.

**(a) It does not depend on `(k,l)`.** Take `(i,j) = (1,1)`, `x = x_11(v)`, and write `y_kl = x_kl(p_kl)`. By (R) for row 2, `y_22 = ± y_21 y_23`. Here `y_21` commutes with `x`, by column 1, and with `y_23`. So `[x, y_22] = x y_21 y_23 x y_21 y_23 = x y_23 x y_23 = [x, y_23]`. By column 2 in the same way `[x, y_22] = [x, y_32]`, and `[x, y_32] = [x, y_33]` by row 3. Other cells are the same after renumbering rows and columns. We write `c_p(v)`, or `c_p(v; ij)`, for this element.

**(b) It is constant along rules.** Let `(v_1, v_2, v_3)` be in `D_1` and `x_j = x_1j(v_j)`. Then `c_p(v_1) = c_p(v_2) = c_p(v_3)`. For the first equation use `y = y_23`. It commutes with `x_3`, hence with `x_1 x_2 = ± x_3`. Multiply `x_1 x_2 y = y x_1 x_2` by `x_1` on the left and `x_2` on the right: `x_2 y x_2 = x_1 y x_1`. So `[x_2, y] = x_2 y x_2 y = x_1 y x_1 y = [x_1, y]`. The others, other rows, and columns are the same.

**(c) It is central.** Call `v` in `V_ij` *used* if it is an entry of an element of `D_i` or of `D^j`. If `v` is used, then `c_p(v)` commutes with all operators `x_kl(u)` of all cells, and `c_p(v)^2 = 1`. Indeed let `v = v_1` be as in (b). By (a), `c_p(v_1)` is a word in `x_11(v_1)` and `y_kl`, for each `k, l` in `{2,3}`. So it commutes with the cells `(1,l)` and `(k,1)`, that is, with the cells `(1,2), (1,3), (2,1), (3,1)`. For the same reason `c_p(v_2)` commutes with the cells `(1,1), (1,3), (2,2), (3,2)`, and `c_p(v_3)` with
`(1,1), (1,2), (2,3), (3,3)`. All three elements are equal, and the lists together contain all nine cells. Finally let `c = [x,y]` commute with `y`. Then `c^{-1} = y x y x = y (x y x y) y = y c y = c`. For used entries of columns exchange rows and columns.

**(d) It is additive.** Let `V'_ij` be the span of the used elements of `V_ij`. If `c_p(v)` and `c_p(v')` are central, then with `x = x_ij(v)`, `x' = x_ij(v')` and `y` as above, `c_p(v + v') = x x' y x x' y = x (x' y x') x y = x (c_p(v') y) x y = c_p(v') c_p(v)`. So `c_p` is a homomorphism from `V'_ij` to central symmetries.

**(e) The form.** The entries of loops are used. For loops `p, q` the element `θ(p,q) = c_p(q_ij)` does not depend on the cell, by (b). It is `[x_11(q_11), x_22(p_22)]`. This is central with square 1, so it is equal to its inverse `[x_22(p_22), x_11(q_11)] = c_q(p_22) = θ(q,p)`. By (d) `θ` is additive in `q`, and by symmetry in `p`.

**(f) The diagonal.** `θ(p,p) = (-1)^{σ(p)}`. Write `y_ij = x_ij(p_ij)`. Then `y_i3 = ± y_i1 y_i2` for `i = 1, 2`, `y_33 = ± y_13 y_23`, and `y_3j = ± y_1j y_2j` for `j = 1, 2`, `y_33 = ± y_31 y_32`. All six rules are used once, so `y_11 y_12 y_21 y_22 = (-1)^{σ(p)} y_11 y_21 y_12 y_22`. Hence `y_12 y_21 = (-1)^{σ(p)} y_21 y_12`, and `θ(p,p) = [y_12, y_21] = (-1)^{σ(p)}`.

## 3. Compression to two qubits

The elements `c_p(v)`, for all loops `p` and all `v` in the spaces `V'_ij`, are finitely many commuting symmetries. Choose a character of the commutative algebra that they generate. It turns them into signs: `c_p(v)` becomes `(-1)^{λ_p(v)}` and `θ(p,q)` becomes `(-1)^{F(p,q)}`. Here `λ_p` is linear on each `V'_ij`, `F` is a symmetric bilinear form on `𝓛` with values in `F_2`, `λ_p(q_ij) = F(p,q)` for each loop `q` and each cell, and `F(p,p) = σ(p)`.

**A characteristic loop.** `σ` is linear and vanishes on the radical of `F`. So there is a loop `p*` with `F(p*, q) = σ(q)` for all loops `q`. Put `λ_ij = λ_{p*}` on `V'_ij` and extend it to a linear function on `V_ij`. By (b),

`λ_i1(v_1) = λ_i2(v_2) = λ_i3(v_3) =: λ_i(v)` for `v` in `D_i`,  (1)

and the same for columns, with `λ^j(v)` for `v` in `D^j`. For each loop `q` and each cell, `λ_ij(q_ij) = σ(q)`.  (2)

**The square.** Let `m_ij` be the nine symmetries of the magic square on two qubits: they commute along rows and columns, `m_i1 m_i2 m_i3 = (-1)^{e_i}`, `m_1j m_2j m_3j = (-1)^{f_j}`, and `e_1 + e_2 + e_3 + f_1 + f_2 + f_3 = 1` in `F_2`. For example the rows `(Z⊗1, 1⊗Z, Z⊗Z)`, `(1⊗X, X⊗1, X⊗X)`, `(Z⊗X, X⊗Z, ZX⊗XZ)`. We look for a solution of the form

`x'_ij(v) = (-1)^{κ_ij(v)} m_ij^{λ_ij(v)}`, `κ_ij` linear on `V_ij`.

These are homomorphisms to symmetries on `C^2 ⊗ C^2` that commute along rows and columns. For `v` in `D_i`, by (1), the product along the row is `(-1)^{κ_i1(v_1) + κ_i2(v_2) + κ_i3(v_3) + e_i λ_i(v)}`. So (R) and (C) hold if

`κ_i1(v_1) + κ_i2(v_2) + κ_i3(v_3) = ε_i(v) + e_i λ_i(v)` on `D_i`, and the same with `ε^j(v) + f_j λ^j(v)` on `D^j`.

By Lemma 1 for these right sides, such `κ_ij` exist if and only if for each loop `q` the number `σ(q) + (e_1 + e_2 + e_3 + f_1 + f_2 + f_3) λ(q)` vanishes, where `λ(q)` is the common value in (2). It is `σ(q) + σ(q) = 0`. So there is a solution on `C^2 ⊗ C^2`. If `σ = 0`, there is a classical one by Lemma 1. By Lemma 0 of `three-by-four-questions-capture-proof` a solution in `M_4(C)` gives a perfect strategy with the maximally entangled state in `C^4 ⊗ C^4`, that is, with two pairs of qubits.

*Decision.* If all allowed sets are nonempty, the game is won classically if and only if `σ = 0`. If `σ != 0`, it has a solution by operators if and only if there are linear `λ_ij` with (1), the same for columns, and (2): the proof shows that they exist, and conversely they give the solution on two qubits. These are linear equations. This proves item 1.

## 4. Odd modulus

Let `d` be odd and let `W_ij = (Z/d)^(n_ij)`, with rules that are linear equations modulo `d`. Let `V_ij` be the group of homomorphisms `W_ij -> Z/d` and `ω = exp(2πi/d)`. Everything in section 1 holds with unitaries `x_ij(v) = sum_w ω^{v(w)} (projection of w)`, with `ε` in place of signs, and with `σ(p) = sum_i ε_i - sum_j ε^j`; Lemma 1 holds because a homomorphism from a subgroup of a finite abelian group of exponent `d` to `Z/d` extends to the whole group. (Nonempty sets given by linear equations modulo `d` are described by such relations, for the same reason.) So we must
show `σ(p) = 0` for a loop `p` if there is a solution by operators.

Put `y_ij = x_ij(p_ij)`. Up to powers of `ω` we have `y_i3 = (y_i1 y_i2)^{-1}` for `i = 1, 2`, `y_3j = (y_1j y_2j)^{-1}` for `j = 1, 2`, and `y_33 = (y_13 y_23)^{-1} = (y_31 y_32)^{-1}`. Collecting the powers of `ω` in the last equation, `y_11 y_12 y_21 y_22 = ω^{±σ(p)} y_11 y_21 y_12 y_22`, so `y_12 y_21 = z y_21 y_12` with the number `z = ω^{±σ(p)}`. Since `y_13` and `y_23` commute, so do `y_11 y_12` and `y_21 y_22`. As `y_11` commutes with `y_12, y_21` and `y_22` commutes with `y_12, y_21`,

`y_11 y_12 y_21 y_22 = (y_12 y_21)(y_11 y_22)` and `y_21 y_22 y_11 y_12 = (y_21 y_12)(y_22 y_11)`,

so `y_22 y_11 = z y_11 y_22`. Since `y_31` and `y_32` commute, so do `y_11 y_21` and `y_12 y_22`: `(y_21 y_12)(y_11 y_22) = (y_12 y_21)(y_22 y_11)`, so `y_11 y_22 = z y_22 y_11`. Together `z^2 = 1`. As `z^d = 1` and `d` is odd, `z = 1` and `σ(p) = 0`. This proves item 2.

## 5. One empty cell

Let the rules be arbitrary. After renumbering rows and columns let the cell `(3,3)` have one letter. By Lemma 0 of `three-by-four-questions-capture-proof` there is a solution in a von Neumann algebra with a faithful normal tracial state `τ`. Let `A_ij` be the commutative algebra generated by the measurement of the cell. Products of commuting projections that are not `0` belong to allowed fillings. So it is enough to find minimal projections `a_j` in `A_1j`, `b_j` in `A_2j`, and `c_1` in `A_31`, `c_2` in `A_32`, with

`a_1 a_2 a_3 != 0`, `b_1 b_2 b_3 != 0`, `c_1 c_2 != 0`, `a_1 b_1 c_1 != 0`, `a_2 b_2 c_2 != 0`, `a_3 b_3 != 0`.

The sum of all products `(a_1 a_2 a_3)(b_1 b_2 b_3)` is `1`. Choose one that is not `0`. It is `a_1 a_2 (a_3 b_3) b_1 b_2`, so `a_3 b_3 != 0`. It is also `a_3 (a_1 a_2 b_1 b_2) b_3`, so `a_1 a_2 b_1 b_2 != 0`. Let `M` be generated by `A_11` and `A_22`, and `M'` by `A_12` and `A_21`. These algebras commute. Put `x = a_2 b_1` in `M'` and `y = a_1 b_2` in `M`. Then `a_1 a_2 b_1 b_2 = x y`. Let `g = y y^*`. The function `m -> τ(m g)` is a trace on `M'`, because `g` commutes with `M'`. So `τ(x x^* g) = τ(x^* x g)`, that is, the norms of `x^* y` and `x y` in `L^2` agree, and `x^* y != 0`. But
`x^* y = b_1 a_2 a_1 b_2 = (a_1 b_1)(a_2 b_2)`.

Let `s_1` be the sum of the minimal projections `c` of `A_31` with `a_1 b_1 c != 0`, and `s_2` the sum of the `c` in `A_32` with `a_2 b_2 c != 0`. Then `a_1 b_1 s_1 = a_1 b_1` and `s_2 a_2 b_2 = a_2 b_2`. So `(a_1 b_1) s_1 s_2 (a_2 b_2) = (a_1 b_1)(a_2 b_2) != 0`, and `s_1 s_2 != 0`. So there are `c_1 <= s_1` and `c_2 <= s_2` with `c_1 c_2 != 0`. All six conditions hold. This proves item 3.

## 6. Four columns

In the game of `three-by-four-questions-capture-proof`, section 3, let the alphabets `A_1, A_2, A_3` have one letter. Then all rules are linear equations over `F_2`: the entries `Z, X, U` have values in the vector space `E`, and `A, D, Y` are signs of linear functions of them. By Corollary 4 of `three-by-four-questions-capture-synchronous-games` this game has a perfect finite-dimensional strategy, and each has local dimensions at least `64^h`. This proves item 4. QED

**Check by computer.** The script in the artifacts makes random tables of Pauli operators on 2 to 8 qubits whose rows and columns commute, takes all their linear relations as rules, computes loops, `F`, a characteristic loop, `λ` and `κ`, and checks that the operators on two qubits satisfy all rules. This worked for all 1260 tables. 23 of them had no classical solution.
