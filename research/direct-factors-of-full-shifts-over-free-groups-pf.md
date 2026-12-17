---
rg: 2
id: direct-factors-of-full-shifts-over-free-groups-pf
kind: route
title: "The numbers of periodic points are the invariants of a tensor; the tensors of X and X' multiply to one with the invariants of a pure tensor, so each has the invariants of a pure tensor"
target: direct-factors-of-full-shifts-over-free-groups
requires: []
---
**Step 1: periodic points as contractions of a tensor.** `A^F` has points that `F` fixes, so `X'` has one too, and `X` is isomorphic to a closed invariant subset of `A^F`, a subshift. A direct factor of a shift of finite type is of finite type (Meyerovitch, Proposition 3.2, for every group). So `X` is given by a finite window. The same holds for `X'`. Let `s_1, ..., s_r` be free generators such that the windows of `X` and `X'` lie in the group that they generate. As the Cayley graph is a tree, we can use the patterns in a large ball as new symbols: there are a finite set `E` and matrices `M_1, ..., M_r` over `E` with entries 0 and 1 such that `X` is isomorphic to

    { x in E^F : M_i(x(g), x(g s_i)) = 1 for all g in F and i = 1, ..., r }.

An equivariant map `φ: V -> X` is determined by `y(v) = φ(v)(1)`, since `φ(v)(g) = y(g^-1 v)`. With `σ_i(v) = s_i^-1 v` we get

    p_V(X) = sum over y: V -> E of the product over v in V and i of M_i(y(v), y(σ_i v)).            (1)

Let `W_i` be a copy of `C^E` with the basis `δ_e`, and `T` in `End(W_1) ⊗ ... ⊗ End(W_r)` the tensor

    T = sum over e in E of ⊗_i (u_(i,e) ⊗ δ_e^*),     u_(i,e) = sum over e' of M_i(e,e') δ_(e').

Put a copy of `T` at each point of `V`, and for each `v` and `i` contract the vector in `W_i` at `v` with the form on `W_i` at `σ_i v`. The result is (1). It is defined for all permutations `σ_1, ..., σ_r` of a finite set `V`, and they are all allowed, because `F` is free. (Further generators may act in any way; they do not occur in (1).) Write `c_V(T)` for this contraction.

**Step 2: these are all invariants.** The group `H = GL(W_1) x ... x GL(W_r)` acts on tensors `T` by conjugation. By the first fundamental theorem of invariant theory the functions `c_V` span the polynomial invariants of `H`. We use the following facts on a reductive group `H` with maximal compact subgroup `K`, here the product of the unitary groups (Hilbert, Mumford; Kempf and Ness).

- The closure of every orbit contains exactly one closed orbit, and two closed orbits on which all invariants agree are equal.
- An orbit is closed exactly if it contains a *critical* point, that is, a point at which the norm is stationary along the orbit. Every orbit of a critical point is closed.

Here `T` is critical exactly if `tr_i(T T^*) = tr_i(T^* T)` for `i = 1, ..., r`, where `tr_i` is the partial trace over all factors except number `i`.

**Step 3: the product.** Let `T'` in `End(W_1') ⊗ ... ⊗ End(W_r')` be the tensor of `X'`, and `n = |A|`. Then `T ⊗ T'` is a tensor for the spaces `W_i ⊗ W_i'`, and for every `V`

    c_V(T ⊗ T') = c_V(T) c_V(T') = p_V(X) p_V(X') = p_V(A^F) = n^|V|.                                (2)

Let `T_0` be a critical point in the closed orbit in the closure of `H·T`, and `T_0'` the same for `T'`. All `c_V` keep their values, so (2) holds for `T_0 ⊗ T_0'`. The condition in Step 2 holds for `T_0 ⊗ T_0'` too, since `tr_i` of a tensor product is the tensor product of the `tr_i`. So `T_0 ⊗ T_0'` has a closed orbit under the product of the groups `GL(W_i ⊗ W_i')`.

Let `P_i` be an orthogonal projection of rank 1 on `W_i ⊗ W_i'`. The tensor `n · P_1 ⊗ ... ⊗ P_r` is critical, so its orbit is closed, and its contractions are `n^|V|`. So the two closed orbits are equal, and

    T_0 ⊗ T_0' = n · Q_1 ⊗ ... ⊗ Q_r     with operators Q_i of rank 1.

This is a pure tensor in the `2r` spaces `W_i ⊗ W_i'` and `(W_i ⊗ W_i')^*`. So for each of them the rank of the flattening, this space against all others, is 1. For `T_0 ⊗ T_0'` this rank is the product of the ranks for `T_0` and `T_0'`. So all these ranks are 1 for `T_0`, and a tensor with this property is pure: `T_0 = ⊗_i (a_i ⊗ β_i)` with vectors `a_i` in `W_i` and forms `β_i` on `W_i`. Hence

    p_V(X) = c_V(T_0) = λ^|V|,     λ = the product of the β_i(a_i).

For a set `V` with one point this says `λ = m`. ∎

*For `r = 1`* this is the known argument: the eigenvalues of two matrices multiply to `n, 0, ..., 0`, so each matrix has only one eigenvalue that is not 0.
