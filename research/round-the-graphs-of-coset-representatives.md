---
rg: 2
id: round-the-graphs-of-coset-representatives
kind: route
title: Correct the action of the smaller group, round the graphs of the coset representatives to invariant sets, and use that equivariant maps which agree at a point agree on its orbit
target: flexible-p-stability-is-virtual-for-kazhdan-groups
requires: []
---
Property (T) passes to subgroups of finite index and to groups that contain the group with finite index. So it is enough to prove two things for groups with property (T).

**Down.** Let `H` be a subgroup of finite index in `G`, and let `G` be flexibly P-stable. Then `G` is very flexibly P-stable, so `H` is very flexibly P-stable by Ioana, arXiv:1909.00282v3, Lemma 3.3. As `H` has property (T), it has property (tau), and by Lemma 3.2 (2) there it is flexibly P-stable.

**Up.** Let `Γ` contain `G` with finite index, and let `G` be flexibly P-stable. We show that `Γ` is.

*Preparation.* Let `N` be the intersection of the conjugates of `G` in `Γ`, a normal subgroup of finite index in `Γ` that is contained in `G`. It has property (T). Let `(T, κ)` be a Kazhdan pair for `N`, `T` finite and symmetric: if a unitary representation of `N` has a vector `f` with `||hf - f|| <= η||f||` for all `h` in `T`, then `||f - f_0|| <= (η/κ)||f||`, where `f_0` is the projection of `f` to the invariant vectors.

Let `σ_n : Γ -> Sym(V_n)` be an asymptotic action, that is, multiplicative up to `o(|V_n|)` points for each pair. Since `G` is flexibly P-stable, there are finite sets `V'_n` containing `V_n` with `|V'_n|/|V_n| -> 1` and true actions of `G` on `V'_n` that agree with `σ_n` up to `o(|V_n|)` points for each element of `G`. We only keep their restriction `ρ_n` to `N`. Extend `σ_n(γ)` by the identity to `V'_n`; this is again an asymptotic action. We write `V` for `V'_n`, omit `n`, and write "small" for `o(|V|)`.

Let `t_0 = 1, t_1, ..., t_m` represent the cosets `γN` in `Γ`. For `γ` in `Γ` let `h^γ = γhγ^-1`. A map `f` from an `N`-invariant subset of `V` to `V` is called *`γ`-equivariant* if `f(ρ(h)v) = ρ(h^γ)f(v)` for all `h` in `N` and all `v` in the subset.

*Step 1: rounding.* Let `t = t_i`, `i >= 1`. Consider the action of `N` on `V x V` given by `h(v,w) = (ρ(h)v, ρ(h^t)w)`, and the graph `S = {(v, σ(t)v)}`. For `h` in `T` the permutations `σ(t)ρ(h)` and `ρ(h^t)σ(t)` agree up to a small set, so the symmetric difference of `hS` and `S` is small. Apply the Kazhdan pair to the indicator function `f` of `S` in `l^2(V x V)`, for which `||f||^2 = |V|`. The invariant function `f_0` satisfies `||f - f_0||^2 = o(|V|)`. The set `S'` of the points where `f_0 >= 1/2` is `N`-invariant, and `|S Δ S'| <= 4||f - f_0||^2` is small.

Let `A_i` be the set of the `v` in `V` for which there is exactly one `w` with `(v,w)` in `S'`, and for this `w` exactly one `v'` with `(v',w)` in `S'`. This set is `N`-invariant, since `S'` is. For `v` in `A_i` let `u_i(v) = w`. The map `u_i : A_i -> V` is injective and `t_i`-equivariant.

The complement of `A_i` is small, and `u_i = σ(t_i)` outside a small set. Indeed, `S` contains exactly one point over each `v` and exactly one over each `w`. If `v` is not the first coordinate of a point of `S Δ S'`, then the points of `S'` over `v` are those of `S`, that is, only `(v,σ(t)v)`. If moreover `w = σ(t)v` is not the second coordinate of a point of `S Δ S'`, then `v` is in `A_i` and `u_i(v) = σ(t)v`. The exceptions are at most `2|S Δ S'|` points `v`.

Let `A_0 = V` and `u_0 = id`.

*Step 2: exact relations.* For all `i, j` let `t_it_j = t_k c`, where `k = k(i,j)` and `c = c_ij` is in `N`. Let `A_ij` be the set of the `v` in `A_j ∩ A_k` with `u_j(v)` in `A_i`. It is `N`-invariant, as `u_j` is `t_j`-equivariant. On `A_ij` we have two maps, `u_i u_j` and `u_k ρ(c)`. Both are `t_it_j`-equivariant; for the second one,

`u_kρ(c)ρ(h)v = u_k ρ(chc^-1)ρ(c)v = ρ(t_k c h c^-1 t_k^-1) u_kρ(c)v`.

So the set `B_ij` of the `v` in `A_ij` with `u_iu_j(v) = u_kρ(c)(v)` is `N`-invariant. By Step 1 and since `σ` is an asymptotic action that is close to `ρ` on `N`, the complement of `B_ij` is small.

Let `U` be the intersection of all `B_ij`, and let `U*` be the set of the `v` in `U` with `u_i(v)` in `U` for all `i`. Both are `N`-invariant with small complement; for `U*` recall that the `u_i` are injective.

*`U*` is invariant under all `u_j`.* Let `v` be in `U*`. Then `u_j(v)` is in `U` and `u_iu_j(v) = u_kρ(c)v = ρ(c^(t_k))u_k(v)` is in `U`.

*Step 3: the action.* For `γ = t_ih`, `h` in `N`, and `v` in `U*` let `τ(γ)v = u_iρ(h)v`. Then `τ(1)` is the identity, and for `h, h'` in `N` and `v` in `U*`

`τ(t_ih)τ(t_jh')v = u_iρ(h)u_jρ(h')v = u_iu_j ρ(t_j^-1ht_j h')v = u_kρ(c_ij t_j^-1ht_j h')v = τ(t_kc_ij t_j^-1ht_jh')v = τ(t_ih t_jh')v`.

So `τ` is an action of `Γ` on `U*`. Let `Γ` act trivially on the small set `V \ U*`. For each `γ = t_ih` the permutation `τ(γ)` agrees with `σ(t_i)σ(h)`, hence with `σ(γ)`, outside a small set. As `V = V'_n` contains `V_n` and `|V'_n|/|V_n| -> 1`, this shows that `Γ` is flexibly P-stable. QED

**Conclusion.** Let `H_1` in `H` and `G_1` in `G` be isomorphic subgroups of finite index. If `G` has property (T), so do `G_1` and `H`. If `G` is flexibly P-stable, so is `G_1` (down) and then `H` (up). The converse is the same with the roles exchanged.
