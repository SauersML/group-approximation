---
rg: 2
id: locally-compact-abelian-groups-mixing-of-all-orders-proof
kind: route
title: "Divide by a small compact subgroup; what is left is a torus times a discrete group, and the torus can be moved into the sets"
target: locally-compact-abelian-groups-mixing-of-all-orders
requires:
  - which-abelian-groups-have-mixing-of-all-orders
  - mixing-actions-of-rn-are-mixing-of-all-orders
---

"`g → ∞`" means that `g` leaves every compact set. Call `Z²`, the groups `Z(p^∞)²` and the direct sums of infinitely many nontrivial finite groups the *bad* groups.

**No compact open subgroup.** By the structure theorem `G` is isomorphic to `R^a × G_0`, where `G_0` has a compact open subgroup. So `G` has none exactly if `a ≥ 1`. In this case the statement is `mixing-actions-of-rn-are-mixing-of-all-orders`.

From now on let `H` be any compact open subgroup of `G`. *Both directions are shown for this `H`; so the condition holds for one `H` exactly if it holds for all.* As `G` is not compact, `G/H` is infinite.

**The condition is necessary.** An action of `G/H` is a continuous action of `G`. A sequence in `G` tends to infinity exactly if its image in `G/H` does. So as an action of `G` it has the same mixing properties as one of `G/H`. If `G/H` contains a bad group, then by `which-abelian-groups-have-mixing-of-all-orders` it has a mixing action that is not mixing of all orders.

**The condition is sufficient.** Let `G/H` contain no bad group, and let `G` act on `X`, continuous and mixing.

*Step 1. We may divide by a small compact subgroup.* Let `f_1, ..., f_k` be bounded functions on `X` and `ε > 0`. There is a neighbourhood `W` of 0 in `H` with `||f_i(h·) - f_i||_1 < ε` for all `h ∈ W` and all `i`. As `H` is compact and abelian, it has a closed subgroup `N ⊂ W` for which `H/N` is a Lie group. The averages of the `f_i` over `N` are functions on the factor `X/N` of the `N`-invariant sets. They have the same bounds as the `f_i` and differ from them by at most `ε` in `L¹`. So `∫ Π f_i(d_ix)` changes by at most a constant times `ε`, for all `d_i`, and the same is true of `Π ∫f_i`. Here `N` depends on `ε`, but the error doesn't depend on the `d_i`, so we can let `ε → 0` at the end. So it is enough to show for each such `N` that the action of `G/N` on `X/N` is mixing of all orders. It is continuous, and it is mixing, because a sequence in `G/N` tends to infinity exactly if its preimages in `G` do.

*Step 2. A torus splits off.* The group `H/N` is a compact abelian Lie group. Its connected component `T` is a torus and has finite index. So `T` is open in `H/N` and in `G/N`. As an abstract group `T` is divisible, so `G/N = T ⊕ G''` for some subgroup `G''`. As `T` is open and `T ∩ G'' = 0`, the group `G''` is discrete, and `G/N = T × G''` also as a topological group.

*Step 3. `G''` contains no bad group.* `G''` is isomorphic to `(G/N)/T`, so it has a finite subgroup `E`, isomorphic to `(H/N)/T`, with `G''/E = G/H`. In particular `G''` is infinite. Let `B ⊂ G''` be a bad group. Then `B/(B ∩ E)` is a subgroup of `G/H`. If `B = Z²`, it is `Z²`. If `B = Z(p^∞)²`, it is again isomorphic to `Z(p^∞)²`, as every quotient of this group by a finite subgroup is. If `B` is an infinite direct sum of finite groups, leave out the finitely many summands in which elements of `B ∩ E` have a component that is not 0. The sum of the others is again a bad group, and it is mapped injectively to `G/H`. In each case `G/H` contains a bad group, against the assumption.

*Step 4. The end.* The group `G''` acts on `X/N`, and this is mixing. By Step 3 and `which-abelian-groups-have-mixing-of-all-orders` it is mixing of all orders. (An element of `N` moves an `N`-invariant set by a null set. So `G/N` acts on the invariant sets up to null sets, and not yet on points, as that theorem demands. To get such an action choose for each `g ∈ G''` an element `g^` of `G` over it. For finitely many invariant sets `A_i` the map `x ↦ (which of the A_i contain g^x)_(g ∈ G'')` carries the measure to a `G''`-invariant one on a space of sequences, and up to null sets it doesn't depend on the choice. This action is mixing, and the theorem for it says what we need about the `A_i`.) Let `d_i = t_i + g_i` with `t_i ∈ T`, `g_i ∈ G''`, and let all `d_i - d_j → ∞`. As `T` is compact, `g_i - g_j → ∞`. If the claim failed for `N`-invariant sets `A_1, ..., A_k`, it would fail along a subsequence on which each `t_i` converges to some `t_i* ∈ T`. By continuity `μ(t_iA_i Δ t_i*A_i) → 0`. So the measure of `d_1A_1 ∩ ... ∩ d_kA_k` differs by `o(1)` from that of `g_1(t_1*A_1) ∩ ... ∩ g_k(t_k*A_k)`, and this tends to the product of the `μ(A_i)`. A contradiction. QED

**The examples.** `Q_p/Z_p = Z(p^∞)`. So `Q_p`, and `Q_p × Q_l` for `p ≠ l`, satisfy the condition, and `Q_p²` does not. The finite adeles of `Q` modulo the closure of `Z` are `Q/Z`, the sum of the groups `Z(p^∞)` over all primes, and this contains the direct sum of the groups `Z/p`. The quotient of `F_q((t))` by `F_q[[t]]` is an infinite direct sum of copies of `F_q`. The adeles and `R × Z^n` contain a closed copy of `R`. For `T × Z²` take `H = T`.
