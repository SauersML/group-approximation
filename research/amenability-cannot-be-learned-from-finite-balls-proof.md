---
rg: 2
id: amenability-cannot-be-learned-from-finite-balls-proof
kind: route
title: "Intersect finite quotients of the groups H_n one after the other: each 1 in the sequence replaces the infinite group H_p by a finite quotient that looks the same up to the place of the next 1; the lamplighter group and Grigorchuk's group give the two families"
target: amenability-cannot-be-learned-from-finite-balls
requires: []
---

Notation as in the target. `F` is the free group on `m` letters, `B_r` the set of its elements of length at most `r`. A marked group is a normal subgroup `N` of `F`, and we also write `F/N` for it. The sets `{N : N ∩ B_r = T}`, for `r ≥ 1` and `T ⊆ B_r`, are open and closed, and they form a basis of the topology. The space is compact and metrizable. `F_σ` means "countable union of closed sets", `G_δ` "countable intersection of open sets".

## 1. What can be learned

Let `X` be a closed set of marked groups, and `P ⊆ X`.

**Lemma 1 (standard).** *The question "is `N` in `P`?" can be learned for the groups in `X` if and only if `P` and `X \ P` are both `F_σ`.*

*Proof.* Suppose that a strategy wins. Let `Y_R` be the set of all `N` in `X` for which it says *yes* at all steps `r ≥ R`. The answer at step `r` depends only on `N ∩ B_r`, so `Y_R` is closed. As the strategy wins, `P` is the union of the `Y_R`. The same holds for *no*.

Conversely, let `P` be the union of closed sets `P_1 ⊆ P_2 ⊆ ...`, and `X \ P` the union of closed sets `Q_1 ⊆ Q_2 ⊆ ...`. Say that `N` *looks like* `P_n` at step `r` if some member of `P_n` has the same intersection with `B_r` as `N`; in the same way for `Q_n`. At step `r` take the least `n` such that `N` looks like `P_n` or like `Q_n`. Say *yes* if it looks like `P_n`, and *no* otherwise. Let `n_0` be the least `n` with `N` in `P_n ∪ Q_n`. For `n < n_0` the closed sets `P_n` and `Q_n` do not contain `N`, so from some step on `N` looks like none of them. If `N` is in `P_(n_0)`, it is not in `Q_(n_0)`; the answer is *yes* from some step on. If `N` is in `Q_(n_0)`, it is not in `P_(n_0)`, so from some step on it does not look like `P_(n_0)`, and the answer is *no*. QED

If `P` is closed, the strategy "*yes* until a ball excludes it" wins and changes its mind at most once.

**Lemma 2.** *Let `Q` be the set of all infinite 0-1-sequences that begin with 1 and contain infinitely many 1s. In the compact space `C` of all 0-1-sequences that begin with 1, the set `Q` is not `F_σ`.*

*Proof.* Suppose that `Q` is the union of closed sets `C_1, C_2, ...`. The complement of `Q` is countable and dense in `C`. So no `C_n` contains a nonempty open set. Then `C` is the union of countably many closed sets without interior, the `C_n` and the points outside `Q`. This contradicts Baire's theorem. QED

So if `α -> D_α` is a continuous map from `C` to marked groups, and `D_α` is in `P` exactly if `α` is in `Q`, then `P` is not `F_σ`, and by Lemma 1 the question `P` cannot be learned, not even for the groups in the compact set of all `D_α`. If moreover `P` is `G_δ`, that is `Π⁰₂`, it is `Π⁰₂`-complete: `Q` is `Π⁰₂`-complete (Kechris, *Classical descriptive set theory*, 23.A), and the map reduces `Q` to `P`.

## 2. The switch

*Proof of Theorem 1.* The `H_n` converge to `A`, so after passing to a subsequence

    (1)   M_p ∩ B_p = N_A ∩ B_p   for all p ≥ 1.

Every `H_p` is a limit of finite marked groups. So for `k > p` there is a normal subgroup `K_(p,k)` of finite index in `F` with

    (2)   K_(p,k) ∩ B_k = M_p ∩ B_k.

Let `α` begin with 1, and let `1 = p_1 < p_2 < ...` be the places of its 1s. Put `K_i = K_(p_i, p_(i+1))`, for every `i` for which `p_(i+1)` exists. Define

- `N_α = K_1 ∩ K_2 ∩ K_3 ∩ ...`, if there are infinitely many 1s;
- `N_α = K_1 ∩ ... ∩ K_(l-1) ∩ M_(p_l)`, if there are exactly `l` of them.

Let `D_α = F/N_α`.

*Continuity.* Let `r ≥ 1`, and let `p_1 < ... < p_j` be the places of the 1s that are at most `r`; so `j ≥ 1`. We show

    (3)   N_α ∩ B_r = K_1 ∩ ... ∩ K_(j-1) ∩ M_(p_j) ∩ B_r .

The right-hand side depends only on the first `r` terms of `α`, so (3) implies continuity. The factor with index `j` in the definition of `N_α` is `M_(p_j)`, or it is `K_(p_j, p_(j+1))` with `p_(j+1) > r`, and then by (2) it has the same intersection with `B_r` as `M_(p_j)`. A factor with index `i > j` belongs to a place `p_i > r`. It is `M_(p_i)`, or `K_(p_i, p_(i+1))` with `p_(i+1) > p_i > r`. In both cases its intersection with `B_r` is `M_(p_i) ∩ B_r = N_A ∩ B_r`, by (2) and (1). As `M_(p_j) ⊆ N_A`, these factors change nothing in (3).

*Infinitely many 1s.* `N_α` is an intersection of normal subgroups of finite index, so `D_α` is residually finite. Let `w` be in `N_A`. If `p_i ≥ |w|`, then `w` is in `M_(p_i)` by (1) and in `K_i` by (2). So

    (4)   every w in N_A is in K_i for all but finitely many i.

In the same way let `w` be in `N_α`, and take `i` with `p_i ≥ |w|`: `w` is in `K_i`, so in `M_(p_i)` by (2), and `M_(p_i) ⊆ N_A`. Hence `N_α ⊆ N_A`. Let `L = N_A / N_α`. Then `D_α / L = A`, and by (4) the map `w -> (w K_i)_i` embeds `L` in the direct sum of the finite groups `F/K_i`.

*Exactly `l` ones.* Let `p = p_l` and `E = M_p / N_α`. Then `D_α / E = F/M_p = H_p`, and `E` embeds in the product of the finite groups `F/K_1, ..., F/K_(l-1)`. QED

Three remarks. A subgroup of a direct sum of finite groups is locally finite, so amenable. If `α` has only finitely many 1s, then `D_α` embeds in the product of a finite group and `H_p`; so it is residually finite if `H_p` is. And in all cases `D_α` maps onto `A`, because `M_p ⊆ N_A`.

## 3. Amenability

**That it is `Π⁰₂`** is Følner's criterion, see Benli and Kaya: for every finite set `S` of words and every `ε > 0` there is a finite nonempty set `Y` with `|sY Δ Y| ≤ ε|Y|` in `F/N` for all `s` in `S`; for given `S`, `ε`, `Y` this depends only on a finite ball.

**Family 1.** Let `m = 2`, and let

    A   = Z/2 wr Z = < a, t | a^2, [a, t^k a t^-k] for all k ≥ 1 >,
    H_n = < a, t | a^2, [a, t^k a t^-k] for 1 ≤ k ≤ n >.

The subgroups `M_n` increase and have the union `N_A`. So `M_n ⊆ N_A` and `H_n -> A`. Write `a_k = t^k a t^-k`. The group `H_n` is an HNN extension: the base is the group `(Z/2)^(n+1)` with the basis `a_0, ..., a_n`, and `t` conjugates the subgroup generated by `a_0, ..., a_(n-1)` to the one generated by `a_1, ..., a_n`, by `a_i -> a_(i+1)`. The base is finite. So `H_n` has a free subgroup of finite index, and it is residually finite, hence a limit of finite marked groups. Both associated subgroups are proper in the base, so `H_n` contains a free group of rank 2. Its first `L²`-Betti number is

    β(H_n) = 2^(-n) - 2^(-n-1) = 2^(-n-1) > 0,

as `H_n` is infinite and has the rational Euler characteristic `2^(-n-1) - 2^(-n)`.

Apply Theorem 1. If `α` has infinitely many 1s, then `D_α` is an extension of the amenable group `L` by the amenable group `A`. So it is amenable, and as it is infinite, `β(D_α) = 0` (Cheeger and Gromov). If `α` has finitely many 1s, then `D_α / E = H_p` with `E` finite. So `D_α` is not amenable, and `β(D_α) = β(H_p)/|E| > 0`. In both cases `D_α` is residually finite and maps onto `A`.

By section 1 this proves Theorem 2 for `m = 2`, for amenability and for the question whether `β = 0`. For larger `m` add letters that are mapped to 1; this is a continuous map from the space for 2 letters to the space for `m` letters.

**Family 2.** Let `Γ` be the first Grigorchuk group. It is infinite, amenable and residually finite, all its elements have finite order, and it is generated by three elements. Let `m = 3` and `Γ = F/N_Γ`. We use one theorem about it (Grigorchuk and de la Harpe; see Benli, Grigorchuk and de la Harpe, arXiv:1206.2072, Theorem 1.6): every finitely presented group that maps onto `Γ` is *large*, that is, it has a subgroup of finite index that maps onto a free group of rank 2. Let `T` be an infinite, residually finite group with two generators in which all elements have finite order and which is not amenable. Such groups exist: Lück and Osin, arXiv:1011.4739, Theorem 4.1, construct them with positive first `L²`-Betti number.

Fix `n`, and let `E_n = F/U_n`, where `U_n` is the normal subgroup generated by `N_Γ ∩ B_n`. This group is finitely presented and maps onto `Γ`, so it is large. Let `V` be a subgroup of finite index in `E_n` that maps onto a free group of rank 2, and let `V'` be a normal subgroup of finite index of `E_n` that is contained in `V`. The image of `V'` in the free group has finite index there. So it is a free group of rank at least 2, and `V'` also maps onto a free group of rank 2, hence onto `T`. Let `J_0` be the kernel of `V' -> T`, and let `J` be the intersection of the conjugates of `J_0` in `E_n`. There are only finitely many of them, since `V'` normalizes `J_0`. So `V'/J` embeds in a finite power of `T`. Hence it is residually finite, all its elements have finite order, and it is not amenable, because it maps onto `T`. The group `E_n / J` contains `V'/J` with finite index, so it has the same three properties. Write `E_n / J = F/R_n`. By construction `N_Γ ∩ B_n ⊆ U_n ⊆ R_n`. Now let

    M_n = N_Γ ∩ R_n,   H_n = F/M_n.

Then `M_n ⊆ N_Γ` and `M_n ∩ B_n = N_Γ ∩ B_n`, so `H_n -> Γ`. The group `H_n` embeds in `Γ x F/R_n`. So it is residually finite, hence a limit of finite marked groups, and all its elements have finite order. It maps onto `F/R_n`, so it is not amenable.

Apply Theorem 1 with `A = Γ`. All `D_α` are infinite, as they map onto `Γ`, and they are residually finite. If `α` has infinitely many 1s, then `D_α` is an extension of a locally finite group by `Γ`; so it is amenable, and all its elements have finite order. If `α` has finitely many 1s, then `D_α` is an extension of a finite group by some `H_p`; so all its elements have finite order, and it is not amenable. This proves Theorem 2 for `m = 3`, and for larger `m` with letters that are mapped to 1.

*Two generators.* (Remark of the reader.) Take the Gupta–Sidki group in place of `Γ`. It is generated by two elements, it is an infinite 3-group, it acts faithfully on a rooted tree and so is residually finite, it is amenable (Bartholdi, Kaimanovich and Nekrashevych), and every finitely presented group that maps onto it is large (arXiv:1206.2072, section 2). The proof does not change.

## 4. Simple groups

Let `m ≥ 2`, and let `Z` be the closure of the set `𝓗` of all marked groups with `m` generators that are hyperbolic, not virtually cyclic, and without nontrivial finite normal subgroups. By Minasyan, Osin and Witzel (arXiv:1911.01137, Proposition 1.3) the simple groups in `Z` contain a countable intersection of dense open subsets of `Z`. Suppose that the set of simple groups in `Z` is a union of closed sets `C_1, C_2, ...`. By Baire's theorem one of them contains a nonempty open subset of `Z`, so it contains a member of `𝓗`. But no group in `𝓗` is simple: a hyperbolic group that is not virtually cyclic has many proper infinite quotients (Gromov; Ol'shanskii; Delzant). So the set of simple groups is not `F_σ`. It is `Π⁰₂` (Benli and Kaya). In a compact metrizable space with a basis of open and closed sets a set that is `Π⁰₂` and not `F_σ` is `Π⁰₂`-complete (Kechris, 22.10).

(Their space is the union of the spaces for all `m`, and each of these is open and closed in it. So their proposition can be used for every fixed `m ≥ 2`.)

## 5. Houghton's groups

Let `A` be the group of permutations of the integers that is generated by `t(x) = x + 1` and the exchange `s` of 0 and 1, `A = F/N_A` with `m = 2`. For `n ≥ 5` let `K_n` be the kernel of the homomorphism from `F` to `Sym(Z/n)` that sends `t` to `x -> x + 1` and `s` to the exchange of 0 and 1. If a word has length `r < n - 2`, then along the word a point moves inside a piece of at most `r + 1 ≤ n - 2` consecutive places. In `Z/n` such a piece can be lifted to `Z`, with 0 going to 0 and 1 to 1 if they occur, so that the letters act on it in the same way: no piece of this length contains 1 and 0 as its first and last place. So a word that is trivial on `Z` is trivial on `Z/n`. Conversely, let the word move a point `x` of `Z`. If the point meets 0 or 1 on its way, then its piece contains no other number that is 0 or 1 modulo `n`, and the word moves `x` also modulo `n`. If it does not, then the exponents of `t` in the word do not add up to 0; then the word also moves a point of `Z/n` whose piece lies in `2, ..., n - 1`. So

    (5)   K_n ∩ B_r = N_A ∩ B_r   for n > r + 2.

For a set `S` of numbers `n ≥ 5` let `G_S = F/N_S`, where `N_S` is the intersection of `N_A` and all `K_n`, `n` in `S`. By (5) the map `S -> G_S` is continuous.

*If `S` is finite*, then `G_S` lies in `A x P` with a finite group `P`. This product acts faithfully on the disjoint union of `Z` and `P`. Every element acts as a translation far out on both sides of `Z`. Put the finitely many points of `P` at the beginning of one of the two rays. So `G_S` lies in `H_2`.

*If `S` is infinite*, then `G_S` is in no `H_k`. Let `L = N_A / N_S`.

- `L` is infinite. For `n` in `S` the image of `N_A` in `Sym(Z/n)` is a normal subgroup, and the quotient of `Sym(Z/n)` by it is also a quotient of `A`. It is finite, so it is a proper quotient of `A`. Every nontrivial normal subgroup of `A` contains all even permutations with finite support, so every proper quotient of `A` is solvable. Hence the image of `N_A` contains `Alt(n)`, and `L` has at least `n!/2` elements.
- `L` is a union of finite normal subgroups of `G_S`. For every `k` the elements of `L` that are trivial in `Sym(Z/n)` for all `n > k` in `S` form a finite normal subgroup of `G_S`. By (5) every element of `L` is in one of them.
- In a finitely generated subgroup `G` of `H_k` the finite normal subgroups together contain only finitely many elements. An element of finite order in `H_k` moves only finitely many points. So a finite normal subgroup `E` of `G` moves the points of a finite set `X_E` only, and `X_E` is invariant under `G`. Take finitely many generators of `G`. Outside a finite set `X_0` they act on each ray as translations. If on some ray one of them is a nontrivial translation, then the points far out on this ray have infinite orbits, so they are in no `X_E`. If on some ray all of them are trivial translations, then the points outside `X_0` on this ray are fixed by `G`, so they are in no `X_E`. So all `X_E` are contained in one finite set, and there are only finitely many elements in all `E` together.

These three points contradict each other if `G_S` is in some `H_k`. (For more than two letters send the other letters to 1.)

All `G_S` are infinite. The infinite sets `S` form a set that is not `F_σ` in the space of all sets of numbers `n ≥ 5`, by the argument of Lemma 2. So the infinite groups that are in no `H_k` are not `F_σ`, and by Lemma 1 the question cannot be learned. QED
