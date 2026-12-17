---
rg: 2
id: which-abelian-groups-have-mixing-of-all-orders-proof
kind: route
title: "A label with many sums is excluded by entropy, a label reached from fixed ones by mixing, and for these groups algebra shows that there is no other label"
target: which-abelian-groups-have-mixing-of-all-orders
requires:
  - mixing-implies-mixing-of-all-orders
  - mixing-not-of-order-three-for-square-of-prufer-group
---

**[O]** is OpenAI's paper and **[RW]** the paper of Rudolph and Weiss; both are named on the claim page. Groups are written additively. "`g → ∞`" means that `g` leaves every finite set.

## 0. The groups

*1 ⇒ 2.* The three kinds of groups have mixing actions that are not mixing of all orders, and the property passes to infinite subgroups; see `mixing-implies-mixing-of-all-orders` and `mixing-not-of-order-three-for-square-of-prufer-group`.

*2 ⇒ 3.* As `G` contains no `Z²`, its torsion-free rank is at most 1. By the third condition the torsion subgroup `T` has only finitely many `p`-parts that are not 0, and each has only finitely many elements of order `p`. So each `p`-part is the sum of a finite group and of finitely many copies of `Z(p^∞)`, by the second condition of at most one copy. The divisible part `D` of `T` is a direct summand of `G`, say `G = D ⊕ G'`. The torsion subgroup of `G'` is finite, so it is a direct summand of `G'`, and the complement has rank at most 1 and no torsion. So it embeds in `Q`.

*3 ⇒ 1.* This is shown in the rest. The property passes from a subgroup of finite index to the whole group: along a subsequence the `d_i` lie in fixed cosets `c_i + G_0`, and one replaces `A_i` by `c_iA_i`. It also passes to infinite subgroups. So we may assume `G = Q ⊕ D_S`, where `S` is a finite set of primes and `D_S` is the sum of the groups `Z(p^∞)`, `p ∈ S`. Call the infinite groups in 3 *admissible*. Subgroups of admissible groups are admissible or finite. If `H` is admissible, then `H/rH` is finite for all `r ≥ 1`.

Fix a Følner sequence `(F_n)` of `G`.

## 1. A witness of zero entropy

Suppose the theorem fails for `G`, and let `k ≥ 3` be the least order at which it fails. The sets that show it generate, with their translates, a factor that is a standard space; work there. Let `Π` be its Pinsker factor. *Claim:* for bounded `f_i`

`∫ Π_i f_i(d_i x) - ∫ Π_i E[f_i|Π](d_i x) → 0` when all `d_i - d_j → ∞`.

Let `T_2` be a Bernoulli action of `G` with the algebra `B_2`, and `A = Π ∨ B_2` in the product `X × X_2`. The product is ergodic, and `G` acts freely on the factor `A`. By [RW], Theorem 4.10, the Pinsker algebra of the product relative to `B_2` is `A`. *Relative to `A` the product has completely positive entropy:* let `h(P|A) = 0` and `ε > 0`. There is a finite `Q` in `A` with `h(P ∨ Q) - h(Q) < ε`, and, since `h(Q|B_2) = 0`, a finite `R` in `B_2` with `h(Q ∨ R) - h(R) < ε`. Then `h(P ∨ R) - h(R) < 2ε`. So `h(P|B_2) = 0`, and `P` lies in `A`. Hence [RW], Theorem 2.13, applies to `A` and constant sets `{d_1, ..., d_k}`: if the `d_i - d_j` avoid a large finite set, then for every finite partition `P` of `X` the entropy `H(⋁ d_iP | A)` is at least `Σ_i H(d_iP | A) - kε`. By Pinsker's inequality the `d_iP` are, given `A`, nearly independent in the mean. For functions on `X` we have `E[f|A] = E[f|Π]`. This gives the claim.

Approximate the `E[f_i|Π]` by functions that are measurable for one finite partition in `Π`, pass to the factor it generates, and centre the functions. As in [O], Proposition 2.1, the result is:

- a mixing action of `G` on a space `X ⊂ 𝒜^G` with a finite alphabet `𝒜`, with `H(x|_(F_n)) = o(|F_n|)`, and mixing of all orders below `k`;
- real functions `f_1, ..., f_k` of one coordinate with `∫f_i = 0`, a `δ > 0`, and tuples `d(b)` with `d_i(b) - d_j(b) → ∞` and `∫ Π_i f_i(d_i(b)x) ≥ δ`.

## 2. Labels

Sections 3, 4 and 5 of [O] hold for `G` in place of the powers of one transformation. The places where time occurs are these. *3.1:* the laws `ρ_n` are invariant under `G`, and fixing an axis adds a common translation, as `G` is abelian; mixing below order `k` gives the independence. *3.2 to 3.4:* take extensions on which `G` acts. *(11), 5.2 (3):* countably many translates of null sets are removed. *5.3:* the operators `M_st` commute with the operator `V_g` of each `g`. *5.4:* the vector `ψ` gets the coordinates `(M^nV_gv)(z)`, `n ∈ Z`, `g ∈ G`. *5.5:* unchanged; its statement assumes zero entropy and a finite alphabet, but its proof doesn't use this. In Lemma 3.3, 3.5, Section 4 and 5.1 time does not occur. The result:

- A countable abelian group `L`, the group of *labels*, divided into finite *blocks* `B_b`, which `G` permutes. Let `E` be the group of all pairs `e = (g, a)` with `g ∈ G` and an automorphism `a` of `L` with `aB_b = B_((-g)·b)` for all `b`; for every `g` there is one. (For almost every `u` the group `L(u)` of the lines on the fibre over `u` is identified with `L` by an isomorphism `J_u : L → L(u)` that respects the blocks, and `g` gives an isomorphism `τ_(u,g) : L(u) → L(gu)`. Take a `u` in an invariant set of full measure and let `a` be the inverse of `J_(gu)^(-1)τ_(u,g)J_u`, as in [O], (49).) We write `el` for `a(l)`. Let `E_g ⊂ E` be the set of the pairs with first entry `g`, and `K = E_0`. For a subset `P` of `G` let `E_P` be the union of the `E_g`, `g ∈ P`. So `K` is a normal subgroup, `E/K = G`, and `Kl` is finite for all `l`. **`E_gl` is a finite set with `|Kl|` elements, on which `K` acts transitively.**
- For almost every point `u` of a probability space `(U, ν)` a probability space `(Y, η)`, a map `x : Y → X` with the law `μ_X`, and functions `χ_l`, `l ∈ L`, on `Y` with `|χ_l| = 1`, `χ_0 = 1`, `∫χ_l dη = 0` for `l ≠ 0`, and `χ_lχ_m` equal to a constant times `χ_(l+m)`.
- A function `f` among the `f_i`, a block `B` and a number `c > 0` such that `s_g(u) = Σ_(l ∈ eB) |∫f(gx)χ_l dη|`, with any `e ∈ E_g`, is bounded, and `∫s_g dν = c` for every `g ∈ G`.

Fix `u`. For a function `F` of finitely many coordinates of `x` with `∫F dμ_X = 0` put `a_F(g, l) = |∫F(gx)χ_l dη|`. A label `l` is **good** if for all such `F`

`(1/|F_n|) Σ_(g ∈ F_n) Σ_(l' ∈ E_gl) a_F(g, l') → 0`.

We show that all labels are good. As `B` is a finite union of orbits of `K`, the mean of `s_g(u)` over `F_n` then tends to 0 for almost every `u`. So the mean of `∫s_g dν = c` tends to 0, a contradiction. The label 0 is good.

## 3. Sums

Let `M` be an abelian group on which `E` acts by automorphisms, with finite orbits of `K`; for example `M = L`. For `w ∈ M` and a finite `F ⊂ G` let `X_F(w)` be the set of all pairs `(g, w')` with `g ∈ F`, `w' ∈ E_gw`. For `T ⊂ X_F(w)` let

`f(T)` = the entropy of `Σ_((g,w') ∈ T) ε_(g,w') w'`, where the `ε` are independent and take the values 0 and 1 with probability 1/2.

- `f` is monotone, `f(T) ≤ |T| log 2`, and `f(T ∪ T') + f(T ∩ T') ≤ f(T) + f(T')`. The last point says for independent `A, B, C` that `H(A+B+C) - H(B+C) ≤ H(A+C) - H(C)`. The left side is the mutual information of `A` and `A+B+C`, the right side that of `A` and `A+C`, and `A+B+C` is obtained from `A+C` by adding independent noise.
- `f(X_(F+g)(w)) = f(X_F(w))`, by an `e ∈ E_g`.

Let **`h(w) = inf_F f(X_F(w))/|F|`** over all nonempty finite `F ⊂ G`. *Then `f(X_(F_n)(w))/|F_n| → h(w)` for every Følner sequence.* For a fixed `F` every point of `F_n` lies in exactly `|F|` of the sets `(F + g) ∩ F_n`. By submodularity (Shearer's inequality) `|F| f(X_(F_n)) ≤ Σ_g f(X_((F+g) ∩ F_n)) ≤ |{g : (F+g) ∩ F_n ≠ ∅}| f(X_F)`, and the number of these `g` is `(1 + o(1))|F_n|`.

A finite family in `M` is *dissociated* if no sum of its members with coefficients in `{0, 1, -1}`, not all 0, vanishes. Then all its subset sums are different, so its `f` is its number times `log 2`.

**Lemma 1.** For every `a > 0` there is a `c(a) > 0`: *a family `T` of `N` elements of an abelian group with at least `e^(aN)` different subset sums contains a dissociated family with at least `c(a)N` members.*

*Proof.* Order `T`. For each subset sum take the lexicographically smallest `ε ∈ {0,1}^T` that gives it. By the Sauer-Shelah lemma this family of at least `e^(aN)` vectors shatters a set `D ⊂ T` with at least `c(a)N` elements. Suppose `Σ_D η_t t = 0` with `η_t ∈ {0, 1, -1}`, not all 0. The family contains an `ε` that is 1 where `η = 1` and 0 at all other places of `D`. Then `ε - η` also has entries 0 and 1 and gives the same sum. As `ε` is the smallest, the first entry of `η` that is not 0 is `-1`. The family also contains an `ε'` that is 1 where `η = -1` and 0 at all other places of `D`. In the same way `ε' + η` shows that this first entry is `+1`. A contradiction. ∎

**Lemma 2.** *If `h(l) > 0` for a label `l`, then `l` is good.*

*Proof.* Let `m = |Kl|`. First, there is a `c_1 > 0` with `f(T) ≥ c_1|T|` for all `T ⊂ X_F(l)` and all `F`. Let `S` be the set of the `g` that occur in `T`; so `|T| ≤ m|S|`. Choose `κ_1, ..., κ_J` at random in the finite group through which `K` acts on `X_S(l)`. A given point of `X_S(l)` lies in `κ_iT` with probability at least `1/m`. So some choice leaves at most `m|S|(1 - 1/m)^J` points outside the union of the `κ_iT`. As `f(κ_iT) = f(T)`, we get `h(l)|S| ≤ f(X_S(l)) ≤ J f(T) + m|S|(1 - 1/m)^J log 2`. Choose `J` so large that the last term is at most `h(l)|S|/2`.

By Lemma 1 every `T ⊂ X_F(l)` contains a dissociated family with at least `c_2|T|` members, where `c_2 > 0` depends only on `l`. Now let `|F| ≤ 1` be a centred function of finitely many coordinates and `ε > 0`, and let `T_n` be the set of the `(g, l') ∈ X_(F_n)(l)` with `a_F(g, l') > ε`. Suppose `|T_n| ≥ ε|F_n|` for infinitely many `n`. Let `D_n ⊂ T_n` be dissociated with `N ≥ c_2ε|F_n|` members. The proof of [O], Lemma 6.3, uses no order of the indices, and gives for the mean of `a_F` over `D_n` the bound `ε/2 + H/(aN) + exp(aN - ε²N/32)` with `a = (H/N)^(1/2) + N^(-1/2)`, where `H` is the entropy of the functions `F(gx)`, `g ∈ F_n`. By zero entropy `H = o(|F_n|)`. So the mean over `D_n` is smaller than `ε` for large `n`, a contradiction. So `|T_n| < ε|F_n|` for large `n`, and the mean in the definition of "good" is at most `mε + ε`. ∎

**Lemma 3.** *Let `w ∈ M` and `y = Σ_j n_je_jw`, a finite sum with `n_j ∈ Z`, `e_j ∈ E`. If `h(y) > 0`, then `h(w) > 0`.*

*Proof.* Let `e_j ∈ E_(g_j)` and `F' = F_n + {g_j}`. By Lemma 1 `X_(F_n)(y)` contains a dissociated family `D` with at least `c|F_n|` members. Each member is `ey = Σ_j n_j ee_jw`, a combination of points of `X_(F')(w)`. A given point of `X_(F')(w)` is used by at most `|Ky|` members for each `j`. So each of the `2^|D|` subset sums of `D` is a combination of the points of `X_(F')(w)` with integer coefficients of absolute value at most `C`, where `C` does not depend on `n`. Write the positive and the negative parts of the coefficients in base 2. So each subset sum of `D` is determined by at most `2 + 2 log_2(C+1)` subset sums of `X_(F')(w)`. Hence `X_(F')(w)` has at least `e^(c'|F_n|)` different subset sums. By Lemma 1 it contains a dissociated family with at least `c''|F_n|` members, so `f(X_(F')(w)) ≥ c''|F_n| log 2`. As `|F'|/|F_n| → 1` and the `F'` are again a Følner sequence, `h(w) > 0`. ∎

If `M → M'` is a homomorphism that commutes with `E` and maps `w` to `w'`, then `h(w) ≥ h(w')`: a sum over `X_F(w)` is mapped to a sum over `X_F(w')` in which each point occurs `|Kw|/|Kw'|` times with independent coefficients, and leaving out independent terms lowers the entropy.

## 4. Differences

**Lemma 4.** *Let `P` be an infinite subgroup of `G` and `l ∈ L`. For each `h ∈ P` let `W_h` be a finite set of good labels, and let `β_h ∈ E_h`, `h ∈ P`, be such that `β_(h')^(-1)β_h l' - l' ∈ W_(h-h')` for all `h, h' ∈ P` and `l' ∈ Kl`. Then `l` is good.*

*Proof.* Let `|F| ≤ 1`, `m = |Kl|`, and let `Q ⊂ P` be finite. For each `g ∈ G` choose `e_g ∈ E_g`. Then `E_(g+h)l = {e_gβ_hl' : l' ∈ Kl}`. By the Følner property the mean in the definition of "good" is, up to `o(1)`, the mean over `g ∈ F_n` of

`Σ_(l' ∈ Kl) (1/|Q|) Σ_(h ∈ Q) a_F(g+h, e_gβ_hl')`.

Let `v_h = ω_hF((g+h)x)χ_(e_gβ_hl')` with a constant `|ω_h| = 1` that makes `∫v_h dη ≥ 0`. By the Cauchy-Schwarz inequality `Σ_(h ∈ Q) a_F(g+h, e_gβ_hl') ≤ ||Σ_h v_h|| ≤ (Σ_(h,h') |⟨v_h, v_(h')⟩|)^(1/2)`. Here

`|⟨v_h, v_(h')⟩| = |∫ F_d((g+h')x) χ_(e_gβ_(h')w) dη|` with `d = h - h'`, `F_d(x) = F(dx)F̄(x)` and `w = β_(h')^(-1)β_hl' - l' ∈ W_d`.

As `e_gβ_(h') ∈ E_(g+h')` and the labels in `W_d` are good, the mean over `g ∈ F_n` of this has a limit superior of at most `|∫F_d dμ_X|`. (Apply the goodness to `F_d - ∫F_d`.) So the limit superior of the mean in question is at most `(m/|Q|)(Σ_(h,h' ∈ Q) |∫F_(h-h')|)^(1/2)`. As `X` is mixing and `P` is infinite, there are for each `N` sets `Q` with `N` elements for which `|∫F_(h-h')| ≤ 1/N` for all `h ≠ h'`. For them the bound is at most `m(2/N)^(1/2)`. ∎

## 5. What can be reached by differences

Let `R` be the field `F_q`, `q` a prime, or `Q`, and `V` a vector space over `R` on which `E` acts linearly, with finite orbits of `K`. For an infinite subgroup `P` of `G` let `V^((P))` be the set of all `v` for which `E_Pv` is finite. This is a subspace. It is mapped to itself by `E`, since `E_Pe = eE_P` as `G` is abelian.

Define subspaces `V_ξ` for ordinals `ξ`: `V_0 = 0`; `V_ξ` is the union of the earlier ones for a limit `ξ`; and `V_(ξ+1)/V_ξ = (V/V_ξ)^((P))`, where `P = P_ξ` is an infinite subgroup for which this is not 0. When there is no such `P` we stop, and call the last space `V_*`.

**Lemma 5.** *(a) Let `l ∈ L` have finite order `N`, let `q` be a prime factor of `N` and `V = {v ∈ L : qv = 0}`. If all labels whose order divides `N/q` are good and `(N/q)l ∈ V_*`, then `l` is good. (b) Let `L_t` be the torsion subgroup of `L` and `V = (L/L_t) ⊗ Q`. If all labels in `L_t` are good and the image of `l` in `V` lies in `V_*`, then `l` is good.*

*Proof.* Let `π` be the map `l' ↦ (N/q)l'` from `{l' : Nl' = 0}` to `V`, or the map `L → V`. We show by induction on `ξ` that all `l` with `π(l) ∈ V_ξ` are good. For `ξ = 0` this is assumed. For a limit `ξ` there is nothing to show. Let `π(l) ∈ V_(ξ+1)`, `P = P_ξ`, and let `v̄` be the image of `π(l)` in `V/V_ξ`. The group `E_P` acts on the finite set `E_Pv̄`. Let `E'` be the kernel. It has finite index in `E_P`, so the set `P'` of all `h ∈ P` with `E' ∩ E_h ≠ ∅` is a subgroup of finite index in `P`, and it is infinite. Choose `β_h ∈ E' ∩ E_h` for `h ∈ P'`. Then `β_(h')^(-1)β_h ∈ E' ∩ E_(h-h')` acts trivially on `Kv̄`. So `β_(h')^(-1)β_hl' - l'` lies for all `l' ∈ Kl` in the finite set `W_(h-h')` of all `l'' - l'` with `l' ∈ Kl`, `l'' ∈ E_(h-h')l` and `π(l'' - l') ∈ V_ξ`. These labels are good by induction. By Lemma 4 `l` is good. ∎

**Proposition 6.** *Let `V` be as above, and suppose that `V^((P)) = 0` for all infinite subgroups `P` of `G`. Then `h(v) > 0` for all `v ≠ 0` in `V`.*

*The theorem follows.* First let `l` have finite order `N`; we use induction on the number of prime factors of `N`. For `N = 1` we have `l = 0`. Let `q`, `V`, `V_*` be as in Lemma 5 (a). If `(N/q)l ∈ V_*`, then `l` is good by Lemma 5. If not, its image in `V/V_*` is not 0, and by Proposition 6 for `V/V_*` and the remark after Lemma 3 `h(l) ≥ h((N/q)l) > 0`. So `l` is good by Lemma 2. Then let `l` have infinite order, and argue in the same way with Lemma 5 (b). So all labels are good. This is the contradiction we wanted.

It remains to prove Proposition 6.

## 6. Reduction to K = 1

Let `v ≠ 0`. The span of `Kv` over `R` has finite dimension, and `K` acts on it through a finite group. Let `τ` be a simple `K`-submodule of it. For `e ∈ E` the module `eτ` is again a simple `K`-module; its isomorphism class depends only on the image `g` of `e` in `G`. Let `H ⊂ G` be the subgroup of the `g` that fix the class of `τ`, and let `V_τ` be the sum of all `K`-submodules of `V` that are isomorphic to `τ`. **For `g` in different cosets of `H` the spaces `E_gV_τ` belong to different classes, so their sum is direct.** Fix `y ≠ 0` in `τ`.

*If `H` is finite*, then for a finite `F ⊂ G` choose one element of `F` in each coset of `H` that meets `F`. The corresponding `ey` are linearly independent, so `f(X_F(y)) ≥ |F| log 2/|H|`. So `h(y) > 0`. By Lemma 3 `h(v) > 0`: `y` is a combination of elements of `Kv`, with integer coefficients if `R = F_q`, and also if `R = Q` after multiplying `y` by an integer, which doesn't change `h(y)`.

*Let `H` be infinite.* Let `ker τ ⊂ K` be the kernel of the action on `τ`. The group `E_H` normalises `ker τ` and acts by conjugation on the finite group `K/ker τ`. Let `E^1` be the kernel of this action. It has finite index in `E_H`. Let `M` be the space of all `K`-homomorphisms `φ : τ → V_τ`. For `e ∈ E^1` and `κ ∈ K` the elements `e^(-1)κe` and `κ` act in the same way on `τ`, so `κ(eφ) = e(e^(-1)κe)φ = (eφ)κ`. So **`E^1` acts on `M`** by `φ ↦ e∘φ`. The group `K ∩ E^1` acts on `M` through the finite group `Z_1 = (K ∩ E^1)/ker τ`. Let `Λ = E^1/ker τ`. It acts on `M`. It is an extension of a subgroup `G_1` of finite index in `H` by `Z_1`, and `Z_1` is central in it by the definition of `E^1`. As `G_1` is abelian, the commutator gives a bimultiplicative map `G_1 × G_1 → Z_1`. Its radical contains `|Z_1|G_1`, which has finite index in `G_1` because `G_1` is admissible. Let `G_2 ⊂ G_1` be the radical, and `Λ_2 ⊂ Λ` its preimage. **`Λ_2` is an abelian group**, an extension of `G_2` by the finite group `Z_1`. It is admissible: its torsion-free rank is at most 1, and it contains no square of a Prüfer group and no infinite direct sum of nontrivial finite groups, because `G_2` doesn't.

The map `φ ↦ φ(y)` from `M` to `V` is linear and injective, since `τ` is simple. It maps `λφ` to `e(φ(y))` if `e ∈ E^1` represents `λ`. So if an infinite subgroup of `Λ_2` fixed some `φ ≠ 0`, then `E_P φ(y) = Kφ(y)` would be finite for its image `P` in `G_2`, an infinite subgroup, against the assumption on `V`. Section 7 shows:

**Proposition 7.** *Let `Λ_2` be an admissible group and `M` a vector space over `R` on which it acts linearly, so that no vector `φ ≠ 0` is fixed by an infinite subgroup. Then for every `φ ≠ 0` there is an `a > 0` such that for every finite `F ⊂ Λ_2` the entropy of `Σ_(λ ∈ F) ε_λ λφ` is at least `a|F|`.*

Apply this to the inclusion `φ : τ → V_τ`, so `φ(y) = y`. Choose for each element of `G_2` one element of `Λ_2`. So `f(X_F(y)) ≥ a|F|` for all finite `F ⊂ G_2`. A finite `F ⊂ G` is divided by the cosets of `G_2` into parts `g_i + F_i` with `F_i ⊂ G_2`. The contributions of different cosets of `H` are independent. In each coset of `H` keep only the largest part. So `f(X_F(y)) ≥ a|F|/|H : G_2|`, and `h(y) > 0`. By Lemma 3, as above, `h(v) > 0`. This proves Proposition 6.

## 7. Modules over admissible groups

*Proof of Proposition 7.* A subgroup of finite index is enough: divide `F` into its cosets and keep the largest part. So let `Λ_2 = A ⊕ D`, where `A` is 0 or a subgroup of `Q` that is not 0, and `D = D_S` for a finite set `S` of primes; not both are 0. By Lemma 3, for this group and `K = 1`, we may replace `φ` by any other vector that is not 0 in the `R[Λ_2]`-module generated by `φ`; for `R = Q` multiply it by an integer to get integer coefficients. And by the infimum rule in Section 3 it is enough to find for *one* Følner sequence, or a subsequence of it, a lower bound `a|F_n|`. Let `q` be the characteristic of `R`, `S' = S \ {q}` and `D' = D_(S')`. Let `D'_n ⊂ D'` be the cyclic subgroup of order `N_n = Π_(p ∈ S') p^n`.

**(a) A field.** *There is a `φ_1 ≠ 0` in the module generated by `φ` and a homomorphism `χ` from `D'` to the roots of unity over `R`, with finite kernel, such that `R[D']` acts on `φ_1` through the field `k = R(χ(D'))`:* `rφ_1 = 0` if and only if `χ(r) = 0`, for `r ∈ R[D']`.

Let `S''` be a subset of `S'` that is minimal with the property that `Π_(p ∈ S'') (h_p - 1)φ = 0` for all choices of `h_p ∈ Z(p^∞)`, if there is such a subset. It is not empty. Let `p_0 ∈ S''`. By minimality there are `h_p` for which `φ' = Π_(p ∈ S'', p ≠ p_0) (h_p - 1)φ ≠ 0`. Then `Z(p_0^∞)` fixes `φ'`, against the assumption. So there is no such subset, and there are `h_p`, `p ∈ S'`, with `φ' = Π_(p ∈ S') (h_p - 1)φ ≠ 0`. For each `n` the algebra `R[D'_n]` is a product of fields, one for each class of characters `χ_n` of `D'_n` under the Galois group of `R`. On `φ'` only classes with `χ_n(h_p) ≠ 1` for all `p ∈ S'` occur. For such a character the order of the restriction to the `p`-part of `D'_n` is at least `p^(n-j)`, if `h_p` has order at most `p^j`. So the image of `χ_n` has at least `c'N_n` elements, and the kernel at most `1/c'`.
*The number of these classes is bounded for `n → ∞`.* The number of all characters of `D'_n` is `N_n`. The class of `χ_n` has `[R(χ_n(D'_n)) : R]` members. This degree is at least `c''N_n`. For `R = Q` this is a property of Euler's function, as only the primes in `S'` occur. For `R = F_q` it is the order of `q` modulo `Π p^(j_p)`, where the `p^(j_p)` are the orders of the restrictions. The order of `q` modulo `p^j` is a constant times `p^j` for large `j`, and for different primes the least common multiple of these orders is at least a constant times the product of the `p^(j_p)`.
So for `n → ∞` the classes that occur on `φ'` form a tree with a bounded number of vertices on each level. Choose a level `n_0` after which the number of the classes that occur on `φ'` doesn't grow any more. (It does not decrease: each class that occurs on `D'_n` is the restriction of one that occurs on `D'_(n+1)`.) Choose a class on this level, and let `φ_1` be the corresponding component of `φ'`. Then on each level only one class occurs on `φ_1`. If `χ_n` is chosen in the class on level `n`, some character in the class on level `n+1` restricts to a conjugate of `χ_n`, and so some member of that class restricts to `χ_n` itself. So one can choose the `χ_n` one after the other so that together they give a homomorphism `χ`. ∎

In particular `[R(χ(D'_n)) : R] ≥ cN_n` with a `c > 0` that doesn't depend on `n`. The module generated by `φ_1` is a cyclic module over `k[A ⊕ D_(S∖S')]`.

**(b) Characteristic `q`, `q ∉ S`.** The module is `k[A]/J`. *If `A ≠ 0`, then `J = 0`.* Let `0 ≠ r ∈ J`. It lies in `k[t, t^(-1)]` for a cyclic subgroup of `A` with the generator `t`, and its coefficients lie in a finite field. So `r` divides `t^i(t^m - 1)^(q^j) = t^i(t^(mq^j) - 1)` for some `i`, `m ≥ 1`, `j`. So `φ_1` is fixed by `t^(mq^j)`, which has infinite order, against the assumption. So for finite `F_A ⊂ A` the elements `λφ_1`, `λ ∈ F_A + D'_n`, span over `F_q` a space of dimension `|F_A| [F_q(χ(D'_n)) : F_q] ≥ c|F_A|N_n`. A basis among them is dissociated, so the entropy is at least `c|F_A|N_n log 2`. If `A = 0`, take `F_A = {0}`.

**(c) Characteristic `q`, `q ∈ S`.** Let `g_n` be generators of the subgroups of order `q^n` of `Z(q^∞)` with `g_(n+1)^q = g_n`, written multiplicatively here, and `y_n = g_n - 1`. So `y_(n+1)^q = y_n`, `y_n^(q^n) = 0`, and `k[Z(q^∞)]` is the union of the rings `k[y_n]/(y_n^(q^n))`. The module is `k[A ⊕ Z(q^∞)]/J`. *`J` is generated by powers of the `y_n`.* Let `0 ≠ r ∈ J`, with coefficients in `k[y_n]`. Write `r = y_n^i r'` with the largest possible `i`, `i < q^n`. So `r' = r_0 + y_n r_1` with `0 ≠ r_0 ∈ k[A]`. As `q` is the characteristic, `r'^(q^n) = r_0^(q^n) + y_n^(q^n) r_1^(q^n) = r_0^(q^n)`. This kills `y_n^iφ_1`. If `A ≠ 0`, it follows as in (b) that an element of infinite order fixes `y_n^iφ_1`, so `y_n^iφ_1 = 0`. If `A = 0`, then `r_0` is a constant, and we get the same. So `y_n^i ∈ J`.
By assumption `Z(q^∞)` does not fix `φ_1`. So there is a `j` with `y_jφ_1 ≠ 0`. For `n ≥ j` we have `y_j = y_n^(q^(n-j))`. So `y_n^i ∉ J` for `i ≤ q^(n-j)`. Hence the elements `λy_n^iφ_1` with `λ ∈ A`, `0 ≤ i ≤ q^(n-j)` are linearly independent over `k`. So the translates of `φ_1` under `F_A + D'_n + ⟨g_n⟩` span over `F_q` a space of dimension at least `c|F_A|N_nq^(n-j)`, and we finish as in (b).

**(d) `R = Q`.** Now `S' = S`, and the module is `k[A]/J`. If `J = 0` or `A = 0`, we finish as in (b). Let `J ≠ 0`, `A ≠ 0`. A nonzero element of `J` is a polynomial in `z` and `z^(-1)` for some `z ∈ A` of infinite order. So there is a `φ_2 ≠ 0` in `k[z, z^(-1)]φ_1` that is killed by an irreducible polynomial in `z` over `k`. Let `α` be a root of it, an algebraic number, not 0. *It is no root of unity:* otherwise the polynomial divides `z^m - 1` for some `m ≥ 1`, and `z^m` fixes `φ_2`.

`A` is the union of cyclic groups that contain `z`. Let `t_n` be their generators, with `t_n^(M_n) = z`. The module `k[t_n, t_n^(-1)]φ_2` has finite dimension over `k` and is not 0. So there are a `θ_n` and a `k`-linear map from it to the algebraic numbers with `t_n^iφ_2 ↦ θ_n^i`. Here `θ_n^(M_n)` is conjugate to `α` over `k`. By a choice of the map we may assume `θ_n^(M_n) = α`. So we get a homomorphism of groups with

`π_n(λt_n^iφ_2) = χ(λ)θ_n^i` for `λ ∈ D'_n`, `i ∈ Z`.

*There is a `c_0 > 0` with `[k(α, θ_n) : k(α)] ≥ c_0M_n` for all `n`.* The field `k(α)` is generated over the number field `Q(α)` by roots of unity. So it is an abelian extension of it, in general an infinite one. Write `ht` for the absolute logarithmic height. By Theorem 1.1 of Amoroso and Zannier, used for numbers of degree 1 over the extension, there is a `c_1 > 0` that depends only on `Q(α)`, with `ht(γ) ≥ c_1` for all `γ ≠ 0` in `k(α)` that are no roots of unity. Let `d` be the degree and `γ` the norm of `θ_n` over `k(α)`. Then `γ^(M_n) = α^d`, so `M_n ht(γ) = d ht(α) > 0` and `d ≥ c_1M_n/ht(α)`.

Let `k_1 = Q(α)`, let `ζ_n` generate `χ(D'_n)`, and let `λ_n ∈ D'_n` with `χ(λ_n) = ζ_n`. We have `[k_1(ζ_n) : k_1] ≥ c_2N_n`. And `[k_1(ζ_n, θ_n) : k_1(ζ_n)] ≥ [k(α, θ_n) : k(α)] ≥ c_0M_n`. So the numbers `ζ_n^jθ_n^i` with `0 ≤ j < c_2N_n`, `0 ≤ i < c_0M_n` are linearly independent over `k_1`. As `α` is not 0 and no root of unity, there is an absolute value on `k_1` with `|α| > 1`. Choose `s ≥ 1` with `|α|^s ≥ 2` if it is archimedean, and `s = 1` otherwise. *The elements*

`λ_n^j t_n^i z^u φ_2` with `0 ≤ j < c_2N_n`, `0 ≤ i < c_0M_n`, `0 ≤ u < n`, `s | u`

*are dissociated:* apply `π_n` to a relation with coefficients 0, 1, -1. By the linear independence over `k_1` we get for each `(i, j)` a relation `Σ_u ε_u α^u = 0`. If not all `ε_u` are 0, the term with the largest `u` has a larger absolute value than the sum of the others: in the archimedean case because `R^b > Σ_(b' < b) R^(b')` for `R = |α|^s ≥ 2`, and in the other case because the absolute values are all different.

These are at least `c_3nM_nN_n` elements, with a `c_3 > 0` that does not depend on `n`, and they lie in the translates of `φ_2` under the set `{t_n^i : 0 ≤ i < nM_n} · D'_n`. This set has `nM_nN_n` elements, and these sets form a Følner sequence of `A ⊕ D`. (A fixed element of `A` is `t_n^i` with `i/M_n` constant for large `n`.) So the entropy of the sums over this set is at least `c_3 log 2` times its number of elements. QED

## 8. Where the condition on the group is used

*For `Z(p^∞)²`* there are two places. In characteristic different from `p` it is (a): the image of `χ_n` has at most `p^n` elements, while the subgroup has `p^(2n)`. So there is no constant `c'`, and there can be infinitely many classes of characters. In characteristic `p` it is (c): in the module `k[x^(1/p^∞)]/(x)` of `mixing-not-of-order-three-for-square-of-prufer-group` the ideal `J` contains elements like `(h_n - 1) - λ_n(g_n - 1)`, whose `p^n`-th power is 0, so that nothing follows from it. *For `Z²`* in characteristic `q` a nonzero ideal `J` as in (b) need not contain any `λ - 1`; the ideal generated by `1 + x + y` in `F_2[Z²]` is the example of Ledrappier. *For infinite direct sums of finite groups* there are two cases. If infinitely many summands have an element of the same prime order `p`, the index of `|Z_1|G_1` in Section 6 is infinite if `p` divides `|Z_1|` and `G_1` has infinitely many elements of order `p`; and in (a) the image of `χ_n` is again too small, or, in characteristic `p`, (c) fails as for `Z(p^∞)²`. If each prime occurs in only finitely many summands, Section 6 goes through, and *only (a)* fails. There `χ_n` can be trivial on infinitely many of the `p`-parts, so the size of its image is not bounded below by a constant times `N_n`. And even where `χ_n` is injective, its degree over `Q` is `N_n` times the product of the `1 - 1/p`, which can tend to 0.

In all these cases there are modules without fixed vectors and with `h = 0`. Such a module alone is not yet an action that fails to be mixing of all orders. For the three kinds of groups such actions are on the pages named in Section 0.
