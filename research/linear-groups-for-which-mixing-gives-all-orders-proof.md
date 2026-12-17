---
rg: 2
id: linear-groups-for-which-mixing-gives-all-orders-proof
kind: route
title: "Five kinds of subgroups destroy the property, and an elementary amenable group without them is a union of finite groups or of groups that are virtually infinite cyclic"
target: linear-groups-for-which-mixing-gives-all-orders
requires:
  - which-abelian-groups-have-mixing-of-all-orders
  - mixing-implies-mixing-of-all-orders
---

"Virtually `Z`" means: with an infinite cyclic subgroup of finite index. `Z(p^∞)` is the Prüfer group. Its automorphisms are the multiplications by units of the `p`-adic integers `Z_p`. A *good sum* is a direct sum `D` of finitely many Prüfer groups for different primes (or 0). So the group `Aut(D)` is abelian. `D[n]` is the finite subgroup of all `d ∈ D` with `nd = 0`.

## 0. Two general facts

*(F1) The property passes to infinite subgroups.* This is shown by co-induction on `mixing-implies-mixing-of-all-orders`.

*(F2) It passes from a subgroup `G_0` of finite index to `G`.* Write `d_i = g_ic_i` with `g_i ∈ G_0` and `c_i` from a finite set of representatives of the cosets `G_0c`. Along a subsequence the `c_i` are constant. Then `d_iA_i = g_i(c_iA_i)`, and `g_i^(-1)g_j = c_i(d_i^(-1)d_j)c_j^(-1)` leaves every finite set.

## 1. The example

Let `0 ≠ A ⊂ Q` be a subgroup, `r ∈ Q`, `r ≠ 0, 1, -1`, `rA = A`, and let `G = A ⋊ ⟨t⟩` be the group of the maps `x ↦ r^nx + b` of the set `A`, where `t` is `x ↦ rx` and `b ∈ A` stands for `x ↦ x + b`. Call these groups *affine*. Let `M` be the group of all functions `A → F_2` with finite support and sum 0, and `e_x` the function that is 1 at `x` only. `G` permutes `A` and acts on `M` with `ge_x = e_(g(x))`. Let `X` be the compact dual group of `M` with the Haar measure, and `(gξ)(m) = ξ(g^(-1)m)`.

*It is mixing.* The characters of `X` are the elements of `M`, and their linear combinations are dense in `L²(X)`. So it is enough that for `m, m' ∈ M`, both not 0, only finitely many `g` satisfy `gm = m'`. Such a `g` maps the support of `m` onto the support of `m'`. Both are finite and have at least two points, and `g` is determined by the images of two points.

*It is not mixing of order 4.* Let `0 ≠ a ∈ A`, `m = e_a - e_0` and `b_n = r^na`. Then `t^nm = e_(b_n) - e_0`, and

`(a t^n)m - t^nm - b_nm + m = (e_(b_n + a) - e_a) - (e_(b_n) - e_0) - (e_(b_n + a) - e_(b_n)) + (e_a - e_0) = 0`.

So the characters `m, -m, -m, m`, moved to the places `d_1 = at^n`, `d_2 = t^n`, `d_3 = b_n`, `d_4 = 1`, have the product 1 for all `n`, though each of them has integral 0. The places move apart: `d_1^(-1)d_2 = t^(-n)a^(-1)t^n` is the translation by `-r^(-n)a`, and `d_3^(-1)d_4` is the one by `-r^na`; these are different elements for different `n`, as `r ≠ 0, ±1`. The other four quotients contain `t^n` or `t^(-n)`. ∎

**Bad groups.** So the following groups don't have the property: `Z²`; the nonabelian free group with two generators; the direct sums of infinitely many nontrivial finite groups; `Z(p^∞)²`; the affine groups. (For the first four see `mixing-implies-mixing-of-all-orders` and the page on abelian groups.) By (F1) a group with the property contains no bad group. From now on we study the groups without bad subgroups.

## 2. Locally finite groups

*A countable locally finite group `T` without bad subgroups has a good sum as a subgroup of finite index.* Let `B ⊂ T` be abelian. If `B` had infinitely many elements of prime order, it would contain an infinite direct sum of groups of prime order. So it has finitely many, and then `B` satisfies the minimal condition for subgroups. By a theorem of Shunkov (*On locally finite groups with a minimality condition for abelian subgroups*, Algebra i Logika 9:5 (1970), 579-615, Theorem 6) a locally finite group all of whose abelian subgroups satisfy the minimal condition is a Chernikov group, that is, it has a subgroup `D` of finite index that is a direct sum of finitely many Prüfer groups. As `T` doesn't contain `Z(p^∞)²`, the primes are different. ∎

`D` is the largest divisible abelian subgroup, so it is mapped to itself by all automorphisms of `T`.

## 3. Lifting

Let `G` be a group and `T` a normal subgroup with a good sum `D` of finite index in `T`.

**Lemma 1.** *(a) If `G/T` contains `Z²`, so does `G`. (b) If `G/T` contains an affine group, so does `G`.*

*Proof of (a).* Let the images of `x, y ∈ G` generate `Z²`. Replace `x` and `y` by powers that commute with `T/D` in `G/D`. Then `c = [x, y]` lies in `T/D` modulo `D` and commutes with `x` and `y` there, so `[x^i, y] = c^i` modulo `D`. Replace `x` by a power for which this is trivial. So now `[x, y] = d ∈ D`. Let `Nd = 0`, let `x` act on `D[N]` with the order `o`, and write `χ` for this action. Then

`[x^i, y] = Σ_(0 ≤ s < i) χ^s d`,

and for `i = oN` this is `N Σ_(s < o) χ^sd = 0`. So `x^i` and `y` commute, and their images generate a `Z²`. ∎

*Proof of (b).* We may assume `G/T = A ⋊ ⟨t⟩`, where `t` acts on `A` as multiplication by `r`. Let `r = m/n` in lowest terms. Let `E` be the preimage of `A` in `G`, and let `s ∈ G` be a preimage of `t`.

*A large part of `E` centralises `D` and `T/D`.* Let `χ : E → Aut(D)` be the action by conjugation. As `Aut(D)` is abelian and `s` acts on `D` too, `χ(ses^(-1)) = χ(e)`. The elements `(ses^(-1))^n` and `e^m` have the same image in `A`, so they differ by an element of `T`. Thus `χ(e)^(n-m) ∈ χ(T)`, and `χ(T)` is finite, since `D` acts trivially on itself. As `n ≠ m`, there is a `q ≥ 1` such that `e^q` centralises `D` and `T/D` for all `e ∈ E`. Let `C` be the centraliser of `D` and `T/D` in `E`. It is normalised by `s`, and its image in `A` contains `qA`.

*An abelian part.* The group `C ∩ T` contains `D`, and `(C ∩ T)/D` is finite and central in `C/D`. The quotient `C/(C ∩ T)` is a subgroup of `Q`, so it is locally cyclic. Hence `C/D` is abelian. Let `k = |(C ∩ T)/D|`, and let `C_2 ⊂ C` be the preimage of `k(C/D)`. Multiplication by `k` kills the torsion subgroup `(C ∩ T)/D` of `C/D`, so `C_2/D` is torsion-free, and it is isomorphic to its image `A_2 ⊂ A`, which is not 0, and `rA_2 = A_2`. As `D` is central in `C_2` with a locally cyclic quotient, **`C_2` is abelian.** As `D` is divisible, `C_2 = D ⊕ A_2`, where we choose a complement and write `A_2` for it. For `a ∈ A_2` we have `sas^(-1) = ra + φ(a)` with a homomorphism `φ : A_2 → D`.

*A complement that a power of `s` preserves.* Let `0 ≠ a_0 ∈ A_2` and `A_3 = Z[r, r^(-1)]a_0`. As `r = m/n` in lowest terms, `Z[r, r^(-1)] = Z[1/(mn)]`. Let `Z(p^∞)` be one of the summands of `D`, `φ_p : A_3 → Z(p^∞)` the component of `φ`, and `χ_p ∈ Z_p` the unit by which `s` acts on it. We look for a homomorphism `ψ_p : A_3 → Z(p^∞)` with

`ψ_p(ra) - χ_pψ_p(a) = φ_p(a)` for all `a ∈ A_3`.  (1)

- *`p` divides `mn`.* The part of `mn` that is prime to `p` is invertible on `Z(p^∞)`. So a homomorphism `ψ : A_3 → Z(p^∞)` is given by the elements `x_i = ψ(p^(-i)a_0)`, `i ≥ 0`, and these can be any sequence with `px_(i+1) = x_i`. The group of these sequences is isomorphic to the field `Q_p`, and the left side of (1) is the multiplication by `r - χ_p` on it. As `χ_p` is a unit of `Z_p` and `r` is not, `r ≠ χ_p`, and (1) has a solution.
- *`p` does not divide `mn`, and `r ≠ χ_p`.* Then `mn` is invertible on `Z(p^∞)`, so `ψ ↦ ψ(a_0)` is an isomorphism from `Hom(A_3, Z(p^∞))` to `Z(p^∞)`. The left side of (1) is the multiplication by `r - χ_p`, a `p`-adic integer that is not 0. It is surjective on `Z(p^∞)`, so (1) has a solution.
- *`p` does not divide `mn`, and `r = χ_p`.* Then `φ_p(ra) = rφ_p(a)`, because `nφ_p(ra) = φ_p(ma) = mφ_p(a)` and `n` is invertible on `Z(p^∞)`. By induction `s^jas^(-j)` has the `p`-component `jr^(j-1)φ_p(a)`. If `φ_p(a_0)` has the order `p^i`, then `p^iφ_p = 0`. So for all multiples `j` of `p^i` this component is 0. Put `ψ_p = 0`.

Let `j ≥ 1` be a common multiple of the numbers `p^i` in the third case, and `ψ = Σ_p ψ_p`. The subgroup `A_4 = {a + ψ(a) : a ∈ A_3}` of `C_2` is torsion-free and isomorphic to `A_3`. In the first two cases (1) says that conjugation by `s` maps `a + ψ_p(a)` to `ra + ψ_p(ra)`. So conjugation by `s^j` maps `A_4` to itself and is the multiplication by `r^j` there. No power of `s` except 1 lies in `E`. So `A_4` and `s^j` generate an affine group. ∎

## 4. Unions of small groups

A virtually `Z` group `V` has a largest finite normal subgroup `K(V)`, and `V/K(V)` is `Z` or the infinite dihedral group.

**Lemma 2.** *Let `G` be a countable group without bad subgroups, and let every finitely generated subgroup of `G` be finite or virtually `Z`. Then `G` has a locally finite normal subgroup `T`, in which a good sum has finite index, such that `G/T` has a subgroup of index at most 2 that is isomorphic to a subgroup of `Q`.*

*Proof.* If `G` is locally finite, take `T = G` and use Section 2. Otherwise `G` is the union of virtually `Z` groups `V_1 ⊂ V_2 ⊂ ...`. We claim `K(V_i) = V_i ∩ K(V_(i+1))`. The right side is a finite normal subgroup of `V_i`, so it lies in `K(V_i)`. The image of `V_i` in `V_(i+1)/K(V_(i+1))` is an infinite subgroup of `Z` or of the infinite dihedral group, so it is a group of one of these two kinds, and it has no finite normal subgroup except 1. So `K(V_i)` is mapped to 1.

Hence `T = ∪ K(V_i)` is a locally finite normal subgroup of `G`; use Section 2. And `G/T` is the union of the groups `V_i/K(V_i)`. In each of them the elements of infinite order generate an infinite cyclic subgroup of index at most 2. The union of these subgroups is torsion-free and locally cyclic, so it is isomorphic to a subgroup of `Q`, and it has index at most 2. ∎

Let `𝒳` be the class of the groups `G` as in the conclusion of Lemma 2: countable, with a normal subgroup `T` in which a good sum `D` has finite index, and with a subgroup of index at most 2 in `G/T` that is isomorphic to a subgroup of `Q` (or trivial).

**Lemma 3.** *A finitely generated group `G` in `𝒳` is finite or virtually `Z`.*

*Proof.* A finitely generated subgroup of `Q` is 0 or `Z`. So `G/T` is finite or virtually `Z`, and so is `G/D`. Hence `G/D` is finitely presented, and `D` is generated, as a normal subgroup of `G`, by finitely many elements. These lie in `D[n]` for some `n`, and `D[n]` is normal in `G`. So `D = D[n]` is finite, and as it is divisible, `D = 0`. ∎

**Lemma 4.** *Let `N` be a normal subgroup of the countable group `G`, `N ∈ 𝒳`, and let `G/N` be finite or infinite cyclic. If `G` contains no bad group, then `G ∈ 𝒳`.*

*Proof.* Let `T` be the largest locally finite normal subgroup of `N`. It is normal in `G`, and by Section 2 a good sum has finite index in it. Let `N' = N/T` and `G' = G/T`. As `N ∈ 𝒳`, there is a locally finite normal subgroup `T' ⊂ T` of `N` for which `N/T'` has a subgroup `B'` of index at most 2 that is isomorphic to a subgroup of `Q`. The locally finite group `T/T'` meets `B'` only in 1, so it has at most 2 elements, and `B'` is mapped injectively to `N' = N/T`. Let `B` be its image. It has index at most 2 in `N'`. If `N'` is finite, it is trivial, as `T` was the largest. Then `G'` is finite or `Z`; in the first case `G` is locally finite and in `𝒳` by Section 2, in the second case `G ∈ 𝒳`.

Let `N'` be infinite, so `B ≠ 0`. If an element `y` of `N'` outside `B` commutes with `B`, then `N'` is abelian; its finite torsion subgroup is trivial by the choice of `T`, so `N'` is isomorphic to a subgroup of `Q`, and we replace `B` by `N'`. Otherwise every `y ∈ N'` outside `B` acts on `B` as -1, because its square lies in `B` and acts trivially, and `y² ∈ B` is fixed by `y`, so `y² = 0`. Then `B` is generated by the elements of infinite order. In both cases `B` is normal in `G'`.

*`G/N` is not infinite cyclic.* Suppose it is, and let `t ∈ G'` be mapped to a generator. It acts on `B` as multiplication by some `r ∈ Q`, `r ≠ 0`. If `r = ±1`, then `t²` commutes with `B`, and `G'` contains `Z²`. Otherwise `B` and `t` generate an affine group. By Lemma 1 `G` contains a bad group, a contradiction.

So `G/N` is finite, and `B` has finite index in `G'`. The finite group `G'/B` acts on `B ⊂ Q` by `±1`. So the centraliser `C` of `B` in `G'` has index at most 2, and its centre contains `B`, which has finite index in it. By Schur's theorem the commutator subgroup of `C` is finite. So the elements of finite order of `C` form a finite normal subgroup `F`, and `C/F` is torsion-free and abelian and contains a copy of `B` as a subgroup of finite index. So it is isomorphic to a subgroup of `Q`. Let `T_1` be the preimage of `F` in `G`. It is normal in `G` and locally finite, so Section 2 applies, and `C/F` has index at most 2 in `G/T_1`. ∎

**Proposition 5.** *A countable elementary amenable group without bad subgroups belongs to `𝒳`.*

*Proof.* By Kropholler, Linnell and Moody (Proc. Amer. Math. Soc. 104, 1988, Lemma 3.1) the elementary amenable groups are the union of classes `𝒴_α`, for ordinals `α`, that are closed under subgroups, with `𝒴_0 = {1}`, `𝒴_α = ∪_(β < α) 𝒴_β` for limits `α`, and such that each `G ∈ 𝒴_(α+1)` has a normal subgroup `N` all of whose finitely generated subgroups lie in `𝒴_α`, while `G/N` is finitely generated and has an abelian subgroup of finite index. We use induction on `α`. Let `G ∈ 𝒴_(α+1)` contain no bad group. By induction the finitely generated subgroups of `N` belong to `𝒳`. By Lemma 3 they are finite or virtually `Z`, and by Lemma 2 `N ∈ 𝒳`. There are normal subgroups `N ⊂ N_1 ⊂ ... ⊂ N_l = G`, each normal in the next, with finite or infinite cyclic quotients. Apply Lemma 4 step by step. ∎

## 5. Proof of Theorem 2

Let `G` be countable, infinite and elementary amenable, with the property. By Section 1 it contains no bad group, so `G ∈ 𝒳`. Let `T` and `D` be as there.

*In general.* In `G/D` let `C` be the centraliser of the finite group `T/D`, intersected with the preimage of the subgroup of `Q`. It has finite index. `C ∩ (T/D)` is central in `C` with a locally cyclic quotient. So `C` is abelian, its torsion subgroup is finite and splits off, and the complement, a group isomorphic to a subgroup of `Q`, has finite index in `G/D`. Its preimage is `G_1`. Suppose that `G_1` acts on `D` through a finite group. Then a subgroup `G_2` of finite index in `G_1` that contains `D` centralises `D`. `G_2/D` is locally cyclic, so `G_2` is abelian, and `G_2 = D ⊕ G_2/D`, as `D` is divisible. By `which-abelian-groups-have-mixing-of-all-orders` `G_2` has the property, and by (F2) so has every group with such a subgroup of finite index.

*Locally finite groups.* Then `G_1/D` is torsion-free and locally finite, so `G_1 = D`, and the action of `D` on itself is trivial.

*Finitely generated groups.* By Lemma 3 `G` is virtually `Z`. Conversely these groups have the property by OpenAI's theorem and (F2).

*Torsion-free groups.* Then `T = 1`, and `G` has a subgroup `B` of index at most 2 that is isomorphic to a subgroup of `Q`. As in the proof of Lemma 4, an element outside `B` that doesn't commute with `B` would have order 2. So `G` is abelian and torsion-free and contains `B` with finite index, and `G` is isomorphic to a subgroup of `Q`. The converse is contained in the theorem on abelian groups. ∎

## 6. Proof of Theorem 1

Let `G ⊂ GL_d(K)` be countable and infinite, with the property. It contains no nonabelian free group. By the theorem of Tits (1972) every finitely generated subgroup of `G` has a solvable subgroup of finite index, so it is elementary amenable, and so is their union `G`. Let `G_1` and `D` be as in Theorem 2. *`G_1` acts on `D` through a finite group:* a summand `Z(p^∞)` of `D` contains elements of order `p^i` for all `i`. If `p` were the characteristic of `K`, these would be unipotent matrices, and their orders are bounded in terms of `d`. So the orders of the elements of `D` are prime to the characteristic. The elements of `D` commute and can be diagonalised over the algebraic closure of `K`, so they can be diagonalised together. The space `K̄^d` is the sum of at most `d` common eigenspaces with different characters of `D`. `G_1` normalises `D`, so it permutes these spaces. A subgroup of finite index maps each of them to itself, and so it commutes with `D`.

So by the last part of Theorem 2 a subgroup of finite index in `G` is abelian of the form `D ⊕ B` with `B ⊂ Q`. Conversely let `H ⊂ Q ⊕ Z(p_1^∞) ⊕ ... ⊕ Z(p_r^∞)` be infinite. It has torsion-free rank at most 1, and its torsion subgroup has finitely many elements of prime order and at most one Prüfer subgroup for each prime. So it contains none of `Z²`, `Z(p^∞)²` and the infinite direct sums, and it has the property by the abelian theorem. By (F2) so has every group that contains `H` with finite index. If `G` is finitely generated, so is this subgroup `D ⊕ B`. Then `D = 0`, as a finitely generated divisible group is 0, and `B` is isomorphic to `Z`. QED
