---
rg: 2
id: isomorphism-one-relator-solvable-bs-intersections-proof
kind: route
title: Property (S) says that the least malnormal family carrying the Baumslag-Solitar subgroups is solvable; relative hyperbolicity certifies it, and one double commutator refutes it
target: isomorphism-one-relator-solvable-bs-intersections
requires: [isomorphism-relative-to-solvable-bs-decidable]
---

## 0. What is quoted

A conjugation-invariant family of nontrivial subgroups is *malnormal* if `D ∩ gDg⁻¹ = 1` for each member `D` and `g ∉ D`, and distinct members meet trivially. It *carries* a subgroup if a member contains it. For a group `G`, `𝓜(G)` is the least malnormal family that carries all Baumslag-Solitar subgroups; it exists, and each of its members contains a Baumslag-Solitar subgroup (arXiv:2612.24512, Section 2).

- **(KM)** arXiv:2612.24512, Theorem A: a finitely generated torsion-free one-relator group `G` is hyperbolic relative to `𝓜(G)`, which has finitely many conjugacy classes, and its members are finitely generated. Lemma 2.1: if a torsion-free group is hyperbolic relative to `𝒫`, then `𝒫` carries `𝓜(G)`.
- **(Lyndon)** A torsion-free one-relator group has cohomological dimension at most 2.
- **(Gildenhuys, 1979)** A solvable group of cohomological dimension 2 is isomorphic to some `BS(1,n)`, `n ≠ 0`, or to a noncyclic subgroup of `Q`.
- **(Kropholler, 1990)** A finitely generated group of cohomological dimension 2 with an infinite cyclic commensurated subgroup acts on a tree with infinite cyclic vertex and edge stabilizers.
- **(Serre)** If a finitely generated group acts on a tree without inversions and every element fixes a vertex, the group fixes a vertex.
- **(Magnus)** The word problem in one-relator groups is solvable.

Throughout, `G` is a torsion-free group of cohomological dimension at most 2.

**(0.1)** *A finitely generated solvable subgroup of `G` is trivial, infinite cyclic, or some `BS(1,n)`. In particular it is metabelian.* In dimension at most 1 it is free and solvable. In dimension 2 use Gildenhuys; a finitely generated subgroup of `Q` is cyclic.

## 1. Property (S) and the family 𝓜(G)

**Proposition 1.** `G` has property (S) if and only if all members of `𝓜(G)` are solvable.

*If all members are solvable:* let `T, T'` be Baumslag-Solitar subgroups with `T ∩ T' ≠ 1`. The members that contain them meet nontrivially, so they are equal, and `⟨T,T'⟩` lies in a solvable group.

*If (S) holds:* for a Baumslag-Solitar subgroup `T` let `𝓡(T)` be the set of all finitely generated solvable subgroups of `G` that contain `T`. By (S), `T ∈ 𝓡(T)`. The members are not cyclic, so they are Baumslag-Solitar subgroups by (0.1).

- If `H, H' ∈ 𝓡(T)`, then `⟨H,H'⟩ ∈ 𝓡(T)` by (S), since `H ∩ H' ⊇ T`. So the union `R(T)` of all members is a subgroup, and it is metabelian by (0.1).
- If `H ∈ 𝓡(T)`, then `R(H) = R(T)`. Clearly `R(H) ⊆ R(T)`. If `H' ∈ 𝓡(T)`, then `H' ⊆ ⟨H,H'⟩ ∈ 𝓡(H)`.
- If `R(T) ∩ R(T') ≠ 1`, then `R(T) = R(T')`. Let `1 ≠ c ∈ H ∩ H'` with `H ∈ 𝓡(T)`, `H' ∈ 𝓡(T')`. By (S), `V = ⟨H,H'⟩` is solvable, so `V ∈ 𝓡(T) ∩ 𝓡(T')` and `R(T) = R(V) = R(T')`.
- `gR(T)g⁻¹ = R(gTg⁻¹)`. If `R = R(T)` meets `gRg⁻¹` nontrivially, then `gRg⁻¹ = R`. Let `V = ⟨T,g⟩`. Then `V ∩ R` is normal in `V`, solvable, and contains `T`, so `V/(V ∩ R)` is cyclic. So `V` is solvable and finitely generated, `V ∈ 𝓡(T)`, and `g ∈ R`.

So the subgroups `R(T)` form a malnormal family that carries all Baumslag-Solitar subgroups. It carries `𝓜(G)`, and the members of `𝓜(G)` are solvable. ∎

## 2. Pairs that commensurate

**Lemma 2.** Let `a, b ∈ G`, `a ≠ 1`, and `ba^m b⁻¹ = a^n` with `m, n ≠ 0`. Then `⟨a,b⟩` is cyclic, or it lies in a member of `𝓜(G)`.

*Proof.* Let `K = ⟨a,b⟩` be not cyclic. The subgroup `⟨a⟩` is commensurated in `K`, since `a` and `b` commensurate it. A noncyclic free group has no such subgroup, so `K` has cohomological dimension 2 and acts on a tree as in Kropholler's theorem. We may assume that there are no inversions (subdivide the edges).

*Claim: `K` has a Baumslag-Solitar subgroup that contains a nontrivial power of `a`.*

Suppose `a` fixes no vertex. Then it translates along a line, and since every element of `K` commensurates `⟨a⟩`, the line is invariant under `K`. The kernel of the action on the line is cyclic or trivial, and the quotient is a subgroup of the infinite dihedral group. So `K` is solvable, and by (0.1) `K` itself is a Baumslag-Solitar group.

Suppose `a` fixes a vertex. For `g ∈ K` there are `p, q ≠ 0` with `ga^p g⁻¹ = a^q`, and `Δ(g) = p/q` defines a homomorphism from `K` to `Q^×`. If some `g` without fixed vertex has `|Δ(g)| = 1`, then `ga^p g⁻¹ = a^{±p}` for some `p ≠ 0`. No nontrivial power of `g` fixes a vertex, so `⟨g⟩ ∩ ⟨a^p⟩ = 1`, and `⟨a^p,g⟩` is `BS(1,1)` or `BS(1,-1)`. Otherwise every element of `N = ker|Δ|` fixes a vertex. By Serre every finitely generated subgroup of `N` fixes a vertex and is cyclic. So `N` is abelian, and `K/N` is abelian, since it embeds in the positive rationals. So `K` is solvable, and again a Baumslag-Solitar group by (0.1).

Now let `D ∈ 𝓜(G)` contain the subgroup of the claim, and `1 ≠ a^k ∈ D`. Since `a` commutes with `a^k`, malnormality gives `a ∈ D`. Since `ba^{mk}b⁻¹ = a^{nk}` and both sides are nontrivial elements of `D`, also `b ∈ D`. ∎

## 3. A finite certificate against (S)

A *certificate* consists of elements `a_1, b_1, a_2, b_2 ∈ G`, all `a_i ≠ 1`, integers `m_i, n_i ≠ 0` with `b_i a_i^{m_i} b_i⁻¹ = a_i^{n_i}` for `i = 1, 2`, an element `c ≠ 1` written both as a word in `a_1, b_1` and as a word in `a_2, b_2`, and elements `g_1, …, g_4 ∈ ⟨a_1,b_1,a_2,b_2⟩` with `[[g_1,g_2],[g_3,g_4]] ≠ 1`.

**Proposition 3.** `G` has a certificate if and only if it does not have property (S).

*If (S) fails*, there are Baumslag-Solitar subgroups `T_1, T_2` with a common element `c ≠ 1` such that `⟨T_1,T_2⟩` is not solvable. Take their standard generators. If all double commutators `[[g_1,g_2],[g_3,g_4]]` in `⟨T_1,T_2⟩` were trivial, all commutators would commute with each other, so the commutator subgroup would be abelian and `⟨T_1,T_2⟩` solvable. So suitable `g_j` exist.

*If (S) holds*, the members of `𝓜(G)` are solvable. Suppose there is a certificate, and let `T_i = ⟨a_i,b_i⟩`. By Lemma 2 each `T_i` is cyclic or lies in a member `D_i`.

- Neither is cyclic: `c ∈ D_1 ∩ D_2`, so `D_1 = D_2` contains both.
- One is cyclic, say `T_1`: its generator commutes with `c ∈ D_2`, so it lies in `D_2` by malnormality.
- Both are cyclic, with generators `h_1, h_2`: then `c = h_1^p`, `p ≠ 0`, and `h_2 h_1^p h_2⁻¹ = h_1^p`. By Lemma 2, `⟨h_1,h_2⟩` is cyclic or lies in a member.

In all cases `⟨T_1,T_2⟩` is solvable and finitely generated, so metabelian by (0.1). This contradicts the last condition. ∎

## 4. The algorithm

Let `G = ⟨X | r⟩` be given. `G` has torsion exactly if `r` is a proper power of a nontrivial word. Then `G` is hyperbolic (Newman).

**Deciding (S).** Let `G` be torsion-free. It satisfies the assumptions above by Lyndon, and we can solve the word problem. Let `𝒞` be the class of the groups `1`, `Z`, `BS(1,n)` with `n ≠ 0`. Run at the same time:

1. the three procedures of `isomorphism-relative-to-solvable-bs-decidable-proof`, Section 5: search for an isomorphism of `G` with a group in `𝒞`; test for hyperbolicity; search for a proper relatively hyperbolic structure with peripheral subgroups in `𝒞`. The word problem, which the third procedure needs, is solved by Magnus's algorithm; Lemma 2.7 of Dahmani and Touikan is not used, since we do not know yet whether `G` is relatively hyperbolic with such peripheral subgroups;
2. a search for a certificate as in Section 3.

*If (S) holds, 1 stops.* By Proposition 1 the members of `𝓜(G)` are solvable, and by (KM) they are finitely generated. They are not cyclic, so they are groups `BS(1,n)` by (0.1). By (KM) `G` is hyperbolic relative to `𝓜(G)`. If this family is empty, `G` is hyperbolic. If `G` is a member, `G ∈ 𝒞`. Otherwise the structure is proper.

*If 1 stops, (S) holds.* A hyperbolic group has no Baumslag-Solitar subgroups. A group in `𝒞` is solvable. If `G` is hyperbolic relative to a family `𝒫` of subgroups in `𝒞`, then `𝒫` carries `𝓜(G)`, so the members of `𝓜(G)` are solvable, and (S) holds by Proposition 1.

*Search 2 stops exactly if (S) fails*, by Proposition 3. So exactly one of 1 and 2 stops, and (S) is decided.

**Comparing.** Let `G_1` have torsion or property (S), and let `G_2` be any one-relator group. Decide the same for `G_2`. Torsion and (S) are invariants of the group.

- If `G_1` has torsion and `G_2` has not, or the other way round, they are not isomorphic. If both have torsion, both are hyperbolic, and the algorithm of Dahmani and Guirardel decides.
- Let both be torsion-free. If `G_2` does not have (S), they are not isomorphic. If it does, both groups are hyperbolic relative to finite families of subgroups in `𝒞`, as shown above. Then Theorem 2 of `isomorphism-relative-to-solvable-bs-decidable` decides. ∎
