---
rg: 2
id: orbit-equivalence-price-for-higher-rank-lattices-proof
kind: route
title: "All couplings lie over one homogeneous coupling, and the rate is inherited from it"
target: orbit-equivalence-has-a-price-for-higher-rank-lattices
requires: []
---

Parts 2 and 3: every lattice of higher rank has a price. Part 4: cocompact ones cost nothing. Part 5: the others do not.

## 1. Mapping class groups

Y. Kida, *Orbit equivalence rigidity for ergodic actions of the mapping class group* ([arXiv:math/0607601](https://arxiv.org/abs/math/0607601)), Theorem 1.4: two weakly orbit equivalent ergodic actions of such a group `G` are conjugate, that is isomorphic after an automorphism `δ` of `G`. A conjugacy is an orbit equivalence with the cocycle `α(g,x) = δ(g)`. This is bounded in `x`. ∎

## 2. Couplings

Let `ρ` and `σ` be actions of `Γ` on the same space with the same orbits. They define a coupling `(Ω, m)`: two commuting free actions of `Γ` on a space with an infinite measure, written `γωδ^(-1)`, with a common fundamental domain of measure 1, such that the action of the first copy on `Ω/Γ` (second copy) is `ρ` and that of the second copy on `Γ\Ω` is `σ`. Conversely, every common fundamental domain `D` of the two copies gives an orbit equivalence between `ρ` and `σ`: its first cocycle is `α(γ, ω) = δ` if `ω` in `D` and `γωδ^(-1)` in `D`; the second one is defined in the same way with the two copies exchanged.

Let `𝒢` be a connected simple Lie group with trivial centre and real rank at least 2, and `Γ` a lattice in it. Put `𝒜 = Aut(𝒢)`. It contains `𝒢` as a subgroup of finite index.

**Theorem (A. Furman,** *Gromov's measure equivalence and rigidity of higher rank lattices*, [arXiv:math/9911262](https://arxiv.org/abs/math/9911262), Theorem 4.1 and Lemma 4.6**).** *For every coupling `(Ω, m)` of `Γ` with itself there is a measurable `Φ: Ω -> 𝒜` with `Φ(γωδ^(-1)) = γΦ(ω)δ^(-1)`. If the coupling is ergodic, then `Φ_* m` is either a multiple of the Haar measure on one coset `𝒢c`, or an atomic measure on one double coset `ΓcΓ` with `ΓcΓ/Γ` finite.*

(The second sentence is Lemma 4.6 there, which comes from Ratner's theorem, applied to the image of `m` in `𝒜/Γ`. On the coset `𝒢c` it is used for the lattices `Γ` and `cΓc^(-1)` of `𝒢`.)

## 3. Lattices have a price

*The Haar case.* `𝒢c`, with the left and the right action of `Γ`, is itself a coupling. The two copies of `Γ` have the same covolume in it, since `c` preserves the Haar measure of `𝒢`. The action of `Γ` on `𝒢c/Γ` is ergodic, so there is a common fundamental domain `D_c`. Its two cocycles are measurable. So for the finitely many cosets `𝒢c` and the finitely many generators there is one unbounded `φ` for which all these cocycles are `φ`-integrable; from the generators one passes to all elements, with other constants. Now let `Ω` be any coupling as in part 2 over `𝒢c`. Then `D = Φ^(-1)(D_c)` is a common fundamental domain for the two copies of `Γ`, and its cocycles are those of `D_c`, composed with `Φ`. As `Φ` maps the normalized measure of `D` to that of `D_c`, they are `φ`-integrable with the same integrals.

*The atomic case.* Let `Λ = Γ ∩ cΓc^(-1)`, and `Ω_c = Φ^(-1)(c)`. The index `n` of `Λ` in `Γ` is finite. It is also the index of `c^(-1)Λc` in `Γ`, since `Γ` and `cΓc^(-1)` have the same covolume. Let `Γ` be the disjoint union of the cosets `r_i Λ` and also of the cosets `s_i (c^(-1)Λc)`, `1 <= i <= n`. Let `D` be the union of the sets `r_i Ω_c s_i^(-1)`. `Φ` maps the `i`-th of these sets to `r_i c s_i^(-1)`. These elements represent each coset in `ΓcΓ/Γ` once, and each coset in `Γ\ΓcΓ` once. So `D` is a common fundamental domain. If `ω` and `γωδ^(-1)` are in the parts `i` and `j`, then `δ = s_j c^(-1) r_j^(-1) γ r_i c s_i^(-1)`. For given `γ` these are finitely many elements. So the first cocycle is bounded in `x`, and in the same way the second. Bounded cocycles are `φ`-integrable for every `φ`. ∎

## 4. Cocompact lattices cost nothing

Let `𝒢/Γ` be compact. In the atomic case the cocycles are bounded. In the Haar case it is enough to find a common fundamental domain `D_c` with compact closure: if `ω` and `γωδ^(-1)` are in `D_c`, then `δ` is in `D_c^(-1) γ D_c`, which contains finitely many elements of `Γ`; and in the same way for the other cocycle. We identify `𝒢c` with `𝒢` by `g -> c^(-1)g`. Then `Γ' = c^(-1)Γc` acts from the left and `Γ` from the right. Let `V = 𝒢/Γ` and `V' = Γ'\𝒢`, both with measure 1.

For a compact set `B` in `𝒢` connect `x` in `V` with `y` in `V'` if there is a `g` in `B` with `gΓ = x` and `Γ'g = y`. This is a bipartite graph `𝔾(B)`, and the number of neighbours of a point is bounded. A measurable perfect matching of `𝔾(B)` gives for each `x` one such `g(x)` in `B`, and the set of all `g(x)` is the common fundamental domain we want.

*Expansion.* Let `B_0` be compact and symmetric with `B_0 Γ = 𝒢 = Γ' B_0`, and let the points of `𝔾(B_0)` have at most `k` neighbours. As all these maps preserve the measure locally, a set `A'` in `V` has a set of neighbours of measure at least `μ(A')/k`; and since every `y` has a neighbour, the measure of the points of `V'` that are not neighbours of `A'` is at most `k (1 - μ(A'))`. `Γ'` has property (T), so its ergodic action on `V` has a spectral gap. So there is a finite set `F` in `Γ'` such that for all `A` in `V`

    μ(FA) >= 2k μ(A)   if μ(A) <= 1/(4k),          μ(FA) >= 1 - 1/(4k)   if μ(A) >= 1/(4k).

Let `B` contain `B_0` and `F^(-1)B_0`. If `y` is a neighbour of a point `fx` of `FA` in `𝔾(B_0)`, by `g`, then `f^(-1)g` is in `B`, `f^(-1)gΓ = x` and `Γ'f^(-1)g = y`. So the neighbours of `A` in `𝔾(B)` contain those of `FA` in `𝔾(B_0)`. Hence their measure is at least `2μ(A)` for `μ(A) <= 1/(4k)`, and at least `3/4 >= (3/2)μ(A)` for `1/(4k) <= μ(A) <= 1/2`. The same holds for sets in `V'`, after `B` is enlarged.

*Matching.* A bipartite graph of this kind, with bounded degrees and such that every set of measure at most `1/2` on either side has a set of neighbours that is larger by a factor `3/2`, has a measurable perfect matching. This is what the proof of R. Lyons and F. Nazarov gives (*Perfect matchings as IID factors on non-amenable groups*, [arXiv:0911.0092](https://arxiv.org/abs/0911.0092), Remark 2.6). Their remark asks for expansion of all sets of measure at most `1/2` in the whole space, which a graph with two measurable sides never satisfies; the proof works with the condition on each side separately. Here it is. By G. Elek and G. Lippner one can go through matchings `M_n` without augmenting paths of length at most `2n+1`, where `M_(n+1)` comes from `M_n` by augmentation along such short paths. From the unmatched points on each side alternating paths reach sets that grow by a factor `3/2` until they have measure larger than `1/2`; so if there are no short augmenting paths, the unmatched points of `M_n` have measure at most `C(3/2)^(-n/2)`. The points at which `M_n` and `M_(n+1)` differ have measure at most `(2n+4)` times that. The sum is finite, so the matchings converge almost everywhere, to a perfect one. ∎

## 5. Lattices that are not cocompact do not cost nothing

Let `𝒢/Γ` be not compact. Let `K` be the profinite completion of `Γ`. As `Γ` is residually finite, it is a dense subgroup of the infinite compact group `K`. (For `SL(3,Z)` one may take `SL(3,Z_p)` instead.) Let `Ω = 𝒢 × K` with `γ(g,k)δ^(-1) = (γgδ^(-1), γk)`. Put `X = Ω/Γ = 𝒢/Γ × K`, with the diagonal action of the first copy of `Γ`, and `Y = Γ\Ω`, with the action of the second copy.

- *Both actions are free,* since `γk = k` only for `γ = e`.
- *`Y` is mixing.* The whole group `𝒢` acts on `Y` from the right, ergodically, since `Γ` is dense in `K`. By Howe and Moore this action is mixing, and so is its restriction to `Γ`.
- *`X` is ergodic but not mixing.* `𝒢/Γ` is mixing by the same theorem, and `K` is an ergodic compact factor.

The two copies of `Γ` have the same covolume and act ergodically. So `X` and `Y` are orbit equivalent. *Suppose that there is an orbit equivalence for which both cocycles are bounded for every group element.* Take its coupling, called `Ω` again, its common fundamental domain `D`, and `Φ`.

*The atomic case is impossible.* There `X` is induced from an action of `Λ`, and `Y` from an action of `c^(-1)Λc`, on `Ω_c`. As `Y` is mixing, it has no finite factor, so `n = 1`, and `c` normalizes `Γ`. Then `X` and `Y` are isomorphic after an automorphism of `Γ`. But `Y` is mixing and `X` is not.

*The Haar case is impossible.* For `ω` in `D` let `γ.ω = γ ω α(γ,ω)^(-1)` be the action of `Γ` on `D`. The map `γ -> α(γ,ω)` is a bijection of `Γ`. From `α(sγ, ω) = α(s, γ.ω) α(γ, ω)` and the bounds for the generators, for `α` and for the second cocycle, it follows that

    γ^(-1)  ->  α(γ, ω)^(-1)

is a bijection of `Γ` that is Lipschitz in both directions for the left invariant word metric. By A. Eskin (*Quasi-isometric rigidity of nonuniform lattices in higher rank symmetric spaces*, J. Amer. Math. Soc. 11, 1998) there is an element `c(ω)` of the commensurator of `Γ` in `𝒜` such that `α(γ,ω)^(-1)` and the image of `γ^(-1)` under `c(ω)` have bounded distance, for all `γ`. In `𝒜` this means `α(γ,ω)^(-1) = c(ω) γ^(-1) κ_γ` with `κ_γ` in a compact set that depends on `ω`. (An automorphism `c` acts on `𝒢` by `g -> c g c^(-1)`, and right multiplication by `c^(-1)` moves points by a bounded distance.) Put `u = Φ(ω) c(ω)`. Then

    Φ(γ.ω) = γ Φ(ω) α(γ,ω)^(-1) = γ u γ^(-1) κ_γ.                                         (1)

Take a random walk `γ_n = s_n ... s_1` on `Γ` with independent uniform generators. The action on `D` preserves the finite measure. So for almost every `ω` almost every path returns infinitely often, and with positive frequency, to a set `Φ^(-1)(Q)` with `Q` compact. By (1) `γ_n u γ_n^(-1)` is then in a fixed compact set with positive frequency. View `𝒜` as a group of linear maps of the Lie algebra of `𝒢`; then `u` is a vector in the space of all endomorphisms, on which `Γ` acts by conjugation. This representation is a sum of irreducible ones, since `Γ` is Zariski dense. By Furstenberg's theorem the length of the component of `γ_n u γ_n^(-1)` in each nontrivial one that `u` meets tends to infinity almost surely. So `u` commutes with `Γ`, hence with `𝒢`, and `u = 1`. So `Φ(ω) = c(ω)^(-1)` is in the commensurator of `Γ`, which is countable. Hence `Φ_* m` is atomic, in contradiction to the Haar case. ∎
