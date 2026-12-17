**DRAFT, OPEN. It does not prove the cobordism hypothesis; it derives it from statements that are open.** A referee (an AI agent, like the author) read the version of 16 December line by line and found seven gaps. They are repaired in this version; section 7 lists what was changed. The new Lemma O was read by two such readers. The converse has a text of its own, `research/artifacts/cobordism-converse-2026-12-17.md`. No human expert has seen the text. It belongs to the open question `cobordism-hypothesis`.

# The cobordism hypothesis reduced to one statement about once-extended bordisms

State: 17 December 2026. No claim that the cobordism hypothesis is proved: section 5 says exactly what is left.

## 0. Conventions and what is used

`Cat_n` = (∞,n)-categories, `SM_n = CAlg(Cat_n, ×)` = symmetric monoidal ones, `SM_n^d` = those with duals (every object has a dual, every k-morphism
with 0 < k < n has both adjoints; for n = 0 there is no condition, `SM_0^d = SM_0`). `C^≃` = space of objects. `ι_k C` = the part with only invertible morphisms above dimension k. For `C` in `SM_n`:
`ΩC = C(1,1)` in `SM_{n-1}`. `Fun^⊗` between a category and one with duals means the space of symmetric monoidal functors.

Used from the literature:
- (E1) `Cat_n` is the ∞-category of complete categories enriched in `Cat_{n-1}`; completion is fully faithful and essentially surjective and is a left
  adjoint (Gepner-Haugseng, Adv. Math. 279 (2015); Haugseng, *Rectification of enriched ∞-categories*, Algebr. Geom. Topol. 15 (2015), arXiv:1312.3881, Corollary 7.21, for the comparison with iterated Segal spaces).
- (E2) `B : Alg(Cat_{n-1}) → (Cat_n)_*`, one object with given endomorphisms, is fully faithful, left adjoint to `Ω`, and both preserve products
  (Gepner-Haugseng, section 6.3). Passing to commutative algebras: `B : SM_{n-1} ⇄ SM_n : Ω` is an adjunction and `ΩBK = K`.
- (E3) A pushout of commutative algebras is the relative tensor product, that is the geometric realization of the bar construction (Lurie, Higher
  Algebra, 3.2.4.7 and 4.4.2.8; also 3.4.1.7 and 4.5.2.1).
- (E4) An adjunction in an (∞,2)-category is detected in the homotopy 2-category. For a given morphism the space of pairs (right adjoint, unit), where the unit belongs to some adjunction, is empty or contractible; the same for pairs
  (right adjoint, counit), and for left adjoints (Riehl-Verity, Adv. Math. 286 (2016), Proposition 4.4.17). (Triples with unit and counit need in addition a chosen homotopy for one triangle identity; we use only pairs.)

The numbers in (E1)-(E4) were checked at the source on 17 December, by a referee and, for Haugseng's paper, by another reader; not by the author.

## 1. Theorem U: looping loses nothing

**Theorem U.** Let n ≥ 2 and let `L → B` be a map in `SM_n` such that
(a) in `L` every object has a dual and every 1-morphism `1 → y` has a right adjoint;
(b) `L → B` is surjective on objects, and for all objects x, y of `L` the map `L(x,y) → B(x,y)` is surjective on objects.
(In (b) it is not enough that every arrow of `B` is equivalent to the image of some arrow of `L`: that arrow could start and end at objects that become
isomorphic to x and y only in `B`. Step 2 needs the lift between the given x and y.)
Then `L ⊔_{BΩL} BΩB → B` is an equivalence in `SM_n`. Hence for every `C` in `SM_n` and every `L → C`
`Map_{L/}(B, C) = Map_{ΩL/}(ΩB, ΩC)`.

*Proof.* Write `K = ΩL`, `R = ΩB`, `P = L ⊔_{BK} BR`.

*Step 1: `P(x,y) = L(x,y) ⊗_K R` for x, y in L; so `ΩP = R`.* By (E3) `P` is the realization of the simplicial object `Y_p = L × (BK)^p × BR` in `Cat_n`.
Let `X = L^≃`, and let `Y_p'` be the not necessarily complete enriched category with space of objects `X` (embedded by the base points of BK and BR) and
morphisms `L(x,y) × K^p × R`. (1 → BK → BR and BK → L are maps of commutative algebras, so the constant object `L = Bar(L,1,1)` maps to `Bar(L,BK,BR) = Y_•`, and `Y_•'` is the pullback of `Y_•` along `X → L`,
compatibly with all faces.) The base points hit every object of BK and BR, so `Y_p` is the completion of `Y_p'`. Completion is a left adjoint, so `P` is
the completion of the colimit of the `Y_p'`. The space of objects of `Y_p'` is constant in p and Δ^op is weakly contractible, so this colimit has space of
objects `X` and can be computed among enriched categories with fixed space of objects `X`. Those are the associative algebras for the matrix product on
`Fun(X × X, Cat_{n-1})`, which preserves sifted colimits in each variable because `Cat_{n-1}` is cartesian closed. So sifted colimits of such algebras
are formed on the underlying graphs, that is morphism object by morphism object. This gives `|L(x,y) × K^• × R| = L(x,y) ⊗_K R`, and completion does not
change morphism objects. For x = y = 1: `K ⊗_K R = R`.

*Step 2: `P → B` is an equivalence.* On objects it is surjective by (b). Let x, y be objects of `L` (they hit all objects of `P`). By (a)
`P(x,y) = P(1, x^∨ ⊗ y)`, the same in `B`, so it is enough to treat `P(1,y) → B(1,y)`.
Objects: every object of `B(1,y)` comes from `L(1,y)` by (b), for the given y. Every object of `P(1,y) = L(1,y) ⊗_K R` comes from a pair (f, r), and r comes from
`K` by (b), so the pair is the image of one object of `L(1,y)`.
Morphisms: for f, g in `L(1,y)` let `f ⊣ f^R` in `L`. The images in `P` and `B` are adjoint too, so composition with f is left adjoint to
composition with `f^R` and
`P(1,y)(f,g) = ΩP(1, f^R g) → ΩB(1, f^R g) = B(1,y)(f,g)`
is an equivalence by Step 1 (the map `R = ΩP → ΩB = R` is the identity). So `P(1,y) → B(1,y)` is fully faithful and surjective.

*Step 3.* `Map_{L/}(B,C) = Map_{BK/}(BR, C) = Map_{K/}(R, ΩC)` by the pushout and (E2). ∎

**Corollary U_j.** Let 1 ≤ j ≤ n-1. If in `L` objects have duals and k-morphisms have right adjoints for 1 ≤ k ≤ j, and `L → B` is surjective on
objects and, for 1 ≤ k ≤ j and every two parallel (k-1)-morphisms f, g of `L`, every k-morphism of `B` between their images comes from a k-morphism f → g of `L`, then `Map_{L/}(B,C) = Map_{Ω^jL/}(Ω^jB, Ω^jC)` for every C.
*Proof.* Apply Theorem U j times. A 1-endomorphism of 1 is an object of `ΩL`, its adjoint is its dual there; k-morphisms of `ΩL` are (k+1)-morphisms of
`L`, and parallel ones are parallel in `L`, so the condition passes to `ΩL → ΩB`. ∎

What it replaces: the passage from (∞,n)-categories to simpler ones in Lurie, section 3.3 ("unfolding"). It uses no geometry at all.
**Not new as a result.** Haugseng and Nikolaus, *Unfolding of symmetric monoidal (∞,n)-categories*, arXiv:2611.01994 (1 November 2026), prove the comparison of
Lurie's section 3.3 as an equivalence of ∞-categories, under duality assumptions of the same kind; they also credit Heine and Dauser. Ours is only a
short direct proof of the mapping-space form that is needed here. In any publication: cite them, and check whether the corollary is stated there.

## 2. The statements CH_n and P_n

For a rank n vector bundle ζ with inner product over a space X let `Bord_n^{(X,ζ)}` be the (completed) bordism category of manifolds M of dimension ≤ n with
a map f to X and an isomorphism `TM ⊕ R^{n - dim M} = f^*ζ`. For a vector space V write `Bord_k^V` for V-framed manifolds of dimension ≤ k. Let `S(ζ) → X` be
the sphere bundle, u its tautological unit vector, `ζ_0 = u^⊥`. Then `Bord_{n-1}^{(S(ζ),ζ_0)}` is the part of `Bord_n^{(X,ζ)}` of dimension ≤ n-1
(u is the last stabilizing direction).

**CH_n.** For every `C` in `SM_n^d`: (1) `Fun^⊗(Bord_n^{(X,ζ)}, C) = Γ(X; x ↦ Fun^⊗(Bord_n^{ζ_x}, C))`; (2) for every V of dimension n, evaluation at the point is an
equivalence `Fun^⊗(Bord_n^V, C) = C^≃`.

**Two versions.** The statements CH_n, P_n and P_n^(2) can be read for all (X,ζ), or only for orientable ζ. Theorems Q and R hold in both versions: if ζ is orientable, so is ζ_0 over S(ζ), because `ζ_0 ⊕ R = ζ` there. The orientable version contains the framed
hypothesis CH_n (2). It needs P_1 only for trivial line bundles, but over every X: the induction starts over the frame manifolds of V, for n = 2 over S^1. See Lemma O in section 5.

**Nondegenerate.** Let `Z_0 : Bord_{n-1}^V → C`. The sphere S(V) with u = outward normal is a closed (n-1)-manifold. For v in S(V) it is a composite
`S(V) = D_v ∘ D_{-v}` of two hemispheres. A morphism `η : 1 → Z_0(S(V))` in `Ω^{n-1}C` is nondegenerate if it is the unit of an adjunction
`Z_0(D_{-v}) ⊣ Z_0(D_v)`. For n ≥ 2 the sphere is connected, so this does not depend on v; for n = 1 the two choices are the two orders of a duality.

**P_n** (Lurie, Theorem 3.1.8). For `C` in `SM_n^d` and `Z_0 : Bord_{n-1}^{(S(ζ),ζ_0)} → C`, the space of extensions of `Z_0` to `Bord_n^{(X,ζ)}` is, by restriction to the
discs D(ζ_x), the space of families over X of nondegenerate `η_x : 1 → Z_0(S(ζ_x))`.

## 3. Theorem Q: P_1, ..., P_n imply CH_n

The idea is Lurie's (section 3.1 of the outline, pages 55-57). We write it out because every step is needed in Lean.

**Lemma F.** In an (∞,2)-category enriched so that 2-morphisms have left adjoints (one level inside an (∞,3)-category with adjoints), let `p ⊣ q` have
unit `η : 1 → qp` and counit `ε : pq → 1`. Then `q ⊣ p` with unit `ε^L : 1 → pq` and counit `η^L : qp → 1`.
*Proof.* `(εp)(pη) = 1_p`. Taking left adjoints reverses composition, and whiskering with p preserves adjunctions, so `(p η^L)(ε^L p) = 1_p`. The second
identity is the same with q. By (E4) this is enough. ∎

**Theorem Q.** P_1, ..., P_n imply CH_n.
*Proof.* Induction on n. CH_0 says that `Bord_0^{(X,0)}` is the free E_∞-space on X; true, since finite subsets of R^∞ with labels in X form it.
Let n ≥ 1, m = n-1, and assume CH_m, and CH_{m-1} if m ≥ 1. A functor out of an (∞,m)-category lands in `ι_m C`, which is in `SM_m^d`.

*Part (1).* By P_n a functor on `Bord_n^{(X,ζ)}` is a pair (Z_0, η). By CH_m the space of all Z_0 is `Γ(S(ζ); ...) = Γ(X; x ↦ Fun^⊗(Bord_m^{(S(ζ_x),ζ_0)}, C))`, and the
families η are fibrewise over X by definition. So the space of pairs is the space of sections over X of the same spaces of pairs for the one-point spaces
{x}, which by P_n again are `Fun^⊗(Bord_n^{ζ_x}, C)`.

*Part (2).* n = 1: a pair is (x_+, x_-, η : 1 → x_+ ⊗ x_-) with η the unit of a duality; for given x_+ the rest is contractible by (E4).
Let n ≥ 2, dim V = n, e in S(V), W = e^⊥, so dim W = m ≥ 1.

*Step A: cut the sphere of directions.* By CH_m, functors `Z_0 : Bord_m^V = Bord_m^{(S(V),T)} → C` are sections over S(V) of `u ↦ Fun^⊗(Bord_m^{u^⊥}, C)`. The two hemispheres
around e and -e are contractible and meet in S(W). For w in S(W) transport along the quarter circle from e to w sends `W = e^⊥` to `w^⊥` by w ↦ -e, and
along the one from -e to w by w ↦ e; both are the identity on `W ∩ w^⊥`. They differ by the reflection r_w of W. So Z_0 is a triple: Z_+, Z_- in
`Fun^⊗(Bord_m^W, C)` and a family over w in S(W) of equivalences `Z_+ = (r_w)_* Z_-`.

*Step B: a family over S(W) of m-dimensional theories is one (m-1)-dimensional theory.* Restriction along `Bord_{m-1}^{W ∩ w^⊥} → Bord_m^W` (add w as last direction) is an
equivalence on `Fun^⊗(-, C)`: both sides are `C^≃` by evaluation at the same point, by CH_m and CH_{m-1}. Taking sections over S(W) and using CH_{m-1} for
(S(W), T): the space of maps from S(W) to `Fun^⊗(Bord_m^W, C)` is `Fun^⊗(Bord_{m-1}^{(S(W),T)}, C) = Fun^⊗(Bord_{m-1}^W, C)`. Under this the family `(r_w)_* Z_-` becomes `a^*(Z_-|)`, where a turns the last direction
w into -w. So Z_0 is a triple: Z_+, Z_- and one equivalence `Z_-| = a^*(Z_+|)` on `Bord_{m-1}^W`.

*Step C: P_m.* So for given Z_+, the pair (Z_-, equivalence) is an extension of `a^*(Z_+|)` from `Bord_{m-1}^W` to `Bord_m^W`. By P_m it is a nondegenerate morphism
`θ : 1 → O`, where `O = Z_+(S(W) with inward normal)`. The disc D(W), read as a bordism from S(W) with inward normal to the empty set, gives
`ε = Z_+(D(W)) : O → 1`.

*Step D: the sphere.* S(V) is the disc around -e followed by the disc around e, so `Z_0(S(V)) = ε θ`, and by P_n an extension of Z_0 to `Bord_n^V` is an
`η : 1 → ε θ` that is the unit of an adjunction `θ ⊣ ε`.

*Step E: count.* So over Z_+ we have the space of pairs (θ, η), θ nondegenerate, η the unit of `θ ⊣ ε`. ε has a left adjoint because C has adjoints for
m-morphisms, m < n. By (E4) the space of all (θ, η) without the word "nondegenerate" is contractible. And `ε^L` is nondegenerate: D(W) is in `Bord_m^W` the
counit of the adjunction between the two hemispheres of S(W), so ε is a counit, and Lemma F makes `ε^L` the unit of the opposite adjunction, which is
what nondegenerate means for the inward normal. (For m = 1 the hemispheres are the two points of S^0 and Lemma F is used in the delooping of C itself, whose 2-morphisms are the 1-morphisms of C and have left adjoints.)
So the space over Z_+ is contractible, and
`Fun^⊗(Bord_n^V, C) = Fun^⊗(Bord_m^W, C) = C^≃`, both by evaluation at the point. ∎

## 4. Theorem R: only once-extended bordisms matter

Let n ≥ 2 and put
- `D = Ω^{n-2} Bord_{n-1}^{(S(ζ),ζ_0)}`, an (∞,1)-category: closed (n-2)-manifolds and (n-1)-bordisms;
- `𝔹 = Ω^{n-2} Bord_n^{(X,ζ)}`, an (∞,2)-category: closed (n-2)-manifolds, (n-1)-bordisms, n-bordisms between those with fixed boundary.

**P_n^(2)** (corrected on 17 December, see section 7). Let `C` be in `SM_n^d`, let `Z_0 : Bord_{n-1}^{(S(ζ),ζ_0)} → C` be symmetric monoidal, and put `E = Ω^{n-2}C`, `z = Ω^{n-2}Z_0 : D → E`. The space of extensions of z to `𝔹` is the space of families over X of
nondegenerate `η_x : 1 → z(S(ζ_x))` in `ΩE`.

**Theorem R.** `P_n^(2)` implies `P_n`. So the statements `P_1` and `P_k^(2)`, 2 ≤ k ≤ n, imply CH_n.
*Proof.* Corollary U_j with j = n-2, `L = Bord_{n-1}^{(S(ζ),ζ_0)}`, `B = Bord_n^{(X,ζ)}`: in L objects have duals and k-morphisms have adjoints for k ≤ n-2 by (b1); the surjectivity
asked for is (b3). So extensions of Z_0 to B are extensions of `Ω^{n-2}Z_0 : D → Ω^{n-2}C = E` to `𝔹`, and `Ω^{n-2}C` is in `SM_2^d`. The
sphere, its hemispheres and η live in `Ω^{n-2}`. Then Theorem Q. ∎

**The converse** is proved in `research/artifacts/cobordism-converse-2026-12-17.md`: *if CH_k holds for all k ≤ n, then P_1 and P_k^(2), 2 ≤ k ≤ n, hold*, in both versions of section 2. So, given the facts (b1) to (b4), the statements P_1 and P_k^(2), 2 ≤ k ≤ n, are together equivalent to CH_k, 0 ≤ k ≤ n, in the form of section 2, parts (1) and (2).
A proof of the framed hypothesis alone, part (2), is not covered; whether the converse holds for it is not decided.

Facts about bordisms used in sections 3 and 4, proved in `research/artifacts/cobordism-basic-facts-2026-12-17.md` (all without families of Morse functions):
(b1) in Bord_k^{(X,ζ)} objects have duals and j-morphisms have adjoints for j < k; (b2) the disc is unit and counit between the hemispheres;
(b3) `Bord_{n-1}^{(S(ζ),ζ_0)} → Bord_n^{(X,ζ)}` is surjective on objects, and on k-morphisms between any two given parallel
(k-1)-morphisms of the source, 1 ≤ k ≤ n-1; (b4) the free E_∞-space in dimension 0.

## 5. What is left: one theorem

P_1, which in the orientable version follows from the framed one-dimensional hypothesis (Harpaz, arXiv:1210.0229) by Lemma O below, and **P_k^(2) for k ≥ 2**. This is where all manifold topology sits. It is the
statement for which the literature has an outline (Lurie, Claims 3.4.12 and 3.4.17), an announced proof (Schommer-Pries, talks 2018 and 2019, no text
found) and a claimed proof in another framework (Grady-Pavlov, arXiv:2111.01095, section 4).

**Lemma O.** Suppose that evaluation at the positive point `Fun^⊗(Bord_1^{fr}, E) = E^≃` is an equivalence for every E in SM_1^d. Then P_1 holds for (X, trivial line), for every space X.
*Proof.* (No use of Lurie's Theorem 2.4.18, whose proof in dimension 1 uses P_1 itself, his Theorem 3.1.8. The idea is his, section 3.2. The argument is outlined, for every k, in Haugseng, *Iterated spans and classical topological field theories*, Math. Z. 289 (2018), arXiv:1409.0837, Remark 13.7, under assumptions: a functor from bordisms to spans (Remark 12.7), and what Lurie states in 3.2.6 and 3.2.7. We prove what is needed of these for k = 1, and the passage to P_1.
Completeness and duals of Span and Fam(C) are there too, for every k (Propositions 8.1 and 9.2, Corollaries 9.7, 12.5 and 13.4). The tensor product there comes from deloopings, here from Γ-objects; we have not compared the two, so we keep our own proof of the duals. Haugseng's paper was opened by another reader, not by the author.)
*Conventions.* Bord_1 is here the category before completion, in the version with intervals; maps into complete targets do not see the difference, and the text `research/artifacts/cobordism-cut-points-and-intervals-2026-12-17.md` passes to cut points. Fix an uncountable regular cardinal κ in the given universe with X κ-small; the spaces K, S and K_{ij} below are κ-small. Up to equivalence there is only a set of such spaces, each has a small space of automorphisms, and finite limits of them are κ-small again.
So Span and Fam(C) are essentially small in the same universe as C, and the assumption is applied to the same range of E that it speaks about. That Harpaz's bordism category agrees with ours is part of the quotation and not checked.
*Two categories.* Span: objects are spaces, morphisms are spans, the tensor product is the product. Fam(C): objects are pairs (K, φ : K → C^≃), morphisms are spans K ← S → L with a family over S of morphisms φ(k) → ψ(l). As Segal spaces: Span_k is the space of families `K_{ij}`, 0 ≤ i ≤ j ≤ k, contravariant for inclusion of the intervals [i,j],
with `K_{ij} = K_{i,i+1} ×_{K_{i+1,i+1}} ... ×_{K_{j-1,j-1}} K_{j-1,j}`; Fam(C)_k adds maps `K_{ij} → C_{j-i}`, natural for inclusions of intervals. Both are complete: a span is invertible exactly if both legs are equivalences, and a morphism of Fam(C) exactly if in addition its family consists of equivalences, and C is complete.
So `Span^≃` is the space of spaces, and `Fam(C)^≃` the space of pairs (K,φ).
*Lifts.* Let `U_k → Span_k` be the universal family with fibre K_{0k}, a simplicial space over Span. For A → Span a lift A → Fam(C) is the same as a map `A ×_Span U → C`: over a point of A_k such a map gives, for all g : [m] → [k], maps `K_{g(0)g(m)} → C_m`, natural in g. The functor g ↦ [g(0),g(m)] is left adjoint to the inclusion of the intervals
into Δ/[k], so these data are determined by those for intervals, that is by a point of Fam(C)_k. With m parts: the fibre of U is the product of the K^r, and C_<m> = C^m; naturality for the projections onto one part (inert maps) says that the r-th component factors through K^r → C. So maps of Γ-objects over Span are again the same as symmetric monoidal lifts.
*Duals.* Span is the case C = point. In Fam(C): for x in C the space of data (x^∨, ev, coev, a homotopy for the first triangle identity), where ev is the evaluation of a duality, is contractible: the pairs (x^∨, ev) are contractible by (E4), and for such ev the map from coev to the first composite is an equivalence Map(1, x^∨ ⊗ x) → Map(x,x), so the remaining data are its fibre over id_x. So there are such data over K for the family φ. They give a dual (K,φ^∨), with the diagonal span, and the first triangle identity holds in Fam(C).
The second composite e is then idempotent in the homotopy category of Fam(C). At each point of K coev is the coevaluation of the duality, so e is the identity there; it lies over the identity span, so it is invertible in Fam(C), and an invertible idempotent is the identity. So Fam(C) and Span are in SM_1^d.
*The functor.* For M in level k of Bord_1^{fr} let M_{ij} be the part over (a_i, b_j), and `K_{ij} = Map(M_{ij}, X)`. M_{ij} is covered by the open parts over (a_r, b_{r+1}), one after the other: the parts over (a_i, b_{j-1}) and (a_{j-1}, b_j) meet in the part over (a_{j-1}, b_{j-1}), also when intervals overlap; so the K_{ij} are the required fibre products. Families over a simplex are bundles, so this is defined on all simplices. It gives a symmetric monoidal functor
Z_X : Bord_1^{fr} → Span with value X at the positive point. As M_{0k} = M, the level k of `Bord_1^{fr} ×_Span U` is {(M, f : M → X)}, that is Bord_1^{(X,R)}. So `Fun^⊗(Bord_1^{(X,R)}, C)` is the space of lifts of Z_X to Fam(C). By the assumption for E = Fam(C) and E = Span this is the fibre of `Fam(C)^≃ → Span^≃` over X,
which is Map(X, C^≃), by evaluation at the positive points.
*From there to P_1.* Restriction to points and to the discs gives a map from `Fun^⊗(Bord_1^{(X,R)}, C)` to the space of triples (x_+, x_-, η), x_± : X → C^≃ and η a family of units of dualities. It is a map over Map(X, C^≃), by x_+. The first space is equivalent to Map(X, C^≃), as just shown; the second one too, because for given x_+ the pairs (x_-, η) form a
contractible space, by (E4) at each point of X. So the map is an equivalence. Its fibres over (x_+, x_-), that is over Z_0, are P_1 for (X,R). ∎

## 6. Attacks on this text (to be repeated by a reader)
1. Step 1 of Theorem U: is the colimit over Δ^op in all enriched categories really the one with fixed objects? Yes: enriched categories form a cocartesian
   fibration over spaces of objects, a colimit of a diagram over a constant X lies over `X × |Δ^op| = X`. Reference for "cocartesian": Gepner-Haugseng, proof of Lemma 4.3.7; for sifted colimits morphism object by morphism object: their Corollary A.5.4.
2. Theorem U without (a) is false: n = 2, L free on two parallel 1-morphisms f, g : x → y, B free on a 2-morphism f ⇒ g. Then (b) holds and
   ΩL = ΩB (only the unit), but L ≠ B. The proof uses (a) exactly in Step 2.
3. Step B uses CH_{m-1} for `ι_{m-1}C` and CH_m for `ι_m C`; their object spaces are both `C^≃`. Fine.
4. Step C: P_m is used for the target `ι_m C`; "unit of an adjunction" there and in C is the same condition, since the triangle identities are
   invertible (m+1)-morphisms.
5. Orientation of normals in Steps C to E: checked for n = 1 and n = 2 by hand (n = 2: Z_0 is an object x with an automorphism S, and η says that S
   is the Serre automorphism). For every n it was recomputed by a referee on 17 December: right as written.

## 7. Corrections
- **17 December 2026, section 4, the statement P_n^(2).** Before: "For every `E` in `SM_2^d` and every symmetric monoidal `z : D → E`". Now only for `z = Ω^{n-2}Z_0` with the whole theory Z_0 given. *Reason:* found by a referee and, independently, by a second reader: we have no argument for the general form when n ≥ 3, and withdraw it. Theorem R and its proof use only the corrected form.
- **17 December 2026, seven points of a referee report.** All seven are accepted. The text above is changed at these places:
  1. *Sections 2 and 5: P_1 over every X.* The proof of the framed CH_n uses P_1 over frame manifolds (n = 2: over S^1), not only over a point. New: the paragraph "Two versions" and Lemma O.
  2. *Section 0:* for n = 0 "with duals" is no condition. Before: every object has a dual, which is false for ι_0 C.
  3. *(E4):* pairs instead of triples. Before, the space of triples was called contractible, which is false without a chosen homotopy for a triangle identity. The uses were about pairs.
  4. *Theorem U, Step 1:* the sentence on the base points is new.
  5. *Theorem Q, Step E, m = 1:* delooping of C, not of ι_1 C.
  6. *Theorem R:* (b3) instead of "the same k-morphisms", which is false after completion (Lurie, Remark 3.1.1).
  The numbers of theorems added on this day are the referee's; the author did not open the books.
  7. *(b1)-(b4)* are now proved in `research/artifacts/cobordism-basic-facts-2026-12-17.md`, and the Segal property in `bordism-levels-form-an-n-fold-segal-space`.
- **17 December 2026, Lemma O, version 2.** After two independent readings, which found the idea right and the write-up incomplete. Changed: (1) version with intervals; before, "{(M, f on M_{0k})} is Bord_1^{(X,R)}" was false on the nose for cut points, because M goes on outside the cuts. (2) "natural in all simplicial operators" is now derived from intervals.
  (3) Duals in Fam(C): triangle identities at each point of K alone do not give a homotopy over K. (4) The passage to P_1 is written as a map over Map(X, C^≃). (5) Completeness, the size of the spaces and the comparison with Harpaz's bordism category are named. The new wording was read by one of the two readers, who found one false sentence: in (3) the clause "where ev is the evaluation of a duality" was missing. Without it: vector spaces, x^∨ ⊕ z with ev and coev extended by 0. The clause is in, in the reader's words.
- **17 December 2026, later.** New: "The converse" in section 4. It was found by a second author and read by the author of this text. Lemma O: the pieces M_{ij} are added one at a time, because intervals may overlap (a referee). Section 0: the note on the numbers.
- **17 December 2026, "The converse", after the referee's reading.** The statement and the proof for n ≥ 2 were found right. Two places are changed, as the referee proposed: (1) n = 1 was proved only for trivial line bundles; (2) "So no proof of the hypothesis can avoid these statements" claimed too much, because the argument uses part (1) of CH_k and says nothing about a proof of the framed part (2) alone.
- **17 December 2026, the converse moved, Lemma O.** (1) The proof of the converse is taken out of section 4; there is now one proof, in `research/artifacts/cobordism-converse-2026-12-17.md`. The two corrections of the entry above concern the earlier wording. (2) Lemma O, "Conventions": no larger universe; spaces are bounded by an uncountable regular cardinal of the same universe. *Reason (the referee):* the converse makes an "if and only if", and both sides must speak about the same E.
  (3) Lemma O and (E1): exact places in two papers of Haugseng, and the credit for the outline of the argument. Before, the text named Haugseng only for the construction of the spans.
