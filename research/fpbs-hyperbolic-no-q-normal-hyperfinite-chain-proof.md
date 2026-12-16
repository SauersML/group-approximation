---
rg: 2
id: fpbs-hyperbolic-no-q-normal-hyperfinite-chain-proof
kind: route
title: Every relation in a q-normalizer chain fixes the boundary field of the first one, by Bowen's theorem on aperiodic subrelations, so the chain stays hyperfinite
target: fpbs-hyperbolic-no-q-normal-hyperfinite-chain
requires: []
---

This proves the claim, and a little more. The new input is Bowen's paper *Equivalence relations that act on bundles of hyperbolic spaces*, Ergodic Theory Dynam. Systems (published online 2017), arXiv:1506.02727, quoted below as [B]. It settles exactly the
case of single-point fields, at which the Attempts of the claim stop.

**Setting.** Let `Γ` be a nonamenable countable group that acts by isometries on a proper geodesic hyperbolic space `Y`, metrically properly, and suppose that the action of `Γ` on `∂Y` is topologically amenable. Examples: a nonelementary hyperbolic group and its Cayley graph (Adams, Topology 33, 1994; in the topological form Germain, appendix to Anantharaman-Delaroche--Renault, *Amenable groupoids*);
a lattice in a simple Lie group of real rank one with finite center and the symmetric space (the boundary is `G/P` with `P` amenable). Let `Λ ⊆ ∂Y` be the limit set of `Γ`; it is closed and invariant. Let `R` be the orbit relation of a free p.m.p. action of `Γ` on `(X, μ)`. For `φ ∈ [R]` and `S ≤ R` put `φ_*S = {(φx, φy) : (x, y) ∈ S}`. Statements about relations are meant up to null sets.

**Theorem.** Let `𝒮` be the smallest class of Borel subrelations of `R` that contains the aperiodic hyperfinite ones and is closed under

- (a) `S_1, S_2 ↦ S_1 ∨ S_2`, if `S_1 ∩ S_2` is aperiodic;
- (b) unions of increasing sequences;
- (c) `S ↦ S ∨ <φ_i : i>`, for countably many `φ_i ∈ [R]` with `S ∩ (φ_i)_*S` aperiodic.

Then all members of `𝒮` are hyperfinite. In particular `R ∉ 𝒮`.

*The claim follows.* In the notation of the claim `T^g = {(x, y) : (gx, gy) ∈ T} = (g^(-1))_*T`. So `T_(k+1) = T_k ∨ R_(<QN(T_k)>)` arises from `T_k` by (c) with the `g^(-1)`, `g ∈ QN(T_k)`, and limit stages are unions of increasing sequences. So all stages are hyperfinite. But `R` is not hyperfinite, since `Γ` is not amenable and acts freely with an invariant probability measure.

## Step 1. An invariant boundary field forces hyperfiniteness

A *field* is a Borel map `ω : X -> Prob(Λ)`. It is *`S`-invariant* if `ω(gx) = g_*ω(x)` for almost all `x` and all `g` with `(x, gx) ∈ S`.

**Lemma 1.** If `S ≤ R` has an invariant field `ω`, then `S` is hyperfinite.

*Proof.* Amenability of the action gives Borel maps `m_k : ∂Y -> Prob(Γ)` with `sup_ξ ||g_*m_k(ξ) - m_k(gξ)||_1 -> 0` for every `g`. Put `M_k(ν) = ∫ m_k dν` for `ν ∈ Prob(Λ)`. Then `||g_*M_k(ν) - M_k(g_*ν)||_1 -> 0`, uniformly in `ν`. Define a probability measure `λ_k^x` on the
`R`-class of `x` by `λ_k^x({h^(-1)x}) = M_k(ω(x))(h)`. Let `(x, gx) ∈ S`. Then `λ_k^(gx)({h^(-1)x}) = M_k(g_*ω(x))(gh)`, and this differs from `(g_*M_k(ω(x)))(gh) = M_k(ω(x))(h) = λ_k^x({h^(-1)x})` by an amount whose sum over `h` tends to 0. So `||λ_k^x - λ_k^y||_1 -> 0` for almost all `(x, y) ∈ S`.

Enumerate `Γ = {g_1, g_2, ...}`, and for `(x, z) ∈ R` let `p(x, z)` be the first `g_jz` that lies in the `S`-class of `x`. It depends only on `z` and on the `S`-class of `x`. So the images of the `λ_k^x` under `p(x, ·)` are probability measures on the `S`-class of `x` with the same asymptotic invariance. So `S` is amenable, hence hyperfinite (Connes--Feldman--Weiss). ∎

*Why this is not quoted.* [B] states the same for every relation with a metrically proper section of a bundle of hyperbolic spaces (Proposition 2.10, and in Theorem 3.2 the statement that `S` is hyperfinite if `Fix(S)` is not empty; arXiv version), with reference to Kaimanovich, *Boundary amenability of hyperbolic spaces*, arXiv:math/0402353, Theorem 3.4. Kaimanovich assumes uniformly bounded vertex degrees. In the generality of [B] such a
hypothesis is missing, and it is needed; examples of this kind are in Kaimanovich, Section 3.5, after Burger and Mozes. Here is a combinatorial one. Let the free group `F_2` act on the combinatorial horoball over its Cayley graph (Groves--Manning). This is a locally finite hyperbolic graph with one boundary point, and the action is free and metrically proper. The boundary point is fixed, but the orbit relation of a free p.m.p. action of `F_2` is not hyperfinite. In the same way `F_2 × Z` shows that the uniqueness of maximal hyperfinite subrelations needs such a hypothesis.
In our setting, in particular for Cayley graphs of hyperbolic groups, Lemma 1 supplies this statement, so what we use from [B] is not affected.

## Step 2. What is used from Bowen's paper

Take the bundle `X × Y -> X` with the action `α(gx, x) = g` of `R` and the section `σ(x) = (x, o)`, `o ∈ Y`. It is metrically proper because the action on `Y` is, and closures of orbits in `Y ∪ ∂Y` are compact. So for almost every ergodic component of `R` the Main Assumption of [B] holds. We use two statements about an aperiodic subrelation `S`:

- **(B1)** If `ω` is an `S`-invariant field, then for almost every `x` the support of `ω(x)` has at most two points. ([B], second half of Theorem 3.2. Proof: a measure whose support has more than two points has a bounded barycenter; the orbit points nearest to it form a finite `S`-invariant set in almost every such class, so `S` has finite classes there.)
- **(B2)** If `S'` is hyperfinite and parabolic, every aperiodic `S ≤ S'` is parabolic. ([B], Theorem 3.5, proved by mass transport; this is where the invariant probability measure enters.)

Here an aperiodic hyperfinite `S` is *parabolic* if it has exactly one invariant field and this consists of point masses, and *loxodromic* if it has an invariant field supported on exactly two points almost everywhere. An aperiodic hyperfinite `S` has an invariant field, because it is amenable and `Λ` is compact. By (B1) and convexity, `X` splits into two `S`-invariant
parts such that `S` is parabolic on one and loxodromic on the other. Let `ω^S` be the invariant field that is the unique one on the first part and gives mass 1/2 to each of the two points on the second. By (B1) it is unique. [B] derives from (B1) and (B2):

- **(B3)** If `S ≤ S'` are aperiodic and hyperfinite, then `ω^S = ω^(S')`. ([B], Lemma 4.3.)

The proofs of (B1), (B2) and (B3) do not use the statement criticized in Step 1. The checking agent found that the printed proof of Theorem 3.5 (Claims 4 and 5) does not treat the case that the steps of the map `Φ` there are unbounded. This can be repaired without bounding them. Let `p` be an orbit point close to the line along which a path of `Φ` runs, and let `z` be the last vertex of the path that is at least a fixed height below `p`.
If the constant `s` there is large compared with `δ`, then `p` is an admissible target for `z`. So by minimality `Φ(z)` lies within a uniform distance of `p`. This gives the limit paths of Claim 4. A point `p` far up towards the fixed boundary point is close to any finite number of the lines at once, and this gives the final contradiction.

The results are stated for an ergodic ambient relation. We apply (B2) with `S'` as ambient relation, on almost every ergodic component of `S'`. In [B] fields consist of measures on the limit set of the ambient relation, here of measures on `Λ`. This makes no difference. Let `S` be aperiodic with an invariant field supported on two points `a_x, b_x`. For large `r` consider the points of the `S`-class of `x` whose orbit points
are `r`-close to a geodesic from `a_x` to `b_x`. If they did not accumulate at `b_x`, those furthest towards `b_x`, up to a bounded error, would form a finite nonempty invariant set, and `S` would have finite classes. So both points are limit points of the `S`-orbit. So a two-point field of `S` lives on the limit set of `S`, and hence on that of `S'`. A parabolic `S'` has its unique field on its own limit set, because by amenability it has an invariant field there. So (B2) in the sense of [B] gives (B2) as stated here.

## Step 3. The theorem

Every member of `𝒮` is aperiodic, since it contains an aperiodic relation. So it is enough to show that (a), (b), (c) lead from hyperfinite relations to hyperfinite ones.

- *(a)* Let `S = S_1 ∩ S_2` be aperiodic and `S_1, S_2` hyperfinite. By (B3) `ω^(S_1) = ω^S = ω^(S_2)`. So this field is invariant under `S_1 ∨ S_2`, and Lemma 1 applies.
- *(b)* An increasing union of hyperfinite relations is hyperfinite (Dye, Krieger; Connes--Feldman--Weiss).
- *(c)* Let `S` be hyperfinite and `S ∩ φ_*S` aperiodic for each `φ = φ_i`. The relation `φ_*S` is aperiodic and hyperfinite, and its canonical field is `φ_*ω^S`, defined by `(φ_*ω)(φx) = g_*ω(x)` for `φx = gx`. By (B3) `ω^S = ω^(S ∩ φ_*S) = φ_*ω^S`. So `ω^S(φx) = g_*ω^S(x)` when `φx = gx`. Hence `ω^S` is invariant under `S` and under all `φ_i`, and Lemma 1 applies. ∎

**Remarks.**

1. In a chain as in the claim all stages have the same canonical field `ω^(T_0)`, by (B3). So the whole chain stays in the stabilizer of this field, which is the largest hyperfinite subrelation that contains `T_0`.
2. For hyperbolic groups [B] itself states the uniqueness of the maximal hyperfinite relation above `S` (Theorem 4.2), and that `S` and its quasi-normalizer in `[R]` generate a hyperfinite relation (Theorem 4.4). With this the claim follows by induction along the chain.
3. The horocyclic pattern mentioned in the Attempts does occur: for ergodic `R`, parabolic elements are generic in `APER ⊆ [R]` by [B]. It does not lead out of a hyperfinite relation.
4. The theorem says nothing about the cost of `R`. It says that for these groups no chain of the steps (a), (b), (c) that starts from hyperfinite relations can reach `R`. Chains that start from other relations of cost one are not covered.
