**Facts about bordisms, proved on paper.** This text proves the statements (b1) to (b4) that `research/artifacts/drafts-1217/cobordism-reduction-draft.md` uses, and writes out the directions of all normal vectors in its Theorem Q. It does not prove the cobordism hypothesis, and it contains nothing about attaching handles in families. It belongs to the open question `cobordism-hypothesis`.

# Basic facts about bordisms: duals, adjoints, discs, low dimensions

State: 17 December 2026. Not formalised in Lean. One referee (an AI agent, like the author) read every line by hand, and asked for five repairs. All five were read again after they were built in, and found right. No human expert has read the text.
Marks: [Q] = quoted from the literature without a check for this text; [CS] = Calaque-Scheimbauer, arXiv:1509.08906v2. The *reduction draft* is the file named above; (E1) and (E4) are in its section 0. Sections 1 to 5 give conventions, statements and ideas, parts A to D and F to I the proofs (there is no part E).
The facts are standard, and we claim nothing new. The adjoints by folding are the usual picture; what is written out here are the structures and the choices.

## 1. Conventions
1. **Model.** Cut points: the presheaf C of `research/artifacts/cobordism-cut-points-and-intervals-2026-12-17.md` (`Cell` in Lean), values on extended simplices, sheaves on parameter manifolds. PBord = before completion, Bord = after.
   Directions 1, ..., n; direction 1 belongs to objects and is the one that Ω removes; direction n is the top one. At a cut in direction i the map to the coordinates i, ..., n is a submersion.
2. **Only full rank is needed.** For a rank n bundle ζ over X and k ≤ n, a structure `TM ⊕ R^{n-k} = f^*ζ` on a k-manifold is the same as a map to the bundle V_{n-k}(ζ) of orthonormal (n-k)-frames together with an isomorphism
   of TM with the complement of the frame (up to a contractible choice, Gram-Schmidt). So `Bord_k^{(X,ζ)} = Bord_k^{(V_{n-k}(ζ), complement)}`, and every fact is needed only for rank = dimension. For k = n-1 this is (S(ζ), ζ_0).
3. **Structures.** f and the isomorphism are continuous, X is any space. For framings the Lean file asks for smooth ones; the inclusion is an equivalence, by smoothing relative to a closed set. Proof in part I.
4. **Morphisms.** For parallel (j-1)-morphisms x, y the space of j-morphisms x → y is the homotopy fibre of the level (1,...,1,0,...,0) with j ones over the boundary. Completion does not change it (Lemma K in part B), and every object of the completion is
   equivalent to one from PBord (reduction draft, (E1), [Q]). So existence statements may be proved in PBord.
5. **Adjoint** = adjoint in the homotopy 2-category. Unit, counit and two equalities between homotopy classes are enough (reduction draft, (E4), [Q]).
6. **Input (b0).** PBord_n^{(X,ζ)} is an n-fold Segal object with the Γ-structure of a symmetric monoidal one. This is stated by Calaque and Scheimbauer; for a proof that covers all structures used here see `bordism-levels-form-an-n-fold-segal-space`.

## 2. The statements
**(b1) Duals and adjoints.** Let ζ have rank n over X. In Bord_n^{(X,ζ)} every object has a dual, and for 1 ≤ j < n every j-morphism has a left and a right adjoint.
*Used in:* Theorem U (a) for L = Bord_{n-1}^{(S(ζ),ζ_0)}, Theorem R.

**(b2) The disc.** Let V have dimension n ≥ 2 and let v be a unit vector. Let D_{-v} : ∅ → S(v^⊥) and D_v : S(v^⊥) → ∅ be the two hemispheres of S(V), with the outward normal u of S(V) as last stabilizing direction, read as
(n-1)-morphisms of Bord_n^V in Ω^{n-2}, with the coordinate <.,v> in direction n-1. Then D_v ∘ D_{-v} = S(V), and D(V) : ∅ → S(V) is the unit of an adjunction D_{-v} ⊣ D_v.
Mirrored in direction n: D(V), read from S(V) with INWARD normal to ∅, is the counit of an adjunction between the hemispheres with inward normal. For n = 1: D(V) is the coevaluation (evaluation) of a duality between the two end points.
*Used in:* the word "nondegenerate" in P_n, Theorem Q Step E.

**(b3) Low dimensions.** *(b3')* For each multi-index (k_1,...,k_{n-1}) and each number of parts the map `PBord_{n-1}^{(S(ζ),ζ_0)}(k_1,...,k_{n-1}) → PBord_n^{(X,ζ)}(k_1,...,k_{n-1},0)`, N ↦ N × R, u = the direction of R, is a weak equivalence.
*(b3)* Hence Bord_{n-1}^{(S(ζ),ζ_0)} → Bord_n^{(X,ζ)} is surjective on objects, and for 1 ≤ k ≤ n-1 and parallel (k-1)-morphisms f, g of the source every k-morphism between their images comes from a k-morphism f → g.
*Used in:* Theorem U (b), Corollary U_j, Theorem R. This is the sharpened form, with f and g given.

**(b4) Dimension 0.** For each space X the map X → Bord_0^{(X,0)} exhibits the target as the free E_∞-space on X, that is ⊔_m (X^m)_{hΣ_m}.
*Used in:* CH_0.

## 3. One tool: pull back along a map of the base
**Lemma P.** Let M ⊂ R^N × R^k × Y be a family over the parameters Y (smooth, submersive over Y, proper over R^k × Y). Let Φ : R^l × Y → R^k × Y be smooth over Y and, for each y, transverse to M_y → R^k. Then
`Φ^*M = {(v, q, y) : (v, Φ(q,y)) in M}` is a family over R^l × Y, with fibre dimension dim M_y + l - k. If M_y → R^k → R^S is a submersion at the points used and Φ_y covers a submersion in the sense that
`Φ^*M → R^{S'}` is the base change of it, it is a submersion too.
*Proof.* Let c = N + k - dim M_y be the codimension. Near a point M is the zero set of a map F to R^c whose derivative along the fibre over y is onto. Φ^*M is the zero set of F(v, Φ(q,y)), and transversality of Φ_y says exactly that its
derivative in the directions (v,q) is onto. This gives smoothness and the submersion to Y. Φ^*M → R^l × Y is the base change of the proper map M → R^k × Y, so it is proper. Submersions are stable under base change. ∎

All operations below are of this kind: reparametrize (Φ a diffeomorphism onto an open set), slice (Φ an inclusion), multiply by R (Φ a projection), fold (next).

## 4. Folding: the idea of (b1)
Let M be a j-morphism f : x → y, cuts a < b in direction j. Fix a smooth monotone χ : R → [a,b] with χ = a on s ≤ -1, χ = b on s ≥ 1, χ' > 0 on (-1,1). For ψ : R^2 → R let M_ψ be the pullback of M along
(p_1,...,p_{j-1}, q_1, q_2) ↦ (p_1,...,p_{j-1}, χ(ψ(q_1,q_2))). It has dimension j+1; q_1 is the new direction j, q_2 the direction j+1.

**Lemma T.** Suppose dψ ≠ 0 where |ψ| < 1. Then M_ψ is a family as in Lemma P. It satisfies the cut conditions in the directions i < j. It satisfies the one in direction j at q_1 = c if |ψ(c, .)| ≥ 1, and the one in direction j+1 at q_2 = d if
∂_1ψ ≠ 0 at all points of the line q_2 = d with |ψ| < 1.
*Proof.* Put h = χ∘ψ. Where |ψ| < 1 we have dh ≠ 0, so the map is a submersion and transverse to everything. Where |ψ| ≥ 1, h is a or b, and there M → (p_i,...,p_j) is a submersion for i = j, which is transversality.
Directions i < j: at a cut p_i = t^i the map M → (p_i,...,p_j) is a submersion, and M_ψ → (p_i,...,p_{j-1},q_1,q_2) is its base change. Direction j: at q_1 = c the value h is a or b, so M → p_j is a submersion there, and M_ψ → (q_1,q_2) is its base change.
Direction j+1: a tangent vector of M_ψ is a pair (ξ,η), ξ tangent to M, η in R^2, dp_j(ξ) = dh(η). To reach every η_2: if |ψ| ≥ 1, choose η_1 = 0 and ξ = 0, since dh = 0. If |ψ| < 1, choose η_1 with dh(η) = 0 and ξ = 0. ∎

(The conditions have to hold for all values of the other coordinate. This is arranged by reparametrizing q_1 and q_2 by bounded embeddings; below q_1 and q_2 run through bounded intervals.)

| what | ψ(q_1,q_2) | cuts |
|---|---|---|
| f | q_1 | q_1 = ±c |
| the adjoint g : y → x | -q_1 | q_1 = ±c |
| unit 1 → g f | q_2 - q_1^2 | q_2 = ±2, q_1 = ±c, c^2 ≥ 3 |
| counit f g → 1 | q_2 + q_1^2 | q_2 = ±2, q_1 = ±c, c^2 ≥ 3 |
| triangle, s from 1 to -1 | q_1^3 - 3 s q_1 + q_2 | q_2 = ±4, and q_2 = 0 for s = 1; q_1 = ±3 |

*The triangle.* For all s we have ∂_2ψ = 1, so dψ ≠ 0. At q_2 = ±4 the points with ∂_1ψ = 0 have |ψ| ≥ 4 - 2 = 2. For s = 1 and q_2 = 0 they have |ψ| = 2: there one sees f g f. The lower half, cut at q_1 = 1 (ψ = q_2 - 2 ≤ -2), is
f after the unit; the upper half, cut at q_1 = -1 (ψ = q_2 + 2 ≥ 2), is the counit after f. For s = -1 ψ increases in q_1, and the convex combinations with q_1 lead to the identity of f. The other triangle: the same with -q_1.

*Structures.* On |ψ| < 1 the plane has the frame (∇ψ/|∇ψ|, its rotation by +90 degrees), and TM_ψ = TM ⊕ R by means of it. In all rows but the second ∇ψ is e_1 or has ∂_2ψ > 0, so its angle is a well defined number in [0, π); for g it is π. So the right adjoint is
f read backwards, with the structure turned by +π in the plane (direction j, first stabilizing direction). With ∂_2ψ < 0 one gets the left adjoint, turned by -π. Extending the turning over |ψ| ≥ 1, where M is a product in direction j, is done in part C2.

*Objects (j = 0).* M × {q = -s^2} and M × {q = s^2} in R^(N+1) × R, and the family q = s^3 - 3 r s for the triangles.

## 5. The idea of the others
**(b2)** Apply the unit row to f = D_{-v} = {(s, p) : s in v^⊥, p = |s|^2}: |s|^2 = q_2 - q_1^2 is the paraboloid q_2 = |s|^2 + q_1^2, which is D(V) with q_1 = <.,v> and q_2 = |.|^2. Part F gives the deformation from χ(ψ) to ψ, the reason why
the disc misses the cuts in the directions 1..n-2, and the comparison of structures. The last one is the same computation as the normals in Theorem Q, so it is done together with them.

**(b3')** Inverse map: slice at the cut p_n = t. Slice after product is the identity. Product after slice: pull back along p_n ↦ t + (1-σ)(p_n - t), σ from 0 to 1. For σ < 1 this is a diffeomorphism, for σ = 1 it is transverse because M → p_n is a submersion at t.
For the structure one needs a vector field w on M with dp_n(w) = 1 everywhere; so first shrink to a window around t, with the bounded pullback of the text on cut points. **(b3)** follows with 1.4, because the space of k-morphisms, k ≤ n-1, is made from levels with k_n = 0.

**(b4)** Finite subsets of R^∞ with labels in X, in m parts: ordered configurations in R^∞ are contractible with free action, so the level is the m-th power of ⊔ (X^r)_{hΣ_r}, and the Γ-structure is the one of the free E_∞-space [Q: Segal, or Higher Algebra].

# Proofs

Notation: Y = parameter manifold; "family" = family over Y; e_σ = the bounded embedding of the text on cut points, e_σ(p) = p / sqrt(1 + σ p^2/r^2), identity for σ = 0, image |q| < r for σ = 1; θ : R → [0,1] smooth, 0 for τ ≤ 1/4 and 1 for τ ≥ 3/4.
"Criterion" = relative surjectivity (Madsen-Weiss, arXiv:math/0212321v3, Proposition 2.4.4). Structures (f, α) are continuous; α : T_vM → f^*ζ is an isomorphism on the vertical tangent bundle.

## A. Proof of (b3')
Let E(Y) be the level (k_1,...,k_{n-1},0) of PBord_n^{(X,ζ)} and F(Y) the level (k_1,...,k_{n-1}) of PBord_{n-1}^{(S(ζ),ζ_0)}. The map F → E sends (N, g, β) to N × R with the cut t = 0 in direction n; if g = (x,u), the structure is β on TN and ∂_n ↦ u.
Let (M, t, f, α) in E(Y), A ⊂ Y closed, and let a lift N_U be given over an open U ⊃ A. So over U: t = 0, M = N_U × R, and the structure does not depend on p_n. Take A ⊂ W, closure(W) ⊂ V, closure(V) ⊂ U, and a smooth λ : Y → [0,1], 0 on W and
1 outside V. We give concordances that are constant over a neighbourhood of A, one after the other; each is constant near its ends, so they can be put together.

**Step 0: t = 0.** Pull back along p_n ↦ p_n + θ(τ) t(y); the cut becomes (1-θ)t. Over U nothing changes.

**Step 1: no critical points of p_n near the cut.** Let Sing_n(M) be the closed set of points of M where dp_n = 0 on the vertical tangent space. It does not meet p_n = 0. Let c(y) be larger than the absolute values of all cuts in the directions i < n, r = 2c, and pull back along
e_σ in the coordinates p_1,...,p_{n-1}, with σ = λ(y)θ(τ). This is a diffeomorphism onto an open set in each coordinate, so all conditions are kept and the cuts move by its inverse; the structure moves by the derivative. Call the result for τ ≥ 1 again M.
*Claim:* there is a smooth ε : Y → (0,1] such that over y ∉ V no point of Sing_n(M) has |p_n| ≤ ε(y). Locally: if λ(y_0) > 0 and there is no such ε near y_0, there are points of Sing_n of the new M over y_ν → y_0 with p_n → 0. Their images in the old M have
bounded coordinates p_1,...,p_{n-1}, since λ(y_ν) → λ(y_0) > 0. The old M is proper over R^n × Y, so a subsequence converges to a point of Sing_n with p_n = 0. Contradiction. The local constants are put together by a partition of unity: a convex combination is at most the
largest constant that occurs, and that one is admissible.

**Step 2: no critical points of p_n at all.** Pull back along e_σ in the coordinate p_n, with r = ε and σ = λ(y)θ(τ). For y outside V and τ ≥ 1 the image is |p_n| < ε(y), so no point of Sing_n is left. Over V there was none before, since M is a product N × R there.

**Step 3: a vector field.** Now dp_n ≠ 0 on every vertical tangent space of M. So there is a vertical vector field w on M with dp_n(w) = 1; these fields form a convex set, so we may take w = ∂_n over a neighbourhood W' of A inside W.

**Step 4: flatten.** Let σ = θ(τ) and M_σ = {(v, p', p_n) : (v, p', (1-σ)p_n) in M}, the pullback along (p',p_n) ↦ (p',(1-σ)p_n). For σ < 1 this map is a diffeomorphism, for σ = 1 it is transverse to M because dp_n ≠ 0. So Lemma P applies.
Cuts in direction i < n: M → (p_i,...,p_n) is a submersion there, and so is its base change. Direction n: a tangent vector of M_σ is (ξ, η) with ξ in TM and dp_n(ξ) = (1-σ)η; take ξ = (1-σ)ηw.
*Structure:* put `ι_σ(ξ,η) = ξ + σ η w`. Then dp_n(ι_σ(ξ,η)) = η, so ι_σ = 0 gives η = 0 and ξ = 0. The dimensions agree, so ι_σ : TM_σ → TM is an isomorphism over M_σ → M, and α ∘ ι_σ is a structure. For σ = 0 it is α. Over W' M_σ and its structure do not change.
For σ = 1: M_1 = N × R with N = M ∩ {p_n = 0}. N is proper over R^{n-1} × Y, submersive over Y, and satisfies the cut conditions in the directions i < n, because M → (p_i,...,p_n) is a submersion there. The structure does not depend on p_n: it is α on TN and ∂_n ↦ b := α(w).

**Step 5: orthogonal.** Deform b to u = b/|b| along the ray, then α|TN to its component orthogonal to u, linearly. This stays an isomorphism, does not depend on p_n, and is constant over W'. The result is the image of (N, (f,u), β). Over W' this is N_U.
By the criterion F → E is a weak equivalence. ∎

## B. Proof of (b3)
**Lemma.** Let L' → B' be a map of n-fold Segal objects, L' constant in direction n, which is an equivalence on all levels with k_n = 0, and let L → B be its completion. Then L → B is surjective on objects, and for 1 ≤ k ≤ n-1 and parallel (k-1)-morphisms f, g of L every k-morphism
between their images comes from one f → g.
*Proof.* Objects: every object of B comes from B'_{0,...,0} = L'_{0,...,0}. Let x, y be objects of L (these are the parallel (k-1)-morphisms for k = 1, and the first step for k > 1). They are equivalent to objects of L', so we may take them there. The object B'(x,y) is the
homotopy fibre of B'_{1,•} → B'_{0,•} × B'_{0,•}, an (n-1)-fold Segal object, and L'(x,y) → B'(x,y) is again an equivalence on levels with last index 0. B(x,y) is the completion of B'(x,y), and L(x,y) that of L'(x,y), by Lemma K below. For k = 1 use the statement about objects for
L(x,y) → B(x,y). For k > 1 use the lemma for L(x,y) → B(x,y), with n-1 and k-1. ∎
With (b3') this gives (b3). ∎

**Lemma K (completion and morphism objects).** Let c_n be the completion of n-fold Segal objects, the left adjoint of the inclusion of the complete ones. (1) c_n preserves finite products, and fibre products A ×_Z B over a constant object Z (a space). (2) For objects x, y of B' the map B'(x,y) → (c_n B')(x,y) is the completion c_{n-1}.
*Proof.* Induction on n; c_0 is the identity. Let n ≥ 1 and suppose (1) for n-1.
*Step 1.* Apply c_{n-1} to B'_{k,•} for each k in direction 1. B'_{0,•} is constant, so by (1) the Segal condition in direction 1 is kept, and since a homotopy fibre over a point of a space is such a fibre product, the morphism objects are now c_{n-1}(B'(x,y)). The result is a category enriched in complete (n-1)-fold objects; that Segal objects of this kind are the same as enriched categories is Haugseng, *Rectification of enriched ∞-categories*, arXiv:1312.3881, Theorem 7.5, applied to complete (n-1)-fold Segal spaces (Definition 7.19 there); complete objects correspond to complete ones by Theorem 7.18 (looked up by another reader).
*Step 2.* Complete in direction 1. This is the completion of enriched categories (Gepner-Haugseng, arXiv:1312.3178, Theorem 5.6.2; looked up by the referee): it is fully faithful, so it does not change morphism objects, and surjective on objects. Both steps are left adjoints, and the composite has values in the complete objects, so it is c_n. This gives (2).
*(1) for n, products.* Step 1 preserves them by induction. For step 2: a map to a complete object is the completion if and only if it is fully faithful and surjective on objects (Gepner-Haugseng, Theorem 5.6.2 with Corollary 5.6.3 and Lemma 5.3.4), and a product of two such maps is again one. (Also their Proposition 5.7.14: the completion is monoidal.)
*(1) for n, over a space Z.* An object A over Z is the family of its fibres A_z, and A is complete if and only if all A_z are, since Z is constant. The fibrewise completion is a colimit over Z of completions, and complete; so it is c_n A. The fibres of A ×_Z B are A_z × B_z. ∎
*Compare* Calaque-Scheimbauer, Remark 7.8, on the map Bord_n^{(∞,d)} → Ω^{n-d}(Bord_n): "Since completion and looping do not necessarily commute, this map is not necessarily an equivalence." By (2), used n-d times, completion and looping do commute here, and the map is an equivalence.

## C. Proof of (b1) for j-morphisms, 1 ≤ j < n
Let f : x → y be a j-morphism. By (b3), used n-j times, it is given by a manifold M of dimension j over R^j, with cuts a < b in direction j, and α : TM ⊕ R^{n-j} → f^*ζ; let ε_1 be the first basis vector of R^{n-j}.

**C1. Preparation.** We add to (M, f, α) a smooth function ε > 0 on Y and a vertical vector field w with dp_j(w) = 1 on the part of M where |p_j - a| < ε or |p_j - b| < ε. *Forgetting (ε, w) is a weak equivalence, naturally in the directions i < j.* We use the criterion. Let (M, f, α) be given over Y,
and (ε_U, w_U) over an open U ⊃ A; take W, V, λ as in A. First pull back along e_σ in p_1,...,p_{j-1} with σ = λθ(τ) and r = 2c as in A, Step 1; p_j does not change, and over U the field w_U is carried along. After that, each point with λ > 0 has a neighbourhood inside {λ > 0} on which there is an ε such that M has no critical points of p_j where |p_j - a| < ε or |p_j - b| < ε:
the argument of A, Step 1, since M is proper over R^j × Y. Over V the function ε_U has this property. A partition of unity for V and these neighbourhoods gives ε on Y, admissible because a convex combination is at most the largest of its members, and ε = ε_U over W, because there λ = 0 and only V contributes.
Only now choose w for this ε; such fields form a convex set, so we may take w = w_U over a neighbourhood of A in W. ∎
Let κ : [a,b] → [0,1] be 1 near a and b and 0 on [a+ε/2, b-ε/2].

**C2. Fold data.** A *fold datum* on a rectangle Q = [-c,c] × [-T,T] is a pair (ψ, φ), ψ smooth and φ continuous near Q, φ with values in [0,π], such that
(i) where |ψ| ≤ 1: ∇ψ ≠ 0 and <∇ψ, ν> > 0, where ν = (cos φ, sin φ);
(ii) q_1 = ±c, and every other line used as a cut in direction 1: |ψ| > 1 and φ = 0 there; (iii) lines q_2 = d used as cuts: ∂_1ψ · cos φ > 0 where |ψ| ≤ 1 (so ∂_1ψ ≠ 0, and φ is on the same side of π/2 as the direction in which ψ grows along the line).
Let h = χ∘ψ and let M_ψ be as in section 4. By Lemma T it is a family with the cut conditions. (To have the conditions on all of R^2, compose with bounded embeddings of the two coordinates whose images are a little larger than the sides of Q.)
*Structure.* Let ν' be ν turned by +90 degrees. For a tangent vector (ξ,η) of M_ψ, that is dp_j(ξ) = dh(η), put
`J(ξ,η) = ( ξ + κ(h) <ν,η> w , <ν',η> ε_1 ) in TM ⊕ R`.
J is an isomorphism: J = 0 gives <ν',η> = 0 and, after dp_j, `(χ'(ψ) <∇ψ,ν> + κ(h)) <ν,η> = 0`. The bracket is positive: for |ψ| < 1 the first term is, for |ψ| ≥ 1 we have κ = 1. So η = 0 and then ξ = 0; the dimensions agree. So α ∘ (J ⊕ 1) is a structure on M_ψ.
This is where φ is needed on all of Q and not only on |ψ| < 1.

**C3. The choice of φ does not matter.** Suppose the angle of ∇ψ lies in [0,π] where |ψ| ≤ 1 (as an angle in this interval). Then the φ for a given ψ exist and form a convex set: (i) says that φ differs from this angle by less than π/2; (iii) says that φ is less than π/2 away from 0, or from π, and the angle of ∇ψ satisfies it if ∂_1ψ ≠ 0; (ii) fixes φ on closed sets that do
not meet |ψ| ≤ 1, and Tietze's theorem gives one. The same holds for families and relative to closed sets.

**C4. One variable.** The same definitions on [-c,c], with k = k(q_1) in place of ψ, φ = φ(q_1), and k' cos φ > 0 where |k| ≤ 1, give j-morphisms M_k. By (iii) the restriction of a fold datum to a line q_2 = d used as a cut is of this kind, with k = ψ(.,d), and M_ψ is there equivalent to M_k: near the line
(1-r)ψ + rk satisfies (i) for all r in [0,1]. On the line, where |k| ≤ 1, the number k' cos φ + (1-r) ∂_2ψ sin φ is positive for r = 0 by (i) and for r = 1 by (iii), and it is linear in r. The set |k| ≤ 1 of the line and the interval [0,1] are compact, so the inequality holds in one neighbourhood of the line for all r;
there φ can be moved linearly to φ(.,d). Each component of |k| ≤ 1 is an interval on which k runs once up (letter f, angle 0) or once down (letter g, angle π). So k has a word: f, g, gf, fg, ...
(from left to right: the first morphism is applied first). For a given word the space of the (k, φ) is contractible: the positions of the ordered crossing intervals form a convex set, and for given positions the k are monotone in the intervals and have a given sign and |k| > 1 in between, which
are convex conditions; then C3.
 - *Word f:* M_k is equivalent to f. Take k = q_1, φ = 0, move the cuts to ±1, and deform χ through monotone functions to the affine function with the same values at ±1. Critical points of these functions occur only at the values a and b, where M → p_j is a submersion.
 - *Empty word:* k > 1 or k < -1. Then h is constant, and M_k is the identity of y or x.
 - *Cutting:* at a point with |k| > 1 and φ = 0 the j-morphism M_k is the composite of its two parts, since h is constant and M_k is a product with standard structure there; beyond the cuts k may be replaced by a constant (pull back along a map that clamps q_1).
So g is defined by the word g, and M_k is the composite of the letters of its word.

**C5. Lower directions.** *What is natural.* Let P be the (j-1)-fold simplicial space, in the directions i < j, of all (M, f, α, ε, w) with two cuts a < b in direction j. For a fixed fold datum (ψ, φ), folding is a map from P to the (j-1)-fold simplicial space of families with cuts in the directions j and j+1. It is strictly compatible with
all face and degeneracy maps in the directions i < j, because these only change cuts p_i = t^i, and folding does not touch p_i. It depends continuously on (ψ, φ).
*What a j-morphism is.* An element of P of level (1,...,1), together with paths (and paths of paths) from its faces in the directions i < j to elements of the kind P_c: M = N × R does not depend on p_j, and w = ∂_j. These stand for identities in direction j; on them the cuts a, b can be moved together.
*Folding on P_c.* There M_ψ = N × R^2 with the structure of N and the frame of the plane given by the matrix with rows (dh + κν), ν'. Its determinant is <dh + κν, ν> = χ'<∇ψ,ν> + κ > 0. Move the first row linearly to ν; the determinant stays positive, and the matrix becomes the rotation by -φ. Then move φ linearly to 0. The result is N × R^2 with
the standard structure, an identity in the directions j and j+1. This homotopy H is again strictly compatible with the directions i < j and continuous in (ψ, φ).
*Together.* Folding carries the given paths from the faces of M to paths from the faces of M_ψ to folded elements of P_c, and H leads on to identities. So M_ψ is a (j+1)-morphism between the j-morphisms at its two cuts in direction j+1, in the homotopy 2-category of (j-1)-, j- and (j+1)-morphisms between the given (j-2)-morphisms
(no condition if j = 1). Because everything is continuous in (ψ, φ), this fits with the deformations of k in C4 and with the families ψ_s in C6.

**C6. The adjunction f ⊣ g.** In the next table ∂_2ψ > 0 everywhere, so the angle of ∇ψ is in (0,π) and C3 applies.

| 2-morphism | ψ | Q | bottom → top |
|---|---|---|---|
| unit η | q_2 - q_1^2 | c = 2, T = 2 | empty (low) → f, g |
| counit ε | q_2 + q_1^2 | c = 2, T = 2 | g, f → empty (high) |

On q_1 = ±2: q_2 - 4 ≤ -2 and q_2 + 4 ≥ 2. On q_2 = ±2 the point with ∂_1ψ = 0 is q_1 = 0, |ψ| = 2. The words at bottom and top are read off. By C4 these are 2-morphisms 1_x → gf and fg → 1_y.

*First triangle.* ψ_s = q_1^3 - 3 s q_1 + q_2 on c = 3, T = 4, s from 1 to -1. On q_1 = ±3: |ψ_s| ≥ 27 - 9 - 4 = 14. On q_2 = ±4 the critical points q_1 = ±√s of ψ_s(., q_2) (s ≥ 0) have |ψ_s| ≥ 4 - 2 = 2. Bottom and top have the word f for all s, so by C4 their
identification with f does not depend on s, and the homotopy class of the 2-morphism f → f is constant in s.
 - s = -1: ψ increases in q_1. So do all convex combinations with q_1, which satisfy (i)-(iii). For ψ = q_1 the 2-morphism is the identity of f.
 - s = 1: the line q_2 = 0 is a cut (critical points: |ψ| = 2), with the word f, g, f. In the lower half q_1 = 1 is a cut (ψ = q_2 - 2 ≤ -2). To its right ψ increases in q_1: the identity of f. To its left ψ = u(q_1) + q_2, where u has one maximum, at q_1 = -1.
   Such ψ, with the maximum moved to one place and q_2 changed affinely, form a convex set in which (i)-(iii) hold: at the lower cut the maximum value is < -1, at the upper cut it is > 1, at the sides ψ < -1. The unit row is one of them. So the lower half is f after η, that is fη : f → f g f.
   In the upper half q_1 = -1 is a cut (ψ = q_2 + 2 ≥ 2). To its left is the identity of f, to its right u has one minimum, and in the same way one gets ε. So the upper half is εf.
Hence (εf)(fη) = 1_f.
*Second triangle.* The same with -q_1 in place of q_1: ψ_s = -(q_1^3 - 3 s q_1) + q_2, the word g at bottom and top, g, f, g at q_2 = 0, s = 1. The lower half is ηg, the upper half gε. For s = -1 deform to -q_1. Hence (gε)(ηg) = 1_g.
So g is right adjoint to f.

**C7. Left adjoint.** Replace ψ(q_1,q_2) by ψ(q_1,-q_2) and let φ have values in [-π,0]. Unit q_1^2 - q_2 : 1_y → f g', counit -(q_1^2 + q_2) : g' f → 1_x. So g' ⊣ f, where g' is f read backwards with the structure turned by -π instead of +π.
In the completion every j-morphism is equivalent to one of this kind (1.4). This proves (b1) for 1 ≤ j < n. ∎

## D. Proof of (b1) for objects
An object is M ⊂ R^N finite over Y, with α : R^n → f^*ζ. Let x^∨ be the same with α changed by ε_1 ↦ -ε_1. For a function q(s) let M_q = {(v, s, q(s))} ⊂ R^(N+1) × R, with the structure ∂_s ↦ ε_1. It is proper over R if |q(s)| → ∞. At a cut that is a regular value, a point with
q'(s) > 0 is a copy of x and one with q'(s) < 0 a copy of x^∨, since there ∂_q = ∂_s/q'(s).
 - q = s^2: coevaluation ∅ → x^∨ ⊗ x (s = -1, 1). q = -s^2: evaluation x ⊗ x^∨ → ∅ (s = -1, 1).
 - q = s^3 - 3rs, r from 1 to -1, cuts ±3: critical values ±2 r^{3/2}. For r = -1 this deforms to q = s, the identity of x. For r = 1 cut also at q = 0: the points s = -√3, 0, √3 are x, x^∨, x. Below: x and a minimum at s = 1. Above: a maximum at s = -1 and x. So (ev ⊗ x)(x ⊗ coev) = 1_x.
 - q = -(s^3 - 3rs): the same for x^∨.
The parts (the variable in Γ) are kept: the curves over different points of M are disjoint, and the three points over q = 0 form an element of the level with three parts. ∎

Notation: V has dimension n and an inner product. S(V)_out, S(V)_in = the sphere with the outward (inward) normal as last stabilizing direction. A manifold cut out of V carries the structure of V.

## F. Proof of (b2)
**Which way the normals point.** On D(V) = {(x, q_n) : q_n = |x|^2}, x in V, with TD(V) = V, the slice at q_n = 1 has the stabilizing direction w with dq_n(w) = 1: the outward normal. So D(V) is an n-morphism ∅ → S(V)_out. With q_n = -|x|^2 the direction w is the inward normal, and D(V)
is an n-morphism S(V)_in → ∅. Call them D(V)_out and D(V)_in.

**Hemispheres.** Let n ≥ 2, |v| = 1, and use <x,v> as coordinate q_{n-1}. The cut q_{n-1} = 0 divides S(V)_out into D_{-v} : ∅ → S(v^⊥) (first, where <x,v> ≤ 0) and D_v : S(v^⊥) → ∅. So D_v ∘ D_{-v} = S(V)_out by definition. In the same way D_v^in ∘ D_{-v}^in = S(V)_in.

**(b2), exact form.** (out) D(V)_out is the unit of an adjunction D_{-v} ⊣ D_v. (in) D(V)_in is the counit of an adjunction D_v^in ⊣ D_{-v}^in.

*Proof of (out).* Let f = {(s, p) : s in v^⊥, p = |s|^2}, an (n-1)-morphism ∅ → S(v^⊥), a = -1, b = 1, with the constant structure Tf = v^⊥, ε_1 ↦ -v. By C6 the manifold M_η = {(s,q) : |s|^2 = χ(ψ(q))}, ψ = q_n - q_{n-1}^2, χ odd, is the unit of an adjunction f ⊣ g.
We deform the triple (f, g, η) into (D_{-v}, D_v, D(V)_out). Being the unit of an adjunction is invariant under such a path.
 1. *The manifold.* For a function h(q) with 0 as regular value, {|s|^2 = h(q)} is smooth, and it is proper over the q-plane. A line q_{n-1} = c is a permitted cut if h ≠ 0 on it, a line q_n = d if ∂h/∂q_{n-1} ≠ 0 at the zeros of h on it. h_σ = (1-σ) χ(ψ) + σψ has the same sign as ψ, and on
    ψ = 0 its derivative is a positive multiple of dψ. So for all σ the lines q_{n-1} = ±2, q_n = ±2 are permitted, and at the top q_n = 2 also q_{n-1} = 0. This cut divides the top slice into a pair (f_σ, g_σ). For σ = 1 we have |s|^2 + q_{n-1}^2 = q_n: this is D(V) with x = s + q_{n-1} v.
    For σ = 0 the pair is (f, g) by C4. The directions 1..n-2 are coordinates of s; q runs through a bounded set, so |s| is bounded and the manifold is empty at the cuts ±R in these directions for large R.
 2. *The structure.* Each of these manifolds is diffeomorphic to R^n, so a path of structures exists between two structures that agree at one point; it may move the structure of the target, since only the source ∅ is fixed. Compare at s = 0, q = 0 for σ = 0: there dh(η) = 0, so the
    tangent space is v^⊥ ⊕ R ∂_{n-1}. Here κ = 0, ∇ψ = (0,1), so ν' = (-1,0), and J(ξ,η) = (ξ, -η_1 ε_1). Hence ∂_{n-1} ↦ -(-v) = v, and v^⊥ ↦ v^⊥ by the identity. This is the structure of V. ∎
*Proof of (in).* The same with q_n → -q_n and C7: -(q_n + q_{n-1}^2) is the counit of g' ⊣ f, where f is the first hemisphere and g' the second. Take ε_1 ↦ v, the inward normal at -v. Now ∇ψ = (0,-1), φ = -π/2, ν' = (1,0), so ∂_{n-1} ↦ ε_1 ↦ v, again the structure of V. ∎
*n = 1.* D(V)_out is q = s^2 and D(V)_in is q = -s^2: coevaluation and evaluation (part D).

*Check of the sign.* With the other turning (+π replaced by -π) one would get ∂_{n-1} ↦ -v in (out), which is not the structure of V. So the direction of the adjunction in (out) is forced: D_{-v} is the left adjoint. This agrees with the reduction draft, section 2: η : 1 → Z(S(V)) is the unit of Z(D_{-v}) ⊣ Z(D_v).

## G. Theorem Q, Steps A to E, with all normals
Let n ≥ 2, m = n-1, dim V = n, e in S(V), W = e^⊥, dim W = m. Z_0 : Bord_m^V → C, and Bord_m^V = Bord_m^{(S(V),T)}: an m-dimensional manifold with a map u to S(V) and TM = u^⊥. The induction hypotheses are CH_m, CH_{m-1} and P_m, P_n.

**G1. Two rotations.** For w in S(W) let A_+ be the quarter turn e → w → -e and A_- the quarter turn -e → w → e in the plane (e,w). Both are the identity on W ∩ w^⊥. As maps W → w^⊥: A_+(w) = -e, A_-(w) = e.

**G2. The equator.** Let ι : Bord_{m-1}^W = Bord_{m-1}^{(S(W),T)} → Bord_m^V send (N, u_1 : N → S(W), TN = W ∩ u_1^⊥) to N with u = u_1 and last stabilizing direction e. This is allowed: TN ⊕ Re = u_1^⊥.
Let Z_± be Z_0 on manifolds with constant u = ±e, theories on Bord_m^W. Turning u from u_1 to e by the inverse of A_+ takes the stabilizing direction e to -u_1; turning u from u_1 to -e by the inverse of A_- takes e to u_1. Let a : Bord_{m-1}^W → Bord_{m-1}^W keep N and TN and
replace the stabilizing direction u_1 in W by -u_1. So we have natural equivalences on Bord_{m-1}^W

    Z_-|  =  Z_0 ∘ ι  =  a^*(Z_+|).                                            (1)

**G3. Z_0 is the triple (Z_+, Z_-, (1)).** By CH_m, part (1), Z_0 is a section over S(V) of u ↦ Fun(Bord_m^{u^⊥}, C). S(V) is two contractible hemispheres glued along S(W). So Z_0 is Z_+, Z_- and an equivalence of the two transported sections over S(W). For w in S(W) restriction from Bord_m^{w^⊥} to
Bord_{m-1}^{W ∩ w^⊥}, with e as last direction, is an equivalence on Fun(-,C): both sides are C^≃ by evaluation at a point (CH_m, CH_{m-1}). By CH_{m-1}, part (1), sections over S(W) of the right side are theories on Bord_{m-1}^{(S(W),T)}, and the whole map is restriction along ι. The transports along the two
hemispheres are the turnings in G2. So the equivalence over S(W) is exactly one equivalence (1).

**G4. Step C.** Fix Z_+. Then (Z_-, (1)) is an extension of a^*(Z_+|) from Bord_{m-1}^W to Bord_m^W. By P_m it is the same as `θ = Z_-(D(W)_out) : 1 → a^*(Z_+|)(S(W)_out) = Z_+(S(W)_in) =: O`, with θ nondegenerate for the theory a^*(Z_+|). Put `ε = Z_+(D(W)_in) : O → 1`.

**G5. Step D: Z_0(S(V)_out) = ε θ.** Use <x,e> as coordinate in direction m and cut at 0. The rim is S(W) with u_1(w) = w and the stabilizing direction with d<x,e> = 1, which is e: so it is ι(S(W)), with TS(W) unchanged.
 - *The part around -e.* Contract u to -e inside this hemisphere, on the rim by the inverse of A_-. The part becomes a disc with the structure of W; the stabilizing direction of the rim becomes w, the outward normal. So its value is Z_-(D(W)_out) = θ.
 - *The part around e.* Contract u to e, on the rim by the inverse of A_+. The stabilizing direction becomes -w, the inward normal of S(W). So its value is Z_+(D(W)_in) = ε.
*In formulas, for the whole disc and not only at the rim.* Let w in S(W), 0 ≤ ρ ≤ π/2. Around -e: x = sin ρ · w - cos ρ · e, u = x, ∂_ρ = cos ρ · w + sin ρ · e. The rotation of the plane (e,w) that takes x to -e takes ∂_ρ to w, and at ρ = π/2 it is the inverse of A_-. Around e: x = sin ρ · w + cos ρ · e,
∂_ρ = cos ρ · w - sin ρ · e; the rotation that takes x to e takes ∂_ρ to w, and at ρ = π/2 it is the inverse of A_+. The directions of TS(W) stay fixed. So x ↦ ρ w is a diffeomorphism to a disc in W that respects the structures up to positive factors, and on the rim it is the turning of G2.
Hence each part is D(W) relative to its rim. The two descriptions of the rim are identified by (1), as in G4. So the composite is ε θ.

**G6. The extension to Bord_n^V.** By P_n it is an η : 1 → Z_0(S(V)_out) that is the unit of Z_0(D_{-v}) ⊣ Z_0(D_v) for one, equivalently each, v. Take v = e: the hemispheres are the two parts in G5, so η : 1 → εθ is the unit of an adjunction θ ⊣ ε.

**G7. Step E: θ is automatically nondegenerate.** ε has a left adjoint, since it is an m-morphism of C and m < n. By uniqueness of adjoints the space of all (θ, η) with η the unit of θ ⊣ ε is contractible. It remains to see that ε^L is nondegenerate for a^*(Z_+|).
 - *m ≥ 2.* Let w in S(W), p = Z_+(D_w^in), q = Z_+(D_{-w}^in), so O = p q. By (b2)(in) for W, ε : pq → 1 is the counit of p ⊣ q. By Lemma F (reduction draft), ε^L : 1 → pq is the unit of q ⊣ p. Since a turns the outward normal into the inward one, q = a^*(Z_+|)(D_{-w}) and p = a^*(Z_+|)(D_w). So ε^L is the unit of
   a^*(Z_+|)(D_{-w}) ⊣ a^*(Z_+|)(D_w). That is the definition of nondegenerate.
 - *m = 1.* S(W)_in is a pair of points, ε is the evaluation of a duality (part D). Regard the objects of C as 1-morphisms of the delooping; Lemma F there says that ε^L is the coevaluation of the opposite duality, which is nondegenerate in P_1.
Lemma F needs left adjoints of the unit and the counit of p ⊣ q; they are m-morphisms, m < n. ∎

So the space of extensions over a given Z_+ is contractible, and Fun(Bord_n^V, C) → Fun(Bord_m^W, C), Z ↦ Z_+, is an equivalence. The point with the structure of W, stabilized by e, is the point with the structure of V. So evaluation at the point is an equivalence to C^≃. This holds for all n ≥ 2. ∎

*Compared with the reduction draft:* the statements of Steps A to E there are right as they stand, including the transport maps w ↦ -e and w ↦ e. New is G2 (the functor ι), which makes the identification of the rim in Step D exact, and the direction in (b2)(in): the counit belongs to D_w^in ⊣ D_{-w}^in.

## H. Proof of (b4)
Level m of PBord_0^{(X,0)} over Y: M ⊂ R^N × Y finite and étale over Y, a map M → X, m parts. As N → ∞ this is the singular simplicial set of ⊔ over (r_1,...,r_m) of `Conf_r(R^∞) ×_{Σ_{r_1} × ... × Σ_{r_m}} X^r`, r = r_1 + ... + r_m. Conf_r(R^∞) is contractible with free action of the symmetric group, so this is the product over i of
⊔_r (X^r)_{hΣ_r}. So the Γ-space is special; call Φ the E_∞-space it defines. The free E_∞-space on X is ⊔_r (X^r)_{hΣ_r} ([Q] Lurie, Higher Algebra, section 3.1.3). The map X → Φ (one point) extends to it, and on the part r it is the map induced by X^r → level r → level 1, r points in r parts, then forget the parts.
This is the quotient by Σ_r above, so an equivalence. ∎

## I. Smooth framings and continuous ones (1.3)
Let X be a point. Let α : T_vM → R^n be a continuous framing, smooth over a neighbourhood of a closed A ⊂ Y. There is a smooth α' that equals α over a smaller neighbourhood of A and is so close to α, by a positive continuous function on M as bound, that (1-s)α + sα' is an isomorphism for all s in [0,1]. With s = θ(τ) this is a
concordance relative to A. By the criterion the presheaf with smooth framings is weakly equivalent to the one with continuous framings, at each level, and the inclusion is natural. ∎
