# C4: the complex of a presentation is homotopy equivalent to a finite simplicial complex

*Plan, 16 December 2026; put here by main-keeper as the author left it. Nothing in it is a claim. *

ga-l2, 16 December 2026. A proof on paper, written to be formalized. Nobody else has read it yet; nothing here has been compiled.
Target: `Triangulable` in `Domination.lean`. Notation of `Basic.lean` and `Complex.lean`.

**In one paragraph.** L is a graph Γ (a triangle for each letter), blown up so that each relator becomes an embedded polygon, plus a cone over each polygon.
There are three steps: `PC rel = M(W, words) ≃ M(|B|, polygons) ≅ |L|`. The first `≃` is one general lemma on attached discs, and its only homotopy is a straight line in |B|.
The last `≅` is a continuous bijection from a compact space to a Hausdorff space, so **no map out of |L| is ever written down**, and nothing is glued.
No simplicial approximation, no subdivision, no shortening of relators. L has high dimension; nothing in the plan needs it small.

**Tested by a program** (`test_l.py`, same folder): Betti numbers 0, 1, 2 of L over the fields with 2 and 3 elements for 11 presentations, with empty, unreduced and several
words: always those of the presentation. The formulas of 2, 5 and 6 at 16,000 random points: no failure. This is a test, not a proof.

## 0. Conventions

- `I` = [0,1]. `trap y = max 0 (min 1 (2 - 2y))` for y ≥ 0: it is 1 for y ≤ 1/2 and 0 for y ≥ 1.
- `δ_v` is the vertex v as a point of |K|. `supp x = {v | 0 < x v}`. K is a `FinComplex V`, V a finite type.
- `[γ]` is the class in `Path.Homotopic.Quotient`; products are `trans`.
- |K| is compact: it is the finite union over the faces s of the closed subsets {0 ≤ x ≤ 1, some x v = 1, x = 0 off s} of a cube.

## 1. Straight lines in |K|

Call x, y in |K| *near* if some face contains supp x ∪ supp y. For near points put

    line v x y = ((1-v) x + v y) / max_w ((1-v) x w + v y w).

The maximum is positive (for v < 1 it is at least 1-v, for v = 1 it is 1), so this is continuous in (v, x, y), and it lies in |K|. It is x at v = 0, y at v = 1, and constant if x = y. So:

- **(1a)** If f, g : Z → |K| are continuous and f z, g z are near for all z, then f ~ g, by a homotopy that is constant at every z with f z = g z.
- **(1b)** Two paths with the same ends that are near at each time are homotopic as paths.

## 2. Edges and polygons in |K|

**Edges.** For {v,w} in K let `e(v,w) t = max (trap t · δ_v) (trap (1-t) · δ_w)`, coordinate by coordinate. It is a path from δ_v to δ_w. (One of t, 1-t is ≤ 1/2, so the maximum is 1.)

- **(2a)** `e(v,v)` is constant, and `e(v,w).symm = e(w,v)`. Both are equalities.
- **(2b)** If {u,v,w} is in K, then `[e(u,v)] [e(v,w)] = [e(u,w)]`, by (1b). (Needed only for u = w, where it is `trans_symm`; so (2b) can be left out.)

**Polygons.** Let m ≥ 3 and c : ZMod m → V (or Fin m) with {c j, c (j+1)} in K for all j. For θ in `AddCircle (m : ℝ)` put

    cyc_c θ v = max over j with c j = v of trap ‖θ - j‖      (0 if there is no such j).

‖·‖ is the norm of `AddCircle`, the distance to the next multiple of m (`AddCircle.norm_eq`, `norm_coe_eq_abs_iff`).

- **(2c)** For 0 ≤ t ≤ 1: `cyc_c (j + t) = e(c j, c (j+1)) t`. Indeed ‖t‖ = t, ‖t - 1‖ = 1 - t since m ≥ 3, and all other distances are ≥ 1. So cyc_c is a continuous map to |K|.
- **(2d)** Let `ℓ_c t = cyc_c (m t)`, a loop at δ_{c 0}. Then `[ℓ_c] = [e(c 0, c 1)] [e(c 1, c 2)] ... [e(c (m-1), c 0)]`.
  *Proof.* For a continuous γ : ℝ → X let γ[a,b] be the path t ↦ γ(a + t(b-a)). Then [γ[a,b]] [γ[b,d]] = [γ[a,d]]: the two paths in ℝ with the same ends are homotopic, since ℝ is
  contractible (`SimplyConnectedSpace.paths_homotopic`), and we map them by γ (`Path.Homotopic.map`, `Path.map_trans`). Now induction, with (2c). ∎
- **(2e)** If c is injective, then cyc_c is injective, and its image is the set of all x in |K| with supp x ⊂ {c j, c (j+1)} for some j.
  *Proof.* Let x = cyc_c θ. Some j has ‖θ - j‖ ≤ 1/2, that is x(c j) = 1. For every such j write θ = j + a with |a| ≤ 1/2. Then x(c (j+1)) = max(0, 2a) and x(c (j-1)) = max(0, -2a), since
  j+1 ≠ j-1 (m ≥ 3). So a = (x(c (j+1)) - x(c (j-1)))/2, and x determines θ. Image: x with support in {c j, c (j+1)} has x(c j) = 1 or x(c (j+1)) = 1. Take θ = j + x(c (j+1))/2 in the first case and θ = j + 1 - x(c j)/2 in the second. ∎

## 3. The complexes Γ, B and L

**Γ.** Vertices `Γ₀ = Unit ⊕ S × Bool`: b, and two vertices s₁, s₂ for each letter. Faces: all subsets of {b,s₁}, {s₁,s₂}, {b,s₂}, for s in S, and of {b}. So Γ is a triangle without inside for each letter; all have the corner b.

**The vertices along a word.** For a word w define `seq w : ℕ → Γ₀` by recursion on the list:

    seq [] j = b
    seq ((s,true)  :: w) = b, s₁, s₂, then seq w         seq ((s,false) :: w) = b, s₂, s₁, then seq w

that is, seq (a :: w) (j+3) = seq w j. Then seq w 0 = b, two neighbours always form a face of Γ, and seq w j = b for j ≥ 3·length w.
Put `m_r = 3·length (rel r) + 3` and `f_r j = seq (rel r) j` for 0 ≤ j < m_r. Since f_r 0 = b and f_r (m_r - 1) = b, this is a closed polygon as in 2, and m_r ≥ 3 for the empty word, too.

**B, the blow-up.** Vertices V' = Γ₀ ⊔ {(r,j) : r in R, 1 ≤ j < m_r}. Let q : V' → Γ₀ be the identity on Γ₀ and q(r,j) = f_r j. A finite set s ⊂ V' is a face of B if q(s) is a face of Γ.
Let ι_r : ZMod m_r → V' be ι_r 0 = b and ι_r j = (r,j) for j ≠ 0. *It is injective*, q ∘ ι_r = f_r, and {ι_r j, ι_r (j+1)} is a face of B. This is the only purpose of B: the word, which may run many times through the same edges of Γ, has become an embedded polygon.

**L.** Vertices V' ⊔ R; write c_r for the vertex r in R. The faces are
- the faces of B, and
- the sets s that contain exactly one c_r, with s \ {c_r} ⊂ {ι_r j, ι_r (j+1)} for some j.

This is closed under subsets and contains all single vertices.

## 4. |Γ| is a strong deformation retract of |B|

    i : |Γ| → |B|,  i x = x on Γ₀ and 0 at all (r,j)            p : |B| → |Γ|,  (p y) γ = max over v with q v = γ of y v

- p i = 1, an equality.
- supp (i p y) ∪ supp y has the image q(supp y) under q, since q is the identity on Γ₀. So i p y and y are near, and `K v y = line v (i p y) y` is a homotopy from i p to 1.
- K is constant on the image of i, since i p i x = i x.

**The words.** Let x₀ = δ_b. Let `h_s = ℓ_c` in |Γ| for c = (b, s₁, s₂), and let a'_r = ℓ_{ι_r} in |B|, both loops at x₀.

**(4a)** *The loop a'_r is homotopic to i ∘ (wordPath h (rel r)).*
*Proof.* K gives a homotopy of loops from i p a'_r to a'_r; the ends stay at x₀ = i x₀. And p a'_r = ℓ_{f_r}, an equality, since max commutes with max. So we need [ℓ_{f_r}] = [wordPath h (rel r)] in |Γ|.
By (2d) the left side is the product of [e(f_r j, f_r (j+1))] for j = 0, ..., m_r - 1. Write `E(g, k)` for the product of [e(g j, g (j+1))] over j < k. We show by induction on w that E(seq w, 3·length w + 3) = [wordPath h w].
For [] it is a product of three constant paths. For (s,true) :: w the first three factors are [e(b,s₁)] [e(s₁,s₂)] [e(s₂,b)], and this is [h_s] by (2d) with m = 3; the rest is E(seq w, 3·length w + 3).
For (s,false) :: w the first three are [e(b,s₂)] [e(s₂,s₁)] [e(s₁,b)] = [h_s]⁻¹ by (2a). ∎

## 5. Discs attached to a space

**M(X, a).** Let X be a space with a point x₀ and a : R → Path x₀ x₀. Let M(X, a) be the quotient of X ⊔ (R × I × I) by (r,0,t) ~ a_r t, (r,1,t) ~ x₀, (r,u,0) ~ x₀, (r,u,1) ~ x₀. This is `PCRel` with X in the place of `Wedge S`. So

    PC rel = M(Wedge S, r ↦ wordPath Wedge.loop (rel r)).

Let j : X → M be the map from X and `disc r : Path (j ∘ a_r) (refl)` as in `Complex.lean`. As there: a map F : X → Y and discs d_r : Path (F ∘ a_r) (refl) give `out F d : M → Y`, and
`G ∘ out F d = out (G ∘ F) (mapDisc G d)`. The proof of `PC.homotopic_out` gives, word for word, with Φ in the place of the letters' homotopies:

**(5a)** *Let Φ : I × X → Y be a homotopy from F to F' with Φ(v, x₀) constant, and let d, d' be discs for F, F'. If for each r the path d_r is homotopic to (v ↦ Φ(v, a_r ·)) · d'_r, then out F d ~ out F' d'.*

**(5b) Lemma.** *Let f : X → X', g : X' → X with g f = 1, and K : I × X' → X' from f g to 1 with K(v, f x) = f x for all v, x. Let a_r be loops at x₀ in X and a'_r loops at f x₀ in X', and suppose a'_r is homotopic to f ∘ a_r for each r. Then M(X, a) ≃ₕ M(X', a').*

*Proof.* Choose paths η_r from a'_r to f ∘ a_r in the space of loops at f x₀. All paths below are paths in spaces of loops. Note g ∘ f ∘ a_r = a_r. Put

    F̂ = out (j' f) (η_r⁻¹ · disc'_r) : M(X,a) → M(X',a')          Ĝ = out (j g) ((g η_r) · disc_r) : M(X',a') → M(X,a).

*Ĝ F̂ ~ 1.* Both maps are j on X. On the disc r we have (g η_r)⁻¹ · (g η_r) · disc_r, and this is homotopic to disc_r. Use (5a) with constant Φ.

*F̂ Ĝ ~ 1.* On X' the maps are j' f g and j'; take Φ = j' K. It is constant at f x₀. On the disc r the first map is (f g η_r) · η_r⁻¹ · disc'_r. By (5a) it is enough that

    (f g η_r) · η_r⁻¹  ~  (v ↦ K(v, a'_r)).

The square (v, w) ↦ K(v, η_r w) has the sides (v ↦ K(v, a'_r)) and w ↦ η_r w, and on the other way w ↦ f g η_r w and v ↦ K(v, f a_r), which is constant. The two ways around the square are homotopic, since two paths in I × I with the same ends are. So (v ↦ K(v, a'_r)) · η_r ~ f g η_r. ∎

**Use.** W = Wedge S is compact. `h = Wedge.out (s ↦ h_s) : W → |Γ|` is a bijection by (2e) for m = 3:
- *onto:* each face of Γ lies in the triangle of some s or is {b};
- *injective:* a point of |Γ| other than x₀ with support in the triangle of s has s₁ or s₂ in its support, so it determines s; then (2e) gives 3t modulo 3, so t, up to t = 0 and t = 1, and both of these are the base point of W.

So h is a homeomorphism (`Continuous.homeoOfEquivCompactToT2`). Take X = W, X' = |B|, f = i h, g = h⁻¹ p, K from 4, a_r = wordPath Wedge.loop (rel r). Then g f = 1, K is constant on the image of f, and f ∘ a_r = i ∘ wordPath h (rel r) is homotopic to a'_r by (4a). So **PC rel ≃ₕ M(|B|, a')**.

## 6. M(|B|, a') is homeomorphic to |L|

**The disc.** Let D be the closed unit disc in ℂ and e(t) = exp(2πit). Put `T(u,t) = (1-u) e(t) + u`. For fixed u this is a circle that touches the unit circle at 1. T is 1 on the three sides t = 0, t = 1, u = 1, and e(t) for u = 0.
- **(6a)** 1 - |T(u,t)|² = 2u(1-u)(1 - cos 2πt). So |T| < 1 if 0 < u < 1 and 0 < t < 1.
- **(6b)** T is injective on the (u,t) with 0 ≤ u < 1, 0 < t < 1, and there T ≠ 1: u = (1 - |z|²)/(2(1 - Re z)) and e(t) = (z - u)/(1-u).
- **(6c)** T : I × I → D is onto: for z = 1 take u = 1. For z ≠ 1 the u of (6b) satisfies 0 ≤ u < 1, because (1 - |z|²) + |z-1|² = 2(1 - Re z), and |z - u| = 1 - u.

**The cone.** Let `P_r : Circle → |B|` be cyc_{ι_r} after the inverse of `AddCircle.homeomorphCircle` for the period m_r. So P_r(e(t)) = cyc_{ι_r}(m_r t) = a'_r t. For z in D with ρ = |z| let `Rad_r z` in |L| be the point

    at c_r: min(1, 2(1-ρ));      at v in V': min(1, 2ρ) · P_r(z/|z|) v;      at the other c_{r'}: 0.

For z = 0 the second line is 0. One of ρ, 1-ρ is ≥ 1/2, so the maximum is 1. The support lies in {c_r, ι_r j, ι_r (j+1)} by (2e). Continuity at 0: the second line is at most 2|z|.
- **(6d)** Rad_r is injective, and its image is the set of x in |L| with support in some {c_r, ι_r j, ι_r (j+1)}. *Proof.* Let κ = x(c_r) and μ = max of x on V'. Then ρ = (1 + μ - κ)/2 (both cases: κ = 1 and μ = 2ρ, or μ = 1 and κ = 2(1-ρ)). If μ > 0, then x/μ on V' is P_r(z/|z|), and P_r is injective. Conversely, given x, define ρ in this way, and take z = 0 if μ = 0; otherwise x/μ on V' is in the image of P_r by (2e). ∎
- **(6e)** Rad_r z has a positive coordinate at c_r exactly if |z| < 1. For |z| = 1 it is P_r(z).

**The map.** Let `Θ = out F (d_r) : M(|B|, a') → |L|` with F the extension by 0 and d_r(u, t) = Rad_r(T(u,t)). It is allowed: d_r(0,t) = P_r(e(t)) = a'_r t, and on the other three sides d_r = Rad_r(1) = δ_b.

*Θ is onto.* A point of |L| with support in V' has a support in B, so it is in the image of F. If c_r is in the support, use (6d) and (6c).

*Θ is injective.* Each point of M is the class of a point of |B|, or of some (r,u,t) with 0 < u < 1 and 0 < t < 1; the sides of the square belong to |B|. Θ of the second kind has a positive coordinate at c_r, by (6a) and (6e); Θ of the first kind has none. Two points of the first kind: F is injective. Two points of the second kind: r is the same; then T(u,t) is the same by (6d), and (u,t) by (6b).

M(|B|, a') is compact, since |B| is compact and R is finite. |L| is Hausdorff. So Θ is a homeomorphism. With 5: PC rel ≃ₕ |L|. ∎

## 7. Order of work, and what can go wrong

| Piece | Needs | Lines, guess |
|---|---|---|
| A. `line`, (1a), (1b), |K| compact | Basic | 120 |
| B. `e`, `cyc`, (2a), (2c), (2d), (2e) | A | 200 |
| C. M(X, a), `out`, (5a), (5b) | Complex | 200 |
| D. Γ, seq, B, L, i, p, K, (4a) | A, B | 200 |
| E. T, Rad, (6a)-(6e) | B | 180 |
| F. h and Θ are bijections, the end | all | 150 |

A, C and E can be written at the same time; E needs only the statement of (2e).

- *C would be shorter* if `PC` were defined as M(Wedge S, words): then `out` and `homotopic_out` are special cases. If op-burnside does not want to change a finished file, `Quot.map` in both directions gives the homeomorphism.
- *The base point.* All loops stay at x₀ and all homotopies fix it. That is why ι_r 0 = b and not a new vertex (r,0). If one takes a new vertex there, (5b) is not enough.
- *g f = 1 is an equality*, not only a homotopy. (5b) uses it twice. In Lean g ∘ f ∘ a_r = a_r is an equality of paths after a cast; state (5b) with an arbitrary y and hypotheses `f x₀ = y`, or give η_r as a map I × I → X'.
- *m ≥ 3* is used in (2c) and (2e). For m = 2 both are false.
- *Two letters s with the same Γ-vertices* cannot occur; S may be empty, then Γ is the point b, W is a point, and B is a full simplex.
- In (2d) the last factor is e(c (m-1), c 0). For f_r both ends are b, so it is constant; that is what the third b at the end of `seq` is for.
