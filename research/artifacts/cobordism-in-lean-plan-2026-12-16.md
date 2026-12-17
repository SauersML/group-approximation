# The cobordism hypothesis in Lean: plan

Goal: for every n, the space of symmetric monoidal functors from the framed bordism (∞,n)-category to C is the space of fully dualizable
objects of C, by F ↦ F(point). This is the plan from before the Lean files; what exists now is in `GroupApproximation/Cobordism/`. Nothing here is a claim that the hypothesis is proved. State of the sources: 16 December 2026.

## 1. What exists
**Mathlib** (commit a04ee16d). Present: simplicial sets, horns, Kan complexes, quasicategories, nerves, lifting properties, the general theory of
model categories; duals in ordinary monoidal categories; smooth manifolds, immersions, submersions, smooth embeddings (no composition lemma yet).
Absent: the Quillen model structure on simplicial sets (cofibrations and fibrations are defined, the rest is marked TODO), Segal and complete Segal
spaces, symmetric monoidal ∞-categories, (∞,n)-categories, collars, transversality, bordisms (only closed singular manifolds).
**Elsewhere.** J. Riou's `topcat-model-category` treats the model structures on simplicial sets and spaces (GitHub shows no licence, so
nothing may be copied). `qinz1yang/differential-geometry` (Apache 2.0) has files on collars, Ehresmann's theorem and h-cobordisms; not checked for
gaps. A GitHub code search finds no Lean file with "cobordism hypothesis" or "fully dualizable".

## 2. The model
Presheaves of simplicial sets on Γ × Δⁿ, as in Grady and Pavlov (arXiv:2111.01095, §2.1, there with an extra smooth factor). A symmetric
monoidal (∞,n)-category is an injectively fibrant presheaf with Segal's Γ-condition, the Segal condition and completeness in each direction,
and constancy after a zero. Why this one:
- "Injectively fibrant" is a lifting property, so the statement needs no model structure. Every presheaf is cofibrant, so Hom(X × Δˡ, C) already is
  the right mapping space.
- C is complete and Segal, so mapping the uncompleted bordism presheaf into C gives the same space. The statement needs no completion of Bord,
  and does not even need the theorem that Bord is Segal.
- Fully dualizable: x lies in a family of k-morphisms (0 ≤ k < n) in which every member has both adjoints (for objects: a dual), with the adjoints
  again in the family, and the units and counits too as long as their dimension is below n. The adjunction equations are written with explicit
  simplices.

## 3. The framed bordisms
An l-simplex in degree (⟨m⟩; k₁,…,kₙ) is:
- a subset M of ℝ^∞ × ℝⁿ × Δˡₑ (Δˡₑ the affine simplex, no corners), coloured by {1,…,m}, inside some ℝᴺ × ℝⁿ × Δˡₑ, proper over ℝⁿ × Δˡₑ;
- near each of its points the zero set of a smooth F with values in ℝᴺ whose derivative along ℝᴺ × ℝⁿ is onto (so M is a smooth family of n-manifolds);
- a framing: n smooth vector fields that form a basis of the kernel of that derivative;
- smooth cut points tⁱ₀ ≤ … ≤ tⁱ_{kᵢ} on Δˡₑ for each direction i;
- the condition: wherever xᵢ = tⁱⱼ, the projection of M to the coordinates i,…,n is a submersion. With a framing this is linear algebra.

All structure maps only reindex or compose, so functoriality is short. No charts, no gluing, no manifolds with corners.
**Credit.** The idea is Lurie's (arXiv:0905.0465). The last condition is the correction by Calaque and Scheimbauer (arXiv:1509.08906, Def. 5.1 and 5.6,
framings Def. 9.10, Γ-structure Def. 7.1); Lurie's weaker condition fails constancy (their Example 6.8). Cut points instead of intervals: their §6.2.3,
and Schommer-Pries (arXiv:1712.08029, Def. 5.8, with a cylinder condition). Families over affine simplices go back to
Galatius, Madsen, Tillmann and Weiss.
**Cut points and intervals.** Calaque and Scheimbauer say that the two give equivalent answers, but leave the details to the reader. A proof is written out in
`research/artifacts/cobordism-cut-points-and-intervals-2026-12-17.md`.

## 4. Size, honestly
**The statement for all n: about 700 lines**, plus 300 for the checks. This is doable now.
**The whole proof: about 90,000 to 200,000 lines**, an estimate by comparison that may be off by a factor of two or three:

| Part | Lines |
|---|---|
| homotopy theory of these presheaves | 15,000–30,000 |
| Bord is a symmetric monoidal (∞,n)-category | 15,000–30,000 |
| calculus of adjoints and duals | 20,000–50,000 |
| handles in families (framed functions or a replacement) | 30,000–60,000 |
| the induction over handles | 10,000–30,000 |

For comparison, Riou's repository is 1.6 MB of Lean, by size roughly 35,000 lines, for the model structures alone. That is more than we can do soon, and lines are not
the only reason: Lean needs a written proof with every step, and none is generally accepted. Lurie's is an outline, Ayala and Francis is conditional,
Grady and Pavlov is a preprint as far as we could see.

**The largest honest part experts would want:** the exact statement for all n; the theorem that Bord is a symmetric monoidal (∞,n)-category, for all n;
and the complete proof for n = 1 (on paper: Harpaz, arXiv:1210.0229). All of it is needed for the full proof anyway.

## 5. Order of work, with checks against empty definitions
1. Presheaves, mapping space, symmetric monoidal (∞,n)-categories. Check: the monoids ℕ and ℤ, seen as discrete examples, satisfy all conditions.
2. Fully dualizable. Check: n = 0 gives every object; n = 1 gives exactly the objects with a dual; in ℕ only 0, in ℤ everything.
3. Bordisms. Check: the point is an object; the parabola x = −v² with cuts −1 and 1 is the evaluation, two points to nothing; with a cut at 0 it is
   rejected.
4. The statement, read by an independent reader before any proof is written.
5. The case n = 0 with proof: finite subsets of ℝ^∞ are the free symmetric monoidal ∞-groupoid on one point.
