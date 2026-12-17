/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.Chains
public import K1Injectivity.Singular.CupProductMore

/-! # Alexander–Whitney face maps and degree bookkeeping -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory

namespace K1Injectivity.Singular.AlexanderWhitney

/-! ## 1. Value lemmas for `Fin.succAbove` and the face map -/

/-- The vertex value of `Fin.succAbove k i`: it is `i` if `i < k` and `i + 1`
otherwise. This is the arithmetic content of "delete the `k`-th vertex". -/
theorem succAbove_val' (n : ℕ) (k : Fin (n + 1)) (i : Fin n) :
    (k.succAbove i : ℕ) = if i.val < k.val then i.val else i.val + 1 := by
  rcases lt_or_ge i.castSucc k with h | h
  · rw [Fin.succAbove_of_castSucc_lt k i h, Fin.val_castSucc, ite_eq_left]; exact h
  · rw [Fin.succAbove_of_le_castSucc k i h, Fin.val_succ, ite_eq_right]
    simp only [Fin.le_def, Fin.val_castSucc] at h; omega

/-- The vertex value of the face map `SimplexCategory.δ k` applied to a vertex `x`:
it deletes the `k`-th vertex, sending `x` to `x` if `x < k` and to `x + 1`
otherwise. -/
@[simp] lemma δ_toOrderHom_val {n : ℕ} (k : Fin (n + 2)) (x : Fin (n + 1)) :
    ((SimplexCategory.δ k).toOrderHom x : ℕ) = if x.val < k.val then x.val else x.val + 1 := by
  show (k.succAbove x : ℕ) = _; rw [succAbove_val']

/-! ## 2. Degree bookkeeping -/

/-- Degree arithmetic for the *left* (front) coboundary term: incrementing the
front degree `p` raises the total `(p+q)`-degree by one. Stated as `p+1+q`
(the degree of `δφ ⌣ ψ`) equals `(p+q)+1` (the degree of `δ(φ ⌣ ψ)`). -/
theorem aw_degree_left_succ (p q : ℕ) : p + 1 + q = p + q + 1 := by omega

/-- Degree arithmetic for the *right* (back) coboundary term: incrementing the
back degree `q` raises the total `(p+q)`-degree by one. Here `p+(q+1)` (the
degree of `φ ⌣ δψ`) is **definitionally** `(p+q)+1`. -/
theorem aw_degree_right_succ (p q : ℕ) : p + (q + 1) = p + q + 1 := rfl

/-- The object-level degree equality `⦋p+1+q⦌ = ⦋p+q+1⦌` in `SimplexCategory`
(propositional, not definitional). -/
theorem awDegLeft (p q : ℕ) : (⦋p + 1 + q⦌ : SimplexCategory) = ⦋p + q + 1⦌ := by
  rw [Nat.succ_add]

/-- The degree-cast isomorphism `⦋p+1+q⦌ ⟶ ⦋p+q+1⦌`, used to bridge the
`δφ ⌣ ψ` summand (degree `(p+1)+q`) with the `δ(φ ⌣ ψ)` summand (degree
`(p+q)+1`). -/
def awCastLeft (p q : ℕ) : (⦋p + 1 + q⦌ : SimplexCategory) ⟶ ⦋p + q + 1⦌ :=
  eqToHom (awDegLeft p q)

/-- The degree cast `awCastLeft` is a relabelling: it preserves vertex values. -/
@[simp] lemma awCastLeft_val (p q : ℕ) (x : Fin (p + 1 + q + 1)) :
    (((awCastLeft p q).toOrderHom x : Fin (p + q + 1 + 1)) : ℕ) = x.val := by
  rw [awCastLeft, SimplexCategory.eqToHom_toOrderHom (awDegLeft p q)]; rfl

/-! ## 3. Internal face-composition identities -/

/-- **Internal front face, `k ≤ p`.** Deleting a vertex `k ≤ p` from `σ` and then
taking the front `p`-face is the same as taking the front `(p+1)`-face of `σ` and
then deleting vertex `k` (reindexed into `⦋p⦌ ⟶ ⦋p+1⦌`), up to the degree cast. -/
theorem frontFace_comp_δ_of_le (p q : ℕ) (k : Fin (p + q + 2)) (hk : k.val ≤ p) :
    frontFace p q ≫ SimplexCategory.δ k
      = SimplexCategory.δ (⟨k.val, by omega⟩ : Fin (p + 2)) ≫ frontFace (p + 1) q
        ≫ awCastLeft p q := by
  ext x : 3; apply Fin.ext
  show ((SimplexCategory.δ k).toOrderHom ((frontFace p q).toOrderHom x) : ℕ)
     = (((awCastLeft p q).toOrderHom
          ((frontFace (p + 1) q).toOrderHom
            ((SimplexCategory.δ (⟨k.val, by omega⟩ : Fin (p + 2))).toOrderHom x))) : ℕ)
  rw [awCastLeft_val, δ_toOrderHom_val, frontFace_apply, frontFace_apply, δ_toOrderHom_val]

/-- **Internal front face, `p < k`.** Deleting a vertex `k > p` from `σ` does not
disturb the front `p`-block, so the front `p`-face of `d_k σ` equals the front
`p`-face of `σ` (now viewed inside the `(p+(q+1))`-simplex `σ`). -/
theorem frontFace_comp_δ_of_gt (p q : ℕ) (k : Fin (p + q + 2)) (hk : p < k.val) :
    frontFace p q ≫ SimplexCategory.δ k = frontFace p (q + 1) := by
  ext x : 3; apply Fin.ext
  show ((SimplexCategory.δ k).toOrderHom ((frontFace p q).toOrderHom x) : ℕ)
     = ((frontFace p (q + 1)).toOrderHom x : ℕ)
  rw [δ_toOrderHom_val]; simp only [frontFace_apply]
  have hx : x.val < p + 1 := x.isLt
  rw [ite_eq_left (by omega)]

/-- **Internal back face, `k ≤ p`.** Deleting a vertex `k ≤ p` from `σ` does not
disturb the back `q`-block (its vertices are `≥ p`), so the back `q`-face of
`d_k σ` equals the back `q`-face of `σ` with the block shifted by one
(`backFace (p+1) q`), up to the degree cast. -/
theorem backFace_comp_δ_of_le (p q : ℕ) (k : Fin (p + q + 2)) (hk : k.val ≤ p) :
    backFace p q ≫ SimplexCategory.δ k
      = backFace (p + 1) q ≫ awCastLeft p q := by
  ext x : 3; apply Fin.ext
  show ((SimplexCategory.δ k).toOrderHom ((backFace p q).toOrderHom x) : ℕ)
     = (((awCastLeft p q).toOrderHom ((backFace (p + 1) q).toOrderHom x)) : ℕ)
  rw [awCastLeft_val, δ_toOrderHom_val, backFace_apply, backFace_apply]
  rw [ite_eq_right (by have := x.isLt; omega)]; omega

/-- **Internal back face, `p < k`.** Deleting a vertex `k > p` from `σ` and then
taking the back `q`-face is the same as taking the back `q`-face of the
`(p+(q+1))`-simplex `σ` and then deleting vertex `k - p` (reindexed into
`⦋q⦌ ⟶ ⦋q+1⦌`). -/
theorem backFace_comp_δ_of_gt (p q : ℕ) (k : Fin (p + q + 2)) (hk : p < k.val) :
    backFace p q ≫ SimplexCategory.δ k
      = SimplexCategory.δ (⟨k.val - p, by have := k.isLt; omega⟩ : Fin (q + 2))
          ≫ backFace p (q + 1) := by
  ext x : 3; apply Fin.ext
  show ((SimplexCategory.δ k).toOrderHom ((backFace p q).toOrderHom x) : ℕ)
     = ((backFace p (q + 1)).toOrderHom
          ((SimplexCategory.δ (⟨k.val - p, by have := k.isLt; omega⟩ : Fin (q + 2))).toOrderHom x) : ℕ)
  rw [δ_toOrderHom_val, backFace_apply, backFace_apply, δ_toOrderHom_val]
  have hf : (⟨k.val - p, by have := k.isLt; omega⟩ : Fin (q + 2)).val = k.val - p := rfl
  rw [hf]
  have hx : x.val < q + 1 := x.isLt
  by_cases hc : x.val + p < k.val
  · rw [ite_eq_left hc, ite_eq_left (by omega)]
  · rw [ite_eq_right hc, ite_eq_right (by omega)]; omega

/-! ## 4. Endpoint identities and their cancellation -/

/-- **Front endpoint.** Deleting the *top* vertex of the front `(p+1)`-face
recovers the front `p`-face: `δ (last) ≫ frontFace (p+1) q ≫ cast = frontFace p
(q+1)`. -/
theorem aw_endpoint_front (p q : ℕ) :
    SimplexCategory.δ (Fin.last (p + 1)) ≫ frontFace (p + 1) q ≫ awCastLeft p q
      = frontFace p (q + 1) := by
  ext x : 3; apply Fin.ext
  show (((awCastLeft p q).toOrderHom
          ((frontFace (p + 1) q).toOrderHom
            ((SimplexCategory.δ (Fin.last (p + 1))).toOrderHom x))) : ℕ)
     = ((frontFace p (q + 1)).toOrderHom x : ℕ)
  rw [awCastLeft_val, frontFace_apply, δ_toOrderHom_val, frontFace_apply]
  have hx : x.val < p + 1 := x.isLt
  rw [Fin.val_last, ite_eq_left (by omega)]

/-- **Back endpoint.** Deleting the *bottom* vertex of the back `(q+1)`-face
recovers the back `q`-face (block shifted by one): `δ 0 ≫ backFace p (q+1) =
backFace (p+1) q ≫ cast`. -/
theorem aw_endpoint_back (p q : ℕ) :
    SimplexCategory.δ 0 ≫ backFace p (q + 1)
      = backFace (p + 1) q ≫ awCastLeft p q := by
  ext x : 3; apply Fin.ext
  show ((backFace p (q + 1)).toOrderHom ((SimplexCategory.δ (0 : Fin (q + 2))).toOrderHom x) : ℕ)
     = (((awCastLeft p q).toOrderHom ((backFace (p + 1) q).toOrderHom x)) : ℕ)
  rw [awCastLeft_val, backFace_apply, δ_toOrderHom_val, backFace_apply]
  simp only [Fin.val_zero]
  rw [ite_eq_right (by omega)]; omega

/-! ## 5. Simplex-level restriction corollaries -/

/-- **Simplex-level internal front face, `p < k`.** The front `p`-face of the
`k`-th boundary face of `σ` (for `k > p`) equals the front `p`-face of `σ`. -/
theorem frontSimplex_faceSimplex_of_gt (X : TopCat.{0}) (p q : ℕ) (k : Fin (p + q + 2))
    (hk : p < k.val)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    frontSimplex X p q (faceSimplex X (p + q) k σ) = frontSimplex X p (q + 1) σ := by
  unfold frontSimplex faceSimplex
  rw [← Functor.map_comp_apply, ← op_comp, frontFace_comp_δ_of_gt p q k hk]

/-- **Simplex-level internal back face, `p < k`.** The back `q`-face of the `k`-th
boundary face of `σ` (for `k > p`) equals the `(k-p)`-th boundary face of the
back `(q+1)`-face of `σ`. -/
theorem backSimplex_faceSimplex_of_gt (X : TopCat.{0}) (p q : ℕ) (k : Fin (p + q + 2))
    (hk : p < k.val)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    backSimplex X p q (faceSimplex X (p + q) k σ)
      = faceSimplex X q (⟨k.val - p, by have := k.isLt; omega⟩ : Fin (q + 2))
          (backSimplex X p (q + 1) σ) := by
  unfold backSimplex faceSimplex
  rw [← Functor.map_comp_apply, ← op_comp, backFace_comp_δ_of_gt p q k hk,
    op_comp, Functor.map_comp_apply]

end K1Injectivity.Singular.AlexanderWhitney
