/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.CoreCircle

/-!
# The coordinates for the product of a circle and a sphere

Let `S` be a fan in which the rays of the pairs are unit vectors, with at least four more coordinates
(`Fan.lean` constructs it for every finite graph).

* `pairForm`: the linear function with the values `1` and `-1` on the two rays of each pair.
* `Sphere.exists_circle_side`: for this function the conical space of `FanCone.lean` is an open piece
  of `Circle × S`, where `S` is the unit sphere of a Euclidean space.  The core is the graph of a given
  map to the circle, over an embedding of the complex in `S`.  Two of the free coordinates are zero on
  the core, and at a point of `S` outside of it.

The number of coordinates is not the smallest possible one.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology

noncomputable section

/-! ## 1. Two linear functions as coordinates -/

/-- Two independent linear functions are the last two coordinates of a linear isomorphism to
`(ℝ ^ n × ℝ) × ℝ`. -/
theorem exists_split {Z : Type} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [ContinuousSMul ℝ Z] [T2Space Z] [FiniteDimensional ℝ Z] {n : ℕ}
    (hn : Module.finrank ℝ Z = n + 2) {φ η : Z →ₗ[ℝ] ℝ} {p q : Z} (h₁ : φ p = 1) (h₂ : η p = 0)
    (h₃ : φ q = 0) (h₄ : η q = 1) :
    ∃ A : Z ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ, ∀ z, (A z).1.2 = η z ∧ (A z).2 = φ z := by
  obtain ⟨F, hF⟩ : ∃ F : Submodule ℝ Z, F = LinearMap.ker φ ⊓ LinearMap.ker η := ⟨_, rfl⟩
  have mem : ∀ z, z ∈ F ↔ φ z = 0 ∧ η z = 0 := fun z ↦ by
    rw [hF]
    exact Submodule.mem_inf
  have h5 : ∀ z, z - φ z • p - η z • q ∈ F := fun z ↦ (mem _).2 ⟨by
    simp only [map_sub, map_smul, h₁, h₃, smul_eq_mul, mul_one, mul_zero, sub_self], by
    simp only [map_sub, map_smul, h₂, h₄, smul_eq_mul, mul_one, mul_zero, sub_zero, sub_self]⟩
  let B : Z ≃ₗ[ℝ] (F × ℝ) × ℝ :=
    { toFun := fun z ↦ ((⟨z - φ z • p - η z • q, h5 z⟩, η z), φ z)
      map_add' := fun x y ↦ by
        refine Prod.ext (Prod.ext (Subtype.ext ?_) (map_add η x y)) (map_add φ x y)
        change x + y - φ (x + y) • p - η (x + y) • q =
          (x - φ x • p - η x • q) + (y - φ y • p - η y • q)
        rw [map_add, map_add, add_smul, add_smul]
        abel
      map_smul' := fun a x ↦ by
        refine Prod.ext (Prod.ext (Subtype.ext ?_) (map_smul η a x)) (map_smul φ a x)
        change a • x - φ (a • x) • p - η (a • x) • q = a • (x - φ x • p - η x • q)
        rw [map_smul, map_smul, smul_sub, smul_sub, smul_assoc, smul_assoc]
      invFun := fun w ↦ (w.1.1 : Z) + w.2 • p + w.1.2 • q
      left_inv := fun z ↦ by
        change z - φ z • p - η z • q + φ z • p + η z • q = z
        abel
      right_inv := fun w ↦ by
        have a₁ : φ (w.1.1 : Z) = 0 := ((mem _).1 w.1.1.2).1
        have a₂ : η (w.1.1 : Z) = 0 := ((mem _).1 w.1.1.2).2
        have b₁ : φ ((w.1.1 : Z) + w.2 • p + w.1.2 • q) = w.2 := by
          simp only [map_add, map_smul, a₁, h₁, h₃, smul_eq_mul, mul_one, mul_zero, zero_add,
            add_zero]
        have b₂ : η ((w.1.1 : Z) + w.2 • p + w.1.2 • q) = w.1.2 := by
          simp only [map_add, map_smul, a₂, h₂, h₄, smul_eq_mul, mul_one, mul_zero, zero_add]
        refine Prod.ext (Prod.ext (Subtype.ext ?_) b₂) b₁
        change (w.1.1 : Z) + w.2 • p + w.1.2 • q - φ ((w.1.1 : Z) + w.2 • p + w.1.2 • q) • p -
          η ((w.1.1 : Z) + w.2 • p + w.1.2 • q) • q = w.1.1
        rw [b₁, b₂]
        abel }
  have h6 : Module.finrank ℝ F = n := by
    have h7 := B.finrank_eq
    rw [hn, Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h7
    omega
  let C : F ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofFinrankEq _ _ (h6.trans finrank_euclideanSpace_fin.symm)
  haveI : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin n) × ℝ) := Prod.continuousSMul
  haveI : ContinuousSMul ℝ ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) := Prod.continuousSMul
  exact ⟨(B.trans ((C.prodCongr (LinearEquiv.refl ℝ ℝ)).prodCongr
    (LinearEquiv.refl ℝ ℝ))).toContinuousLinearEquiv, fun _ ↦ ⟨rfl, rfl⟩⟩

/-! ## 2. The linear function on the space of the fan -/

section PairForm

variable (V : Type) [Fintype V] (k : ℕ)

/-- The sum over all pairs of the difference of the two coordinates. -/
def pairForm : ((V × Bool) ⊕ Fin k → ℝ) →ₗ[ℝ] ℝ :=
  ∑ y : V, ((LinearMap.proj (Sum.inl (y, true)) : ((V × Bool) ⊕ Fin k → ℝ) →ₗ[ℝ] ℝ) -
    (LinearMap.proj (Sum.inl (y, false)) : ((V × Bool) ⊕ Fin k → ℝ) →ₗ[ℝ] ℝ))

theorem pairForm_apply (z : (V × Bool) ⊕ Fin k → ℝ) :
    pairForm V k z = ∑ y : V, (z (Sum.inl (y, true)) - z (Sum.inl (y, false))) := by
  unfold pairForm
  rw [LinearMap.sum_apply]
  rfl

variable {V k} [DecidableEq V]

theorem pairForm_true (y : V) : pairForm V k (Pi.single (Sum.inl (y, true)) 1) = 1 := by
  rw [pairForm_apply, Finset.sum_eq_single y]
  · simp
  · intro y' _ h
    simp [h]
  · exact fun h ↦ absurd (Finset.mem_univ y) h

theorem pairForm_false (y : V) : pairForm V k (Pi.single (Sum.inl (y, false)) 1) = -1 := by
  rw [pairForm_apply, Finset.sum_eq_single y]
  · simp
  · intro y' _ h
    simp [h]
  · exact fun h ↦ absurd (Finset.mem_univ y) h

theorem pairForm_inr (t : Fin k) : pairForm V k (Pi.single (Sum.inr t) 1) = 0 := by
  rw [pairForm_apply]
  exact Finset.sum_eq_zero fun y _ ↦ by simp

end PairForm

/-! ## 3. The theorem -/

namespace Sphere

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {V₁ : Set V} {k : ℕ}

omit [Fintype V] in
theorem IsUnit.apply_inr {S : Sphere G ((V × Bool) ⊕ Fin k)} (hS : S.IsUnit) (a : V × Bool)
    (t : Fin k) : S.w (S.ι a) (Sum.inr t) = 0 := by
  rw [hS a, Pi.single_apply]
  exact if_neg Sum.inr_ne_inl

theorem IsUnit.pairForm_eq {S : Sphere G ((V × Bool) ⊕ Fin k)} (hS : S.IsUnit) (y : V) :
    pairForm V k (S.w (S.ι (y, true))) = 1 ∧ pairForm V k (S.w (S.ι (y, false))) = -1 := by
  rw [hS, hS]
  exact ⟨pairForm_true y, pairForm_false y⟩

/-- The two values on a pair are opposite. -/
theorem IsUnit.pairForm_add {S : Sphere G ((V × Bool) ⊕ Fin k)} (hS : S.IsUnit) (V₁ : Set V) :
    ∀ y ∈ V₁, pairForm V k (S.w (S.ι (y, true))) + pairForm V k (S.w (S.ι (y, false))) = 0 :=
  fun y _ ↦ by rw [(hS.pairForm_eq y).1, (hS.pairForm_eq y).2, add_neg_cancel]

/-- **The conical space in `Circle × S`.**  The core is the graph of `c` over an embedding `j` of the
complex in the sphere `S`.  Two independent linear functions `f` and `g` are zero on `j`, and also at a
point `s` of the sphere outside of the image of `j`. -/
theorem exists_circle_side {m : ℕ} {S : Sphere G ((V × Bool) ⊕ Fin (m + 4))} (hS : S.IsUnit)
    (hne : V₁.Nonempty) {c : Realization (G.induce V₁) → Circle} (hc : Continuous c) :
    ∃ (j : Realization (G.induce V₁) →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card V + m + 2))) 1)
      (i : S.CoreNbhd V₁ (pairForm V (m + 4)) → Circle ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card V + m + 2))) 1),
      IsEmbedding j ∧ IsOpenEmbedding i ∧
      (∀ ξ, i (S.coreMap (hS.pairForm_add V₁) ξ) = (c ξ, j ξ)) ∧
      ∃ (f g : EuclideanSpace ℝ (Fin (2 * Fintype.card V + m + 2)) →L[ℝ] ℝ)
        (u v : EuclideanSpace ℝ (Fin (2 * Fintype.card V + m + 2)))
        (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card V + m + 2))) 1),
        f u = 1 ∧ f v = 0 ∧ g u = 0 ∧ g v = 1 ∧ (∀ ξ, f (j ξ) = 0 ∧ g (j ξ) = 0) ∧
          f s = 0 ∧ g s = 0 ∧ s ∉ range j := by
  -- four free coordinates
  obtain ⟨e, he⟩ : ∃ e : Fin 4 → Fin (m + 4), Function.Injective e :=
    ⟨_, Fin.castLE_injective (Nat.le_add_left 4 m)⟩
  have s1 : ∀ a b : Fin 4, (Pi.single (Sum.inr (e a)) 1 : (V × Bool) ⊕ Fin (m + 4) → ℝ)
      (Sum.inr (e b)) = if b = a then 1 else 0 := fun a b ↦ by
    rw [Pi.single_apply]
    exact if_congr (Sum.inr_injective.comp he).eq_iff rfl rfl
  have hn : Module.finrank ℝ ((V × Bool) ⊕ Fin (m + 4) → ℝ) =
      2 * Fintype.card V + m + 2 + 2 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
    ring
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨A, hA⟩ := exists_split hn (φ := pairForm V (m + 4))
    (η := LinearMap.proj (Sum.inr (e 0))) (p := Pi.single (Sum.inl (y₀, true)) 1)
    (q := Pi.single (Sum.inr (e 0)) 1) (pairForm_true y₀)
    (by
      change (Pi.single (Sum.inl (y₀, true)) 1 : (V × Bool) ⊕ Fin (m + 4) → ℝ)
        (Sum.inr (e 0)) = 0
      rw [Pi.single_apply]
      exact if_neg Sum.inr_ne_inl)
    (pairForm_inr (e 0)) ((s1 0 0).trans (if_pos rfl))
  have hη : ∀ y ∈ V₁, (A (S.w (S.ι (y, true)))).1.2 + (A (S.w (S.ι (y, false)))).1.2 = 0 :=
    fun y _ ↦ by
      rw [(hA (S.w (S.ι (y, true)))).1, (hA (S.w (S.ι (y, false)))).1]
      change S.w (S.ι (y, true)) (Sum.inr (e 0)) + S.w (S.ι (y, false)) (Sum.inr (e 0)) = 0
      rw [hS.apply_inr, hS.apply_inr, add_zero]
  obtain ⟨j, i, hj, hi, hij, hja⟩ := S.exists_conical_circle (fun z ↦ (hA z).2)
    (hS.pairForm_add V₁) ⟨y₀, hy₀⟩ hη hc
  -- the free coordinates as linear functions on the Euclidean space
  let L : EuclideanSpace ℝ (Fin (2 * Fintype.card V + m + 2)) →L[ℝ]
      ((V × Bool) ⊕ Fin (m + 4) → ℝ) :=
    (A.symm : _ →L[ℝ] ((V × Bool) ⊕ Fin (m + 4) → ℝ)).comp
      ((ContinuousLinearMap.inl ℝ _ ℝ).comp (ContinuousLinearMap.inl ℝ _ ℝ))
  let f : Fin 4 → EuclideanSpace ℝ (Fin (2 * Fintype.card V + m + 2)) →L[ℝ] ℝ := fun b ↦
    (ContinuousLinearMap.proj (Sum.inr (e b)) : ((V × Bool) ⊕ Fin (m + 4) → ℝ) →L[ℝ] ℝ).comp L
  let u : Fin 4 → EuclideanSpace ℝ (Fin (2 * Fintype.card V + m + 2)) := fun a ↦
    (A (Pi.single (Sum.inr (e a)) 1)).1.1
  have f1 : ∀ a b, a ≠ 0 → f b (u a) = if b = a then 1 else 0 := fun a b h ↦ by
    have h1 : L (u a) = Pi.single (Sum.inr (e a)) 1 := by
      change A.symm (((A (Pi.single (Sum.inr (e a)) 1)).1.1, 0), 0) = _
      refine A.symm_apply_eq.2 (Prod.ext (Prod.ext rfl ?_) ?_)
      · exact ((hA _).1.trans ((s1 a 0).trans (if_neg h.symm))).symm
      · exact ((hA _).2.trans (pairForm_inr (e a))).symm
    change L (u a) (Sum.inr (e b)) = _
    rw [h1]
    exact s1 a b
  have f2 : ∀ b ξ, f b (j ξ) = 0 := fun b ξ ↦ by
    obtain ⟨a, -, ha⟩ := hja ξ
    have h1 : L (j ξ) = a • S.toFan (S.doubled V₁ ξ.1) := by
      change A.symm (((j ξ : EuclideanSpace ℝ (Fin (2 * Fintype.card V + m + 2))), 0), 0) = _
      rw [ha, ← map_smul A]
      exact A.symm_apply_apply _
    have h2 := S.apply_toFan_corePart (V₁ := V₁) (φ := LinearMap.proj (Sum.inr (e b)))
      (fun y _ ↦ by
        change S.w (S.ι (y, true)) (Sum.inr (e b)) + S.w (S.ι (y, false)) (Sum.inr (e b)) = 0
        rw [hS.apply_inr, hS.apply_inr, add_zero]) (S.doubled V₁ ξ.1)
    rw [S.corePart_doubled V₁] at h2
    change L (j ξ) (Sum.inr (e b)) = 0
    rw [h1]
    exact mul_eq_zero_of_right a h2
  have h3 : f 3 (u 3) = 1 := (f1 3 3 (by decide)).trans (if_pos rfl)
  have h4 : u 3 ≠ 0 := fun h ↦ by
    rw [h, map_zero] at h3
    exact zero_ne_one h3
  have h5 : ∀ b, b ≠ 3 → f b (‖u 3‖⁻¹ • u 3) = 0 := fun b h ↦ by
    rw [map_smul, f1 3 b (by decide), if_neg h, smul_zero]
  refine ⟨j, i, hj, hi, hij, f 1, f 2, u 1, u 2, ⟨_, normalized_mem h4⟩,
    (f1 1 1 (by decide)).trans (if_pos rfl), (f1 2 1 (by decide)).trans (if_neg (by decide)),
    (f1 1 2 (by decide)).trans (if_neg (by decide)), (f1 2 2 (by decide)).trans (if_pos rfl),
    fun ξ ↦ ⟨f2 1 ξ, f2 2 ξ⟩, h5 1 (by decide), h5 2 (by decide), ?_⟩
  rintro ⟨ξ, h⟩
  have h6 := f2 3 ξ
  rw [h] at h6
  change f 3 (‖u 3‖⁻¹ • u 3) = 0 at h6
  rw [map_smul, h3, smul_eq_mul, mul_one] at h6
  exact inv_ne_zero (norm_ne_zero_iff.2 h4) h6

end Sphere

end

end AsphericalHopfQuestion.Aspherical
