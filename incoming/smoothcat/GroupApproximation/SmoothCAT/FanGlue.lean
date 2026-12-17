import GroupApproximation.SmoothCAT.FanJoin
import GroupApproximation.SmoothCAT.Links
import GroupApproximation.SmoothCAT.Subdivision

/-!
# The special subdivision inside the fan

The rays of `C₃ K` on the hyperplane that lie in a common simplex with a vertex of `K` are the
vertices `Mixed K` of the thickening. Here these coordinates are replaced by the coordinates of the
special subdivision (`glue`); all other coordinates stay as they are. The result `coneR K` is a
union of faces, and `toFan K` is a linear bijection from it to `ℝ⁶`.

The function `height K` is `lam` in these coordinates. It is zero on the rays that belong to `K` and
to the special subdivision, and the other rays of a simplex with a vertex of `K` lie on one side
(`abs_height`, `ray_pos`).
-/

namespace SmoothCAT

namespace Fan

open Thicken

set_option linter.unusedSectionVars false

/-! ### The special subdivision, for cones -/

theorem isConeOfFaces_cone {R : Type*} (S : Cx R) : IsConeOfFaces S.cone where
  nonneg _ hx := hx.1
  mono x hx y hy h := by
    refine ⟨hy, ?_⟩
    rcases hx.2 with e | ⟨s, hs, hsx⟩
    · left
      funext u
      by_contra h'
      exact h u h' (congrFun e u)
    · exact Or.inr ⟨s, hs, fun u hu => hsx u (h u hu)⟩

section Special

variable {I : Type} [Fintype I] {Y : Cx I}

theorem toY_injOn_cone (hY : ∀ s ∈ Y.faces, s.card ≤ 4) :
    Set.InjOn (Sub.toY Y) (Sub.sub Y).cone := by
  have : Fact (∀ s ∈ Y.faces, s.card ≤ 4) := ⟨hY⟩
  intro x hx x' hx' h
  have hs : ∑ a, x a = ∑ a, x' a := by rw [← Sub.sum_toY x, h, Sub.sum_toY x']
  have e0 : ∑ a : Sub.Vtx Y, (0 : Sub.Vtx Y → ℝ) a = 0 := Finset.sum_const_zero
  by_cases h0 : x = 0
  · by_cases h0' : x' = 0
    · rw [h0, h0']
    · have h1 := (Links.unit_mem hx' h0').1
      rw [← hs, h0, e0] at h1
      exact (lt_irrefl _ h1).elim
  · by_cases h0' : x' = 0
    · have h1 := (Links.unit_mem hx h0).1
      rw [hs, h0', e0] at h1
      exact (lt_irrefl _ h1).elim
    · obtain ⟨hp, hu⟩ := Links.unit_mem hx h0
      have hu' := (Links.unit_mem hx' h0').2
      rw [← hs] at hu'
      have e : Sub.toY Y ((∑ a, x a)⁻¹ • x) = Sub.toY Y ((∑ a, x a)⁻¹ • x') := by
        rw [map_smul, map_smul, h]
      have e' : (∑ a, x a)⁻¹ • x = (∑ a, x a)⁻¹ • x' := Sub.toY_injOn hY hu hu' e
      rw [← smul_inv_smul₀ hp.ne' x, e', smul_inv_smul₀ hp.ne' x']

theorem exists_toY (hY : ∀ s ∈ Y.faces, s.card ≤ 4) {y : I → ℝ} (hy : y ∈ Y.cone) :
    ∃ x ∈ (Sub.sub Y).cone, Sub.toY Y x = y := by
  by_cases h0 : y = 0
  · exact ⟨0, ⟨fun _ => le_rfl, Or.inl rfl⟩, by rw [h0, map_zero]⟩
  obtain ⟨hp, hu⟩ := Links.unit_mem hy h0
  obtain ⟨x, hx, e⟩ := Sub.toY_surjOn hY hu
  refine ⟨(∑ i, y i) • x, ⟨fun a => mul_nonneg hp.le (hx.1 a), Or.inr ?_⟩, ?_⟩
  · obtain ⟨t, ht, h⟩ := hx.2.2
    refine ⟨t, ht, fun a ha => h a fun h' => ha ?_⟩
    show (∑ i, y i) * x a = 0
    rw [h', mul_zero]
  · rw [map_smul, e, smul_inv_smul₀ hp.ne']

end Special

/-! ### The new coordinates -/

/-- A linear map is the sum of its values on the basis vectors. -/
theorem map_eq_sum_unitVec {R E : Type*} [Fintype R] [DecidableEq R] [AddCommGroup E] [Module ℝ E]
    (T : (R → ℝ) →ₗ[ℝ] E) (x : R → ℝ) : T x = ∑ r, x r • T (unitVec r) :=
  LinearMap.pi_apply_eq_sum_univ T x

section Glue

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The complex of all vertices of the thickening. -/
abbrev Yc (K : Cx (Fin 3 × A)) : Cx (Mixed K) := unionCx (around K)

/-- The vertices of the special subdivision of the thickening. -/
abbrev Wt (K : Cx (Fin 3 × A)) : Type := Sub.Vtx (Yc K)

/-- The complexes that belong to the vertices of `K`. -/
noncomputable abbrev thick (K : Cx (Fin 3 × A)) : Fin 3 × A → Cx (Wt K) :=
  subdivide (around K) (Sub.sub (Yc K)) fun a => Sub.car a.1

/-- The names of the rays. The third kind consists of the rays that do not belong to `K` or to the
thickening. -/
abbrev Rays (K : Cx (Fin 3 × A)) : Type :=
  ((Fin 3 × A) ⊕ Wt K) ⊕ Finset ((Fin 3 × A) ⊕ Finset (Big A))

/-- The coordinates at the vertices of the thickening, from those of the special subdivision. -/
noncomputable def mid (K : Cx (Fin 3 × A)) :
    (Rays K → ℝ) →ₗ[ℝ] (Finset ((Fin 3 × A) ⊕ Finset (Big A)) → ℝ) :=
  Function.ExtendByZero.linearMap ℝ (mray : Mixed K → _) ∘ₗ Sub.toY (Yc K) ∘ₗ
    LinearMap.funLeft ℝ ℝ fun a => Sum.inl (Sum.inr a)

/-- The linear map from the new coordinates to those of the second subdivision. -/
noncomputable def glue (K : Cx (Fin 3 × A)) :
    (Rays K → ℝ) →ₗ[ℝ] ((Fin 3 × A) ⊕ Finset ((Fin 3 × A) ⊕ Finset (Big A)) → ℝ) :=
  LinearMap.pi (Sum.elim (fun v => LinearMap.proj (Sum.inl (Sum.inl v)))
    (fun τ => LinearMap.proj (Sum.inr τ) + LinearMap.proj τ ∘ₗ mid K) :
      (Fin 3 × A) ⊕ Finset ((Fin 3 × A) ⊕ Finset (Big A)) → ((Rays K → ℝ) →ₗ[ℝ] ℝ))

variable {K : Cx (Fin 3 × A)}

theorem glue_inl (x : Rays K → ℝ) (v : Fin 3 × A) :
    glue K x (Sum.inl v) = x (Sum.inl (Sum.inl v)) := rfl

theorem glue_inr (x : Rays K → ℝ) (τ : Finset ((Fin 3 × A) ⊕ Finset (Big A))) :
    glue K x (Sum.inr τ) = x (Sum.inr τ) + Function.extend (mray : Mixed K → _)
      (Sub.toY (Yc K) fun a => x (Sum.inl (Sum.inr a))) 0 τ := rfl

theorem glue_mray (x : Rays K → ℝ) (i : Mixed K) :
    glue K x (Sum.inr (mray i)) =
      x (Sum.inr (mray i)) + Sub.toY (Yc K) (fun a => x (Sum.inl (Sum.inr a))) i := by
  rw [glue_inr, mray_injective.extend_apply]

theorem glue_of_ne (x : Rays K → ℝ) {τ : Finset ((Fin 3 × A) ⊕ Finset (Big A))}
    (h : ¬∃ i : Mixed K, mray i = τ) : glue K x (Sum.inr τ) = x (Sum.inr τ) := by
  rw [glue_inr, Function.extend_apply' _ _ _ h]
  exact add_zero _

theorem glue_nonneg {x : Rays K → ℝ} (hx : ∀ r, 0 ≤ x r) (k) : 0 ≤ glue K x k := by
  rcases k with v | τ
  · exact hx (Sum.inl (Sum.inl v))
  · by_cases h : ∃ i : Mixed K, mray i = τ
    · obtain ⟨i, rfl⟩ := h
      rw [glue_mray]
      exact add_nonneg (hx _)
        (Sub.toY_nonneg (Y := Yc K) (x := fun a => x (Sum.inl (Sum.inr a)))
          (fun a => hx (Sum.inl (Sum.inr a))) i)
    · rw [glue_of_ne x h]
      exact hx _

theorem glue_ne_zero_mono {x y : Rays K → ℝ} (hx : ∀ r, 0 ≤ x r) (hy : ∀ r, 0 ≤ y r)
    (h : ∀ r, y r ≠ 0 → x r ≠ 0) (k) (hk : glue K y k ≠ 0) : glue K x k ≠ 0 := by
  rcases k with v | τ
  · exact h (Sum.inl (Sum.inl v)) hk
  by_cases hτ : ∃ i : Mixed K, mray i = τ
  · obtain ⟨i, rfl⟩ := hτ
    rw [glue_mray] at hk ⊢
    have h1 := hx (Sum.inr (mray i))
    have h2 := Sub.toY_nonneg (Y := Yc K) (x := fun a => x (Sum.inl (Sum.inr a)))
      (fun a => hx (Sum.inl (Sum.inr a))) i
    by_cases h3 : y (Sum.inr (mray i)) = 0
    · rw [h3, zero_add] at hk
      obtain ⟨a, h4, h5⟩ := (Sub.toY_ne_zero (Y := Yc K) (x := fun a => y (Sum.inl (Sum.inr a)))
        (fun a => hy (Sum.inl (Sum.inr a))) i).1 hk
      have h6 := (Sub.toY_ne_zero (Y := Yc K) (x := fun a => x (Sum.inl (Sum.inr a)))
        (fun a => hx (Sum.inl (Sum.inr a))) i).2 ⟨a, h (Sum.inl (Sum.inr a)) h4, h5⟩
      exact (add_pos_of_nonneg_of_pos h1 (lt_of_le_of_ne h2 h6.symm)).ne'
    · exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne h1 (h _ h3).symm) h2).ne'
  · rw [glue_of_ne y hτ] at hk
    rw [glue_of_ne x hτ]
    exact h _ hk

/-- The cone over the complex of all rays. -/
def coneR (K : Cx (Fin 3 × A)) : Set (Rays K → ℝ) :=
  {x | (∀ r, 0 ≤ x r) ∧ (∀ i : Mixed K, x (Sum.inr (mray i)) = 0) ∧
    (fun a => x (Sum.inl (Sum.inr a))) ∈ (Sub.sub (Yc K)).cone ∧ glue K x ∈ C₃ K}

theorem isConeOfFaces_coneR : IsConeOfFaces (coneR K) where
  nonneg _ hx := hx.1
  mono x hx y hy h := by
    refine ⟨hy, fun i => ?_, ?_, ?_⟩
    · by_contra h'
      exact h _ h' (hx.2.1 i)
    · exact (isConeOfFaces_cone _).mono _ hx.2.2.1 _ (fun a => hy _) fun a ha => h _ ha
    · exact (isConeOfFaces_chainCone _ _ _ _).mono _ hx.2.2.2 _ (glue_nonneg hy)
        (glue_ne_zero_mono hx.1 hy h)

theorem glue_injOn (hY : ∀ s ∈ (Yc K).faces, s.card ≤ 4) : Set.InjOn (glue K) (coneR K) := by
  intro x hx x' hx' h
  have h2 : (fun a => x (Sum.inl (Sum.inr a))) = fun a => x' (Sum.inl (Sum.inr a)) := by
    refine toY_injOn_cone hY hx.2.2.1 hx'.2.2.1 (funext fun i => ?_)
    have e := congrFun h (Sum.inr (mray i))
    rw [glue_mray, glue_mray, hx.2.1, hx'.2.1, zero_add, zero_add] at e
    exact e
  funext r
  rcases r with (v | a) | τ
  · exact congrFun h (Sum.inl v)
  · exact congrFun h2 a
  · by_cases hτ : ∃ i : Mixed K, mray i = τ
    · obtain ⟨i, rfl⟩ := hτ
      rw [hx.2.1, hx'.2.1]
    · have e := congrFun h (Sum.inr τ)
      rw [glue_of_ne x hτ, glue_of_ne x' hτ] at e
      exact e

/-- The mixed simplices of a chain have a common vertex in `K`. -/
theorem exists_mem_around {t : Finset (Mixed K)} (hn : t.Nonempty)
    (hc : ∀ i ∈ t, ∀ j ∈ t, i.1 ⊆ j.1 ∨ j.1 ⊆ i.1) : ∃ v, t ∈ (around K v).faces := by
  obtain ⟨i, hi, hmin⟩ := t.exists_min_image (fun i => i.1.card) hn
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces i.2.left).1
  refine ⟨v, mem_around.2 ⟨hn, fun j hj => ?_, hc⟩⟩
  have h : i.1 ⊆ j.1 := by
    rcases hc i hi j hj with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmin j hj)).ge
  exact h (Finset.mem_toLeft.1 hv)

theorem exists_glue (hY : ∀ s ∈ (Yc K).faces, s.card ≤ 4) {y} (hy : y ∈ C₃ K) :
    ∃ x ∈ coneR K, glue K x = y := by
  classical
  have hz : (fun i : Mixed K => y (Sum.inr (mray i))) ∈ (Yc K).cone := by
    refine ⟨fun i => hy.1 _, ?_⟩
    obtain ⟨t, ht⟩ : ∃ t : Finset (Mixed K), ∀ i, i ∈ t ↔ y (Sum.inr (mray i)) ≠ 0 :=
      ⟨Finset.univ.filter fun i => y (Sum.inr (mray i)) ≠ 0, fun i => by simp⟩
    rcases t.eq_empty_or_nonempty with e | hn
    · left
      funext i
      by_contra h
      have h1 := (ht i).2 h
      rw [e] at h1
      exact Finset.notMem_empty i h1
    · obtain ⟨v, hv⟩ := exists_mem_around hn fun i hi j hj =>
        (hy.2.2.2 _ _ ((ht i).1 hi) ((ht j).1 hj)).imp mray_subset.1 mray_subset.1
      exact Or.inr ⟨t, ⟨v, hv⟩, fun i hi => (ht i).2 hi⟩
  obtain ⟨x₂, hx₂, e₂⟩ := exists_toY hY hz
  obtain ⟨x, hx⟩ : ∃ x : Rays K → ℝ, x = Sum.elim (Sum.elim (fun v => y (Sum.inl v)) x₂)
    fun τ => if ∃ i : Mixed K, mray i = τ then 0 else y (Sum.inr τ) := ⟨_, rfl⟩
  have xl : ∀ v, x (Sum.inl (Sum.inl v)) = y (Sum.inl v) := fun v =>
    congrFun hx (Sum.inl (Sum.inl v))
  have xm : (fun a => x (Sum.inl (Sum.inr a))) = x₂ := funext fun a =>
    congrFun hx (Sum.inl (Sum.inr a))
  have xr : ∀ i : Mixed K, x (Sum.inr (mray i)) = 0 := fun i =>
    (congrFun hx (Sum.inr (mray i))).trans (if_pos ⟨i, rfl⟩)
  have xn : ∀ τ, (¬∃ i : Mixed K, mray i = τ) → x (Sum.inr τ) = y (Sum.inr τ) := fun τ h =>
    (congrFun hx (Sum.inr τ)).trans (if_neg h)
  have e : glue K x = y := by
    funext k
    rcases k with v | τ
    · exact xl v
    · by_cases hτ : ∃ i : Mixed K, mray i = τ
      · obtain ⟨i, rfl⟩ := hτ
        have h : Sub.toY (Yc K) x₂ i = y (Sum.inr (mray i)) := congrFun e₂ i
        rw [glue_mray, xr, xm, h, zero_add]
      · rw [glue_of_ne x hτ, xn τ hτ]
  refine ⟨x, ⟨?_, xr, ?_, ?_⟩, e⟩
  · rintro ((v | a) | τ)
    · rw [xl]
      exact hy.1 _
    · have h : x (Sum.inl (Sum.inr a)) = x₂ a := congrFun xm a
      rw [h]
      exact hx₂.1 a
    · by_cases hτ : ∃ i : Mixed K, mray i = τ
      · obtain ⟨i, rfl⟩ := hτ
        exact (xr i).ge
      · rw [xn τ hτ]
        exact hy.1 _
  · rw [xm]
    exact hx₂
  · rw [e]
    exact hy

/-! ### The linear bijection to the space of dimension 6 -/

/-- The linear map from the coordinates to the space of dimension 6. -/
noncomputable def toFan (K : Cx (Fin 3 × A)) : (Rays K → ℝ) →ₗ[ℝ] (Fin 3 × Fin 2 → ℝ) :=
  toE ∘ₗ toZ K ∘ₗ glue K

theorem toFan_injOn (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w)
    (hY : ∀ s ∈ (Yc K).faces, s.card ≤ 4) : Set.InjOn (toFan K) (coneR K) :=
  fun _ hx _ hy e => glue_injOn hY hx hy (toZ_injOn hK hx.2.2.2 hy.2.2.2
    (toE_inj (toZ_mem hK hx.2.2.2) (toZ_mem hK hy.2.2.2) e))

theorem toFan_surj (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w)
    (hY : ∀ s ∈ (Yc K).faces, s.card ≤ 4) (p : Fin 3 × Fin 2 → ℝ) :
    ∃ x ∈ coneR K, toFan K x = p := by
  obtain ⟨z, hz, ez⟩ := toE_surj (A := A) p
  obtain ⟨y, hy, ey⟩ := toZ_surj hK hz
  obtain ⟨x, hx, ex⟩ := exists_glue hY hy
  refine ⟨x, hx, ?_⟩
  show toE (toZ K (glue K x)) = p
  rw [ex, ey, ez]

open scoped Classical in
/-- If only the coordinates of `K` and of the thickening are not zero, then the image is the sum of
the vectors on these rays. -/
theorem toFan_eq_sum {x : Rays K → ℝ} (hx : ∀ τ, x (Sum.inr τ) = 0) :
    toFan K x = ∑ u, x (Sum.inl u) • toFan K (unitVec (Sum.inl u)) := by
  have h : toFan K x = ∑ r, x r • toFan K (unitVec r) := map_eq_sum_unitVec (toFan K) x
  have h1 : ∑ r, x r • toFan K (unitVec r) = (∑ u, x (Sum.inl u) • toFan K (unitVec (Sum.inl u))) +
      ∑ τ, x (Sum.inr τ) • toFan K (unitVec (Sum.inr τ)) :=
    Fintype.sum_sum_type fun r => x r • toFan K (unitVec r)
  have h2 : ∑ τ, x (Sum.inr τ) • toFan K (unitVec (Sum.inr τ)) = 0 :=
    Finset.sum_eq_zero fun τ _ => by rw [hx, zero_smul]
  rw [h, h1, h2, add_zero]

/-! ### The height -/

/-- The function `lam` in the new coordinates. -/
noncomputable def height (K : Cx (Fin 3 × A)) : (Rays K → ℝ) →ₗ[ℝ] ℝ :=
  ((LinearMap.proj (Sum.inr true) : (Big A → ℝ) →ₗ[ℝ] ℝ) -
    (LinearMap.proj (Sum.inr false) : (Big A → ℝ) →ₗ[ℝ] ℝ)) ∘ₗ toZ K ∘ₗ glue K

theorem height_apply (x : Rays K → ℝ) :
    height K x = toZ K (glue K x) (Sum.inr true) - toZ K (glue K x) (Sum.inr false) := rfl

theorem toZ_glue_side {x : Rays K → ℝ} (hx : ∀ τ, x (Sum.inr τ) = 0) (b : Bool) :
    toZ K (glue K x) (Sum.inr b) = 0 := by
  rw [toZ_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases k with v | τ
  · rw [ray_inl, mul_zero]
  · by_cases h : ∃ i : Mixed K, mray i = τ
    · obtain ⟨i, rfl⟩ := h
      rw [ray_mray, mul_zero]
    · rw [glue_of_ne x h, hx, zero_mul]

/-- The rays of `K` and of the thickening have height zero. -/
theorem height_eq_zero {x : Rays K → ℝ} (hx : ∀ τ, x (Sum.inr τ) = 0) : height K x = 0 := by
  rw [height_apply, toZ_glue_side hx, toZ_glue_side hx, sub_zero]

/-- The absolute value of the height is a sum over the rays, since only one side occurs. -/
theorem abs_height (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w) {x : Rays K → ℝ}
    (hx : x ∈ coneR K) : |height K x| =
      ∑ k, glue K x k * (ray K k (Sum.inr true) + ray K k (Sum.inr false)) := by
  have h1 : ∑ k, glue K x k * (ray K k (Sum.inr true) + ray K k (Sum.inr false)) =
      toZ K (glue K x) (Sum.inr true) + toZ K (glue K x) (Sum.inr false) := by
    rw [toZ_apply, toZ_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => mul_add _ _ _
  have h2 := toZ_mem hK hx.2.2.2
  have p1 := h2.1.1 (Sum.inr true)
  have p2 := h2.1.1 (Sum.inr false)
  rw [h1, height_apply]
  rcases h2.1.2.2 with h | h
  · rw [h, zero_sub, abs_neg, abs_of_nonneg p2, zero_add]
  · rw [h, sub_zero, abs_of_nonneg p1, add_zero]

/-- In a simplex with a vertex of `K` the rays of the third kind do not have height zero. -/
theorem ray_pos {x : Rays K → ℝ} (hx : x ∈ coneR K) {v : Fin 3 × A}
    (hv : x (Sum.inl (Sum.inl v)) ≠ 0) {τ : Finset ((Fin 3 × A) ⊕ Finset (Big A))}
    (hτ : x (Sum.inr τ) ≠ 0) :
    0 < ray K (Sum.inr τ) (Sum.inr true) + ray K (Sum.inr τ) (Sum.inr false) := by
  have h1 : ¬∃ i : Mixed K, mray i = τ := by
    rintro ⟨i, rfl⟩
    exact hτ (hx.2.1 i)
  have h2 : glue K x (Sum.inr τ) ≠ 0 := by
    rw [glue_of_ne x h1]
    exact hτ
  obtain ⟨-, -, hQ, -⟩ := hx.2.2.2
  obtain ⟨h3, h4⟩ := hQ τ h2
  have h5 : Sum.inl v ∈ τ := h4 v hv
  have p1 := ray_nonneg K (Sum.inr τ) (Sum.inr true)
  have p2 := ray_nonneg K (Sum.inr τ) (Sum.inr false)
  by_contra h
  have h6 := not_lt.1 h
  refine h1 (exists_ray h3 h5 fun b => ?_)
  cases b
  · linarith
  · linarith

/-- Near the vertex `v` of `K` the height grows with speed one in the direction of the first
coordinate of the plane of `v`. -/
theorem height_cross (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w) {x x' : Rays K → ℝ}
    (hx : x ∈ coneR K) (hx' : x' ∈ coneR K) {v : Fin 3 × A} (hv : x (Sum.inl (Sum.inl v)) ≠ 0)
    (hv' : x' (Sum.inl (Sum.inl v)) ≠ 0) {r : ℝ}
    (h : toFan K x' = toFan K x + r • unitVec ((v.1, 0) : Fin 3 × Fin 2)) :
    height K x' = height K x + r := by
  rw [height_apply, height_apply]
  exact side_cross (toZ_mem hK hx.2.2.2) (toZ_mem hK hx'.2.2.2)
    (toZ_ne_zero (v := v) hx.2.2.2 hv) (toZ_ne_zero (v := v) hx'.2.2.2 hv') h

/-- Near `K` the height and the coordinates of `K` and of the thickening bound the norm. -/
theorem exists_norm_le (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w) :
    ∃ C : ℝ, ∀ x ∈ coneR K, ∀ v, x (Sum.inl (Sum.inl v)) ≠ 0 →
      ‖toFan K x‖ ≤ C * (|height K x| + ∑ u, x (Sum.inl u)) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset ((Fin 3 × A) ⊕ Finset (Big A)) → ℝ, ∀ τ, S τ =
    ray K (Sum.inr τ) (Sum.inr true) + ray K (Sum.inr τ) (Sum.inr false) := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Rays K → ℝ, ∀ r, N r = ‖toFan K (unitVec r)‖ := ⟨_, fun _ => rfl⟩
  have S0 : ∀ τ, 0 ≤ S τ := fun τ => by
    rw [hS]
    exact add_nonneg (ray_nonneg _ _ _) (ray_nonneg _ _ _)
  have N0 : ∀ r, 0 ≤ N r := fun r => by
    rw [hN]
    exact norm_nonneg _
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (∑ u, N (Sum.inl u)) + ∑ τ, N (Sum.inr τ) / S τ := ⟨_, rfl⟩
  have s1 : 0 ≤ ∑ u, N (Sum.inl u) := Finset.sum_nonneg fun u _ => N0 _
  have s2 : 0 ≤ ∑ τ, N (Sum.inr τ) / S τ := Finset.sum_nonneg fun τ _ => div_nonneg (N0 _) (S0 τ)
  have B0 : 0 ≤ B := by
    rw [hB]
    exact add_nonneg s1 s2
  have B1 : ∀ u, N (Sum.inl u) ≤ B := by
    intro u
    have h : N (Sum.inl u) ≤ ∑ u, N (Sum.inl u) :=
      Finset.single_le_sum (f := fun u => N (Sum.inl u)) (fun u _ => N0 _) (Finset.mem_univ u)
    rw [hB]
    linarith
  have B2 : ∀ τ, 0 < S τ → N (Sum.inr τ) ≤ B * S τ := by
    intro τ h0
    have h : N (Sum.inr τ) / S τ ≤ ∑ τ, N (Sum.inr τ) / S τ :=
      Finset.single_le_sum (f := fun τ => N (Sum.inr τ) / S τ)
        (fun τ _ => div_nonneg (N0 _) (S0 τ)) (Finset.mem_univ τ)
    refine (div_le_iff₀ h0).1 ?_
    rw [hB]
    linarith
  refine ⟨B, fun x hx v hv => ?_⟩
  have h1 : ‖toFan K x‖ ≤ ∑ r, x r * N r := by
    have h : toFan K x = ∑ r, x r • toFan K (unitVec r) := map_eq_sum_unitVec (toFan K) x
    rw [h]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    have e : ‖x r • toFan K (unitVec r)‖ = x r * N r := by
      rw [norm_smul, Real.norm_of_nonneg (hx.1 r), hN]
    exact e.le
  have h2 : ∑ r, x r * N r =
      (∑ u, x (Sum.inl u) * N (Sum.inl u)) + ∑ τ, x (Sum.inr τ) * N (Sum.inr τ) :=
    Fintype.sum_sum_type fun r => x r * N r
  have h3 : ∑ u, x (Sum.inl u) * N (Sum.inl u) ≤ B * ∑ u, x (Sum.inl u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (B1 u) (hx.1 _)
  have h4 : ∑ τ, x (Sum.inr τ) * N (Sum.inr τ) ≤ B * ∑ τ, glue K x (Sum.inr τ) * S τ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    by_cases h0 : x (Sum.inr τ) = 0
    · rw [h0, zero_mul]
      exact mul_nonneg B0 (mul_nonneg (glue_nonneg hx.1 _) (S0 τ))
    · have h5 : ¬∃ i : Mixed K, mray i = τ := by
        rintro ⟨i, rfl⟩
        exact h0 (hx.2.1 i)
      have h6 : 0 < S τ := by
        rw [hS]
        exact ray_pos hx hv h0
      rw [glue_of_ne x h5]
      calc x (Sum.inr τ) * N (Sum.inr τ) ≤ x (Sum.inr τ) * (B * S τ) :=
            mul_le_mul_of_nonneg_left (B2 τ h6) (hx.1 _)
        _ = B * (x (Sum.inr τ) * S τ) := by ring
  have h7 : |height K x| = ∑ τ, glue K x (Sum.inr τ) * S τ := by
    have e : ∑ k, glue K x k * (ray K k (Sum.inr true) + ray K k (Sum.inr false)) =
        (∑ v, glue K x (Sum.inl v) *
          (ray K (Sum.inl v) (Sum.inr true) + ray K (Sum.inl v) (Sum.inr false))) +
        ∑ τ, glue K x (Sum.inr τ) *
          (ray K (Sum.inr τ) (Sum.inr true) + ray K (Sum.inr τ) (Sum.inr false)) :=
      Fintype.sum_sum_type fun k =>
        glue K x k * (ray K k (Sum.inr true) + ray K k (Sum.inr false))
    have e1 : ∑ v, glue K x (Sum.inl v) *
        (ray K (Sum.inl v) (Sum.inr true) + ray K (Sum.inl v) (Sum.inr false)) = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [ray_inl, ray_inl, add_zero, mul_zero]
    have e2 : ∑ τ, glue K x (Sum.inr τ) * S τ = ∑ τ, glue K x (Sum.inr τ) *
        (ray K (Sum.inr τ) (Sum.inr true) + ray K (Sum.inr τ) (Sum.inr false)) :=
      Finset.sum_congr rfl fun τ _ => by rw [hS]
    rw [abs_height hK hx, e, e1, zero_add, e2]
  calc ‖toFan K x‖ ≤ ∑ r, x r * N r := h1
    _ = (∑ u, x (Sum.inl u) * N (Sum.inl u)) + ∑ τ, x (Sum.inr τ) * N (Sum.inr τ) := h2
    _ ≤ B * ∑ u, x (Sum.inl u) + B * |height K x| := by
      rw [h7]
      exact add_le_add h3 h4
    _ = B * (|height K x| + ∑ u, x (Sum.inl u)) := by ring

end Glue

end Fan

end SmoothCAT
