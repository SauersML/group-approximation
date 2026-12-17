import GroupApproximation.SmoothCAT.FanGlue
import GroupApproximation.SmoothCAT.SmoothStatement

/-!
# The fan around the cone over `K`

`fanExists` proves the statement `FanExists`: a finite complex `K` whose vertices have three
colours, different on each simplex, has a thickening with good links, and there is a complete
simplicial fan in `ℝ⁶` whose cones on the hyperplane `lam = 0` near `K` are the cones over the
simplices of the thickening.

The coordinates are the inverse of the linear bijection `toFan K` of `FanGlue.lean`. By
`exists_inverse` they are Lipschitz.
-/

namespace SmoothCAT

namespace Fan

open Thicken

set_option linter.unusedSectionVars false

variable {A : Type} [Fintype A] [DecidableEq A] {K : Cx (Fin 3 × A)}

/-- A vector of height zero near `K` lies in the cone over a mixed simplex. -/
theorem isMixed_of_height (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w)
    {x : Rays K → ℝ} (hx : x ∈ coneR K) {v : Fin 3 × A} (hv : x (Sum.inl (Sum.inl v)) ≠ 0)
    (h : height K x = 0) :
    (∀ τ, x (Sum.inr τ) = 0) ∧ SmoothCAT.IsMixed K (thick K) fun u => x (Sum.inl u) := by
  have hr : ∀ k, 0 ≤ ray K k (Sum.inr true) + ray K k (Sum.inr false) := fun k =>
    add_nonneg (ray_nonneg K k _) (ray_nonneg K k _)
  have h1 := abs_height hK hx
  rw [h, abs_zero] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (glue_nonneg hx.1 k) (hr k)).1 h1.symm
  have h3 : ∀ τ, x (Sum.inr τ) = 0 := by
    intro τ
    by_contra h0
    have h4 : ¬∃ i : Mixed K, mray i = τ := by
      rintro ⟨i, rfl⟩
      exact h0 (hx.2.1 i)
    have h5 := h2 (Sum.inr τ) (Finset.mem_univ _)
    rw [glue_of_ne x h4] at h5
    exact mul_ne_zero h0 (ray_pos hx hv h0).ne' h5
  refine ⟨h3, ?_⟩
  obtain ⟨hx0, hx1, hx2, -, ⟨s₀, hs₀, hs₀'⟩, hQ, hc⟩ := hx
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin 3 × A), ∀ w, w ∈ s ↔ x (Sum.inl (Sum.inl w)) ≠ 0 :=
    ⟨Finset.univ.filter fun w => x (Sum.inl (Sum.inl w)) ≠ 0, fun w => by simp⟩
  obtain ⟨t, ht⟩ : ∃ t : Finset (Wt K), ∀ a, a ∈ t ↔ x (Sum.inl (Sum.inr a)) ≠ 0 :=
    ⟨Finset.univ.filter fun a => x (Sum.inl (Sum.inr a)) ≠ 0, fun a => by simp⟩
  have hm : ∀ a ∈ t, ∀ i ∈ Sub.car a.1, glue K x (Sum.inr (mray i)) ≠ 0 := by
    intro a ha i hi
    rw [glue_mray, hx1, zero_add]
    exact (Sub.toY_ne_zero (Y := Yc K) (x := fun a => x (Sum.inl (Sum.inr a)))
      (fun a => hx0 (Sum.inl (Sum.inr a))) i).2 ⟨a, (ht a).1 ha, hi⟩
  refine ⟨s, t, ?_, fun hn w hw => ⟨?_, fun a ha => ?_⟩, hs, ht⟩
  · exact mem_faces_of_sims (sims_mono hs₀ fun w hw => hs₀' w ((hs w).1 hw)) ⟨v, (hs v).2 hv⟩
  · obtain ⟨a, ha⟩ := hn
    rcases hx2.2 with e | ⟨t', ht', h'⟩
    · exact ((ht a).1 ha (congrFun e a)).elim
    · exact ((Sub.sub (Yc K)).isRelLowerSet_faces ht').2 (fun b hb => h' b ((ht b).1 hb)) ⟨a, ha⟩
  · refine mem_around.2 ⟨((Yc K).isRelLowerSet_faces a.2.2.2).1, fun i hi => ?_,
      fun i hi j hj => ?_⟩
    · exact inl_mem_mray.1 ((hQ _ (hm a ha i hi)).2 w ((hs w).1 hw))
    · exact (hc _ _ (hm a ha i hi) (hm a ha j hj)).imp mray_subset.1 mray_subset.1

/-- The cones over the mixed simplices belong to the fan. -/
theorem mem_coneR_of_isMixed {a : (Fin 3 × A) ⊕ Wt K → ℝ} (h0 : ∀ u, 0 ≤ a u)
    (h : SmoothCAT.IsMixed K (thick K) a) :
    (Sum.elim a fun _ => 0 : Rays K → ℝ) ∈ coneR K := by
  obtain ⟨s, t, hs, ht, hs', ht'⟩ := h
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hs).1
  obtain ⟨x, hx⟩ : ∃ x : Rays K → ℝ, x = Sum.elim a fun _ => 0 := ⟨_, rfl⟩
  rw [← hx]
  have xl : ∀ u, x (Sum.inl u) = a u := fun u => congrFun hx (Sum.inl u)
  have xr : ∀ τ, x (Sum.inr τ) = 0 := fun τ => congrFun hx (Sum.inr τ)
  have x0 : ∀ r, 0 ≤ x r := by
    rintro (u | τ)
    · rw [xl]
      exact h0 u
    · exact (xr τ).ge
  have hV : ∀ w, glue K x (Sum.inl w) ≠ 0 → w ∈ s := by
    intro w hw
    rw [glue_inl, xl] at hw
    exact (hs' w).2 hw
  have hW : ∀ b, x (Sum.inl (Sum.inr b)) ≠ 0 → b ∈ t := by
    intro b hb
    rw [xl] at hb
    exact (ht' b).2 hb
  have hg : ∀ τ, glue K x (Sum.inr τ) ≠ 0 →
      ∃ i : Mixed K, mray i = τ ∧ ∃ b ∈ t, i ∈ Sub.car b.1 := by
    intro τ hτ
    by_cases h1 : ∃ i : Mixed K, mray i = τ
    · obtain ⟨i, rfl⟩ := h1
      rw [glue_mray, xr, zero_add] at hτ
      obtain ⟨b, hb, hi⟩ := (Sub.toY_ne_zero (Y := Yc K) (x := fun a => x (Sum.inl (Sum.inr a)))
        (fun a => x0 (Sum.inl (Sum.inr a))) i).1 hτ
      exact ⟨i, rfl, b, hW b hb, hi⟩
    · rw [glue_of_ne x h1, xr] at hτ
      exact (hτ rfl).elim
  refine ⟨x0, fun i => xr _, ⟨fun b => x0 _, ?_⟩, glue_nonneg x0, ⟨s, Or.inr hs, hV⟩,
    fun τ hτ => ?_, fun τ τ' hτ hτ' => ?_⟩
  · rcases t.eq_empty_or_nonempty with e | hn
    · left
      funext b
      by_contra hb
      have h1 := hW b hb
      rw [e] at h1
      exact Finset.notMem_empty b h1
    · exact Or.inr ⟨t, (ht hn v hv).1, hW⟩
  · obtain ⟨i, rfl, b, hb, hi⟩ := hg τ hτ
    exact ⟨ray_mem i, fun w hw =>
      inl_mem_mray.2 ((mem_around.1 ((ht ⟨b, hb⟩ w (hV w hw)).2 b hb)).2.1 i hi)⟩
  · obtain ⟨i, rfl, b, hb, hi⟩ := hg τ hτ
    obtain ⟨i', rfl, b', hb', hi'⟩ := hg τ' hτ'
    obtain ⟨h1, h2⟩ := ht ⟨b, hb⟩ v hv
    obtain ⟨c, hc, htop⟩ := Sub.exists_top h1
    exact ((mem_around.1 (h2 c hc)).2.2 i (htop b hb hi) i' (htop b' hb' hi')).imp
      mray_subset.2 mray_subset.2

open scoped Classical in
/-- **The inverse of `toFan K` gives the coordinates of a fan.** -/
theorem isFan (hK : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w)
    {g : (Fin 3 × Fin 2 → ℝ) → Rays K → ℝ} (g1 : ∀ p, g p ∈ coneR K)
    (g2 : ∀ p, toFan K (g p) = p) (g3 : ∀ x ∈ coneR K, g (toFan K x) = x) {c : NNReal}
    (hc : LipschitzWith c g) :
    IsFan K (thick K) (fun u p => g p (Sum.inl u)) (fun p => height K (g p))
      (fun u => toFan K (unitVec (Sum.inl u))) fun v => unitVec ((v.1, 0) : Fin 3 × Fin 2) where
  lipschitz := by
    obtain ⟨c', hc'⟩ : ∃ c', LipschitzWith c' fun p => height K (g p) :=
      ⟨_, (LinearMap.toContinuousLinearMap (height K)).lipschitz.comp hc⟩
    refine ⟨max c c', fun u => ?_, hc'.weaken (le_max_right _ _)⟩
    have h := (LipschitzWith.eval (α := fun _ : Rays K => ℝ) (Sum.inl u)).comp hc
    rw [one_mul] at h
    exact h.weaken (le_max_left _ _)
  nonneg u p := (g1 p).1 _
  shift u p r hp hr := by
    have e : g (p + r • toFan K (unitVec (Sum.inl u))) = g p + r • unitVec (Sum.inl u) :=
      apply_add_unit isConeOfFaces_coneR g1 g2 g3 hp hr
    have hu : ∀ k, (g p + r • unitVec (Sum.inl u) : Rays K → ℝ) k =
        g p k + r * (if Sum.inl u = k then 1 else 0) := fun _ => rfl
    have h0 : height K (unitVec (Sum.inl u)) = 0 := height_eq_zero fun _ => if_neg Sum.inl_ne_inr
    refine ⟨?_, ?_, fun u' hu' => ?_⟩
    · show height K (g (p + r • toFan K (unitVec (Sum.inl u)))) = height K (g p)
      rw [e, map_add, map_smul, h0, smul_zero, add_zero]
    · show g (p + r • toFan K (unitVec (Sum.inl u))) (Sum.inl u) = g p (Sum.inl u) + r
      rw [e, hu, if_pos rfl, mul_one]
    · show g (p + r • toFan K (unitVec (Sum.inl u))) (Sum.inl u') = g p (Sum.inl u')
      have n : (Sum.inl u : Rays K) ≠ Sum.inl u' := fun h => hu' (Sum.inl_injective h).symm
      rw [e, hu, if_neg n, mul_zero, add_zero]
  cross v p r hp hr := height_cross hK (g1 p) (g1 _) hp.ne' hr.ne' (by rw [g2, g2])
  mixed p v h hv := by
    obtain ⟨h1, h2⟩ := isMixed_of_height hK (g1 p) hv.ne' h
    exact ⟨h2, (toFan_eq_sum h1).symm.trans (g2 p)⟩
  coord a h0 ha := by
    have hx := mem_coneR_of_isMixed h0 ha
    have e : ∑ u, a u • toFan K (unitVec (Sum.inl u)) = toFan K (Sum.elim a fun _ => 0) :=
      (toFan_eq_sum (x := Sum.elim a fun _ => 0) fun _ => rfl).symm
    have e' : g (∑ u, a u • toFan K (unitVec (Sum.inl u))) = Sum.elim a fun _ => 0 :=
      (congrArg g e).trans (g3 _ hx)
    exact ⟨(congrArg (height K) e').trans (height_eq_zero fun _ => rfl),
      fun u => congrFun e' (Sum.inl u)⟩
  proper := by
    obtain ⟨C, hC⟩ := exists_norm_le hK
    refine ⟨C, fun p v hv => ?_⟩
    have h := hC (g p) (g1 p) v hv.ne'
    rw [g2] at h
    exact h

end Fan

/-- **PART A3.** A finite complex whose vertices have three colours, different on each simplex, has
a thickening with good links, and there is a fan for it in dimension 6. -/
theorem fanExists : FanExists := by
  intro A _ _ K hK₁ hK₂
  classical
  have hT := Thicken.isThickening hK₁ hK₂
  have hY : ∀ s ∈ (unionCx (Thicken.around K)).faces, s.card ≤ 4 := by
    rintro s ⟨v, hs⟩
    exact hT.dim v s hs
  have hS := Sub.isSpecialSubdivision_sub hY
  have hcard : ∀ s ∈ K.faces, s.card ≤ 3 := fun s hs =>
    (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 3))) Prod.fst
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      fun v h1 w h2 e => hK₂ s hs v h1 w h2 e).trans_eq (Finset.card_fin 3)
  have L := linksAfterSubdivision _ _ _ K (Thicken.around K) (Sub.sub _) _ hcard hK₁ hT hS
  obtain ⟨g, g1, g2, g3, c, hc⟩ := Fan.exists_inverse Fan.isConeOfFaces_coneR
    (Fan.toFan_injOn hK₂ hY) (Fan.toFan_surj hK₂ hY)
  have hdim : Module.finrank ℝ (Fin 3 × Fin 2 → ℝ) = 6 := by simp
  refine ⟨Fan.Wt K, inferInstance, inferInstance, Fan.thick K, L, fun i => ?_,
    Fin 3 × Fin 2 → ℝ, inferInstance, inferInstance, _, _, _, _, hdim, Fan.isFan hK₂ g1 g2 g3 hc⟩
  obtain ⟨v, hv⟩ := i.2.2.2
  refine ⟨v, hS.vertex i, fun b hb => ?_⟩
  rw [Finset.mem_singleton.1 hb]
  exact hv

end SmoothCAT
