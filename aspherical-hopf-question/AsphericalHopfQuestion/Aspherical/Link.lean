/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.SphereStatement

/-!
# The links of a complete fan

Let `S` be a sphere given by a complete fan in `ℝ^I`, and `C` a clique of `G`.  The cone on the link
of the pairs of all `y` in `C` is homeomorphic to `ℝ^m` with `m = |I| - 2 |C|`, and the
homeomorphism commutes with scaling (`statementLink`).

The map is: go to the space of the fan, and divide by the span of the rays of the pairs.

* It is injective, because one can add large multiples of these rays on both sides and use that the
  fan map is injective (`eq_of_toFan`).  The same argument shows that these rays are linearly
  independent.
* It is onto, with a continuous inverse, because far out in the direction of the rays of the pairs
  the inverse of the fan map has only positive coordinates at the pairs (`exists_local_inverse`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology

noncomputable section

section Link

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I) (C : Finset V)

/-- The vertex of the sphere for an element of a pair. -/
def pv (e : C × Bool) : S.U := S.ι (e.1.1, e.2)

theorem pv_injective : Function.Injective (pv S C) := by
  intro e e' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (S.ι.injective h)
  exact Prod.ext (Subtype.ext h1) h2

/-- The function on the vertices with given values at the pairs, and `0` elsewhere. -/
def pairs (a : C × Bool → ℝ) (v : S.U) : ℝ := ∑ e, if pv S C e = v then a e else 0

theorem pairs_pv (a : C × Bool → ℝ) (e : C × Bool) : pairs S C a (pv S C e) = a e := by
  unfold pairs
  rw [Finset.sum_eq_single e, if_pos rfl]
  · exact fun e' _ h ↦ if_neg fun h' ↦ h (pv_injective S C h')
  · exact fun h ↦ absurd (Finset.mem_univ e) h

variable {C} in
theorem pairs_of_ne (a : C × Bool → ℝ) {v : S.U} (h : ∀ e, pv S C e ≠ v) : pairs S C a v = 0 :=
  Finset.sum_eq_zero fun e _ ↦ if_neg (h e)

theorem pairs_nonneg {a : C × Bool → ℝ} (h : ∀ e, 0 ≤ a e) (v : S.U) : 0 ≤ pairs S C a v := by
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs
  · exact h e
  · exact le_rfl

theorem toFan_add (x y : S.U → ℝ) : S.toFan (x + y) = S.toFan x + S.toFan y := by
  unfold Sphere.toFan
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ add_smul _ _ _

theorem toFan_smul (c : ℝ) (x : S.U → ℝ) : S.toFan (c • x) = c • S.toFan x := by
  unfold Sphere.toFan
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ mul_smul _ _ _

theorem toFan_pairs (a : C × Bool → ℝ) :
    S.toFan (pairs S C a) = ∑ e, a e • S.w (pv S C e) := by
  unfold Sphere.toFan pairs
  simp_rw [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_ite_eq Finset.univ (pv S C e) fun v ↦ a e • S.w v, if_pos (Finset.mem_univ _)]

theorem continuous_toFan : Continuous S.toFan :=
  continuous_finsetSum _ fun v _ ↦ (continuous_apply v).smul continuous_const

variable {S C}

theorem pv_adj (hC : G.IsClique (C : Set V)) {e e' : C × Bool} (h : e ≠ e') :
    S.H.Adj (pv S C e) (pv S C e') := by
  refine (S.full _ _).2 ⟨fun h' ↦ h (pv_injective S C (congrArg S.ι h')), ?_⟩
  by_cases h1 : e.1.1 = e'.1.1
  · exact Or.inl h1
  · exact Or.inr (hC e.1.2 e'.1.2 h1)

theorem link_pv {x : S.U → ℝ} (hx : x ∈ S.linkCone (C : Set V)) (e : C × Bool) :
    x (pv S C e) = 0 :=
  (hx.2 e.1.1 e.1.2 e.2).1

theorem link_adj {x : S.U → ℝ} (hx : x ∈ S.linkCone (C : Set V)) (e : C × Bool) {v : S.U}
    (h : x v ≠ 0) : S.H.Adj (pv S C e) v :=
  (hx.2 e.1.1 e.1.2 e.2).2 v h

theorem zero_mem_link : (0 : S.U → ℝ) ∈ S.linkCone (C : Set V) :=
  ⟨⟨fun _ ↦ le_rfl, fun _ _ _ _ ↦ Or.inl rfl⟩, fun _ _ _ ↦ ⟨rfl, fun _ h ↦ absurd rfl h⟩⟩

/-- Positive multiples of the pairs can be added to a point of the link. -/
theorem add_pairs_mem (hC : G.IsClique (C : Set V)) {x : S.U → ℝ}
    (hx : x ∈ S.linkCone (C : Set V)) {a : C × Bool → ℝ} (ha : ∀ e, 0 ≤ a e) :
    x + pairs S C a ∈ CliqueCone S.H := by
  have aux : ∀ e v, pv S C e ≠ v → ¬ S.H.Adj (pv S C e) v → (x + pairs S C a) v = 0 := by
    intro e v hne hadj
    have h1 : x v = 0 := by
      by_contra h
      exact hadj (link_adj hx e h)
    have h2 : pairs S C a v = 0 := by
      refine pairs_of_ne S a fun e' h ↦ ?_
      subst h
      exact hadj (pv_adj hC fun h' ↦ hne (congrArg _ h'))
    rw [Pi.add_apply, h1, h2, add_zero]
  refine ⟨fun v ↦ add_nonneg (hx.1.1 v) (pairs_nonneg S C ha v), fun v v' hne hadj ↦ ?_⟩
  by_cases h : ∃ e, pv S C e = v
  · obtain ⟨e, rfl⟩ := h
    exact Or.inr (aux e v' hne hadj)
  by_cases h' : ∃ e, pv S C e = v'
  · obtain ⟨e, rfl⟩ := h'
    exact Or.inl (aux e v hne.symm fun h ↦ hadj h.symm)
  have h1 := pairs_of_ne S a (not_exists.1 h)
  have h2 := pairs_of_ne S a (not_exists.1 h')
  rw [Pi.add_apply, Pi.add_apply, h1, h2, add_zero, add_zero]
  exact hx.1.2 v v' hne hadj

/-- The map to the space of the fan is injective on the link, even modulo the rays of the pairs. -/
theorem eq_of_toFan (hC : G.IsClique (C : Set V)) {x x' : S.U → ℝ}
    (hx : x ∈ S.linkCone (C : Set V)) (hx' : x' ∈ S.linkCone (C : Set V)) {a : C × Bool → ℝ}
    (h : S.toFan x = S.toFan x' + ∑ e, a e • S.w (pv S C e)) : x = x' ∧ ∀ e, a e = 0 := by
  have hf : IsHomeomorph fun x : CliqueCone S.H ↦ ∑ v, x.1 v • S.w v := S.fan
  have hn := add_pairs_mem hC hx (a := fun e ↦ max (-a e) 0) fun e ↦ le_max_right _ _
  have hp := add_pairs_mem hC hx' (a := fun e ↦ max (a e) 0) fun e ↦ le_max_right _ _
  have e1 : S.toFan (x + pairs S C fun e ↦ max (-a e) 0) =
      S.toFan (x' + pairs S C fun e ↦ max (a e) 0) := by
    rw [toFan_add, toFan_add, toFan_pairs, toFan_pairs, h, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← add_smul]
    congr 1
    rcases le_total (a e) 0 with h0 | h0
    · rw [max_eq_left (neg_nonneg.2 h0), max_eq_right h0, add_neg_cancel]
    · rw [max_eq_right (neg_nonpos.2 h0), max_eq_left h0, add_zero]
  have e2 : (x + pairs S C fun e ↦ max (-a e) 0) = x' + pairs S C fun e ↦ max (a e) 0 := by
    have h3 : (⟨_, hn⟩ : CliqueCone S.H) = ⟨_, hp⟩ := hf.injective e1
    have h4 := congrArg Subtype.val h3
    exact h4
  have ha : ∀ e, a e = 0 := by
    intro e
    have h3 := congrFun e2 (pv S C e)
    rw [Pi.add_apply, Pi.add_apply, pairs_pv, pairs_pv, link_pv hx, link_pv hx', zero_add,
      zero_add] at h3
    rcases le_total (a e) 0 with h0 | h0
    · rw [max_eq_left (neg_nonneg.2 h0), max_eq_right h0] at h3
      exact neg_eq_zero.1 h3
    · rw [max_eq_right (neg_nonpos.2 h0), max_eq_left h0] at h3
      exact h3.symm
  refine ⟨funext fun v ↦ ?_, ha⟩
  by_cases hv : ∃ e, pv S C e = v
  · obtain ⟨e, rfl⟩ := hv
    rw [link_pv hx, link_pv hx']
  · have h3 := congrFun e2 v
    rw [Pi.add_apply, Pi.add_apply, pairs_of_ne S _ (not_exists.1 hv),
      pairs_of_ne S _ (not_exists.1 hv), add_zero, add_zero] at h3
    exact h3

/-! ## Dividing by the rays of the pairs -/

/-- A linear map onto `ℝ^m` whose kernel is spanned by given independent vectors, with a linear
section. -/
theorem exists_projection [Fintype I] {J : Type} [Fintype J] {b : J → I → ℝ}
    (hb : LinearIndependent ℝ b) {m : ℕ} (hm : m = Fintype.card I - Fintype.card J) :
    ∃ (π : (I → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (σ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] I → ℝ),
      (∀ z, π (σ z) = z) ∧ (∀ j, π (b j) = 0) ∧ ∀ z, π z = 0 → ∃ a : J → ℝ, ∑ j, a j • b j = z := by
  have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span ℝ (Set.range b))
  rw [finrank_span_eq_card hb, Module.finrank_fintype_fun_eq_card] at h1
  have h2 : Module.finrank ℝ ((I → ℝ) ⧸ Submodule.span ℝ (Set.range b)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨L⟩ : Nonempty (((I → ℝ) ⧸ Submodule.span ℝ (Set.range b)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin m)) := ⟨LinearEquiv.ofFinrankEq _ _ h2⟩
  have hs : Function.Surjective (L.toLinearMap ∘ₗ (Submodule.span ℝ (Set.range b)).mkQ) :=
    L.surjective.comp (Submodule.mkQ_surjective _)
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.2 hs)
  refine ⟨L.toLinearMap ∘ₗ (Submodule.span ℝ (Set.range b)).mkQ, σ, fun z ↦ ?_, fun j ↦ ?_,
    fun z hz ↦ ?_⟩
  · exact LinearMap.congr_fun hσ z
  · have h3 : (Submodule.span ℝ (Set.range b)).mkQ (b j) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Set.mem_range_self j))
    rw [LinearMap.comp_apply, h3, map_zero]
  · have h3 : (Submodule.span ℝ (Set.range b)).mkQ z = 0 := L.map_eq_zero_iff.1 hz
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((Submodule.Quotient.mk_eq_zero _).1 h3)

/-- Taking away the coordinates at the pairs from a point of the cone in which they are all positive
gives a point of the link. -/
theorem sub_pairs_mem {x : S.U → ℝ} (hx : x ∈ CliqueCone S.H) (hpos : ∀ e, 0 < x (pv S C e))
    {c : ℝ} (hc : 0 ≤ c) :
    c • (x + pairs S C fun e ↦ -x (pv S C e)) ∈ S.linkCone (C : Set V) := by
  have h1 : ∀ e, (c • (x + pairs S C fun e ↦ -x (pv S C e))) (pv S C e) = 0 := by
    intro e
    rw [Pi.smul_apply, Pi.add_apply, pairs_pv, add_neg_cancel, smul_zero]
  have h2 : ∀ v, (∀ e, pv S C e ≠ v) → (c • (x + pairs S C fun e ↦ -x (pv S C e))) v = c * x v := by
    intro v hv
    rw [Pi.smul_apply, Pi.add_apply, pairs_of_ne S _ hv, add_zero, smul_eq_mul]
  have h3 : ∀ v, x v = 0 → (c • (x + pairs S C fun e ↦ -x (pv S C e))) v = 0 := by
    intro v h
    by_cases hv : ∃ e, pv S C e = v
    · obtain ⟨e, rfl⟩ := hv
      exact h1 e
    · rw [h2 v (not_exists.1 hv), h, mul_zero]
  refine ⟨⟨fun v ↦ ?_, fun v v' hne hadj ↦ (hx.2 v v' hne hadj).imp (h3 v) (h3 v')⟩,
    fun y hy b ↦ ⟨h1 (⟨y, hy⟩, b), fun v hv ↦ ?_⟩⟩
  · by_cases hv : ∃ e, pv S C e = v
    · obtain ⟨e, rfl⟩ := hv
      exact (h1 e).ge
    · rw [h2 v (not_exists.1 hv)]
      exact mul_nonneg hc (hx.1 v)
  · have hne : pv S C (⟨y, hy⟩, b) ≠ v := by
      rintro rfl
      exact hv (h1 _)
    by_contra hadj
    rcases hx.2 _ v hne hadj with h | h
    · exact (hpos _).ne' h
    · exact hv (h3 v h)

/-- Near each point of the quotient there is a continuous inverse. -/
theorem exists_local_inverse (hC : G.IsClique (C : Set V)) {m : ℕ}
    {π : (I → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)} {σ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] I → ℝ}
    (hσ : ∀ z, π (σ z) = z) (hπ : ∀ e, π (S.w (pv S C e)) = 0) (z₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ g : EuclideanSpace ℝ (Fin m) → S.U → ℝ, Continuous g ∧
      ∀ᶠ z in 𝓝 z₀, g z ∈ S.linkCone (C : Set V) ∧ π (S.toFan (g z)) = z := by
  obtain ⟨-, inv, hl, hr, hinv⟩ := isHomeomorph_iff_exists_inverse.1
    (show IsHomeomorph fun x : CliqueCone S.H ↦ ∑ v, x.1 v • S.w v from S.fan)
  have hr' : ∀ z, S.toFan (inv z).1 = z := hr
  have h1 : pairs S C (fun _ ↦ 1) ∈ CliqueCone S.H := by
    have h := add_pairs_mem (S := S) hC zero_mem_link (a := fun _ ↦ 1) fun _ ↦ zero_le_one
    rwa [zero_add] at h
  obtain ⟨u, hu⟩ : ∃ u, u = S.toFan (pairs S C fun _ ↦ 1) := ⟨_, rfl⟩
  have hinvu : (inv u).1 = pairs S C fun _ ↦ 1 := by
    rw [hu]
    have h2 := congrArg Subtype.val (hl ⟨_, h1⟩)
    exact h2
  have hπs : ∀ a : C × Bool → ℝ, π (S.toFan (pairs S C a)) = 0 := by
    intro a
    rw [toFan_pairs, map_sum]
    exact Finset.sum_eq_zero fun e _ ↦ by rw [map_smul, hπ, smul_zero]
  have hσc : Continuous σ := LinearMap.continuous_of_finiteDimensional σ
  have hP : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ (inv (q.1 • σ q.2 + u)).1 :=
    continuous_subtypeVal.comp
      (hinv.comp ((continuous_fst.smul (hσc.comp continuous_snd)).add continuous_const))
  have hev : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin m) in 𝓝 (0, z₀),
      ∀ e, 0 < (inv (q.1 • σ q.2 + u)).1 (pv S C e) := by
    refine Filter.eventually_all.2 fun e ↦ ?_
    refine (((continuous_apply (pv S C e)).comp hP).tendsto (0, z₀)).eventually (lt_mem_nhds ?_)
    change 0 < (inv ((0 : ℝ) • σ z₀ + u)).1 (pv S C e)
    rw [zero_smul, zero_add, hinvu, pairs_pv]
    exact zero_lt_one
  obtain ⟨s, hs, hs0⟩ := ((hev.curry_nhds.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hs0 : 0 < s := hs0
  have hPs : Continuous fun z : EuclideanSpace ℝ (Fin m) ↦ (inv (s • σ z + u)).1 :=
    hP.comp (continuous_const.prodMk continuous_id)
  have hQ : Continuous fun z : EuclideanSpace ℝ (Fin m) ↦
      pairs S C fun e ↦ -(inv (s • σ z + u)).1 (pv S C e) := by
    refine continuous_pi fun v ↦ ?_
    unfold pairs
    refine continuous_finsetSum _ fun e _ ↦ ?_
    split_ifs
    · exact ((continuous_apply (pv S C e)).comp hPs).neg
    · exact continuous_const
  refine ⟨fun z ↦ s⁻¹ • ((inv (s • σ z + u)).1 +
    pairs S C fun e ↦ -(inv (s • σ z + u)).1 (pv S C e)), ?_, hs.mono fun z hz ↦ ⟨?_, ?_⟩⟩
  · exact (hPs.add hQ).const_smul s⁻¹
  · exact sub_pairs_mem (inv _).2 hz (inv_nonneg.2 hs0.le)
  · have hπu : π u = 0 := by
      rw [hu]
      exact hπs _
    rw [toFan_smul, toFan_add, map_smul, map_add, hπs, add_zero, hr', map_add, hπu, add_zero,
      map_smul, hσ, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]

end Link

/-- **The cone on the link of a clique is a space `ℝ^m`.** -/
theorem statementLink : StatementLink := by
  intro V I _ G S C hC
  have hb : LinearIndependent ℝ fun e ↦ S.w (pv S C e) := by
    refine Fintype.linearIndependent_iff.2 fun a ha ↦ ?_
    refine (eq_of_toFan (S := S) hC zero_mem_link zero_mem_link (a := a) ?_).2
    rw [ha, add_zero]
  have hm : Fintype.card I - 2 * C.card = Fintype.card I - Fintype.card (C × Bool) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]
  obtain ⟨π, σ, hσ, hπ, hker⟩ := exists_projection hb hm
  have hπc : Continuous π := LinearMap.continuous_of_finiteDimensional π
  have hinj : Function.Injective fun x : S.linkCone (C : Set V) ↦ π (S.toFan x.1) := by
    intro x x' h
    have h1 : π (S.toFan x.1 - S.toFan x'.1) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 h
    obtain ⟨a, ha⟩ := hker _ h1
    refine Subtype.ext (eq_of_toFan hC x.2 x'.2 (a := a) ?_).1
    rw [ha, add_sub_cancel]
  have hsurj : Function.Surjective fun x : S.linkCone (C : Set V) ↦ π (S.toFan x.1) := by
    intro z
    obtain ⟨g, -, hg⟩ := exists_local_inverse hC hσ hπ z
    exact ⟨⟨g z, hg.self_of_nhds.1⟩, hg.self_of_nhds.2⟩
  refine ⟨{ toEquiv := Equiv.ofBijective _ ⟨hinj, hsurj⟩
            continuous_toFun := hπc.comp ((continuous_toFan S).comp continuous_subtypeVal)
            continuous_invFun := continuous_iff_continuousAt.2 fun z₀ ↦ ?_ }, ?_⟩
  · obtain ⟨g, hg, hev⟩ := exists_local_inverse hC hσ hπ z₀
    refine IsInducing.subtypeVal.continuousAt_iff.2 (hg.continuousAt.congr (hev.mono fun z hz ↦ ?_))
    have h : Equiv.ofBijective (fun x : S.linkCone (C : Set V) ↦ π (S.toFan x.1)) ⟨hinj, hsurj⟩
        ⟨g z, hz.1⟩ = z := hz.2
    exact (congrArg Subtype.val ((Equiv.symm_apply_eq _).2 h.symm)).symm
  · intro s x y _ hxy
    change π (S.toFan y.1) = s • π (S.toFan x.1)
    rw [hxy, toFan_smul, map_smul]

end

end AsphericalHopfQuestion.Aspherical
