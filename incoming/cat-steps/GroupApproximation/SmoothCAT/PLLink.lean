import GroupApproximation.SmoothCAT.ConicPieces
import GroupApproximation.SmoothCAT.PLCone

/-!
# The links of a piecewise linear sphere are piecewise linear spheres

`plLinkOfVertex` proves `PLLinkOfVertex`. Let `f` be a homogeneous piecewise linear homeomorphism
from the cone over `L` to `ℝ ^ (n + 1)`, let `u` be a vertex, `e` the vector on its ray, and `D` the
cone over the link of `u`. The vectors `R • e + y` with `y` in `D` belong to the cone over `L`. If
`R` is large, compared with the sum of the coordinates of `y`, then `f (R • e + y)` grows by `f e`
when `R` grows by `1` (`IsNear.apply_ray`). So we take one such `R = K * ∑ a, y a` and map `y` to
the class of `f (R • e + y)` modulo the line through `f e`. This is a bijection from `D` to `ℝ ^ n`,
and its inverse is given by `f⁻¹`, far out in the direction of `f e`.
-/

open scoped Topology

namespace SmoothCAT

namespace PLCone

set_option linter.unusedSectionVars false

section Link

variable {U : Type} [Fintype U] [DecidableEq U] {L : Cx U} {u : U}

/-! ### The vector on the ray of a vertex -/

/-- The vector on the ray of the vertex `u`. -/
noncomputable def vtx (u : U) : U → ℝ := Pi.single u 1

theorem vtx_self : vtx u u = 1 := Pi.single_eq_same u 1

theorem vtx_ne {a : U} (h : a ≠ u) : vtx u a = 0 := Pi.single_eq_of_ne h 1

theorem add_vtx_self (R : ℝ) (y : U → ℝ) : (R • vtx u + y) u = R + y u := by
  show R * vtx u u + y u = R + y u
  rw [vtx_self, mul_one]

theorem add_vtx_ne {a : U} (h : a ≠ u) (R : ℝ) (y : U → ℝ) : (R • vtx u + y) a = y a := by
  show R * vtx u a + y a = y a
  rw [vtx_ne h, mul_zero, zero_add]

/-- Replace the coordinate at `u` by zero. -/
noncomputable def drop (u : U) : (U → ℝ) →ₗ[ℝ] (U → ℝ) :=
  LinearMap.id - (LinearMap.proj u : (U → ℝ) →ₗ[ℝ] ℝ).smulRight (vtx u)

theorem drop_apply (x : U → ℝ) (a : U) : drop u x a = x a - x u * vtx u a := rfl

theorem drop_self (x : U → ℝ) : drop u x u = 0 := by
  rw [drop_apply, vtx_self, mul_one, sub_self]

theorem drop_ne {a : U} (h : a ≠ u) (x : U → ℝ) : drop u x a = x a := by
  rw [drop_apply, vtx_ne h, mul_zero, sub_zero]

theorem add_drop (x : U → ℝ) : x u • vtx u + drop u x = x := by
  funext a
  show x u * vtx u a + (x a - x u * vtx u a) = x a
  ring

/-- Add `K` times the sum of the coordinates at `u`. -/
noncomputable def raise (K : ℝ) (u : U) : (U → ℝ) →ₗ[ℝ] (U → ℝ) :=
  (K • Links.sumL U).smulRight (vtx u) + LinearMap.id

theorem raise_apply (K : ℝ) (y : U → ℝ) : raise K u y = (K * ∑ a, y a) • vtx u + y := rfl

/-! ### The cone over the link -/

theorem link_self {y : U → ℝ} (hy : y ∈ (linkCx L u).cone) : y u = 0 := by
  by_contra h
  rcases hy.2 with e | ⟨t, ⟨_, hu, _⟩, ht⟩
  · exact h (congrFun e u)
  · exact hu (ht u h)

theorem add_mem_cone (hu : {u} ∈ L.faces) {y : U → ℝ} (hy : y ∈ (linkCx L u).cone) {R : ℝ}
    (hR : 0 ≤ R) : R • vtx u + y ∈ L.cone := by
  refine ⟨fun a => ?_, Or.inr ?_⟩
  · by_cases h : a = u
    · rw [h, add_vtx_self, link_self hy, add_zero]
      exact hR
    · rw [add_vtx_ne h]
      exact hy.1 a
  · rcases hy.2 with e | ⟨t, ⟨_, _, ht⟩, h⟩
    · refine ⟨{u}, hu, fun a ha => Finset.mem_singleton.2 ?_⟩
      by_contra h
      exact ha ((add_vtx_ne h R y).trans (congrFun e a))
    · refine ⟨insert u t, ht, fun a ha => ?_⟩
      by_cases e : a = u
      · rw [e]
        exact Finset.mem_insert_self u t
      · rw [add_vtx_ne e] at ha
        exact Finset.mem_insert_of_mem (h a ha)

theorem vtx_mem_cone (hu : {u} ∈ L.faces) : vtx u ∈ L.cone := by
  have k := add_mem_cone hu (zero_mem_cone (linkCx L u)) (zero_le_one (α := ℝ))
  rwa [one_smul, add_zero] at k

theorem drop_mem_cone {x : U → ℝ} (hx : x ∈ L.cone) (hu : x u ≠ 0) :
    drop u x ∈ (linkCx L u).cone := by
  refine ⟨fun a => ?_, ?_⟩
  · by_cases h : a = u
    · have k : drop u x a = 0 := by
        rw [h]
        exact drop_self x
      exact k.ge
    · rw [drop_ne h]
      exact hx.1 a
  · rcases hx.2 with e | ⟨s, hs, h⟩
    · exact absurd (congrFun e u) hu
    have hd : ∀ a, drop u x a ≠ 0 → a ∈ s.erase u := by
      intro a ha
      have n : a ≠ u := by
        intro e
        rw [e, drop_self] at ha
        exact ha rfl
      rw [drop_ne n] at ha
      exact Finset.mem_erase.2 ⟨n, h a ha⟩
    by_cases h0 : drop u x = 0
    · exact Or.inl h0
    · obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
      refine Or.inr ⟨s.erase u, ⟨⟨a, hd a ha⟩, Finset.notMem_erase u s, ?_⟩, hd⟩
      rw [Finset.insert_erase (h u hu)]
      exact hs

/-! ### Far out on the ray -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (U → ℝ) → F} {ε K : ℝ}

/-- What is used about `f`: it is homogeneous, and affine on segments of length less than `ε` that
start at the vector of `u`. The number `K` is larger than `1 / ε`. -/
structure IsNear (L : Cx U) (u : U) (f : (U → ℝ) → F) (ε K : ℝ) : Prop where
  face : {u} ∈ L.faces
  hom : ∀ x ∈ L.cone, ∀ t : ℝ, 0 ≤ t → f (t • x) = t • f x
  pos : 0 < K
  large : 1 < ε * K
  radial : ∀ v : U → ℝ, ‖v‖ < ε → (∀ t ∈ Set.Icc (0 : ℝ) 1, vtx u + t • v ∈ L.cone) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f (vtx u + t • v) = f (vtx u) + t • (f (vtx u + v) - f (vtx u))

theorem IsNear.sum_nonneg (h : IsNear L u f ε K) {y : U → ℝ} (hy : y ∈ (linkCx L u).cone) :
    0 ≤ K * ∑ a, y a := mul_nonneg h.pos.le (Finset.sum_nonneg fun a _ => hy.1 a)

theorem IsNear.raise_mem (h : IsNear L u f ε K) {y : U → ℝ} (hy : y ∈ (linkCx L u).cone) :
    raise K u y ∈ L.cone := add_mem_cone h.face hy (h.sum_nonneg hy)

/-- **Far out on the ray of `u` the map `f` grows with constant speed `f (vtx u)`.** -/
theorem IsNear.apply_ray (h : IsNear L u f ε K) {y : U → ℝ} (hy : y ∈ (linkCx L u).cone) {R : ℝ}
    (hR : K * ∑ a, y a ≤ R) :
    f (R • vtx u + y) = f (raise K u y) + (R - K * ∑ a, y a) • f (vtx u) := by
  have he := vtx_mem_cone h.face
  rw [raise_apply]
  by_cases h0 : y = 0
  · have s : ∑ a, y a = 0 := by
      rw [h0]
      exact Finset.sum_const_zero
    rw [s, mul_zero] at hR ⊢
    rw [h0, add_zero, add_zero, sub_zero, h.hom _ he R hR, h.hom _ he 0 le_rfl, zero_smul, zero_add]
  · obtain ⟨hp, -⟩ := Links.unit_mem hy h0
    obtain ⟨S, hS⟩ : ∃ S, S = K * ∑ a, y a := ⟨_, rfl⟩
    have S0 : 0 < S := by
      rw [hS]
      exact mul_pos h.pos hp
    have n : ‖S⁻¹ • y‖ < ε := by
      rw [hS]
      exact norm_small hp h.pos h.large (norm_le_sum hy.1)
    rw [← hS] at hR ⊢
    have R0 : 0 < R := S0.trans_le hR
    have mem : ∀ t : ℝ, 0 ≤ t → vtx u + t • y ∈ L.cone := by
      intro t ht
      have k := add_mem_cone h.face (smul_mem_cone hy ht) (zero_le_one (α := ℝ))
      rwa [one_smul] at k
    have a1 : ∀ T : ℝ, 0 < T → f (T • vtx u + y) = T • f (vtx u + T⁻¹ • y) := by
      intro T hT
      rw [← h.hom _ (mem _ (inv_pos.2 hT).le) T hT.le, smul_add, smul_inv_smul₀ hT.ne']
    have k := h.radial (S⁻¹ • y) n (fun t ht => by
      rw [smul_smul]
      exact mem _ (mul_nonneg ht.1 (inv_pos.2 S0).le)) (R⁻¹ * S)
      ⟨mul_nonneg (inv_pos.2 R0).le S0.le, (inv_mul_le_one₀ R0).2 hR⟩
    have e1 : (R⁻¹ * S) • S⁻¹ • y = R⁻¹ • y := by
      rw [mul_smul, smul_inv_smul₀ S0.ne']
    rw [e1] at k
    rw [a1 R R0, a1 S S0, k, smul_add, mul_smul, smul_inv_smul₀ R0.ne', smul_sub, sub_smul]
    abel

theorem IsNear.eq_of_add (h : IsNear L u f ε K) (inj : Set.InjOn f L.cone) {y y' : U → ℝ}
    (hy : y ∈ (linkCx L u).cone) (hy' : y' ∈ (linkCx L u).cone) {c : ℝ} (hc : 0 ≤ c)
    (e : f (raise K u y) = f (raise K u y') + c • f (vtx u)) : y = y' := by
  have h1 := h.apply_ray hy' (R := K * ∑ a, y' a + c) (le_add_of_nonneg_right hc)
  rw [add_sub_cancel_left, ← e] at h1
  have h2 := inj (add_mem_cone h.face hy' (add_nonneg (h.sum_nonneg hy') hc)) (h.raise_mem hy) h1
  rw [raise_apply] at h2
  funext a
  by_cases n : a = u
  · rw [n, link_self hy, link_self hy']
  · have h3 := congrFun h2 a
    rw [add_vtx_ne n, add_vtx_ne n] at h3
    exact h3.symm

/-! ### The projection along a line -/

/-- A linear map to `ℝ ^ n` whose zeros are the multiples of `w`, with a right inverse. -/
theorem exists_proj {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : w ≠ 0) :
    ∃ (q : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (j : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)),
      (∀ z, q (j z) = z) ∧ q w = 0 ∧ ∀ p, q p = 0 → ∃ c : ℝ, p = c • w := by
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℝ (Fin (n + 1) → ℝ), S = Submodule.span ℝ {w} := ⟨_, rfl⟩
  have h1 : Module.finrank ℝ ((Fin (n + 1) → ℝ) ⧸ S) = Module.finrank ℝ (Fin n → ℝ) := by
    have k := Submodule.finrank_quotient_add_finrank S
    have k1 : Module.finrank ℝ S = 1 := by
      rw [hS]
      exact finrank_span_singleton hw
    rw [k1, Module.finrank_fin_fun] at k
    rw [Module.finrank_fin_fun]
    omega
  obtain ⟨e⟩ : Nonempty (((Fin (n + 1) → ℝ) ⧸ S) ≃ₗ[ℝ] (Fin n → ℝ)) :=
    ⟨LinearEquiv.ofFinrankEq _ _ h1⟩
  obtain ⟨q, hq⟩ : ∃ q : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ), ∀ p, q p = e (S.mkQ p) :=
    ⟨e.toLinearMap ∘ₗ S.mkQ, fun _ => rfl⟩
  have hs : Function.Surjective q := by
    intro z
    obtain ⟨p, hp⟩ := S.mkQ_surjective (e.symm z)
    exact ⟨p, by rw [hq, hp, e.apply_symm_apply]⟩
  obtain ⟨j, hj⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  refine ⟨q, j, fun z => LinearMap.congr_fun hj z, ?_, fun p hp => ?_⟩
  · have k : S.mkQ w = 0 := by
      refine (Submodule.Quotient.mk_eq_zero S).2 ?_
      rw [hS]
      exact Submodule.mem_span_singleton_self w
    rw [hq, k, map_zero]
  · rw [hq] at hp
    have k : S.mkQ p = 0 := e.map_eq_zero_iff.1 hp
    have k1 := (Submodule.Quotient.mk_eq_zero S).1 k
    rw [hS] at k1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 k1
    exact ⟨c, hc.symm⟩

/-! ### The homeomorphism -/

/-- **The cone over the link of a vertex is piecewise linearly homeomorphic to `ℝ ^ n`.** -/
theorem exists_isPLHomeo_link {n : ℕ} (hu : {u} ∈ L.faces) {f : (U → ℝ) → Fin (n + 1) → ℝ}
    {g : (Fin (n + 1) → ℝ) → U → ℝ} (h : IsPLHomeo f g L.cone Set.univ)
    (hf : ∀ x ∈ L.cone, ∀ t : ℝ, 0 ≤ t → f (t • x) = t • f x)
    (hg : ∀ p, ∀ t : ℝ, 0 ≤ t → g (t • p) = t • g p) :
    ∃ P Q, IsPLHomeo P Q (linkCx L u).cone (Set.univ : Set (Fin n → ℝ)) := by
  have he := vtx_mem_cone hu
  obtain ⟨ε, hε, hr⟩ := exists_radial h.affine he
  obtain ⟨K, hK, hKε⟩ := exists_large hε 1
  have G : IsNear L u f ε K := ⟨hu, hf, hK, hKε, hr⟩
  have inj : Set.InjOn f L.cone := by
    intro x hx y hy e
    rw [← h.left_inv x hx, e, h.left_inv y hy]
  have g0 : g 0 = 0 := by
    have k := hg 0 0 le_rfl
    rwa [zero_smul, zero_smul] at k
  have f0 : f 0 = 0 := by
    have k := hf 0 (zero_mem_cone L) 0 le_rfl
    rwa [zero_smul, zero_smul] at k
  obtain ⟨w, hw⟩ : ∃ w, w = f (vtx u) := ⟨_, rfl⟩
  have g1 : g w = vtx u := by rw [hw, h.left_inv _ he]
  have w0 : w ≠ 0 := by
    intro e
    rw [e, g0] at g1
    have k : (0 : ℝ) = 1 := (congrFun g1 u).trans vtx_self
    exact zero_ne_one k
  obtain ⟨q, j, hqj, hqw, hq⟩ := exists_proj w0
  have hq' : ∀ (p : Fin (n + 1) → ℝ) (r : ℝ), q (p + r • w) = q p := by
    intro p r
    rw [map_add, map_smul, hqw, smul_zero, add_zero]
  -- near `w` the map `g` has values far out on the ray of `u`
  have cg : Continuous g := continuousOn_univ.1 h.affine_inv.1
  have cs : Continuous fun x : U → ℝ => K * ∑ a, drop u x a :=
    continuous_const.mul (LinearMap.continuous_of_finiteDimensional (Links.sumL U ∘ₗ drop u))
  have cj : Continuous fun z : Fin n → ℝ => g (w + j z) :=
    cg.comp (continuous_const.add j.continuous_of_finiteDimensional)
  have ev : ∀ᶠ z in 𝓝 (0 : Fin n → ℝ),
      K * ∑ a, drop u (g (w + j z)) a < g (w + j z) u ∧ 0 < g (w + j z) u := by
    have e0 : g (w + j 0) = vtx u := by rw [map_zero, add_zero, g1]
    have d0 : drop u (vtx u) = 0 := by
      funext a
      by_cases e : a = u
      · rw [e]
        exact drop_self _
      · exact (drop_ne e _).trans (vtx_ne e)
    have c0 : ContinuousAt (fun _ : Fin n → ℝ => (0 : ℝ)) 0 := continuousAt_const
    have c1 : ContinuousAt (fun z => K * ∑ a, drop u (g (w + j z)) a) 0 :=
      (cs.comp cj).continuousAt
    have c2 : ContinuousAt (fun z => g (w + j z) u) 0 :=
      ((continuous_apply u).comp cj).continuousAt
    refine (c1.eventually_lt c2 ?_).and (c0.eventually_lt c2 ?_)
    · show K * ∑ a, drop u (g (w + j 0)) a < g (w + j 0) u
      have s : ∑ a, (0 : U → ℝ) a = 0 := Finset.sum_const_zero
      rw [e0, d0, vtx_self, s, mul_zero]
      exact zero_lt_one
    · show 0 < g (w + j 0) u
      rw [e0, vtx_self]
      exact zero_lt_one
  obtain ⟨ρ, hρ, hz⟩ := Metric.eventually_nhds_iff.1 ev
  obtain ⟨M, hM, hMρ⟩ := exists_large hρ 1
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin n → ℝ) → U → ℝ, ∀ z, Q z =
    drop u (g (j z + (M * ∑ i, |z i|) • w)) := ⟨_, fun _ => rfl⟩
  have key : ∀ z, Q z ∈ (linkCx L u).cone ∧ q (f (raise K u (Q z))) = z := by
    intro z
    by_cases h0 : z = 0
    · have s : ∑ i, |z i| = 0 := by
        rw [h0]
        exact Finset.sum_eq_zero fun i _ => abs_zero
      have e : Q z = 0 := by
        rw [hQ, s, mul_zero, zero_smul, add_zero, h0, map_zero, g0, map_zero]
      rw [e, map_zero, f0, map_zero]
      exact ⟨zero_mem_cone _, h0.symm⟩
    · have p0 : 0 < ∑ i, |z i| := (norm_pos_iff.2 h0).trans_le (norm_le_sum_abs z)
      have b := hQ z
      obtain ⟨c, hc⟩ : ∃ c, c = M * ∑ i, |z i| := ⟨_, rfl⟩
      have c0 : 0 < c := by
        rw [hc]
        exact mul_pos hM p0
      have m : ‖c⁻¹ • z‖ < ρ := by
        rw [hc]
        exact norm_small p0 hM hMρ (norm_le_sum_abs z)
      rw [← hc] at b
      have m' : dist (c⁻¹ • z) 0 < ρ := by rwa [dist_zero_right]
      have k0 : K * ∑ a, drop u (g (w + j (c⁻¹ • z))) a < g (w + j (c⁻¹ • z)) u ∧
          0 < g (w + j (c⁻¹ • z)) u := hz m'
      obtain ⟨k1, k2⟩ := k0
      obtain ⟨x, hx⟩ : ∃ x, x = g (w + j (c⁻¹ • z)) := ⟨_, rfl⟩
      rw [← hx] at k1 k2
      have xC : x ∈ L.cone := by
        rw [hx]
        exact h.mapsTo_inv (Set.mem_univ _)
      have e1 : j z + c • w = c • (w + j (c⁻¹ • z)) := by
        rw [smul_add, ← j.map_smul, smul_inv_smul₀ c0.ne', add_comm (j z)]
      have e2 : g (j z + c • w) = c • x := by rw [e1, hg _ c c0.le, hx]
      have e3 : Q z = c • drop u x := by rw [b, e2, (drop u).map_smul]
      have yD : c • drop u x ∈ (linkCx L u).cone := smul_mem_cone (drop_mem_cone xC k2.ne') c0.le
      have e4 : (c * x u) • vtx u + c • drop u x = c • x := by
        rw [mul_smul, ← smul_add, add_drop]
      have k3 : K * ∑ a, (c • drop u x) a ≤ c * x u := by
        have e5 : ∑ a, (c • drop u x) a = c * ∑ a, drop u x a :=
          (Finset.mul_sum Finset.univ (fun a => drop u x a) c).symm
        rw [e5, mul_left_comm]
        exact mul_le_mul_of_nonneg_left k1.le c0.le
      have k4 := G.apply_ray yD k3
      rw [e4, ← e2, h.right_inv _ (Set.mem_univ _), ← hw] at k4
      have k5 := congrArg q k4
      rw [hq', hq', hqj] at k5
      rw [e3]
      exact ⟨yD, k5.symm⟩
  have left : ∀ y ∈ (linkCx L u).cone, ∀ y' ∈ (linkCx L u).cone,
      q (f (raise K u y)) = q (f (raise K u y')) → y = y' := by
    intro y hy y' hy' e
    obtain ⟨c, hc⟩ := hq (f (raise K u y) - f (raise K u y')) (by rw [map_sub, e, sub_self])
    rw [hw] at hc
    have e1 : f (raise K u y) = f (raise K u y') + c • f (vtx u) := by rw [← hc, add_sub_cancel]
    rcases le_total 0 c with h0 | h0
    · exact G.eq_of_add inj hy hy' h0 e1
    · refine (G.eq_of_add inj hy' hy (neg_nonneg.2 h0) ?_).symm
      rw [e1, neg_smul, add_neg_cancel_right]
  refine ⟨fun y => q (f (raise K u y)), Q, ⟨fun _ _ => Set.mem_univ _, fun z _ => (key z).1,
    fun y hy => left _ (key (q (f (raise K u y)))).1 y hy (key _).2, fun z _ => (key z).2, ?_, ?_⟩⟩
  · exact (IsPiecewiseAffineOn.of_linearMap q Set.univ).comp
      (h.affine.comp (IsPiecewiseAffineOn.of_linearMap (raise K u) _) fun y hy => G.raise_mem hy)
      fun _ _ => Set.mem_univ _
  · have k1 : IsPiecewiseAffineOn (fun z : Fin n → ℝ => (M * ∑ i, |z i|) • w) Set.univ :=
      (IsPiecewiseAffineOn.of_linearMap ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight w) Set.univ).comp
        ((IsPiecewiseAffineOn.sum_abs Set.univ).smul M) fun _ _ => Set.mem_univ _
    have k2 : IsPiecewiseAffineOn (fun z : Fin n → ℝ => j z + (M * ∑ i, |z i|) • w) Set.univ :=
      (IsPiecewiseAffineOn.of_linearMap j Set.univ).add k1
    have e : Q = fun z => drop u (g (j z + (M * ∑ i, |z i|) • w)) := funext hQ
    rw [e]
    exact (IsPiecewiseAffineOn.of_linearMap (drop u) Set.univ).comp
      (h.affine_inv.comp k2 fun _ _ => Set.mem_univ _) fun _ _ => Set.mem_univ _

end Link

end PLCone

/-- **The link of a vertex in a piecewise linear sphere is a piecewise linear sphere.** -/
theorem plLinkOfVertex : PLLinkOfVertex := by
  intro m U _ _ L hL u hu
  obtain ⟨f₀, g₀, h₀⟩ := hL
  obtain ⟨f, g, h, hf, hg⟩ := PLCone.exists_homogeneous (PLCone.zero_mem_cone L)
    (fun x hx t ht => PLCone.smul_mem_cone hx ht) h₀
  exact PLCone.exists_isPLHomeo_link hu h hf hg

end SmoothCAT
