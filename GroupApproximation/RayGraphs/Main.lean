import GroupApproximation.RayGraphs.Homotopy

/-!
# `PMap(Γ_{n,0})` and `PMap(Γ_{n,1})` are not isomorphic

A question of Domat, Hoganson and Kwak (arXiv:2309.07885v1, Question 1.4; Question 1.5 in
Ann. H. Lebesgue 8 (2025)). The answer is no, for every `n ≥ 1`, also for the groups without their
topology (`not_isomorphicWithOneMoreRay`).

* The group `PMap(Γ_{n,0})` acts faithfully on the free group on the circles by outer automorphisms.
  All transvections occur, and proper maps carry circles far out to words far out. So the group has
  no free normal subgroup except `1` (`Rigidity.lean`).
* In `Γ_{n,1}` there is one ray without circles. A path from the base point to its end gives a
  preferred representative, so `PMap(Γ_{n,1})` acts faithfully by automorphisms, not only by outer
  ones. A map that drags the ray around a circle acts as an inner automorphism. So the elements that
  act by inner automorphisms form a free normal subgroup that is not trivial.
-/

open Set Topology Filter TopologicalSpace
open scoped unitInterval

noncomputable section

namespace RayGraphs

theorem eq_one_of_empty {B : Type*} {w : FreeGroup B} (h : w ∈ letters (∅ : Set B)) : w = 1 := by
  rw [letters, image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at h
  exact h

variable {n r : ℕ} [Nonempty (Fin n)]

/-! ## Normalised data -/

/-- The map carries far points of the rays without circles to far points of the same rays. -/
def KeepsRays (f : C(RayGraph n r, RayGraph n r)) : Prop :=
  ∀ (i : Fin r) (K : ℕ), ∃ N : ℕ, ∀ x ∈ region (Sum.inr i) N, f x ∈ region (Sum.inr i) K

/-- The function is `1` far out on the rays without circles. -/
def IsNorm (κ : RayGraph n r → FreeGroup (Fin n × ℕ)) : Prop :=
  ∀ i : Fin r, ∃ N : ℕ, ∀ x ∈ region (Sum.inr i) N, κ x = 1

theorem keepsRays_of_fixesEnd {f : C(RayGraph n r, RayGraph n r)}
    (h : ∀ e : SpaceEnd (RayGraph n r), FixesEnd f e) : KeepsRays f :=
  fun i K ↦ exists_of_fixesEnd (h (rayEnd (Sum.inr i))) K

omit [Nonempty (Fin n)] in
theorem KeepsRays.comp {f g : C(RayGraph n r, RayGraph n r)} (hg : KeepsRays g)
    (hf : KeepsRays f) : KeepsRays (g.comp f) := by
  intro i K
  obtain ⟨N, hN⟩ := hg i K
  obtain ⟨M, hM⟩ := hf i N
  exact ⟨M, fun x hx ↦ hN _ (hM x hx)⟩

omit [Nonempty (Fin n)] in
theorem isNorm_one : IsNorm fun _ : RayGraph n r ↦ (1 : FreeGroup (Fin n × ℕ)) :=
  fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩

omit [Nonempty (Fin n)] in
theorem IsNorm.comp {f : C(RayGraph n r, RayGraph n r)} (hf : KeepsRays f)
    {κ μ : RayGraph n r → FreeGroup (Fin n × ℕ)} (hκ : IsNorm κ) (hμ : IsNorm μ)
    (b : FreeGroup (Fin n × ℕ) →* FreeGroup (Fin n × ℕ)) :
    IsNorm fun x ↦ b (κ x) * μ (f x) := by
  intro i
  obtain ⟨N, hN⟩ := hκ i
  obtain ⟨M, hM⟩ := hμ i
  obtain ⟨L, hL⟩ := hf i M
  refine ⟨max N L, fun x hx ↦ ?_⟩
  have h1 : b (κ x) * μ (f x) = 1 := by
    rw [hN x (region_mono _ (le_max_left _ _) hx),
      hM _ (hL x (region_mono _ (le_max_right _ _) hx)), map_one, one_mul]
  exact h1

/-- Far out on a ray without circles, the function `κ` is constant. -/
theorem exists_const {f : C(RayGraph n r, RayGraph n r)} (hf : KeepsRays f)
    {a : FreeGroup (Fin n × ℕ) →* FreeGroup (Fin n × ℕ)} {κ : RayGraph n r → FreeGroup (Fin n × ℕ)}
    (hd : (graphLoops n r).IsData f a κ) (i : Fin r) :
    ∃ (c : FreeGroup (Fin n × ℕ)) (N : ℕ), ∀ x ∈ region (Sum.inr i) N, κ x = c := by
  obtain ⟨N, hN⟩ := hf i 0
  have hv : (vert (some (Sum.inr i, N)) : RayGraph n r) ∈ region (Sum.inr i) N :=
    vert_mem_region _ le_rfl
  refine ⟨κ (vert (some (Sum.inr i, N))), N, fun x hx ↦ ?_⟩
  have h1 := data_mem_far hd hN hv hx (one_mem _)
  rw [map_one, mul_one, far_inr] at h1
  exact (inv_mul_eq_one.1 (eq_one_of_empty h1)).symm

/-- With at most one ray without circles, the data can be normalised. -/
theorem exists_norm [Subsingleton (Fin r)] {f : C(RayGraph n r, RayGraph n r)}
    (hf : KeepsRays f) : ∃ a κ, (graphLoops n r).IsData f a κ ∧ IsNorm κ := by
  obtain ⟨a, κ, hd, -⟩ := (graphLoops n r).exists_isData f
  rcases isEmpty_or_nonempty (Fin r) with h | ⟨⟨i⟩⟩
  · exact ⟨a, κ, hd, fun i ↦ h.elim i⟩
  · obtain ⟨c, N, hc⟩ := exists_const hf hd i
    refine ⟨_, _, hd.conj c⁻¹, fun i' ↦ ⟨N, fun x hx ↦ ?_⟩⟩
    rw [Subsingleton.elim i' i] at hx
    have h1 : c⁻¹ * κ x = 1 := by rw [hc x hx, inv_mul_cancel]
    exact h1

/-- Properly homotopic maps have the same normalised endomorphisms. -/
theorem norm_of_homotopic {f f' : C(RayGraph n r, RayGraph n r)} (h : ProperlyHomotopic f f')
    (hf : KeepsRays f) {a : FreeGroup (Fin n × ℕ) →* FreeGroup (Fin n × ℕ)}
    {κ : RayGraph n r → FreeGroup (Fin n × ℕ)} (hd : (graphLoops n r).IsData f a κ)
    (hκ : IsNorm κ) : ∃ κ', (graphLoops n r).IsData f' a κ' ∧ IsNorm κ' := by
  obtain ⟨H, hH⟩ := h
  refine ⟨_, hd.of_homotopy H, fun i ↦ ?_⟩
  obtain ⟨N₁, h1⟩ := hκ i
  obtain ⟨N₂, h2⟩ := hf i 0
  obtain ⟨R, hR⟩ := (isProperMap_iff_homotopy H).1 hH (((0 : ℕ) : ℝ) + 1 / 2)
  obtain ⟨N₃, h3⟩ := exists_nat_ge R
  refine ⟨N₁ + N₂ + N₃, fun x hx ↦ ?_⟩
  have hx1 : x ∈ region (Sum.inr i) N₁ := region_mono _ (by omega) hx
  have hx2 : x ∈ region (Sum.inr i) N₂ := region_mono _ (by omega) hx
  have hx3 : x ∈ region (Sum.inr i) N₃ := region_mono _ (by omega) hx
  have h4 : range (H.evalAt x) ⊆ region (Sum.inr i) 0 := by
    refine subset_region (isPreconnected_range (H.evalAt x).continuous) ?_
      ⟨0, (H.evalAt x).source⟩ (h2 x hx2)
    rintro _ ⟨t, rfl⟩
    have h5 := height_of_region hx3
    have h7 : R ≤ height x := by linarith
    exact hR (t, x) h7
  have h6 := wind_mem_far (H.evalAt x) fun t ↦ h4 (mem_range_self t)
  rw [far_inr] at h6
  have h7 : κ x * (graphLoops n r).wind (H.evalAt x).toContinuousMap = 1 := by
    rw [h1 x hx1, one_mul, eq_one_of_empty h6]
  exact h7

/-- Normalised data are unique, up to a conjugation if every ray has circles. -/
theorem norm_unique {f : C(RayGraph n r, RayGraph n r)}
    {a b : FreeGroup (Fin n × ℕ) →* FreeGroup (Fin n × ℕ)}
    {κ μ : RayGraph n r → FreeGroup (Fin n × ℕ)} (hd : (graphLoops n r).IsData f a κ)
    (hκ : IsNorm κ) (hd' : (graphLoops n r).IsData f b μ) (hμ : IsNorm μ) :
    ∃ u, (∀ w, b w = u * a w * u⁻¹) ∧ (Nonempty (Fin r) → u = 1) := by
  obtain ⟨u, hu, hu'⟩ := hd.exists_conj hd'
  refine ⟨u, hu, ?_⟩
  rintro ⟨i⟩
  obtain ⟨N, hN⟩ := hκ i
  obtain ⟨M, hM⟩ := hμ i
  have h1 : (vert (some (Sum.inr i, max N M)) : RayGraph n r) ∈ region (Sum.inr i) N :=
    vert_mem_region _ (le_max_left _ _)
  have h2 : (vert (some (Sum.inr i, max N M)) : RayGraph n r) ∈ region (Sum.inr i) M :=
    vert_mem_region _ (le_max_right _ _)
  have h3 := hu' (vert (some (Sum.inr i, max N M)))
  rw [hN _ h1, hM _ h2, mul_one] at h3
  exact h3.symm

/-! ## The action on the free group -/

/-- The automorphism `a` belongs to the mapping class `u`, with the normalisation at the rays
without circles. -/
def Acts (u : PureMappingClassGroup (RayGraph n r)) (a : MulAut (FreeGroup (Fin n × ℕ))) : Prop :=
  ∃ (f : ProperSelfMap (RayGraph n r)) (κ : RayGraph n r → FreeGroup (Fin n × ℕ)),
    (f : (properHomotopyCon (RayGraph n r)).Quotient) = u.1.val ∧
      (graphLoops n r).IsData f.toMap (MulEquiv.toMonoidHom a) κ ∧ IsNorm κ

omit [Nonempty (Fin n)] in
theorem fixesEnd_of_rep {u : PureMappingClassGroup (RayGraph n r)}
    {f : ProperSelfMap (RayGraph n r)}
    (h : (f : (properHomotopyCon (RayGraph n r)).Quotient) = u.1.val)
    (e : SpaceEnd (RayGraph n r)) : FixesEnd f.toMap e := by
  have h1 : ∀ f : ProperSelfMap (RayGraph n r),
      (f : (properHomotopyCon (RayGraph n r)).Quotient) = u.1.val →
      ∀ e : SpaceEnd (RayGraph n r), FixesEnd f.toMap e := u.2
  exact h1 f h e

theorem keepsRays_of_rep {u : PureMappingClassGroup (RayGraph n r)}
    {f : ProperSelfMap (RayGraph n r)}
    (h : (f : (properHomotopyCon (RayGraph n r)).Quotient) = u.1.val) : KeepsRays f.toMap :=
  keepsRays_of_fixesEnd (fixesEnd_of_rep h)

theorem Acts.mul {u v : PureMappingClassGroup (RayGraph n r)}
    {a b : MulAut (FreeGroup (Fin n × ℕ))} (hu : Acts u a) (hv : Acts v b) :
    Acts (u * v) (a * b) := by
  obtain ⟨f, κ, hf, hd, hκ⟩ := hu
  obtain ⟨g, μ, hg, hd', hμ⟩ := hv
  refine ⟨f * g, fun x ↦ MulEquiv.toMonoidHom a (μ x) * κ (g.toMap x), ?_, ?_,
    IsNorm.comp (keepsRays_of_rep hg) hμ hκ _⟩
  · change (f : (properHomotopyCon (RayGraph n r)).Quotient) *
      (g : (properHomotopyCon (RayGraph n r)).Quotient) = u.1.val * v.1.val
    rw [hf, hg]
  · have h1 : MulEquiv.toMonoidHom (a * b) =
        (MulEquiv.toMonoidHom a).comp (MulEquiv.toMonoidHom b) := MonoidHom.ext fun _ ↦ rfl
    rw [h1]
    exact hd.comp hd'

theorem Acts.unique {u : PureMappingClassGroup (RayGraph n r)}
    {a b : MulAut (FreeGroup (Fin n × ℕ))} (ha : Acts u a) (hb : Acts u b) :
    ∃ v, b = MulAut.conj v * a ∧ (Nonempty (Fin r) → v = 1) := by
  obtain ⟨f, κ, hf, hd, hκ⟩ := ha
  obtain ⟨g, μ, hg, hd', hμ⟩ := hb
  have h1 : ProperlyHomotopic f.toMap g.toMap := properHomotopyCon_iff.1 (hf.trans hg.symm)
  obtain ⟨κ', hd1, hκ'⟩ := norm_of_homotopic h1 (keepsRays_of_rep hf) hd hκ
  obtain ⟨v, hv, hv'⟩ := norm_unique hd1 hκ' hd' hμ
  exact ⟨v, MulEquiv.ext fun w ↦ hv w, hv'⟩

omit [Nonempty (Fin n)] in
theorem toMonoidHom_one : MulEquiv.toMonoidHom (1 : MulAut (FreeGroup (Fin n × ℕ))) =
    MonoidHom.id (FreeGroup (Fin n × ℕ)) := MonoidHom.ext fun _ ↦ rfl

theorem acts_one : Acts (1 : PureMappingClassGroup (RayGraph n r)) 1 := by
  refine ⟨1, fun _ ↦ 1, rfl, ?_, isNorm_one⟩
  rw [toMonoidHom_one]
  exact LoopSystem.IsData.id

/-- If every ray has circles, only the outer automorphism is determined. -/
theorem Acts.conj_mul [IsEmpty (Fin r)] {u : PureMappingClassGroup (RayGraph n r)}
    {a : MulAut (FreeGroup (Fin n × ℕ))} (h : Acts u a) (v : FreeGroup (Fin n × ℕ)) :
    Acts u (MulAut.conj v * a) := by
  obtain ⟨f, κ, hf, hd, -⟩ := h
  refine ⟨f, fun x ↦ v * κ x, hf, ?_, fun i ↦ isEmptyElim i⟩
  have h1 : MulEquiv.toMonoidHom (MulAut.conj v * a) =
      (MulEquiv.toMonoidHom (MulAut.conj v)).comp (MulEquiv.toMonoidHom a) :=
    MonoidHom.ext fun _ ↦ rfl
  rw [h1]
  exact hd.conj v

theorem exists_conj_of_comp {f g : ProperSelfMap (RayGraph n r)}
    (h : ((g * f : ProperSelfMap (RayGraph n r)) : (properHomotopyCon (RayGraph n r)).Quotient) =
      ((1 : ProperSelfMap (RayGraph n r)) : (properHomotopyCon (RayGraph n r)).Quotient))
    (hf : KeepsRays f.toMap) (hg : KeepsRays g.toMap)
    {a b : FreeGroup (Fin n × ℕ) →* FreeGroup (Fin n × ℕ)}
    {κ μ : RayGraph n r → FreeGroup (Fin n × ℕ)} (hd : (graphLoops n r).IsData f.toMap a κ)
    (hκ : IsNorm κ) (hd' : (graphLoops n r).IsData g.toMap b μ) (hμ : IsNorm μ) :
    ∃ v, ∀ w, b (a w) = v * w * v⁻¹ := by
  have h1 : ProperlyHomotopic (g.toMap.comp f.toMap) (ContinuousMap.id (RayGraph n r)) :=
    properHomotopyCon_iff.1 h
  obtain ⟨κ', hd1, hκ'⟩ := norm_of_homotopic h1 (hg.comp hf) (hd'.comp hd) (hκ.comp hf hμ b)
  obtain ⟨v, hv, -⟩ := norm_unique LoopSystem.IsData.id isNorm_one hd1 hκ'
  exact ⟨v, hv⟩

/-- With at most one ray without circles, every pure mapping class acts. -/
theorem exists_acts [Subsingleton (Fin r)] (u : PureMappingClassGroup (RayGraph n r)) :
    ∃ a, Acts u a := by
  obtain ⟨f, hf⟩ := Con.mk'_surjective (c := properHomotopyCon (RayGraph n r)) u.1.val
  obtain ⟨g, hg⟩ := Con.mk'_surjective (c := properHomotopyCon (RayGraph n r)) (u⁻¹).1.val
  have hf' : (f : (properHomotopyCon (RayGraph n r)).Quotient) = u.1.val := hf
  have hg' : (g : (properHomotopyCon (RayGraph n r)).Quotient) = (u⁻¹).1.val := hg
  have kf := keepsRays_of_rep hf'
  have kg := keepsRays_of_rep hg'
  obtain ⟨a, κ, hd, hκ⟩ := exists_norm kf
  obtain ⟨b, μ, hd', hμ⟩ := exists_norm kg
  have hgf : ((g * f : ProperSelfMap (RayGraph n r)) :
      (properHomotopyCon (RayGraph n r)).Quotient) =
      ((1 : ProperSelfMap (RayGraph n r)) : (properHomotopyCon (RayGraph n r)).Quotient) := by
    change (g : (properHomotopyCon (RayGraph n r)).Quotient) *
      (f : (properHomotopyCon (RayGraph n r)).Quotient) = 1
    rw [hf', hg']
    exact u.1.inv_mul
  have hfg : ((f * g : ProperSelfMap (RayGraph n r)) :
      (properHomotopyCon (RayGraph n r)).Quotient) =
      ((1 : ProperSelfMap (RayGraph n r)) : (properHomotopyCon (RayGraph n r)).Quotient) := by
    change (f : (properHomotopyCon (RayGraph n r)).Quotient) *
      (g : (properHomotopyCon (RayGraph n r)).Quotient) = 1
    rw [hf', hg']
    exact u.1.mul_inv
  obtain ⟨v, hv⟩ := exists_conj_of_comp hgf kf kg hd hκ hd' hμ
  obtain ⟨v', hv'⟩ := exists_conj_of_comp hfg kg kf hd' hμ hd hκ
  have hbij : Function.Bijective a := by
    constructor
    · intro w w' h
      have h1 := congrArg b h
      rw [hv, hv] at h1
      exact mul_left_cancel (mul_right_cancel h1)
    · intro w
      refine ⟨b (v'⁻¹ * w * v'), ?_⟩
      rw [hv']
      group
  refine ⟨MulEquiv.ofBijective a hbij, f, κ, hf', ?_, hκ⟩
  have h1 : MulEquiv.toMonoidHom (MulEquiv.ofBijective a hbij) = a := MonoidHom.ext fun _ ↦ rfl
  rw [h1]
  exact hd

/-- The action is faithful. -/
theorem eq_one_of_acts {u : PureMappingClassGroup (RayGraph n r)} (h : Acts u 1) : u = 1 := by
  obtain ⟨f, κ, hf, hd, hκ⟩ := h
  rw [toMonoidHom_one] at hd
  have h1 := properlyHomotopic_id f.proper hd (keepsRays_of_rep hf) hκ
  have h2 : ((1 : ProperSelfMap (RayGraph n r)) : (properHomotopyCon (RayGraph n r)).Quotient) =
      f := properHomotopyCon_iff.2 h1
  exact Subtype.ext (Units.ext (hf.symm.trans h2.symm))

/-- Two maps that act by inverse automorphisms give a pure mapping class. -/
theorem exists_acts_of_maps {a : MulAut (FreeGroup (Fin n × ℕ))}
    (h : ∀ b, b = a ∨ b = a⁻¹ → ∃ f : ProperSelfMap (RayGraph n r),
      (∀ e : SpaceEnd (RayGraph n r), FixesEnd f.toMap e) ∧
        ∃ κ, (graphLoops n r).IsData f.toMap (MulEquiv.toMonoidHom b) κ ∧ IsNorm κ) :
    ∃ u : PureMappingClassGroup (RayGraph n r), Acts u a := by
  obtain ⟨f, hf, κ, hd, hκ⟩ := h a (Or.inl rfl)
  obtain ⟨g, hg, μ, hd', hμ⟩ := h a⁻¹ (Or.inr rfl)
  have h1 : ((f * g : ProperSelfMap (RayGraph n r)) :
      (properHomotopyCon (RayGraph n r)).Quotient) =
      ((1 : ProperSelfMap (RayGraph n r)) : (properHomotopyCon (RayGraph n r)).Quotient) := by
    have h2 := hd.comp hd'
    have h3 : (MulEquiv.toMonoidHom a).comp (MulEquiv.toMonoidHom a⁻¹) = MonoidHom.id _ :=
      MonoidHom.ext fun w ↦ MulAut.apply_inv_self _ a w
    rw [h3] at h2
    refine Eq.symm (properHomotopyCon_iff.2 ?_)
    exact properlyHomotopic_id (f * g).proper h2
      ((keepsRays_of_fixesEnd hf).comp (keepsRays_of_fixesEnd hg))
      (hμ.comp (keepsRays_of_fixesEnd hg) hκ _)
  have h1' : ((g * f : ProperSelfMap (RayGraph n r)) :
      (properHomotopyCon (RayGraph n r)).Quotient) =
      ((1 : ProperSelfMap (RayGraph n r)) : (properHomotopyCon (RayGraph n r)).Quotient) := by
    have h2 := hd'.comp hd
    have h3 : (MulEquiv.toMonoidHom a⁻¹).comp (MulEquiv.toMonoidHom a) = MonoidHom.id _ :=
      MonoidHom.ext fun w ↦ MulAut.inv_apply_self _ a w
    rw [h3] at h2
    refine Eq.symm (properHomotopyCon_iff.2 ?_)
    exact properlyHomotopic_id (g * f).proper h2
      ((keepsRays_of_fixesEnd hg).comp (keepsRays_of_fixesEnd hf))
      (hκ.comp (keepsRays_of_fixesEnd hf) hμ _)
  let U : MappingClassGroup (RayGraph n r) := ⟨f, g, h1, h1'⟩
  have hU' : ∀ f' : ProperSelfMap (RayGraph n r),
      (f' : (properHomotopyCon (RayGraph n r)).Quotient) = U.val →
      ∀ e : SpaceEnd (RayGraph n r), FixesEnd f'.toMap e := by
    intro f' hf' e
    have h2 : (f : (properHomotopyCon (RayGraph n r)).Quotient) = f' := hf'.symm
    exact (hf e).of_properlyHomotopic (properHomotopyCon_iff.1 h2)
  have hU : U ∈ PureMappingClassGroup (RayGraph n r) := hU'
  exact ⟨⟨U, hU⟩, f, κ, rfl, hd, hκ⟩

/-- Automorphisms that come from proper maps are asymptotic. -/
theorem Acts.asymptotic {u : PureMappingClassGroup (RayGraph n r)}
    {a : MulAut (FreeGroup (Fin n × ℕ))} (h : Acts u a) : Asymptotic a := by
  obtain ⟨f, κ, -, hd, -⟩ := h
  intro K i
  obtain ⟨j', N, hN⟩ := exists_region_image f.proper (Sum.inl i) K
  have hv : (vert (some (Sum.inl i, N)) : RayGraph n r) ∈ region (Sum.inl i) N :=
    vert_mem_region _ le_rfl
  have h1 : ∀ k, N ≤ k → (κ (vert (some (Sum.inl i, N))))⁻¹ * a (FreeGroup.of (i, k)) *
      κ (vert (some (Sum.inl i, N))) ∈ letters (far j' K) :=
    fun k hk ↦ data_mem_far hd hN hv hv (of_mem_letters ⟨rfl, hk⟩)
  rcases j' with i' | i'
  · refine ⟨κ (vert (some (Sum.inl i, N))), i', N, fun k hk ↦ ?_⟩
    rw [← far_inl (r := r) i' K]
    exact h1 k hk
  · refine ⟨κ (vert (some (Sum.inl i, N))), i, N, fun k hk ↦ letters_mono ?_ (h1 k hk)⟩
    rw [far_inr]
    exact empty_subset _

/-! ## Maps that change one edge -/

/-- The map that is the identity on all edges except `e₀`, which goes along the path `ω`. -/
theorem exists_modify (e₀ : Edge n r) (ω : Path (vert (src e₀)) (vert (tgt e₀))) :
    ∃ f : ProperSelfMap (RayGraph n r), (∀ e, e ≠ e₀ → ∀ s, f.toMap (edge e s) = edge e s) ∧
      (∀ s, f.toMap (edge e₀ s) = ω s) ∧
      (∀ e : SpaceEnd (RayGraph n r), FixesEnd f.toMap e) ∧
      ∀ (j : Fin n ⊕ Fin r), ∀ x ∈ region j (lev e₀ + 2), f.toMap x = x := by
  classical
  obtain ⟨G, hG⟩ := exists_glue (Z := RayGraph n r) vert fun e ↦
    if h : e = e₀ then ω.cast (by rw [h]) (by rw [h]) else edge e
  have h1 : ∀ e, e ≠ e₀ → ∀ s, G (edge e s) = edge e s := by
    intro e he s
    rw [hG, dif_neg he]
  have h2 : ∀ s, G (edge e₀ s) = ω s := by
    intro s
    refine (hG e₀ s).trans ?_
    exact DFunLike.congr_fun (dif_pos rfl) s
  have h3 : ∀ x, (lev e₀ : ℝ) + 2 ≤ height x → G x = x := by
    intro x hx
    obtain ⟨e, s, rfl⟩ := exists_edge x
    refine h1 e ?_ s
    intro he
    have h4 := height_le_lev e s
    rw [congrArg lev he] at h4
    linarith
  refine ⟨⟨G, isProperMap_of_eq G h3⟩, h1, h2, fixesEnd_of_eq h3, fun j x hx ↦ h3 x ?_⟩
  have h4 := height_of_region hx
  rw [Nat.cast_add, Nat.cast_ofNat] at h4
  linarith

section Kappa

variable {f : C(RayGraph n r, RayGraph n r)}
  {a : FreeGroup (Fin n × ℕ) →* FreeGroup (Fin n × ℕ)} {κ : RayGraph n r → FreeGroup (Fin n × ℕ)}

theorem data_edge (hd : (graphLoops n r).IsData f a κ) (e : Edge n r)
    (h : ∀ s, f (edge e s) = edge e s) : (graphLoops n r).wind (edge e).toContinuousMap =
      (κ (vert (src e)))⁻¹ * a ((graphLoops n r).wind (edge e).toContinuousMap) *
        κ (vert (tgt e)) := by
  have h1 := hd (edge e)
  have h2 : f.comp (edge e).toContinuousMap = (edge e).toContinuousMap := ContinuousMap.ext h
  rw [h2] at h1
  exact h1

/-- On a segment that is not moved, `κ` has the same value at both ends. -/
theorem kappa_segment (hd : (graphLoops n r).IsData f a κ) (j : Fin n ⊕ Fin r) (k : ℕ)
    (h : ∀ s, f (edge (.inl (j, k)) s) = edge (.inl (j, k)) s) :
    κ (vert (src (.inl (j, k)))) = κ (vert (some (j, k))) := by
  have h1 := data_edge hd (.inl (j, k)) h
  rw [wind_edge_inl, map_one, mul_one] at h1
  exact inv_mul_eq_one.1 h1.symm

theorem kappa_vert (hd : (graphLoops n r).IsData f a κ) (j : Fin n ⊕ Fin r)
    (h : ∀ k s, f (edge (.inl (j, k)) s) = edge (.inl (j, k)) s) (k : ℕ) :
    κ (vert (some (j, k))) = κ origin := by
  induction k with
  | zero => exact (kappa_segment hd j 0 (h 0)).symm
  | succ k ih => exact (kappa_segment hd j (k + 1) (h (k + 1))).symm.trans ih

theorem kappa_vert' (hd : (graphLoops n r).IsData f a κ) (j : Fin n ⊕ Fin r)
    (h : ∀ k s, f (edge (.inl (j, k + 1)) s) = edge (.inl (j, k + 1)) s) (k : ℕ) :
    κ (vert (some (j, k))) = κ (vert (some (j, 0))) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (kappa_segment hd j (k + 1) (h k)).symm.trans ih

/-- On a region that is not moved, `κ` is constant. -/
theorem kappa_region (hd : (graphLoops n r).IsData f a κ) (j : Fin n ⊕ Fin r) (N : ℕ)
    (h : ∀ x ∈ region j N, f x = x) {x : RayGraph n r} (hx : x ∈ region j N) :
    κ x = κ (vert (some (j, N))) := by
  obtain ⟨p, hp, hp'⟩ := exists_wind_region (vert_mem_region j (le_refl N)) hx (one_mem _)
  have h1 := hd p
  have h2 : f.comp p.toContinuousMap = p.toContinuousMap := ContinuousMap.ext fun t ↦ h _ (hp' t)
  rw [h2, hp, map_one, mul_one] at h1
  exact (inv_mul_eq_one.1 h1.symm).symm

/-- A circle that is not moved, at a vertex with `κ = 1`. -/
theorem data_circle (hd : (graphLoops n r).IsData f a κ) (b : Fin n × ℕ)
    (h : ∀ s, f (edge (.inr b) s) = edge (.inr b) s)
    (hκ : κ (vert (some (Sum.inl b.1, b.2))) = 1) : a (FreeGroup.of b) = FreeGroup.of b := by
  obtain ⟨i, k⟩ := b
  have h1 := data_edge hd (.inr (i, k)) h
  have hs : κ (vert (src (.inr (i, k)))) = 1 := hκ
  have ht : κ (vert (tgt (.inr (i, k)))) = 1 := hκ
  rw [wind_edge_inr, hs, ht, inv_one, one_mul, mul_one] at h1
  exact h1.symm

end Kappa

/-- A map that acts as `y ↦ y g`. -/
theorem exists_tweak_map (y : Fin n × ℕ) (g : FreeGroup (Fin n × ℕ)) :
    ∃ f : ProperSelfMap (RayGraph n r), (∀ e : SpaceEnd (RayGraph n r), FixesEnd f.toMap e) ∧
      ∃ κ, (graphLoops n r).IsData f.toMap (tweak y g) κ ∧ IsNorm κ := by
  obtain ⟨i, k⟩ := y
  obtain ⟨ω, hω⟩ := (graphLoops n r).exists_wind (vert (src (.inr (i, k))))
    (vert (tgt (.inr (i, k)))) (FreeGroup.of (i, k) * g)
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_modify (.inr (i, k)) ω
  obtain ⟨a, κ, hd, hκ⟩ := (graphLoops n r).exists_isData f.toMap
  have hκ0 : κ origin = 1 := hκ
  have hv : ∀ (j : Fin n ⊕ Fin r) (k : ℕ), κ (vert (some (j, k))) = 1 := by
    intro j k
    rw [kappa_vert hd j (fun k s ↦ h1 _ Sum.inl_ne_inr s) k, hκ0]
  have ha : a = tweak (i, k) g := by
    refine FreeGroup.ext_hom _ _ fun b ↦ ?_
    by_cases hb : b = (i, k)
    · rw [hb, tweak_self]
      have h5 := hd (edge (.inr (i, k)))
      have h6 : f.toMap.comp (edge (.inr (i, k))).toContinuousMap = ω.toContinuousMap :=
        ContinuousMap.ext h2
      have hs : κ (vert (src (.inr (i, k)))) = 1 := hv _ _
      have ht : κ (vert (tgt (.inr (i, k)))) = 1 := hv _ _
      rw [h6, hω, wind_edge_inr, hs, ht, inv_one, one_mul, mul_one] at h5
      exact h5.symm
    · rw [tweak_of_ne hb]
      exact data_circle hd b (h1 _ fun h ↦ hb (Sum.inr_injective h)) (hv _ _)
  rw [ha] at hd
  refine ⟨f, h3, κ, hd, fun _ ↦ ⟨lev (.inr (i, k) : Edge n r) + 2, fun x hx ↦ ?_⟩⟩
  rw [kappa_region hd _ _ (h4 _) hx, hv]

/-- A map that drags the ray without circles along a loop with word `w`. -/
theorem exists_drag_map [Subsingleton (Fin r)] (i₀ : Fin r) (w : FreeGroup (Fin n × ℕ)) :
    ∃ f : ProperSelfMap (RayGraph n r), (∀ e : SpaceEnd (RayGraph n r), FixesEnd f.toMap e) ∧
      ∃ κ, (graphLoops n r).IsData f.toMap (MulEquiv.toMonoidHom (MulAut.conj w⁻¹)) κ ∧
        IsNorm κ := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : Edge n r, e₀ = .inl (Sum.inr i₀, 0) := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ := (graphLoops n r).exists_wind (vert (src e₀)) (vert (tgt e₀)) w
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_modify e₀ ω
  obtain ⟨a, κ, hd, hκ⟩ := (graphLoops n r).exists_isData f.toMap
  have hκ0 : κ origin = 1 := hκ
  have hv : ∀ (i : Fin n) (k : ℕ), κ (vert (some (Sum.inl i, k))) = 1 := by
    intro i k
    refine (kappa_vert hd (Sum.inl i) (fun k s ↦ h1 _ ?_ s) k).trans hκ0
    rw [he₀]
    intro h
    exact Sum.inl_ne_inr (congrArg Prod.fst (Sum.inl_injective h))
  have ha : a = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun b ↦ data_circle hd b (h1 _ ?_) (hv _ _)
    rw [he₀]
    exact Sum.inr_ne_inl
  have hw : κ (vert (some (Sum.inr i₀, 0))) = w := by
    have h5 := hd (edge e₀)
    have h6 : f.toMap.comp (edge e₀).toContinuousMap = ω.toContinuousMap := ContinuousMap.ext h2
    rw [h6, hω] at h5
    subst he₀
    have hs : κ (vert (src (.inl (Sum.inr i₀, 0)))) = 1 := hκ0
    rw [wind_edge_inl, map_one, mul_one, hs, inv_one, one_mul] at h5
    exact h5.symm
  have hw' : ∀ k, κ (vert (some (Sum.inr i₀, k))) = w := by
    intro k
    refine (kappa_vert' hd (Sum.inr i₀) (fun k s ↦ h1 _ ?_ s) k).trans hw
    rw [he₀]
    intro h
    exact absurd (congrArg Prod.snd (Sum.inl_injective h)) (Nat.succ_ne_zero k)
  have hd' := hd.conj w⁻¹
  rw [ha, MonoidHom.comp_id] at hd'
  refine ⟨f, h3, _, hd', fun i ↦ ⟨lev e₀ + 2, fun x hx ↦ ?_⟩⟩
  rw [Subsingleton.elim i i₀] at hx
  have h5 : w⁻¹ * κ x = 1 := by rw [kappa_region hd _ _ (h4 _) hx, hw', inv_mul_cancel]
  exact h5

/-- All transvections come from pure mapping classes. -/
theorem exists_acts_transvection (y x : Fin n × ℕ) (h : x ≠ y) :
    ∃ u : PureMappingClassGroup (RayGraph n r), Acts u (transvection y x h) := by
  refine exists_acts_of_maps ?_
  rintro b (rfl | rfl)
  · obtain ⟨f, hf, κ, hd, hκ⟩ := exists_tweak_map (r := r) y (FreeGroup.of x)
    refine ⟨f, hf, κ, ?_, hκ⟩
    have h1 : MulEquiv.toMonoidHom (transvection y x h) = tweak y (FreeGroup.of x) :=
      MonoidHom.ext fun w ↦ transvection_apply h w
    rw [h1]
    exact hd
  · obtain ⟨f, hf, κ, hd, hκ⟩ := exists_tweak_map (r := r) y (FreeGroup.of x)⁻¹
    refine ⟨f, hf, κ, ?_, hκ⟩
    have h1 : MulEquiv.toMonoidHom (transvection y x h)⁻¹ = tweak y (FreeGroup.of x)⁻¹ :=
      MonoidHom.ext fun w ↦ transvection_inv_apply h w
    rw [h1]
    exact hd

/-- If there is one ray without circles, all inner automorphisms come from pure mapping classes. -/
theorem exists_acts_conj [Subsingleton (Fin r)] (i₀ : Fin r) (v : FreeGroup (Fin n × ℕ)) :
    ∃ u : PureMappingClassGroup (RayGraph n r), Acts u (MulAut.conj v) := by
  refine exists_acts_of_maps ?_
  rintro b (rfl | rfl)
  · have h1 := exists_drag_map i₀ v⁻¹
    rwa [inv_inv] at h1
  · have h1 := exists_drag_map i₀ v
    rwa [map_inv MulAut.conj v] at h1

/-! ## The two groups -/

/-- `PMap(Γ_{n,0})` acts by outer automorphisms. -/
def outerData (n : ℕ) [Nonempty (Fin n)] :
    OuterData (PureMappingClassGroup (RayGraph n 0)) (Fin n × ℕ) where
  Rel := Acts
  exists_rel := exists_acts
  mul := Acts.mul
  one a := by
    constructor
    · intro h
      obtain ⟨v, hv, -⟩ := acts_one.unique h
      exact ⟨v, by rw [hv, mul_one]⟩
    · rintro ⟨v, rfl⟩
      have h := Acts.conj_mul (acts_one (n := n) (r := 0)) v
      rwa [mul_one] at h

/-- `PMap(Γ_{n,0})` has no free normal subgroup except the trivial one. -/
theorem not_isFreeGroup_of_normal (n : ℕ) [Nonempty (Fin n)]
    (N : Subgroup (PureMappingClassGroup (RayGraph n 0))) [N.Normal] (hN : N ≠ ⊥) :
    ¬ IsFreeGroup N := by
  refine not_isFreeGroup_of_data (outerData n) (fun u v h ↦ ?_) exists_acts_transvection
    (fun u a h ↦ Acts.asymptotic h) N hN
  have h1 : Acts u (MulAut.conj v) := h
  have h2 := h1.conj_mul v⁻¹
  rw [map_inv, inv_mul_cancel] at h2
  exact eq_one_of_acts h2

/-- `PMap(Γ_{n,1})` has a free normal subgroup that is not trivial. -/
theorem exists_normal_isFreeGroup (n : ℕ) [Nonempty (Fin n)] :
    ∃ N : Subgroup (PureMappingClassGroup (RayGraph n 1)), N.Normal ∧ N ≠ ⊥ ∧ IsFreeGroup N := by
  choose θ hθ using exists_acts (n := n) (r := 1)
  have huniq : ∀ (u : PureMappingClassGroup (RayGraph n 1)) (a : MulAut (FreeGroup (Fin n × ℕ))),
      Acts u a → θ u = a := by
    intro u a ha
    obtain ⟨v, hv, hv'⟩ := (hθ u).unique ha
    rw [hv, hv' ⟨0⟩, map_one, one_mul]
  let Θ : PureMappingClassGroup (RayGraph n 1) →* MulAut (FreeGroup (Fin n × ℕ)) :=
    MonoidHom.mk' θ fun u v ↦ huniq _ _ ((hθ u).mul (hθ v))
  have hΘ : Function.Injective Θ := by
    refine (injective_iff_map_eq_one Θ).2 fun u hu ↦ eq_one_of_acts ?_
    have h1 : θ u = 1 := hu
    rw [← h1]
    exact hθ u
  obtain ⟨b⟩ : Nonempty (Fin n × ℕ) := inferInstance
  obtain ⟨u, hu⟩ := exists_acts_conj (n := n) (r := 1) 0 (FreeGroup.of b)
  haveI : Nontrivial (Fin n × ℕ) := ⟨⟨(b.1, 0), (b.1, 1), by simp⟩⟩
  exact exists_free_normal Θ hΘ (FreeGroup.of_ne_one b) (huniq u _ hu)

/-- **The answer to the question of Domat, Hoganson and Kwak.** For no `n ≥ 1` are the groups
`PMap(Γ_{n,0})` and `PMap(Γ_{n,1})` isomorphic, not even as groups without a topology. -/
theorem not_isomorphicWithOneMoreRay (n : ℕ) (hn : 1 ≤ n) : ¬ IsomorphicWithOneMoreRay n := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rintro ⟨e⟩
  obtain ⟨N, hN, hN1, hN2⟩ := exists_normal_isFreeGroup n
  haveI : IsFreeGroup N := hN2
  let g : PureMappingClassGroup (RayGraph n 1) →* PureMappingClassGroup (RayGraph n 0) := e.symm
  haveI : (N.map g).Normal := hN.map g e.symm.surjective
  refine not_isFreeGroup_of_normal n (N.map g) (fun h ↦ hN1 ?_) ?_
  · have hg : Function.Injective g := e.symm.injective
    exact (Subgroup.map_eq_bot_iff_of_injective N hg).1 h
  · exact IsFreeGroup.ofMulEquiv (e.symm.subgroupMap N)

end RayGraphs

end
