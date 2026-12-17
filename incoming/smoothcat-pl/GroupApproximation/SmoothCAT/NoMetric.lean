import GroupApproximation.SmoothCAT.Coverings
import GroupApproximation.SmoothCAT.GroupStatement

/-!
# The group forbids nonpositive curvature

Let `M` retract onto the explicit complex, and let `cov : X → M` be a simply connected covering.

* `not_free_action`: the group of deck transformations of `cov` does not act freely and by isometries on
  a complete Hadamard space with Euclidean tangent spaces.
* `groupForbids`: so the fundamental group of `M` is not isomorphic to a subgroup of the fundamental
  group of a closed manifold with a Riemannian metric of nonpositive sectional curvature.

Proof. Suppose there is such an action. The lifts of the complex over its open stars give a labelling in
the group (`exists_cocycle`). By the fixed point theorem it comes from a function on the vertices
(`ExplicitComplex.exists_potential`). So the whole complex has a lift to `X`
(`exists_lift_of_potential`). As `X` is simply connected and `M` retracts onto the complex, every
labelling in every group comes from a function on the vertices (`exists_potential_of_lift`). But the
labelling in the additive group of the field does not (`ExplicitComplex.not_exists_potential`).

The group of a closed manifold `N` of nonpositive curvature acts in this way on the universal cover of
`N`, by the theorem of Cartan and Hadamard (`HadamardCover`). If the group of `M` were a subgroup, it
would act in this way too.
-/

namespace SmoothCAT

set_option linter.unusedSectionVars false

/-! ### Deck transformations -/

/-- The group of deck transformations. -/
def deckGroup {X M : Type*} [TopologicalSpace X] (cov : X → M) : Subgroup (X ≃ₜ X) where
  carrier := {f | ∀ x, cov (f x) = cov x}
  mul_mem' := fun {f g} hf hg x => (hf (g x)).trans (hg x)
  one_mem' := fun _ => rfl
  inv_mem' := fun {f} hf x => by
    have k := hf (f.symm x)
    rw [f.apply_symm_apply] at k
    exact k.symm

/-! ### Labellings of the explicit complex -/

namespace ExplicitComplex

variable {F : Type*} [Field F] [DecidableEq F]

theorem triangle_mem (τ : Tri F) (a b c : Fin 3) :
    {cvert τ a, cvert τ b, cvert τ c} ∈ (complex F).faces := by
  refine ⟨Finset.insert_nonempty _ _, τ, fun v hv => ?_⟩
  rcases Finset.mem_insert.1 hv with e | hv
  · exact ⟨a, e⟩
  · rcases Finset.mem_insert.1 hv with e | hv
    · exact ⟨b, e⟩
    · exact ⟨c, Finset.mem_singleton.1 hv⟩

theorem exists_triangle_of_ne {v w : Vert F} (h : v.1 ≠ w.1) :
    ∃ τ : Tri F, v = cvert τ v.1 ∧ w = cvert τ w.1 := by
  obtain ⟨c, h1, h2⟩ := exists_corner v w h
  refine ⟨c.2, ?_, ?_⟩
  · rw [← h1]
    rfl
  · rw [← h2]
    rfl

theorem edge_mem {v w : Vert F} (h : v.1 ≠ w.1) : {v, w} ∈ (complex F).faces := by
  obtain ⟨τ, h1, h2⟩ := exists_triangle_of_ne h
  have k := triangle_mem τ v.1 v.1 w.1
  rw [← h1, ← h2, Finset.insert_eq_of_mem (Finset.mem_insert_self v {w})] at k
  exact k

theorem vertex_mem (v : Vert F) : {v} ∈ (complex F).faces := by
  have n : ∀ k : Fin 3, k ≠ k + 1 := by decide
  have k := edge_mem (F := F) (v := v) (w := (v.1 + 1, 1)) (n v.1)
  exact ((complex F).isRelLowerSet_faces k).2
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self v _)) (Finset.singleton_nonempty v)

theorem ne_of_edge_mem {v w : Vert F} (h : {v, w} ∈ (complex F).faces) (n : v ≠ w) :
    v.1 ≠ w.1 := by
  obtain ⟨-, τ, h⟩ := h
  obtain ⟨a, ha⟩ := h v (Finset.mem_insert_self v {w})
  obtain ⟨b, hb⟩ := h w (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  intro e
  apply n
  have e' : a = b := by
    rw [ha, hb] at e
    exact e
  rw [ha, hb, e']

variable {Γ : Type*} [Group Γ]

/-- A labelling in the sense of `IsCocycle` is one in the sense of `Labelling`. -/
def Labelling.ofCocycle {lab : Vert F → Vert F → Γ} (h : IsCocycle (complex F) lab) :
    Labelling Γ F where
  lab := lab
  lab_inv v w hvw := by
    obtain ⟨τ, h1, h2⟩ := exists_triangle_of_ne hvw
    have k := triangle_mem τ w.1 v.1 w.1
    rw [← h1, ← h2] at k
    exact eq_inv_of_mul_eq_one_left ((h.mul w v w k).trans (h.self w))
  lab_mul τ i j k _ _ _ := h.mul _ _ _ (triangle_mem τ i j k)

theorem Labelling.isCocycle (L : Labelling Γ F) :
    IsCocycle (complex F) fun v w => if v = w then 1 else L.lab v w := by
  refine ⟨fun v => if_pos rfl, fun v w x h => ?_⟩
  obtain ⟨-, τ, h⟩ := h
  obtain ⟨a, ha⟩ := h v (by simp)
  obtain ⟨b, hb⟩ := h w (by simp)
  obtain ⟨c, hc⟩ := h x (by simp)
  have inj : ∀ a b, cvert τ a = cvert τ b → a = b := fun a b e => congrArg Prod.fst e
  clear h
  subst ha hb hc
  show (if cvert τ a = cvert τ b then 1 else L.lab (cvert τ a) (cvert τ b)) *
    (if cvert τ b = cvert τ c then 1 else L.lab (cvert τ b) (cvert τ c)) =
    if cvert τ a = cvert τ c then 1 else L.lab (cvert τ a) (cvert τ c)
  by_cases h1 : a = b
  · rw [h1, if_pos (rfl : cvert τ b = cvert τ b), one_mul]
  by_cases h2 : b = c
  · rw [h2, if_pos (rfl : cvert τ c = cvert τ c), mul_one]
  have n1 : cvert τ a ≠ cvert τ b := fun e => h1 (inj _ _ e)
  have n2 : cvert τ b ≠ cvert τ c := fun e => h2 (inj _ _ e)
  rw [if_neg n1, if_neg n2]
  by_cases h3 : a = c
  · rw [← h3, if_pos (rfl : cvert τ a = cvert τ a),
      L.lab_inv (cvert τ a) (cvert τ b) (show a ≠ b from h1), mul_inv_cancel]
  · have n3 : cvert τ a ≠ cvert τ c := fun e => h3 (inj _ _ e)
    rw [if_neg n3]
    exact L.lab_mul τ a b c h1 h2 h3

end ExplicitComplex

/-! ### The deck transformations of a simply connected covering -/

section Deck

variable {X M : Type*} [TopologicalSpace X]

/-- The deck transformations act on the covering space. -/
@[reducible] def deckAction (cov : X → M) : MulAction (deckGroup cov) X where
  smul := fun g x => (g : X ≃ₜ X) x
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl

variable [TopologicalSpace M] {cov : X → M} [SimplyConnectedSpace X]

/-- Two maps over `M` that agree at a point are equal. -/
theorem deck_unique (hcov : IsCoveringMap cov) {f g : X → X} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, cov (f x) = cov (g x)) (a : X) (ha : f a = g a) (x : X) : f x = g x :=
  congrFun (hcov.eq_of_comp_eq hf hg (funext h) a ha) x

theorem deck_free (hcov : IsCoveringMap cov) (g : deckGroup cov) (x : X)
    (h : (g : X ≃ₜ X) x = x) : g = 1 :=
  Subtype.ext (Homeomorph.ext (deck_unique hcov (f := fun z => (g : X ≃ₜ X) z) (g := id)
    (g : X ≃ₜ X).continuous continuous_id (fun z => g.2 z) x h))

variable [LocallyPathConnectedSpace X]

theorem deck_trans (hcov : IsCoveringMap cov) {x y : X} (h : cov x = cov y) :
    ∃ g : deckGroup cov, x = (g : X ≃ₜ X) y := by
  obtain ⟨f, ⟨f1, f2⟩, -⟩ := hcov.existsUnique_continuousMap_lifts ⟨cov, hcov.continuous⟩ y x h
  obtain ⟨f', ⟨f1', f2'⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts ⟨cov, hcov.continuous⟩ x y h.symm
  have f3 : ∀ z, cov (f z) = cov z := congrFun f2
  have f3' : ∀ z, cov (f' z) = cov z := congrFun f2'
  have k1 : ∀ z, f' (f z) = z := deck_unique hcov (f := fun z => f' (f z)) (g := id)
    (f'.continuous.comp f.continuous) continuous_id (fun z => (f3' _).trans (f3 z)) y (by
      show f' (f y) = y
      rw [f1, f1'])
  have k2 : ∀ z, f (f' z) = z := deck_unique hcov (f := fun z => f (f' z)) (g := id)
    (f.continuous.comp f'.continuous) continuous_id (fun z => (f3 _).trans (f3' z)) x (by
      show f (f' x) = x
      rw [f1', f1])
  exact ⟨⟨⟨⟨f, f', k1, k2⟩, f.continuous, f'.continuous⟩, f3⟩, f1.symm⟩

/-- `M` is the quotient of `X` by the deck transformations. -/
theorem isQuotientCoveringMap_deck (hcov : IsCoveringMap cov) (hs : Function.Surjective cov) :
    @IsQuotientCoveringMap X M _ _ cov (deckGroup cov) _ (deckAction cov) := by
  letI := deckAction cov
  have right : ∀ (g g' : deckGroup cov) (x : X), g • x = g' • x → g = g' := by
    intro g g' x h
    have k : (g'⁻¹ * g) • x = x := by rw [mul_smul, h, inv_smul_smul]
    exact (inv_mul_eq_one.1 (deck_free hcov (g'⁻¹ * g) x k)).symm
  refine (isQuotientCoveringMap_iff_isCoveringMap_and ..).2
    ⟨hcov, hs, ⟨fun g => (g : X ≃ₜ X).continuous⟩,
      { left_cancel' := fun g _ _ h => smul_left_cancel g h, right_cancel' := right },
      fun {x y} => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨g, hg⟩ := deck_trans hcov h
    exact ⟨g, hg.symm⟩
  · rintro ⟨g, rfl⟩
    exact g.2 y

/-- The fundamental group is the group of deck transformations, with the opposite multiplication. -/
noncomputable def deckEquiv (hcov : IsCoveringMap cov) (hs : Function.Surjective cov) (x : X) :
    FundamentalGroup M (cov x) ≃* (deckGroup cov)ᵐᵒᵖ :=
  letI := deckAction cov
  (isQuotientCoveringMap_deck hcov hs).fundamentalGroupEquiv (e := ⟨x, rfl⟩)

end Deck

/-! ### The theorems -/

/-- The group of a space that retracts onto the explicit complex has no free action by isometries on a
complete Hadamard space with Euclidean tangent spaces. -/
theorem not_free_action {M X Y : Type} [TopologicalSpace M] [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {cov : X → M} (hcov : IsCoveringMap cov)
    (hs : Function.Surjective cov) (i : C(ExplicitSpace, M)) (r : C(M, ExplicitSpace))
    (hri : ∀ x, r (i x) = x) [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] (hY : IsHadamard Y)
    (tY : ∀ b : Y, HasEuclideanTangent b) [MulAction (deckGroup cov) Y]
    [IsIsometricSMul (deckGroup cov) Y]
    (free : ∀ (g : deckGroup cov) (y : Y), g • y = y → g = 1) : False := by
  letI := deckAction cov
  haveI : ContinuousConstSMul (deckGroup cov) X := ⟨fun g => (g : X ≃ₜ X).continuous⟩
  have deck : ∀ (g : deckGroup cov) (x : X), cov (g • x) = cov x := fun g x => g.2 x
  obtain ⟨σ, lab, cocy, cσ, iσ, lσ⟩ := exists_cocycle hcov hs i ExplicitComplex.vertex_mem deck
    (fun _ _ h => deck_trans hcov h) fun g x h => deck_free hcov g x h
  -- the labelling comes from a function on the vertices, and the complex has a lift to `X`
  obtain ⟨p, hp⟩ :=
    ExplicitComplex.exists_potential hY tY free (ExplicitComplex.Labelling.ofCocycle cocy)
  obtain ⟨G, hG⟩ := exists_lift_of_potential deck cσ iσ lσ (p := p) fun v w h => by
    by_cases e : v = w
    · rw [e, cocy.self, mul_inv_cancel]
    · exact hp v w (ExplicitComplex.ne_of_edge_mem h e)
  -- so every labelling comes from a function on the vertices
  obtain ⟨p', hp'⟩ := exists_potential_of_lift G (r.comp ⟨cov, hcov.continuous⟩)
    (fun x => (congrArg r (hG x)).trans (hri x))
    (ExplicitComplex.additiveLabelling (ZMod 11)).isCocycle
  refine ExplicitComplex.not_exists_potential (F := ZMod 11) (by decide) ⟨p', fun v w h => ?_⟩
  have k := hp' v w (ExplicitComplex.edge_mem h)
  have e : v ≠ w := fun e => h (congrArg Prod.fst e)
  exact (if_neg e).symm.trans k

/-- The group of a closed manifold of nonpositive curvature has such an action. -/
theorem exists_free_action (h10 : HadamardCover) {n : ℕ} {N X : Type} [TopologicalSpace N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N] (hadm : AdmitsNonpositiveCurvature n N)
    [TopologicalSpace X] [SimplyConnectedSpace X] {cov : X → N} (hcov : IsCoveringMap cov) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : MulAction (deckGroup cov) Y),
      IsIsometricSMul (deckGroup cov) Y ∧ CompleteSpace Y ∧ Nonempty Y ∧ IsHadamard Y ∧
        (∀ b : Y, HasEuclideanTangent b) ∧ ∀ (g : deckGroup cov) (y : Y), g • y = y → g = 1 := by
  obtain ⟨Y, mY, φ, cY, hY, tY, iso⟩ := h10 n N hadm X cov hcov
  letI aY : MulAction (deckGroup cov) Y :=
    { smul := fun g y => φ ((g : X ≃ₜ X) (φ.symm y))
      one_smul := fun y => φ.apply_symm_apply y
      mul_smul := fun g h y => by
        show φ ((g : X ≃ₜ X) ((h : X ≃ₜ X) (φ.symm y))) =
          φ ((g : X ≃ₜ X) (φ.symm (φ ((h : X ≃ₜ X) (φ.symm y)))))
        rw [φ.symm_apply_apply] }
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  refine ⟨Y, mY, aY, ⟨fun g => iso (g : X ≃ₜ X) (funext fun z => g.2 z)⟩, cY, ⟨φ x₀⟩, hY, tY,
    fun g y h => ?_⟩
  have k : φ ((g : X ≃ₜ X) (φ.symm y)) = y := h
  exact deck_free hcov g (φ.symm y) ((φ.symm_apply_apply _).symm.trans (congrArg φ.symm k))

/-- **The group forbids nonpositive curvature.** -/
theorem groupForbids (h10 : HadamardCover) (h1 : LocallyHadamard) (h2 : CartanHadamardZero)
    {M X : Type} [TopologicalSpace M] [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {cov : X → M} (hcov : IsCoveringMap cov)
    (hs : Function.Surjective cov) (i : C(ExplicitSpace, M)) (r : C(M, ExplicitSpace))
    (hri : ∀ x, r (i x) = x) : GroupForbidsNonpositiveCurvature M := by
  intro m N _ _ _ _ hadm p q θ hθ
  -- the universal cover of `N`
  obtain ⟨N', mN, h, hgeo, -, hball⟩ := h1 m N hadm
  haveI : CompactSpace N' := h.compactSpace
  haveI : ConnectedSpace N' := h.surjective.connectedSpace h.continuous
  obtain ⟨Z, mZ, c, hc, -, -⟩ := h2 N' hgeo hball
  haveI : SimplyConnectedSpace Z := hc.simplyConnected
  obtain ⟨c', hc'⟩ : ∃ c' : Z → N, c' = h.symm ∘ c := ⟨_, rfl⟩
  have k1 : IsCoveringMap c' := by
    rw [hc']
    exact hc.isCoveringMap.homeomorph_comp h.symm
  have k2 : Function.Surjective c' := by
    rw [hc']
    exact h.symm.surjective.comp hc.surjective
  obtain ⟨Y, mY, aY, iY, cY, nY, hY, tY, fY⟩ := exists_free_action h10 hadm k1
  haveI : LocallyPathConnectedSpace Z := by
    obtain ⟨cN, -⟩ := hadm
    obtain ⟨cZ⟩ : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin m)) Z) :=
      nonempty_chartedSpace k1.isLocalHomeomorph
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin m)) Z
  -- the group of `M` acts through the group of `N`
  obtain ⟨x, rfl⟩ := hs p
  obtain ⟨z, rfl⟩ := k2 q
  obtain ⟨ψ, hψ⟩ : ∃ ψ : deckGroup cov →* deckGroup c', Function.Injective ψ := by
    refine ⟨MonoidHom.unop (((deckEquiv k1 k2 z).toMonoidHom.comp θ).comp
      (deckEquiv hcov hs x).symm.toMonoidHom), fun g g' e => ?_⟩
    have e' : deckEquiv k1 k2 z (θ ((deckEquiv hcov hs x).symm (MulOpposite.op g))) =
        deckEquiv k1 k2 z (θ ((deckEquiv hcov hs x).symm (MulOpposite.op g'))) :=
      MulOpposite.unop_injective e
    exact MulOpposite.op_injective
      ((deckEquiv hcov hs x).symm.injective (hθ ((deckEquiv k1 k2 z).injective e')))
  letI : MulAction (deckGroup cov) Y := MulAction.compHom Y ψ
  haveI : IsIsometricSMul (deckGroup cov) Y := ⟨fun g => isometry_smul Y (ψ g)⟩
  exact not_free_action hcov hs i r hri hY tY fun g y e =>
    hψ ((fY (ψ g) y e).trans (map_one ψ).symm)

end SmoothCAT
