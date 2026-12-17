import GroupApproximation.HopfDegreeOne.StepSpace

/-!
# Exchanging a piece of a space, and a loop that survives

Let `p : E → W` be a covering of a compact Hausdorff space that is the quotient by a group `N`, and
let `φ : N → Q` be a homomorphism.  Cut a piece out of `W` and glue in another piece `B` with the
same boundary.  When does the covering of `W` with group `Q` extend over `B`?

Let `V → W` be a covering of a neighbourhood of the old piece, with a group `M`, so that all loops
of `V` go to `1` in `Q`.  Let `B' → B` be a covering of the new piece with the same group `M`, and
suppose that near the boundary `B'` is mapped to `V`, compatible with `M`.  Then it extends.  In the
application `M` is infinite cyclic, `V` and `B'` lie in `ℝ × S^(n-1)`, and the map from `B'` to `V`
is the identity: both sides of the cut are outer sides of the old piece, so no collar is needed.

The covering is given by a map to the space `Cls Q` of the file `HopfDegreeOne.StepSpace`, which is
covered by the contractible space `StepFun Q` of functions `[0, 1) → Q`, with group `Q`.

* `exists_classifying`: there is a map `F : E → StepFun Q` with `F (n • e) = φ n • F e`, so a map
  `c : W → Cls Q` below it.  Over a small open set such a map is given by the sheets.  Two maps are
  joined by `cut t f g`, the function `f` on `[0, t)` and `g` on `[t, 1)`, where `t` moves from `0`
  to `1`.  Finitely many steps are enough.
* `exists_lift_of_loops`: on `V` the map `c` lifts to `StepFun Q`.  By `exists_deck_hom` the lift
  is compatible with a homomorphism `μ : M → Q`.
* `exists_exchange`: the map `c` extends to the new space.  On `B'` join the lift with any map that
  is compatible with `μ`.
* `not_homotopic_refl_of_lift`: a loop outside of `B` that does not go to `1` in `Q` is not
  contractible in the new space.  This is what is used of the harder half of the theorem of Seifert
  and van Kampen; no fundamental group is computed.
-/

namespace GroupApproximation.Aspherical

open Set Topology HopfDegreeOne.Detect
open scoped unitInterval ENNReal NNReal

noncomputable section

/-! ## Joining two functions -/

section Cut

variable {Q : Type*}

/-- The function `cut t f g` depends continuously on all three arguments. -/
theorem continuous_cut_real :
    Continuous fun p : ℝ × (StepFun Q × StepFun Q) ↦ cut p.1 p.2.1 p.2.2 := by
  refine LipschitzWith.continuous (K := 3) fun p q ↦ ?_
  have h0 : edist p.2 q.2 ≤ edist p q := by
    rw [Prod.edist_eq p q]
    exact le_max_right _ _
  have h1 : edist p.2.1 q.2.1 ≤ edist p q := by
    refine le_trans ?_ h0
    rw [Prod.edist_eq p.2 q.2]
    exact le_max_left _ _
  have h2 : edist p.2.2 q.2.2 ≤ edist p q := by
    refine le_trans ?_ h0
    rw [Prod.edist_eq p.2 q.2]
    exact le_max_right _ _
  have h3 : edist p.1 q.1 ≤ edist p q := by
    rw [Prod.edist_eq p q]
    exact le_max_left _ _
  calc edist (cut p.1 p.2.1 p.2.2) (cut q.1 q.2.1 q.2.2)
      ≤ edist p.2.1 q.2.1 + edist p.2.2 q.2.2 + edist p.1 q.1 := edist_cut_le _ _ _ _ _ _
    _ ≤ edist p q + edist p q + edist p q := add_le_add (add_le_add h1 h2) h3
    _ = ((3 : ℝ≥0) : ℝ≥0∞) * edist p q := by
      rw [ENNReal.coe_ofNat]
      ring

theorem cut_smul [Group Q] (q : Q) (t : ℝ) (f g : StepFun Q) :
    cut t (q • f) (q • g) = q • cut t f g := by
  funext x
  rcases lt_or_ge (x : ℝ) t with h | h
  · rw [HopfDegreeOne.Detect.smul_apply, cut_of_lt _ _ h, cut_of_lt _ _ h,
      HopfDegreeOne.Detect.smul_apply]
  · rw [HopfDegreeOne.Detect.smul_apply, cut_of_le _ _ h, cut_of_le _ _ h,
      HopfDegreeOne.Detect.smul_apply]

variable {E : Type*} [TopologicalSpace E]

/-- The join `cut (τ e) (F e) (g e)` is continuous even if `g` is so only in an open set `U`, as
long as `τ = 1` near all points outside `U`. -/
theorem continuousOn_cut {S U : Set E} {F g : E → StepFun Q} {τ : E → ℝ} (hU : IsOpen U)
    (hτ : Continuous τ) (hF : ContinuousOn F S) (hg : ContinuousOn g (U ∩ S))
    (h1 : ∀ e, e ∉ U → ∀ᶠ e' in 𝓝 e, τ e' = 1) :
    ContinuousOn (fun e ↦ cut (τ e) (F e) (g e)) S := by
  intro e he
  by_cases heU : e ∈ U
  · have h2 : ContinuousWithinAt g S e := (hg e ⟨heU, he⟩).mono_of_mem_nhdsWithin
      (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds heU)) self_mem_nhdsWithin)
    have h3 : ContinuousWithinAt (fun e ↦ (τ e, (F e, g e))) S e :=
      hτ.continuousWithinAt.prodMk ((hF e he).prodMk h2)
    have h4 := (continuous_cut_real (Q := Q)).continuousAt.comp_continuousWithinAt h3
    exact h4
  · have h2 : ∀ᶠ e' in 𝓝 e, cut (τ e') (F e') (g e') = F e' :=
      (h1 e heU).mono fun e' he' ↦ by rw [he', cut_one]
    exact (hF e he).congr_of_eventuallyEq_of_mem (h2.filter_mono nhdsWithin_le_nhds) he

end Cut

/-- A function that is `0` around a closed set and `1` around all points outside an open one. -/
theorem exists_bump {X : Type*} [TopologicalSpace X] [NormalSpace X] {O C : Set X}
    (hO : IsOpen O) (hC : IsClosed C) (h : C ⊆ O) :
    ∃ (τ : C(X, ℝ)) (W : Set X), IsOpen W ∧ C ⊆ W ∧ (∀ y ∈ W, τ y = 0) ∧
      ∀ y, y ∉ O → ∀ᶠ y' in 𝓝 y, τ y' = 1 := by
  obtain ⟨u, hu, hCu, huO⟩ := normal_exists_closure_subset hC hO h
  obtain ⟨v, hv, huv, hvO⟩ := normal_exists_closure_subset isClosed_closure hO huO
  obtain ⟨τ, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_closure (s := u))
    hv.isClosed_compl (disjoint_compl_right_iff_subset.mpr huv)
  refine ⟨τ, u, hu, hCu, fun y hy ↦ h0 (subset_closure hy), fun y hy ↦ ?_⟩
  have h2 : y ∈ (closure v)ᶜ := fun h ↦ hy (hvO h)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h2] with y' hy'
  exact h1 fun h ↦ hy' (subset_closure h)

/-! ## The map to `Cls Q` of a covering and a homomorphism -/

section Classifying

variable {E X N Q : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group N] [MulAction N E]
  [Group Q] {p : E → X}

/-- Over a small open set the sheets of the covering give an equivariant map. -/
theorem exists_local_equivariant (hp : IsQuotientCoveringMap p N) (φ : N →* Q) (e₀ : E) :
    ∃ (O : Set X) (g : E → StepFun Q), IsOpen O ∧ p e₀ ∈ O ∧ ContinuousOn g (p ⁻¹' O) ∧
      ∀ (n : N) (e : E), p e ∈ O → g (n • e) = φ n • g e := by
  classical
  have := hp.toContinuousConstSMul
  obtain ⟨U, hU, hd⟩ := hp.disjoint e₀
  obtain ⟨V, hVU, hV, heV⟩ := mem_nhds_iff.mp hU
  -- only one element of `N` moves a given point into `V`
  have huniq : ∀ (e : E) (n m : N), n⁻¹ • e ∈ V → m⁻¹ • e ∈ V → n = m := by
    intro e n m hn hm
    have h1 : (m⁻¹ * n) • (n⁻¹ • e) = m⁻¹ • e := by rw [mul_smul, smul_inv_smul]
    have h2 : m⁻¹ * n = 1 := hd _ ⟨m⁻¹ • e, ⟨n⁻¹ • e, hVU hn, h1⟩, hVU hm⟩
    exact (inv_mul_eq_one.mp h2).symm
  have hex : ∀ e, p e ∈ p '' V → ∃ n : N, n⁻¹ • e ∈ V := by
    rintro e ⟨v, hv, hve⟩
    obtain ⟨n, hn⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp hve.symm)
    refine ⟨n, ?_⟩
    rw [← hn, inv_smul_smul]
    exact hv
  choose! s hs using hex
  have hs' : ∀ (e : E) (n : N), n⁻¹ • e ∈ V → s e = n := fun e n hn ↦
    huniq e _ _ (hs e ⟨n⁻¹ • e, hn, hp.map_smul n⁻¹⟩) hn
  refine ⟨p '' V, fun e ↦ cst (φ (s e)), hp.isCoveringMap.isOpenMap _ hV, ⟨e₀, heV, rfl⟩, ?_, ?_⟩
  · intro e he
    have h2 : IsOpen {e' : E | (s e)⁻¹ • e' ∈ V} := hV.preimage (continuous_const_smul (s e)⁻¹)
    have h1 : ∀ᶠ e' in 𝓝 e, (cst (φ (s e)) : StepFun Q) = cst (φ (s e')) := by
      filter_upwards [h2.mem_nhds (hs e he)] with e' he'
      rw [hs' e' (s e) he']
    have h3 : ContinuousAt (fun _ : E ↦ (cst (φ (s e)) : StepFun Q)) e := continuousAt_const
    exact (h3.congr h1).continuousWithinAt
  · intro n e he
    have h1 : s (n • e) = n * s e := by
      refine hs' _ _ ?_
      rw [mul_inv_rev, mul_smul, inv_smul_smul]
      exact hs e he
    have h2 : (cst (φ n * φ (s e)) : StepFun Q) = φ n • cst (φ (s e)) := rfl
    change (cst (φ (s (n • e))) : StepFun Q) = φ n • cst (φ (s e))
    rw [h1, map_mul, h2]

/-- For a covering of a compact space there is an equivariant map to `StepFun Q`. -/
theorem exists_equivariant [CompactSpace X] [T2Space X] (hp : IsQuotientCoveringMap p N)
    (φ : N →* Q) :
    ∃ F : E → StepFun Q, Continuous F ∧ ∀ (n : N) (e : E), F (n • e) = φ n • F e := by
  classical
  have hpc : Continuous p := hp.isCoveringMap.continuous
  have hloc : ∀ x : X, ∃ (O W : Set X) (τ : C(X, ℝ)) (g : E → StepFun Q), IsOpen O ∧ IsOpen W ∧
      x ∈ W ∧ (∀ y ∈ W, τ y = 0) ∧ (∀ y, y ∉ O → ∀ᶠ y' in 𝓝 y, τ y' = 1) ∧
        ContinuousOn g (p ⁻¹' O) ∧ ∀ (n : N) (e : E), p e ∈ O → g (n • e) = φ n • g e := by
    intro x
    obtain ⟨e₀, rfl⟩ := hp.surjective x
    obtain ⟨O, g, hO, hx, hg, hg'⟩ := exists_local_equivariant hp φ e₀
    obtain ⟨τ, W, hW, hxW, h0, h1⟩ :=
      exists_bump hO isClosed_singleton (singleton_subset_iff.mpr hx)
    exact ⟨O, W, τ, g, hO, hW, hxW rfl, h0, h1, hg, hg'⟩
  choose O W τ g hO hW hxW h0 h1 hg hg' using hloc
  -- join the local maps one after the other
  have key : ∀ t : Finset X, ∃ F : E → StepFun Q, Continuous F ∧
      ∀ e, (∃ x ∈ t, τ x (p e) = 0) → ∀ n : N, F (n • e) = φ n • F e := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨fun _ ↦ cst 1, continuous_const, fun _ ⟨x, hx, _⟩ ↦
        absurd hx (Finset.notMem_empty x)⟩
    | insert x t _ ih =>
      obtain ⟨F, hF, hF'⟩ := ih
      refine ⟨fun e ↦ cut (τ x (p e)) (F e) (g x e), ?_, ?_⟩
      · rw [← continuousOn_univ]
        exact continuousOn_cut (U := p ⁻¹' O x) (τ := fun e ↦ τ x (p e)) ((hO x).preimage hpc)
          ((τ x).continuous.comp hpc) hF.continuousOn ((hg x).mono inter_subset_left)
          fun e he ↦ (hpc.tendsto e).eventually (h1 x (p e) he)
      · rintro e ⟨y, hy, hye⟩ n
        change cut (τ x (p (n • e))) (F (n • e)) (g x (n • e)) =
          φ n • cut (τ x (p e)) (F e) (g x e)
        have h4 : p (n • e) = p e := hp.map_smul n
        rw [h4]
        by_cases heO : p e ∈ O x
        · rw [hg' x n e heO]
          rcases Finset.mem_insert.mp hy with hyx | hy
          · rw [← hyx, hye, cut_zero, cut_zero]
          · rw [hF' e ⟨y, hy, hye⟩ n, cut_smul]
        · have h2 : τ x (p e) = 1 := (h1 x (p e) heO).self_of_nhds
          rcases Finset.mem_insert.mp hy with hyx | hy
          · rw [hyx, h2] at hye
            exact absurd hye one_ne_zero
          · rw [h2, cut_one, cut_one]
            exact hF' e ⟨y, hy, hye⟩ n
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover W fun x _ ↦ (hW x).mem_nhds (hxW x)
  obtain ⟨F, hF, hF'⟩ := key t
  refine ⟨F, hF, fun n e ↦ hF' e ?_ n⟩
  obtain ⟨x, hx, h3⟩ := mem_iUnion₂.mp (ht (mem_univ (p e)))
  exact ⟨x, hx, h0 x (p e) h3⟩

/-- A map to `StepFun Q` that is compatible with `φ` gives a map to `Cls Q` below it. -/
theorem exists_below (hp : IsQuotientCoveringMap p N) {φ : N →* Q} {F : E → StepFun Q}
    (hF : Continuous F) (hF' : ∀ (n : N) (e : E), F (n • e) = φ n • F e) :
    ∃ c : C(X, Cls Q), ∀ e, c (p e) = proj (F e) := by
  have hs := hp.surjective
  have h : ∀ e, proj (F (Function.surjInv hs (p e))) = proj (F e) := by
    intro e
    obtain ⟨n, hn⟩ := MulAction.mem_orbit_iff.mp
      (hp.apply_eq_iff_mem_orbit.mp (Function.surjInv_eq hs (p e)))
    rw [← hn, hF', proj_smul]
  have hc : Continuous fun x ↦ proj (F (Function.surjInv hs x)) :=
    hp.toIsQuotientMap.continuous_iff.mpr
      ((isCoveringMap_proj.continuous.comp hF).congr fun e ↦ (h e).symm)
  exact ⟨⟨_, hc⟩, h⟩

/-- **The map to `Cls Q` that belongs to a covering and a homomorphism `φ : N → Q`.** -/
theorem exists_classifying [CompactSpace X] [T2Space X] (hp : IsQuotientCoveringMap p N)
    (φ : N →* Q) : ∃ (F : C(E, StepFun Q)) (c : C(X, Cls Q)),
      (∀ (n : N) (e : E), F (n • e) = φ n • F e) ∧ ∀ e, c (p e) = proj (F e) := by
  obtain ⟨F, hF, hF'⟩ := exists_equivariant hp φ
  obtain ⟨c, hc⟩ := exists_below hp hF hF'
  exact ⟨⟨F, hF⟩, c, hF', hc⟩

end Classifying

/-! ## Lifts -/

section Lifts

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- A contractible loop has only closed lifts. -/
theorem eq_of_lift_of_homotopic_refl (hp : IsCoveringMap p) {a b : E} {x : X} (Γ : Path a b)
    (γ : Path x x) (h : ∀ t, p (Γ t) = γ t) (hγ : γ.Homotopic (Path.refl x)) : a = b := by
  have h0 : p a = x := by
    have h1 := h 0
    rwa [Γ.source, γ.source] at h1
  have e1 : ContinuousMap.comp ⟨p, hp.continuous⟩ Γ.toContinuousMap = γ.toContinuousMap :=
    ContinuousMap.ext h
  have e2 : ContinuousMap.comp ⟨p, hp.continuous⟩ (Path.refl a).toContinuousMap =
      (Path.refl x).toContinuousMap := ContinuousMap.ext fun _ ↦ h0
  have h1 : (ContinuousMap.comp ⟨p, hp.continuous⟩ Γ.toContinuousMap).HomotopicRel
      (ContinuousMap.comp ⟨p, hp.continuous⟩ (Path.refl a).toContinuousMap) {0, 1} := by
    rw [e1, e2]
    exact hγ
  have h2 := (hp.homotopicRel_iff_comp (f₀ := Γ.toContinuousMap)
    (f₁ := (Path.refl a).toContinuousMap) (S := {0, 1}) ⟨0, Or.inl rfl, Γ.source⟩).mpr h1
  have h3 : Γ 1 = a := h2.fst_eq_snd (x := 1) (Or.inr rfl)
  rw [Γ.target] at h3
  exact h3.symm

variable {N Q V : Type*} [Group N] [MulAction N E] [Group Q] [TopologicalSpace V]

/-- Let `k : V → X` be a map for which every loop at `v₀`, lifted to a path from `e₀` to `n • e₀`,
has `φ n = 1`.  Then the map to `Cls Q` lifts on `V` to `StepFun Q`. -/
theorem exists_lift_of_loops [PathConnectedSpace V] [LocallyPathConnectedSpace V]
    (hp : IsQuotientCoveringMap p N) {φ : N →* Q} {F : C(E, StepFun Q)} {c : C(X, Cls Q)}
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e))
    (k : C(V, X)) {v₀ : V} {e₀ : E} (he₀ : p e₀ = k v₀)
    (hV : ∀ (γ : Path v₀ v₀) (n : N) (Γ : Path e₀ (n • e₀)), (∀ t, p (Γ t) = k (γ t)) → φ n = 1) :
    ∃ G : C(V, StepFun Q), G v₀ = F e₀ ∧ ∀ v, proj (G v) = c (k v) := by
  have he : proj (F e₀) = (c.comp k) v₀ := (hc e₀).symm.trans (congrArg c he₀)
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := isCoveringMap_proj.existsUnique_continuousMap_lifts_of_range_le
    (f := c.comp k) (a₀ := v₀) (e₀ := F e₀) he (by
      rintro _ ⟨g, rfl⟩
      obtain ⟨γ, hγ⟩ : ∃ γ : Path v₀ v₀,
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
        Path.Homotopic.Quotient.mk_surjective g.toPath
      subst hγ
      obtain ⟨Γ, hΓ, hΓ0⟩ := hp.isCoveringMap.exists_path_lifts (k.comp γ.toContinuousMap) e₀
        ((congrArg k γ.source).trans he₀.symm)
      have h1 : ∀ t, p (Γ t) = k (γ t) := fun t ↦ congrFun hΓ t
      have h2 : p (Γ 1) = p e₀ := (h1 1).trans ((congrArg k γ.target).trans he₀.symm)
      obtain ⟨n, hn⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp h2)
      have h3 : φ n = 1 := hV γ n ⟨Γ, hΓ0, hn.symm⟩ h1
      have h4 : F (Γ 1) = F e₀ := by rw [← hn, hF, h3, one_smul]
      let Δ : Path (F e₀) (F e₀) := ⟨F.comp Γ, congrArg F hΓ0, h4⟩
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Δ), ?_⟩
      rw [FundamentalGroup.mapOfEq_apply]
      have h5 : (Δ.map isCoveringMap_proj.continuous).cast he.symm he.symm =
          γ.map (c.comp k).continuous := Path.ext (funext fun t ↦
        (hc (Γ t)).symm.trans (congrArg c (h1 t)))
      exact congrArg Path.Homotopic.Quotient.mk h5)
  exact ⟨G, hG0, fun v ↦ congrFun hG v⟩

/-- If a group `M` acts on a connected space `V`, and `G : V → StepFun Q` is compatible with it up
to elements of `Q`, then these elements are given by a homomorphism. -/
theorem exists_deck_hom {M : Type*} [Group M] [MulAction M V] [ContinuousConstSMul M V]
    [PreconnectedSpace V] (v₀ : V) (G : C(V, StepFun Q))
    (h : ∀ (m : M) (v : V), proj (G (m • v)) = proj (G v)) :
    ∃ μ : M →* Q, ∀ (m : M) (v : V), G (m • v) = μ m • G v := by
  have hfree := (isQuotientCoveringMap_proj (Q := Q)).isCancelSMul
  have h1 : ∀ m : M, ∃ q : Q, q • G v₀ = G (m • v₀) := fun m ↦
    MulAction.mem_orbit_iff.mp (isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.mp (h m v₀))
  choose μ hμ using h1
  -- two lifts that agree at one point
  have h2 : ∀ (m : M) (v : V), G (m • v) = μ m • G v := by
    intro m
    have h3 : (fun v ↦ G (m • v)) = fun v ↦ μ m • G v := by
      refine isCoveringMap_proj.eq_of_comp_eq (G.continuous.comp (continuous_const_smul m))
        (G.continuous.const_smul (μ m)) (funext fun v ↦ ?_) v₀ (hμ m).symm
      exact (h m v).trans (proj_smul (μ m) (G v)).symm
    exact fun v ↦ congrFun h3 v
  refine ⟨MonoidHom.mk' μ fun a b ↦ ?_, h2⟩
  refine IsCancelSMul.right_cancel _ _ (G v₀) ?_
  rw [hμ (a * b), mul_smul a b v₀, h2 a, ← hμ b, mul_smul (μ a) (μ b)]


end Lifts

/-! ## The exchange -/

section Exchange

variable {E W N Q : Type*} [TopologicalSpace E] [TopologicalSpace W] [Group N] [MulAction N E]
  [Group Q] {p : E → W} {φ : N →* Q} {F : C(E, StepFun Q)} {c : C(W, Cls Q)}
  {Y : Type*} [TopologicalSpace Y] {A B O : Set Y} {j : Y → W}

/-- **The exchange.**  Let `p : E → W` be the covering with group `N`, and `c : W → Cls Q` the
map that belongs to `φ : N → Q`.

* `V` is a covering, with group `M`, of a piece of `W`, by the map `k`.  All its loops go to `1` in
  `Q`.
* The new space `Y` is the union of the closed sets `A` and `B`.  The set `A` is a part of `W`, by
  the map `j`.
* `B` has a covering `p' : B' → B` with group `M`.  Over a neighbourhood `O` of `A ∩ B` it is
  mapped to `V` by `i`, compatible with `M`, and over `A ∩ B` this map lies over `j`.

Then `c` extends from `A` to `Y`.  Over `B` it is given by a map `Φ : B' → StepFun Q`, compatible
with a homomorphism `μ : M → Q`.  If a path in `V` from `v₀` to `m • v₀` lifts to a path from `e₀`
to `n • e₀`, then `μ m = φ n`. -/
theorem exists_exchange (hp : IsQuotientCoveringMap p N)
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e))
    -- the old piece
    {V M : Type*} [TopologicalSpace V] [PathConnectedSpace V] [LocallyPathConnectedSpace V]
    [Group M] [MulAction M V] [ContinuousConstSMul M V] (k : C(V, W))
    (hk : ∀ (m : M) (v : V), k (m • v) = k v) {v₀ : V} {e₀ : E} (he₀ : p e₀ = k v₀)
    (hV : ∀ (γ : Path v₀ v₀) (n : N) (Γ : Path e₀ (n • e₀)), (∀ t, p (Γ t) = k (γ t)) → φ n = 1)
    -- the new space
    [CompactSpace Y] [T2Space Y] (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (hO : IsOpen O) (hABO : A ∩ B ⊆ O) (hj : ContinuousOn j A)
    -- the new piece
    {B' : Type*} [TopologicalSpace B'] [MulAction M B'] {p' : B' → B}
    (hp' : IsQuotientCoveringMap p' M) {i : B' → V}
    (hi : ContinuousOn i {b | (p' b : Y) ∈ O})
    (hiM : ∀ (m : M) (b : B'), (p' b : Y) ∈ O → i (m • b) = m • i b)
    (hij : ∀ b, (p' b : Y) ∈ A → k (i b) = j (p' b)) :
    ∃ (c' : C(Y, Cls Q)) (μ : M →* Q) (Φ : C(B', StepFun Q)), (∀ y ∈ A, c' y = c (j y)) ∧
      (∀ b, c' (p' b) = proj (Φ b)) ∧ (∀ (m : M) (b : B'), Φ (m • b) = μ m • Φ b) ∧
        ∀ (m : M) (n : N) (γ : Path v₀ (m • v₀)) (Γ : Path e₀ (n • e₀)),
          (∀ t, p (Γ t) = k (γ t)) → μ m = φ n := by
  classical
  obtain ⟨G, hG0, hG⟩ := exists_lift_of_loops hp hF hc k he₀ hV
  obtain ⟨μ, hμ⟩ := exists_deck_hom (M := M) v₀ G fun m v ↦ by rw [hG, hG, hk]
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_equivariant hp' μ
  obtain ⟨τ, U, -, hU, h0, h1⟩ := exists_bump hO (hA.inter hB) hABO
  have hpc : Continuous fun b ↦ (p' b : Y) :=
    continuous_subtype_val.comp hp'.isCoveringMap.continuous
  -- over the new piece: the lift near the boundary, joined with `Ψ`
  let Φ : B' → StepFun Q := fun b ↦ cut (τ (p' b)) (Ψ b) (G (i b))
  have hΦ : Continuous Φ := by
    rw [← continuousOn_univ]
    exact continuousOn_cut (U := {b | (p' b : Y) ∈ O}) (g := fun b ↦ G (i b))
      (τ := fun b ↦ τ (p' b)) (hO.preimage hpc) (τ.continuous.comp hpc) hΨ.continuousOn
      ((G.continuous.comp_continuousOn hi).mono inter_subset_left)
      fun b hb ↦ (hpc.tendsto b).eventually (h1 (p' b) hb)
  have hΦ' : ∀ (m : M) (b : B'), Φ (m • b) = μ m • Φ b := by
    intro m b
    change cut (τ (p' (m • b))) (Ψ (m • b)) (G (i (m • b))) =
      μ m • cut (τ (p' b)) (Ψ b) (G (i b))
    have h2 : p' (m • b) = p' b := hp'.map_smul m
    rw [h2, hΨ' m b]
    by_cases hb : (p' b : Y) ∈ O
    · rw [hiM m b hb, hμ, cut_smul]
    · have h3 : τ (p' b) = 1 := (h1 _ hb).self_of_nhds
      rw [h3, cut_one, cut_one]
  obtain ⟨d, hd⟩ := exists_below hp' hΦ hΦ'
  -- glue
  let c' : Y → Cls Q := fun y ↦ if hy : y ∈ B then d ⟨y, hy⟩ else c (j y)
  have hcB : ∀ (y : Y) (hy : y ∈ B), c' y = d ⟨y, hy⟩ := fun y hy ↦ dif_pos hy
  have hcA : ∀ y ∈ A, c' y = c (j y) := by
    intro y hyA
    by_cases hy : y ∈ B
    · obtain ⟨b, hb⟩ := hp'.surjective ⟨y, hy⟩
      have hby : (p' b : Y) = y := congrArg Subtype.val hb
      have h2 : Φ b = G (i b) := by
        change cut (τ (p' b)) (Ψ b) (G (i b)) = G (i b)
        rw [h0 (p' b) (hU (by rw [hby]; exact ⟨hyA, hy⟩)), cut_zero]
      rw [hcB y hy, ← hb, hd, h2, hG, hij b (by rw [hby]; exact hyA), hby]
    · exact dif_neg hy
  have h2 : ContinuousOn c' (A ∪ B) := by
    refine ContinuousOn.union_of_isClosed ((c.continuous.comp_continuousOn hj).congr hcA) ?_ hA hB
    rw [continuousOn_iff_continuous_restrict]
    exact d.continuous.congr fun y ↦ (hcB y y.2).symm
  rw [hAB] at h2
  refine ⟨⟨c', continuousOn_univ.mp h2⟩, μ, ⟨Φ, hΦ⟩, hcA,
    fun b ↦ (hcB (p' b) (p' b).2).trans (hd b), hΦ', fun m n γ Γ h ↦ ?_⟩
  -- two lifts of the same path
  have h3 : (fun t ↦ G (γ t)) = fun t ↦ F (Γ t) := by
    refine isCoveringMap_proj.eq_of_comp_eq (G.continuous.comp γ.continuous)
      (F.continuous.comp Γ.continuous) (funext fun t ↦ ?_) 0 ?_
    · exact (hG (γ t)).trans ((congrArg c (h t).symm).trans (hc (Γ t)))
    · rw [γ.source, Γ.source, hG0]
  have h4 : G (γ 1) = F (Γ 1) := congrFun h3 1
  rw [γ.target, Γ.target, hμ, hF, hG0] at h4
  have hfree := (isQuotientCoveringMap_proj (Q := Q)).isCancelSMul
  exact IsCancelSMul.right_cancel _ _ (F e₀) h4

/-- **A loop that survives the exchange.**  Let `c'` be a map on the new space `Y` that extends the
map `c` from `A`, as in `exists_exchange`.  If a loop in `A` lifts to a path from `e` to `n • e`
with `φ n ≠ 1`, then it is not contractible in `Y`. -/
theorem not_homotopic_refl_of_lift (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e)
    (hc : ∀ e, c (p e) = proj (F e)) {c' : C(Y, Cls Q)} (hc' : ∀ y ∈ A, c' y = c (j y))
    {y : Y} (γ : Path y y) (hγ : ∀ t, γ t ∈ A) {e : E} {n : N} (Γ : Path e (n • e))
    (hΓ : ∀ t, p (Γ t) = j (γ t)) (hn : φ n ≠ 1) : ¬ γ.Homotopic (Path.refl y) := by
  intro h
  have h1 : F e = F (n • e) := by
    refine eq_of_lift_of_homotopic_refl isCoveringMap_proj (Γ.map F.continuous)
      (γ.map c'.continuous) (fun t ↦ ?_) (h.map c')
    change proj (F (Γ t)) = c' (γ t)
    rw [← hc, hΓ, hc' _ (hγ t)]
  have h2 : φ n • F e = F e := (hF n e).symm.trans h1.symm
  have hfree := (isQuotientCoveringMap_proj (Q := Q)).isCancelSMul
  exact hn (IsCancelSMul.eq_one_of_smul h2)

end Exchange

end

end GroupApproximation.Aspherical
