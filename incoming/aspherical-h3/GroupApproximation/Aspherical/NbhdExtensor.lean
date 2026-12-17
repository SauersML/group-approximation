import GroupApproximation.Aspherical.Exchange
import GroupApproximation.Aspherical.Extension

/-!
# Compact manifolds and their boundaries are neighbourhood retracts

A subset `s` of a space is a *neighbourhood extensor* for `Z` (`IsNbhdExtensor Z s`) if every
continuous map from a closed subset of `Z` to `s` extends to a neighbourhood, with values in `s`.

* `IsNbhdExtensor.union`, `IsNbhdExtensor.of_isCompact`: for normal `Z` this is a local property of
  a compact set `s`.  For absolute neighbourhood retracts among separable metric spaces this is a
  theorem of O. Hanner (Some theorems on absolute neighborhood retracts, Ark. Mat. 1 (1951),
  389-408, Theorems 3.2 and 3.3).  He says that T. Yajima had proved it before for compact spaces
  (Osaka Math. J. 2 (1950), 59-62).  Here `Z` is normal and `s` is compact, so finitely many pieces
  are enough.
* `isEuclideanRetract_of_chartedSpace`: a nonempty compact Hausdorff space with charts in a model
  with corners of finite dimension is a neighbourhood retract of some `ℝ^ι`.  In particular this
  holds for compact topological manifolds without boundary, with boundary and with corners.
* `isNbhdRetract_boundary`: a closed subset `B` of a compact manifold with boundary that is given by
  the equation `x 0 = 0` in charts is a neighbourhood retract.
* `isNbhdRetract_of_collar`: a subset that has a collar is a neighbourhood retract.

Tietze's theorem gives the property in a chart.  For the second statement, embed the space in `ℝ^ι`
and extend its identity to a neighbourhood; for the third, extend the identity of `B`.  No collar is
needed there.

It is not proved here that the points with `x 0 = 0` in one chart have this property in every other
chart (invariance of the boundary).  So the charts that describe `B` are a hypothesis.
-/

namespace GroupApproximation.Aspherical

open Set Topology

universe u v w

/-- Continuous maps from closed subsets of `Z` to `s` extend to neighbourhoods, with values in
`s`. -/
def IsNbhdExtensor (Z : Type u) [TopologicalSpace Z] {Y : Type v} [TopologicalSpace Y]
    (s : Set Y) : Prop :=
  ∀ (A : Set Z) (f : Z → Y), IsClosed A → ContinuousOn f A → MapsTo f A s →
    ∃ (O : Set Z) (g : Z → Y), IsOpen O ∧ A ⊆ O ∧ ContinuousOn g O ∧ MapsTo g O s ∧ EqOn g f A

section Local

variable {Z : Type u} [TopologicalSpace Z] {Y : Type v} [TopologicalSpace Y]

/-- A relatively open subset of a neighbourhood extensor is one. -/
theorem IsNbhdExtensor.inter_isOpen {s V : Set Y} (hs : IsNbhdExtensor Z s) (hV : IsOpen V) :
    IsNbhdExtensor Z (s ∩ V) := by
  intro A f hA hf hfs
  obtain ⟨O, g, hO, hAO, hg, hgs, hgf⟩ := hs A f hA hf fun z hz ↦ (hfs hz).1
  refine ⟨O ∩ g ⁻¹' V, g, hg.isOpen_inter_preimage hO hV, fun z hz ↦ ⟨hAO hz, ?_⟩,
    hg.mono inter_subset_left, fun z hz ↦ ⟨hgs hz.1, hz.2⟩, hgf⟩
  change g z ∈ V
  rw [hgf hz]
  exact (hfs hz).2

/-- **Two pieces.**  Let `V₁` and `V₂` be open.  If `s ∩ V₁` and `s ∩ V₂` are neighbourhood
extensors, then so is `s ∩ (V₁ ∪ V₂)`.

Proof: let `f` be a map from a closed set to `s ∩ (V₁ ∪ V₂)`.  Divide `Z` by a function `u` into
the parts `u ≤ 1/2`, where `f` has values in `V₁`, and `1/2 ≤ u`, where it has values in `V₂`.
Extend `f` first near the common part, and then to both sides. -/
theorem IsNbhdExtensor.union [NormalSpace Z] {s V₁ V₂ : Set Y} (h₁ : IsNbhdExtensor Z (s ∩ V₁))
    (h₂ : IsNbhdExtensor Z (s ∩ V₂)) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) :
    IsNbhdExtensor Z (s ∩ (V₁ ∪ V₂)) := by
  classical
  intro A f hA hf hfs
  have hF₁ : IsClosed (A ∩ f ⁻¹' V₂ᶜ) := hf.preimage_isClosed_of_isClosed hA hV₂.isClosed_compl
  have hF₂ : IsClosed (A ∩ f ⁻¹' V₁ᶜ) := hf.preimage_isClosed_of_isClosed hA hV₁.isClosed_compl
  have hd : Disjoint (A ∩ f ⁻¹' V₂ᶜ) (A ∩ f ⁻¹' V₁ᶜ) :=
    Set.disjoint_left.2 fun z hz hz' ↦ (hfs hz.1).2.elim hz'.2 hz.2
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed hF₁ hF₂ hd
  have k₁ : ∀ z ∈ A, u z ≤ 1 / 2 → f z ∈ V₁ := by
    intro z hz h
    by_contra h'
    have h1 : u z = 1 := hu1 ⟨hz, h'⟩
    linarith
  have k₂ : ∀ z ∈ A, 1 / 2 ≤ u z → f z ∈ V₂ := by
    intro z hz h
    by_contra h'
    have h0 : u z = 0 := hu0 ⟨hz, h'⟩
    linarith
  have hM : IsClosed {z | u z = 1 / 2} := isClosed_eq u.continuous continuous_const
  -- the extension near the common part
  obtain ⟨O₀, g₀, hO₀, hAO₀, hg₀, hgs₀, hgf₀⟩ := (h₁.inter_isOpen hV₂) (A ∩ {z | u z = 1 / 2}) f
    (hA.inter hM) (hf.mono inter_subset_left) fun z hz ↦ by
      have h : u z = 1 / 2 := hz.2
      exact ⟨⟨(hfs hz.1).1, k₁ z hz.1 h.le⟩, k₂ z hz.1 h.ge⟩
  obtain ⟨W, hW, hAW, hWO⟩ := normal_exists_closure_subset (hA.inter hM) hO₀ hAO₀
  let K : Set Z := closure W ∩ {z | u z = 1 / 2}
  have hK : IsClosed K := isClosed_closure.inter hM
  have hKO : K ⊆ O₀ := fun z hz ↦ hWO hz.1
  let k : Z → Y := fun z ↦ if z ∈ A then f z else g₀ z
  have kA : ∀ z ∈ A, k z = f z := fun z hz ↦ if_pos hz
  have kK : ∀ z ∈ K, k z = g₀ z := by
    intro z hz
    by_cases h : z ∈ A
    · exact (kA z h).trans (hgf₀ ⟨h, hz.2⟩).symm
    · exact if_neg h
  -- the extension to one side
  have step : ∀ (V : Set Y) (C : Set Z), IsNbhdExtensor Z (s ∩ V) → IsClosed C →
      (∀ z ∈ A ∩ C, f z ∈ V) → (∀ z ∈ O₀, g₀ z ∈ V) → ∃ (O : Set Z) (g : Z → Y), IsOpen O ∧
        A ∩ C ∪ K ⊆ O ∧ ContinuousOn g O ∧ MapsTo g O (s ∩ V) ∧ EqOn g k (A ∩ C ∪ K) := by
    intro V C hV hC h1 h2
    refine hV (A ∩ C ∪ K) k ((hA.inter hC).union hK) ?_ ?_
    · have c1 : ContinuousOn k (A ∩ C) :=
        (hf.mono inter_subset_left).congr fun z hz ↦ kA z hz.1
      have c2 : ContinuousOn k K := (hg₀.mono hKO).congr kK
      exact c1.union_of_isClosed c2 (hA.inter hC) hK
    · rintro z (hz | hz)
      · rw [kA z hz.1]
        exact ⟨(hfs hz.1).1, h1 z hz⟩
      · rw [kK z hz]
        exact ⟨(hgs₀ (hKO hz)).1.1, h2 z (hKO hz)⟩
  obtain ⟨O₁, g₁, hO₁, hAO₁, hg₁, hgs₁, hgk₁⟩ := step V₁ {z | u z ≤ 1 / 2} h₁
    (isClosed_le u.continuous continuous_const) (fun z hz ↦ k₁ z hz.1 hz.2)
    fun z hz ↦ (hgs₀ hz).1.2
  obtain ⟨O₂, g₂, hO₂, hAO₂, hg₂, hgs₂, hgk₂⟩ := step V₂ {z | 1 / 2 ≤ u z} h₂
    (isClosed_le continuous_const u.continuous) (fun z hz ↦ k₂ z hz.1 hz.2)
    fun z hz ↦ (hgs₀ hz).2
  -- both sides together
  let O : Set Z := ({z | 1 / 2 < u z} ∪ O₁) ∩ ({z | u z < 1 / 2} ∪ O₂) ∩ ({z | u z ≠ 1 / 2} ∪ W)
  let g : Z → Y := fun z ↦ if u z ≤ 1 / 2 then g₁ z else g₂ z
  have p₁ : ∀ z ∈ O, u z ≤ 1 / 2 → z ∈ O₁ := fun z hz h ↦ hz.1.1.resolve_left (not_lt.2 h)
  have p₂ : ∀ z ∈ O, 1 / 2 ≤ u z → z ∈ O₂ := fun z hz h ↦ hz.1.2.resolve_left (not_lt.2 h)
  have p₃ : ∀ z ∈ O, u z = 1 / 2 → z ∈ K := fun z hz h ↦
    ⟨subset_closure (hz.2.resolve_left fun h' ↦ h' h), h⟩
  have q₁ : ∀ z, u z ≤ 1 / 2 → g z = g₁ z := fun z h ↦ if_pos h
  have q₂ : ∀ z, 1 / 2 < u z → g z = g₂ z := fun z h ↦ if_neg (not_le.2 h)
  refine ⟨O, g, ?_, fun z hz ↦ ⟨⟨?_, ?_⟩, ?_⟩, continuousOn_of_forall_continuousAt fun z hz ↦ ?_,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (((isOpen_lt continuous_const u.continuous).union hO₁).inter
      ((isOpen_lt u.continuous continuous_const).union hO₂)).inter
      ((isOpen_ne_fun u.continuous continuous_const).union hW)
  · rcases lt_or_ge (1 / 2) (u z) with h | h
    · exact Or.inl h
    · exact Or.inr (hAO₁ (Or.inl ⟨hz, h⟩))
  · rcases lt_or_ge (u z) (1 / 2) with h | h
    · exact Or.inl h
    · exact Or.inr (hAO₂ (Or.inl ⟨hz, h⟩))
  · by_cases h : u z = 1 / 2
    · exact Or.inr (hAW ⟨hz, h⟩)
    · exact Or.inl h
  · rcases lt_trichotomy (u z) (1 / 2) with h | h | h
    · have c1 : ContinuousAt g₁ z := hg₁.continuousAt (hO₁.mem_nhds (p₁ z hz h.le))
      have c2 : ∀ᶠ y in 𝓝 z, u y < 1 / 2 :=
        (isOpen_lt u.continuous continuous_const).mem_nhds h
      have c3 : g =ᶠ[𝓝 z] g₁ := c2.mono fun y hy ↦ q₁ y (le_of_lt hy)
      exact c1.congr c3.symm
    · have c1 : ContinuousAt g₁ z := hg₁.continuousAt (hO₁.mem_nhds (p₁ z hz h.le))
      have c2 : ContinuousAt g₂ z := hg₂.continuousAt (hO₂.mem_nhds (p₂ z hz h.ge))
      have e1 : g₁ z = g z := (q₁ z h.le).symm
      have e2 : g₂ z = g z :=
        (hgk₂ (Or.inr (p₃ z hz h))).trans ((hgk₁ (Or.inr (p₃ z hz h))).symm.trans e1)
      refine Filter.tendsto_def.2 fun N hN ↦ ?_
      have n1 : g₁ ⁻¹' N ∈ 𝓝 z := c1.preimage_mem_nhds (by rw [e1]; exact hN)
      have n2 : g₂ ⁻¹' N ∈ 𝓝 z := c2.preimage_mem_nhds (by rw [e2]; exact hN)
      filter_upwards [n1, n2] with y a1 a2
      change g y ∈ N
      rcases le_or_gt (u y) (1 / 2) with hy | hy
      · rw [q₁ y hy]
        exact a1
      · rw [q₂ y hy]
        exact a2
    · have c1 : ContinuousAt g₂ z := hg₂.continuousAt (hO₂.mem_nhds (p₂ z hz h.le))
      have c2 : ∀ᶠ y in 𝓝 z, 1 / 2 < u y :=
        (isOpen_lt continuous_const u.continuous).mem_nhds h
      have c3 : g =ᶠ[𝓝 z] g₂ := c2.mono fun y hy ↦ q₂ y hy
      exact c1.congr c3.symm
  · rcases le_or_gt (u z) (1 / 2) with h | h
    · rw [q₁ z h]
      exact ⟨(hgs₁ (p₁ z hz h)).1, Or.inl (hgs₁ (p₁ z hz h)).2⟩
    · rw [q₂ z h]
      exact ⟨(hgs₂ (p₂ z hz h.le)).1, Or.inr (hgs₂ (p₂ z hz h.le)).2⟩
  · rcases le_or_gt (u z) (1 / 2) with h | h
    · exact (q₁ z h).trans ((hgk₁ (Or.inl ⟨hz, h⟩)).trans (kA z hz))
    · exact (q₂ z h).trans ((hgk₂ (Or.inl ⟨hz, h.le⟩)).trans (kA z hz))

/-- **A compact set that is locally a neighbourhood extensor is a neighbourhood extensor.** -/
theorem IsNbhdExtensor.of_isCompact [NormalSpace Z] {s : Set Y} (hs : IsCompact s)
    (h : ∀ y ∈ s, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ IsNbhdExtensor Z (s ∩ V)) :
    IsNbhdExtensor Z s := by
  let P : Set Y → Prop := fun t ↦
    ∃ V : Set Y, IsOpen V ∧ t ⊆ V ∧ IsNbhdExtensor Z (s ∩ V)
  obtain ⟨V, -, hV, h'⟩ : P s := by
    refine hs.induction_on (p := P) ?_ ?_ ?_ ?_
    · refine ⟨∅, isOpen_empty, Subset.rfl, fun A f _ _ hfs ↦ ?_⟩
      have hA : A = ∅ := eq_empty_of_forall_notMem fun z hz ↦ (hfs hz).2
      exact ⟨∅, f, isOpen_empty, hA.subset, continuousOn_empty f, mapsTo_empty f _,
        fun _ _ ↦ rfl⟩
    · rintro t t' ht ⟨V, hV, htV, h'⟩
      exact ⟨V, hV, ht.trans htV, h'⟩
    · rintro t t' ⟨V, hV, htV, h1⟩ ⟨V', hV', htV', h2⟩
      exact ⟨V ∪ V', hV.union hV', union_subset_union htV htV', h1.union h2 hV hV'⟩
    · intro y hy
      obtain ⟨V, hV, hyV, h'⟩ := h y hy
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hyV), V, hV, Subset.rfl, h'⟩
  rwa [inter_eq_left.2 hV] at h'

/-- If the identity of `t` factors through a space `K` for which Tietze's theorem holds, then `t` is
a neighbourhood extensor. -/
theorem isNbhdExtensor_of_tietze [NormalSpace Z] {K : Type w} [TopologicalSpace K]
    [TietzeExtension.{u, w} K] {t : Set Y} (a : C(Y, K)) (b : C(K, Y)) (hb : ∀ k, b k ∈ t)
    (hab : ∀ y ∈ t, b (a y) = y) : IsNbhdExtensor Z t := by
  intro A f hA hf hft
  have hc : Continuous fun z : A ↦ a (f z) :=
    a.continuous.comp (continuousOn_iff_continuous_restrict.1 hf)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA (⟨_, hc⟩ : C(A, K))
  refine ⟨univ, fun z ↦ b (g z), isOpen_univ, subset_univ A,
    (b.continuous.comp g.continuous).continuousOn, fun z _ ↦ hb _, fun z hz ↦ ?_⟩
  have h : g z = a (f z) := congrArg (fun k : C(A, K) ↦ k ⟨z, hz⟩) hg
  exact (congrArg b h).trans (hab _ (hft hz))

/-- If a chart sends the part of `s` in its source to a neighbourhood extensor `t`, then this part
is a neighbourhood extensor. -/
theorem IsNbhdExtensor.of_chart {H : Type w} [TopologicalSpace H] {t : Set H}
    (ht : IsNbhdExtensor Z t) (φ : OpenPartialHomeomorph Y H) {s : Set Y}
    (hst : ∀ y ∈ φ.source, y ∈ s ↔ φ y ∈ t) : IsNbhdExtensor Z (s ∩ φ.source) := by
  intro A f hA hf hfs
  obtain ⟨O, g, hO, hAO, hg, hgs, hgf⟩ := (ht.inter_isOpen φ.open_target) A (fun z ↦ φ (f z)) hA
    (φ.continuousOn.comp hf fun z hz ↦ (hfs hz).2)
    fun z hz ↦ ⟨(hst _ (hfs hz).2).1 (hfs hz).1, φ.map_source (hfs hz).2⟩
  refine ⟨O, fun z ↦ φ.symm (g z), hO, hAO, φ.continuousOn_symm.comp hg fun z hz ↦ (hgs hz).2,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h1 : φ.symm (g z) ∈ φ.source := φ.map_target (hgs hz).2
    refine ⟨(hst _ h1).2 ?_, h1⟩
    rw [φ.right_inv (hgs hz).2]
    exact (hgs hz).1
  · exact (congrArg φ.symm (hgf hz)).trans (φ.left_inv (hfs hz).2)

/-- A compact set that is given in charts by a neighbourhood extensor `t` is one. -/
theorem IsNbhdExtensor.of_charts [NormalSpace Z] {H : Type w} [TopologicalSpace H] {t : Set H}
    (ht : IsNbhdExtensor Z t) {s : Set Y} (hs : IsCompact s)
    (h : ∀ y ∈ s, ∃ φ : OpenPartialHomeomorph Y H, y ∈ φ.source ∧
      ∀ y' ∈ φ.source, y' ∈ s ↔ φ y' ∈ t) : IsNbhdExtensor Z s := by
  refine .of_isCompact hs fun y hy ↦ ?_
  obtain ⟨φ, hyφ, hφ⟩ := h y hy
  exact ⟨φ.source, φ.open_source, hyφ, ht.of_chart φ hφ⟩

end Local

section Retracts

variable {X : Type v} [TopologicalSpace X]

/-- A closed set that is a neighbourhood extensor for the whole space is a neighbourhood retract. -/
theorem IsNbhdExtensor.isNbhdRetract {B : Set X} (h : IsNbhdExtensor X B) (hB : IsClosed B) :
    IsNbhdRetract B := by
  obtain ⟨O, r, hO, hBO, hr, hrB, h1⟩ := h B id hB continuousOn_id fun _ hx ↦ hx
  exact ⟨O, r, hO, hBO, hr, hrB, fun b hb ↦ h1 hb⟩

/-- A compact subspace of `ℝ^ι` that is a neighbourhood extensor is a neighbourhood retract. -/
theorem IsNbhdExtensor.isEuclideanRetract [CompactSpace X] [Nonempty X] {ι : Type} [Fintype ι]
    (h : IsNbhdExtensor (ι → ℝ) (univ : Set X)) (e : C(X, ι → ℝ)) (he : Function.Injective e) :
    IsEuclideanRetract X := by
  have he' : IsClosedEmbedding e := e.continuous.isClosedEmbedding he
  have h1 : ∀ x, Function.invFun e (e x) = x := Function.leftInverse_invFun he
  have h2 : ContinuousOn (Function.invFun e) (range e) := by
    refine he'.isEmbedding.isInducing.continuousOn_iff.2 (continuousOn_id.congr ?_)
    rintro _ ⟨x, rfl⟩
    exact congrArg e (h1 x)
  obtain ⟨O, g, hO, hAO, hg, -, hgf⟩ :=
    h (range e) (Function.invFun e) he'.isClosed_range h2 fun _ _ ↦ mem_univ _
  exact ⟨ι, inferInstance, e, O, g, hO, hg, fun x ↦
    ⟨hAO (mem_range_self x), (hgf (mem_range_self x)).trans (h1 x)⟩⟩

/-- **Embedding.**  A compact Hausdorff space with charts in a subspace of some `ℝ^κ` has a
continuous injective map to some `ℝ^ι`. -/
theorem exists_injective_pi {H : Type w} [TopologicalSpace H] {κ : Type} [Fintype κ]
    {j : H → κ → ℝ} (hj : Continuous j) (hj' : Function.Injective j) [CompactSpace X] [T2Space X]
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X H, x ∈ φ.source) :
    ∃ (ι : Type) (_ : Fintype ι) (e : C(X, ι → ℝ)), Function.Injective e := by
  have key : ∃ (ι : Type) (_ : Fintype ι) (e : C(X, ι → ℝ)),
      ∀ x ∈ (univ : Set X), ∀ y, e x = e y → x = y := by
    refine isCompact_univ.induction_on (p := fun t : Set X ↦ ∃ (ι : Type) (_ : Fintype ι)
      (e : C(X, ι → ℝ)), ∀ x ∈ t, ∀ y, e x = e y → x = y) ?_ ?_ ?_ ?_
    · exact ⟨Unit, inferInstance, ⟨fun _ _ ↦ 0, continuous_const⟩, fun x hx ↦
        absurd hx (notMem_empty x)⟩
    · rintro s t hst ⟨ι, hι, e, he⟩
      exact ⟨ι, hι, e, fun x hx ↦ he x (hst hx)⟩
    · rintro s t ⟨ι, hι, e, he⟩ ⟨ι', hι', e', he'⟩
      have hc : Continuous fun (x : X) (i : ι ⊕ ι') ↦ Sum.elim (e x) (e' x) i := by
        refine continuous_pi fun i ↦ ?_
        rcases i with i | i
        · exact (continuous_apply i).comp e.continuous
        · exact (continuous_apply i).comp e'.continuous
      refine ⟨ι ⊕ ι', inferInstance, ⟨_, hc⟩, ?_⟩
      rintro x (hx | hx) y hxy
      · exact he x hx y (funext fun i ↦ congrFun hxy (Sum.inl i))
      · exact he' x hx y (funext fun i ↦ congrFun hxy (Sum.inr i))
    · intro x _
      obtain ⟨φ, hx⟩ := hX x
      obtain ⟨τ, W, hW, hxW, h0, h1⟩ :=
        exists_bump φ.open_source isClosed_singleton (singleton_subset_iff.2 hx)
      -- the coordinates of the chart, cut off outside its source, and the cut-off function
      let e : X → Option κ → ℝ := fun y i ↦ i.elim (1 - τ y) fun k ↦ (1 - τ y) * j (φ y) k
      have he : Continuous e := by
        refine continuous_pi fun i ↦ ?_
        have c0 : Continuous fun y ↦ 1 - τ y := continuous_const.sub τ.continuous
        rcases i with - | k
        · exact c0
        · refine continuous_iff_continuousAt.2 fun y ↦ ?_
          by_cases hy : y ∈ φ.source
          · have c1 : ContinuousAt (fun y' ↦ j (φ y') k) y :=
              ((continuous_apply k).comp hj).continuousAt.comp (φ.continuousAt hy)
            exact c0.continuousAt.mul c1
          · have c1 : (fun y' ↦ (1 - τ y') * j (φ y') k) =ᶠ[𝓝 y] fun _ ↦ 0 := by
              filter_upwards [h1 y hy] with y' hy'
              rw [hy', sub_self, zero_mul]
            exact continuousAt_const.congr c1.symm
      have src : ∀ y, 1 - τ y = 1 → y ∈ φ.source := by
        intro y hy
        by_contra h
        have h2 : τ y = 1 := (h1 y h).self_of_nhds
        rw [h2, sub_self] at hy
        exact zero_ne_one hy
      refine ⟨W, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (hxW rfl)), Option κ, inferInstance,
        ⟨e, he⟩, fun y hy z hyz ↦ ?_⟩
      have a0 : 1 - τ y = 1 - τ z := congrFun hyz none
      have a1 : 1 - τ y = 1 := by rw [h0 y hy, sub_zero]
      have a2 : 1 - τ z = 1 := a0.symm.trans a1
      have a3 : j (φ y) = j (φ z) := by
        funext k
        have h : (1 - τ y) * j (φ y) k = (1 - τ z) * j (φ z) k := congrFun hyz (some k)
        rwa [a1, a2, one_mul, one_mul] at h
      exact φ.injOn (src y a1) (src z a2) (hj' a3)
  obtain ⟨ι, hι, e, he⟩ := key
  exact ⟨ι, hι, e, fun x y h ↦ he x (mem_univ x) y h⟩

/-- **A compact manifold is a neighbourhood retract of some `ℝ^ι`.**  The manifold is topological,
and it may have a boundary and corners. -/
theorem isEuclideanRetract_of_chartedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    [CompactSpace X] [T2Space X] [Nonempty X] [ChartedSpace H X] : IsEuclideanRetract X := by
  let L := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  obtain ⟨ι, _, e, he⟩ := exists_injective_pi (X := X) (j := fun h ↦ L (J h))
    (L.continuous.comp J.continuous) (L.injective.comp J.injective)
    fun x ↦ ⟨chartAt H x, mem_chart_source H x⟩
  have : TietzeExtension.{0} E := TietzeExtension.of_tvs ℝ
  have h1 : IsNbhdExtensor (ι → ℝ) (univ : Set H) :=
    isNbhdExtensor_of_tietze ⟨J, J.continuous⟩ ⟨J.symm, J.continuous_symm⟩ (fun _ ↦ mem_univ _)
      fun y _ ↦ J.left_inv y
  have h2 : IsNbhdExtensor (ι → ℝ) (univ : Set X) := h1.of_charts isCompact_univ fun x _ ↦
    ⟨chartAt H x, mem_chart_source H x, fun _ _ ↦ ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_univ _⟩⟩
  exact h2.isEuclideanRetract e he

/-- The boundary of the half-space is a neighbourhood extensor. -/
theorem isNbhdExtensor_boundary_halfSpace {Z : Type u} [TopologicalSpace Z] [NormalSpace Z] (n : ℕ)
    [NeZero n] : IsNbhdExtensor Z {h : EuclideanHalfSpace n | h.1 0 = 0} := by
  let J := modelWithCornersEuclideanHalfSpace n
  let s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have hs : s 0 = 1 := by simp [s]
  -- the projection to the hyperplane `x 0 = 0`
  let p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ x - x 0 • s
  have hp : Continuous p := by
    have c : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous
    exact continuous_id.sub (c.smul continuous_const)
  have p0 : ∀ x, p x 0 = 0 := by
    intro x
    change x 0 - x 0 * s 0 = 0
    rw [hs, mul_one, sub_self]
  have hr : ∀ x, p x ∈ range J := by
    intro x
    have h : p x ∈ range (Subtype.val : EuclideanHalfSpace n → _) := by
      rw [range_euclideanHalfSpace]
      exact (p0 x).ge
    exact h
  have : TietzeExtension.{u} (EuclideanSpace ℝ (Fin n)) := TietzeExtension.of_tvs ℝ
  refine isNbhdExtensor_of_tietze ⟨J, J.continuous⟩
    ⟨fun x ↦ J.symm (p x), J.continuous_symm.comp hp⟩ (fun x ↦ ?_) fun h hh ↦ ?_
  · have h : J (J.symm (p x)) = p x := J.right_inv (hr x)
    exact (congrArg (fun y : EuclideanSpace ℝ (Fin n) ↦ y 0) h).trans (p0 x)
  · have h0 : J h 0 = 0 := hh
    have h1 : p (J h) = J h := by
      change J h - J h 0 • s = J h
      rw [h0, zero_smul, sub_zero]
    exact (congrArg J.symm h1).trans (J.left_inv h)

/-- **The boundary of a compact manifold is a neighbourhood retract.**  Here `B` is a closed set
that is given by the equation `x 0 = 0` in charts with values in the half-space. -/
theorem isNbhdRetract_boundary [CompactSpace X] [T2Space X] {n : ℕ} [NeZero n] {B : Set X}
    (hB : IsClosed B) (h : ∀ b ∈ B, ∃ φ : OpenPartialHomeomorph X (EuclideanHalfSpace n),
      b ∈ φ.source ∧ ∀ x ∈ φ.source, x ∈ B ↔ (φ x).1 0 = 0) : IsNbhdRetract B :=
  ((isNbhdExtensor_boundary_halfSpace n).of_charts hB.isCompact h).isNbhdRetract hB

/-- A set that has a collar is a neighbourhood retract. -/
theorem isNbhdRetract_of_collar {B : Set X} {c : B × Ico (0 : ℝ) 1 → X} (hc : IsOpenEmbedding c)
    (h0 : ∀ b : B, c (b, ⟨0, by norm_num⟩) = (b : X)) : IsNbhdRetract B := by
  let r : X → X := Function.extend c (fun p ↦ (p.1 : X)) id
  have hr : ∀ p, r (c p) = (p.1 : X) := fun p ↦ hc.injective.extend_apply _ _ p
  refine ⟨range c, r, hc.isOpen_range, fun b hb ↦ ⟨_, h0 ⟨b, hb⟩⟩,
    continuousOn_of_forall_continuousAt ?_, ?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨p, rfl⟩
    have h : r ∘ c = fun p ↦ (p.1 : X) := funext hr
    refine hc.continuousAt_iff.1 ?_
    rw [h]
    exact (continuous_subtype_val.comp continuous_fst).continuousAt
  · rintro _ ⟨p, rfl⟩
    rw [hr p]
    exact p.1.2
  · exact (congrArg r (h0 ⟨b, hb⟩)).symm.trans (hr _)

end Retracts

end GroupApproximation.Aspherical
