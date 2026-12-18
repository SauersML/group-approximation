module

public import MixingOfAllOrders.Coinduced

/-! # Piece 10. Places that become central after a correction in a larger group

The core asks for tuples of times that are asymptotically central. Here `d b i` lies in the acting
group `H`, and only `(c i)⁻¹ * d b i` is asymptotically central, where `c i` may lie in a larger
group on which nothing acts. No matrices, no Lie groups.

* `tendsto_of_open_normal`: `H` is an open normal subgroup of the larger group. The action of `H`
  lives inside an action of the larger group (`exists_coinduced`), and there `tendsto_of_central`
  applies.
* `tendsto_of_isOpenEmbedding`: the same for a homomorphism that embeds `H` as an open normal
  subgroup.
* `tendsto_of_extension`: `H` is a closed subgroup of `P`, and the kernel of a homomorphism `q`
  from a subgroup `E` of `P` to a countable group `Q`. The group `{(g, q g) | g ∈ E}` in `P × Q`,
  with `Q` discrete, contains `H` as an open normal subgroup.
* `tendsto_of_normalizing`: the `c i` normalise `H` and commute modulo `H`. -/

@[expose] public section

namespace MixingOfAllOrders

open MeasureTheory Filter
open scoped Topology
universe u v

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- 10.1 The larger group contains `H` as an open normal subgroup. Proof.
Take `Ω', π` from 9.2 and `a b i = (c i)⁻¹ * d b i`. An open subgroup of `G` meets `H` in an open
subgroup of `H`, and `H` is closed in `G`, so none is compact. `a_i a_j⁻¹ = c_i⁻¹ (d_i d_j⁻¹) c_j`
goes far away. So 6.3 applies in `G` to the sets `B i = {y | π (c i • y) ∈ A i}`. Now `a b i • y ∈ B
i` says `π (d b i • y) ∈ A i`, that is `d b i • π y ∈ A i`; and `μ' (B i) = μ (A i)`. -/
theorem tendsto_of_open_normal {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    (H : Subgroup G) [H.Normal] (hH : IsOpen (H : Set G))
    (hopen : ∀ K : Subgroup H, IsOpen (K : Set H) → ¬ IsCompact (K : Set H)) [MulAction H Ω]
    (hmp : ∀ h : H, MeasurePreserving (fun x : Ω => h • x) μ μ)
    (hcont : ContinuousTime (fun (h : H) (x : Ω) => h • x) μ)
    (hmix : MixingAlong (fun (h : H) (x : Ω) => h • x) μ (cocompact H))
    {k : ℕ} (d : ℕ → Fin k → H) (c : Fin k → G)
    (hfar : ∀ i j, i ≠ j → Tendsto (fun b => d b i * (d b j)⁻¹) atTop (cocompact H))
    (hcentral : ∀ i, AsymptoticallyCentral fun b => (c i)⁻¹ * (d b i : G))
    {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun b => μ (⋂ i, (fun x => d b i • x) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))) := by
  obtain ⟨Ω', _, μ', _, _, π, hπ, hequiv, hmp', hcont', hmix'⟩ :=
    exists_coinduced H hH hmp hcont hmix
  have hι : Topology.IsClosedEmbedding ((↑) : H → G) :=
    (H.isClosed_of_isOpen hH).isClosedEmbedding_subtypeVal
  have hopen' : ∀ K : Subgroup G, IsOpen (K : Set G) → ¬ IsCompact (K : Set G) := by
    intro K hK hKc
    have h1 : IsOpen ((K.comap H.subtype : Subgroup H) : Set H) :=
      hK.preimage continuous_subtypeVal
    exact hopen _ h1 (hι.isCompact_preimage hKc)
  have hfar' : ∀ i j, i ≠ j → Tendsto
      (fun b => (c i)⁻¹ * (d b i : G) * ((c j)⁻¹ * (d b j : G))⁻¹) atTop (cocompact G) := by
    intro i j hij
    have h1 := hι.tendsto_cocompact.comp (hfar i j hij)
    have h2 := (Homeomorph.mulLeft (c i)⁻¹).isClosedEmbedding.tendsto_cocompact.comp h1
    have h3 := (Homeomorph.mulRight (c j)).isClosedEmbedding.tendsto_cocompact.comp h2
    refine h3.congr fun b => ?_
    simp [mul_assoc]
  have hB : ∀ i, MeasurePreserving (fun y : Ω' => π (c i • y)) μ' μ := fun i =>
    hπ.comp (hmp' (c i))
  have key := tendsto_of_central hopen' hmp' hcont' hmix'
    (fun b i => (c i)⁻¹ * (d b i : G)) hfar' hcentral
    (A := fun i => (fun y : Ω' => π (c i • y)) ⁻¹' A i) fun i => (hB i).measurable (hA i)
  have hset : ∀ b, μ' (⋂ i, (fun y : Ω' => ((c i)⁻¹ * (d b i : G)) • y) ⁻¹'
      ((fun y : Ω' => π (c i • y)) ⁻¹' A i)) = μ (⋂ i, (fun x => d b i • x) ⁻¹' A i) := by
    intro b
    have hS : MeasurableSet (⋂ i, (fun x : Ω => d b i • x) ⁻¹' A i) :=
      MeasurableSet.iInter fun i => (hmp (d b i)).measurable (hA i)
    have hs : (⋂ i, (fun y : Ω' => ((c i)⁻¹ * (d b i : G)) • y) ⁻¹'
        ((fun y : Ω' => π (c i • y)) ⁻¹' A i)) = π ⁻¹' ⋂ i, (fun x => d b i • x) ⁻¹' A i := by
      ext y
      simp only [Set.mem_iInter, Set.mem_preimage, smul_smul, mul_inv_cancel_left, hequiv]
    rw [hs, hπ.measure_preimage hS.nullMeasurableSet]
  have hprod : ∏ i, μ' ((fun y : Ω' => π (c i • y)) ⁻¹' A i) = ∏ i, μ (A i) :=
    Finset.prod_congr rfl fun i _ => (hB i).measure_preimage (hA i).nullMeasurableSet
  rw [← hprod]
  exact key.congr hset

/-- 10.1 for a homomorphism `f` that embeds the acting group `L` as an open normal subgroup. -/
theorem tendsto_of_isOpenEmbedding {L : Type*} [Group L] [TopologicalSpace L] {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] (f : L →* G) (hf : Topology.IsOpenEmbedding f)
    (hn : f.range.Normal)
    (hopen : ∀ K : Subgroup L, IsOpen (K : Set L) → ¬ IsCompact (K : Set L)) [MulAction L Ω]
    (hmp : ∀ h : L, MeasurePreserving (fun x : Ω => h • x) μ μ)
    (hcont : ContinuousTime (fun (h : L) (x : Ω) => h • x) μ)
    (hmix : MixingAlong (fun (h : L) (x : Ω) => h • x) μ (cocompact L))
    {k : ℕ} (d : ℕ → Fin k → L) (c : Fin k → G)
    (hfar : ∀ i j, i ≠ j → Tendsto (fun b => d b i * (d b j)⁻¹) atTop (cocompact L))
    (hcentral : ∀ i, AsymptoticallyCentral fun b => (c i)⁻¹ * f (d b i))
    {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun b => μ (⋂ i, (fun x => d b i • x) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))) := by
  let e : L ≃* f.range := MonoidHom.ofInjective hf.injective
  have he : Continuous e := continuous_induced_rng.2 (hf.continuous.congr fun _ =>
    (MonoidHom.ofInjective_apply hf.injective).symm)
  have he' : Continuous e.symm := by
    refine hf.isInducing.continuous_iff.2 ?_
    exact continuous_subtypeVal.congr fun y =>
      (MonoidHom.apply_ofInjective_symm hf.injective y).symm
  let E : L ≃ₜ f.range :=
    { e.toEquiv with
      continuous_toFun := he
      continuous_invFun := he' }
  let : MulAction f.range Ω := MulAction.compHom Ω e.symm.toMonoidHom
  have hsmul : ∀ (l : L) (x : Ω), e l • x = l • x := by
    intro l x
    change e.symm (e l) • x = l • x
    rw [e.symm_apply_apply]
  have hrange : IsOpen (f.range : Set G) := by
    rw [MonoidHom.coe_range]
    exact hf.isOpen_range
  have hopen' : ∀ K : Subgroup f.range, IsOpen (K : Set f.range) →
      ¬ IsCompact (K : Set f.range) := by
    intro K hK hKc
    have h1 : IsOpen ((K.comap e.toMonoidHom : Subgroup L) : Set L) := hK.preimage he
    exact hopen _ h1 (E.isClosedEmbedding.isCompact_preimage hKc)
  have hone : Tendsto e.symm (𝓝 1) (𝓝 1) := by
    have h1 := he'.tendsto 1
    rwa [map_one] at h1
  have hcont' : ContinuousTime (fun (y : f.range) (x : Ω) => y • x) μ := by
    intro B hB
    exact (hcont B hB).comp hone
  have hmix' : MixingAlong (fun (y : f.range) (x : Ω) => y • x) μ (cocompact f.range) := by
    intro B C hB hC
    exact (hmix B C hB hC).comp E.symm.isClosedEmbedding.tendsto_cocompact
  have hfar' : ∀ i j, i ≠ j →
      Tendsto (fun b => e (d b i) * (e (d b j))⁻¹) atTop (cocompact f.range) := by
    intro i j hij
    refine (E.isClosedEmbedding.tendsto_cocompact.comp (hfar i j hij)).congr fun b => ?_
    change e (d b i * (d b j)⁻¹) = e (d b i) * (e (d b j))⁻¹
    rw [map_mul, map_inv]
  have hcentral' : ∀ i, AsymptoticallyCentral fun b =>
      (c i)⁻¹ * ((e (d b i) : f.range) : G) := fun i => hcentral i
  have key := tendsto_of_open_normal f.range hrange hopen' (fun y => hmp (e.symm y)) hcont' hmix'
    (fun b i => e (d b i)) c hfar' hcentral' hA
  refine key.congr fun b => ?_
  simp only [hsmul]

/-- 10.2 with the larger group as an extension. `H ≤ E ≤ P`, `H` is closed in `P`, and `H` is the
kernel of a homomorphism `q` from `E` to a countable group. The classes `q (c i)` commute with all
classes. Proof. Give `Q` the discrete topology and let `G = {(g, q g) | g ∈ E} ⊆ P × Q`. The map
`h ↦ (h, 1)` embeds `H` as an open normal subgroup of `G`. So `G` is locally compact, because `H`
is. For `a = (c i)⁻¹ * d b i` the class of `a * g * a⁻¹` is the class of `g`. So the convergence in
`P` is one in `G`, and 10.1 applies. -/
theorem tendsto_of_extension {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [LocallyCompactSpace P] [SecondCountableTopology P] [T2Space P]
    (H : Subgroup P) (hclosed : IsClosed (H : Set P))
    (hopen : ∀ K : Subgroup H, IsOpen (K : Set H) → ¬ IsCompact (K : Set H)) [MulAction H Ω]
    (hmp : ∀ h : H, MeasurePreserving (fun x : Ω => h • x) μ μ)
    (hcont : ContinuousTime (fun (h : H) (x : Ω) => h • x) μ)
    (hmix : MixingAlong (fun (h : H) (x : Ω) => h • x) μ (cocompact H))
    (E : Subgroup P) (hHE : H ≤ E) {Q : Type u} [Group Q] [Countable Q] (q : E →* Q)
    (hq : ∀ e : E, q e = 1 ↔ (e : P) ∈ H)
    {k : ℕ} (d : ℕ → Fin k → H) (c : Fin k → E)
    (hfar : ∀ i j, i ≠ j → Tendsto (fun b => d b i * (d b j)⁻¹) atTop (cocompact H))
    (hcomm : ∀ i e, q (c i) * q e = q e * q (c i))
    (hcentral : ∀ (i : Fin k) (e : E), Tendsto (fun b =>
      (c i : P)⁻¹ * (d b i : P) * (e : P) * ((c i : P)⁻¹ * (d b i : P))⁻¹) atTop (𝓝 (e : P)))
    {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun b => μ (⋂ i, (fun x => d b i • x) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))) := by
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Subgroup (P × Q), ∀ (x : P) (y : Q),
      (x, y) ∈ G ↔ ∃ e : E, (e : P) = x ∧ q e = y :=
    ⟨(E.subtype.prod q).range, fun x y => by
      simp only [MonoidHom.mem_range, MonoidHom.prod_apply, Prod.mk.injEq, Subgroup.coe_subtype]⟩
  have hmem : ∀ h : H, ((h : P), (1 : Q)) ∈ G := fun h =>
    (hG _ _).2 ⟨⟨h, hHE h.2⟩, rfl, (hq _).2 h.2⟩
  let f : H →* G :=
    { toFun := fun h => ⟨((h : P), (1 : Q)), hmem h⟩
      map_one' := rfl
      map_mul' := fun a b => Subtype.ext (Prod.ext rfl (one_mul (1 : Q)).symm) }
  have hrange : ∀ g : G, (∃ h, f h = g) ↔ (g : P × Q).2 = 1 := by
    intro g
    constructor
    · rintro ⟨h, rfl⟩
      rfl
    · intro hg
      obtain ⟨e, he1, he2⟩ := (hG (g : P × Q).1 (g : P × Q).2).1 g.2
      have h1 : (e : P) ∈ H := (hq e).1 (he2.trans hg)
      exact ⟨⟨e, h1⟩, Subtype.ext (Prod.ext he1 hg.symm)⟩
  have hf : Topology.IsOpenEmbedding f := by
    have h1 : Continuous fun g : G => (g : P × Q).1 := continuous_fst.comp continuous_subtypeVal
    have h2 : Continuous fun g : G => (g : P × Q).2 := continuous_snd.comp continuous_subtypeVal
    have h3 : Continuous f :=
      continuous_induced_rng.2 (continuous_subtypeVal.prodMk continuous_const)
    have h4 : Topology.IsEmbedding ((fun g : G => (g : P × Q).1) ∘ f) :=
      (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding ((↑) : H → P))
    have h5 : Set.range f = (fun g : G => (g : P × Q).2) ⁻¹' {1} := by
      ext g
      simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, hrange]
    refine ⟨Topology.IsEmbedding.of_comp h3 h1 h4, ?_⟩
    rw [h5]
    exact (isOpen_discrete _).preimage h2
  have hn : f.range.Normal := by
    refine ⟨fun g hg x => ?_⟩
    rw [MonoidHom.mem_range, hrange] at hg ⊢
    change (x : P × Q).2 * (g : P × Q).2 * ((x : P × Q).2)⁻¹ = 1
    rw [hg, mul_one, mul_inv_cancel]
  have : LocallyCompactSpace H := hclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : H)
  have : LocallyCompactSpace G :=
    (hK.image hf.continuous).locallyCompactSpace_of_mem_nhds_of_group
      (hf.isOpenMap.image_mem_nhds hK1)
  have hQ : SecondCountableTopology Q :=
    (isTopologicalBasis_singletons Q).secondCountableTopology
      ((Set.countable_range fun x : Q => ({x} : Set Q)).mono (by
        rintro _ ⟨x, rfl⟩
        exact Set.mem_range_self x))
  have hval : Topology.IsEmbedding ((↑) : G → P × Q) := Topology.IsEmbedding.subtypeVal
  have hG2 : SecondCountableTopology G := hval.secondCountableTopology
  let c' : Fin k → G := fun i => ⟨((c i : P), q (c i)), (hG _ _).2 ⟨c i, rfl, rfl⟩⟩
  have hcentral' : ∀ i, AsymptoticallyCentral fun b => (c' i)⁻¹ * f (d b i) := by
    intro i g
    obtain ⟨e, he1, he2⟩ := (hG (g : P × Q).1 (g : P × Q).2).1 g.2
    have h1 := hcentral i e
    rw [he1] at h1
    have h2 : Tendsto (fun _ : ℕ => (g : P × Q).2) atTop (𝓝 (g : P × Q).2) := tendsto_const_nhds
    refine tendsto_subtype_rng.2 ((Prod.tendsto_iff _ _).2 ⟨h1, h2.congr fun b => ?_⟩)
    change (g : P × Q).2 = (q (c i))⁻¹ * 1 * (g : P × Q).2 * ((q (c i))⁻¹ * 1)⁻¹
    rw [← he2, mul_one, inv_inv, mul_assoc, ← hcomm, inv_mul_cancel_left]
  exact tendsto_of_isOpenEmbedding f hf hn hopen hmp hcont hmix d c' hfar hcentral' hA

/-- A homomorphism from the group generated by `H` and the `c i`, trivial on `H`, takes its values
in every subgroup that contains the images of the `c i`. -/
theorem map_closure_mem {P Q : Type*} [Group P] [Group Q] {H : Subgroup P} {k : ℕ} {c : Fin k → P}
    (hc : ∀ i, c i ∈ Subgroup.closure ((H : Set P) ∪ Set.range c))
    (q : Subgroup.closure ((H : Set P) ∪ Set.range c) →* Q)
    (hq : ∀ e : Subgroup.closure ((H : Set P) ∪ Set.range c), (e : P) ∈ H → q e = 1)
    (R : Subgroup Q) (hR : ∀ i, q ⟨c i, hc i⟩ ∈ R)
    (x : P) (hx : x ∈ Subgroup.closure ((H : Set P) ∪ Set.range c)) : q ⟨x, hx⟩ ∈ R := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · have h : q ⟨x, Subgroup.subset_closure (Set.mem_union_left _ hx)⟩ = 1 := hq _ hx
      rw [h]
      exact R.one_mem
    · exact hR i
  | one =>
    have h : q ⟨1, one_mem _⟩ = 1 := hq _ H.one_mem
    rw [h]
    exact R.one_mem
  | mul x y hx hy h1 h2 =>
    have h : q ⟨x * y, mul_mem hx hy⟩ = q ⟨x, hx⟩ * q ⟨y, hy⟩ := map_mul q ⟨x, hx⟩ ⟨y, hy⟩
    rw [h]
    exact R.mul_mem h1 h2
  | inv x hx h1 =>
    have h : q ⟨x⁻¹, inv_mem hx⟩ = (q ⟨x, hx⟩)⁻¹ := map_inv q ⟨x, hx⟩
    rw [h]
    exact R.inv_mem h1

/-- 10.2 `H` is closed in a group `P`; the `c i ∈ P` normalise `H` and commute modulo `H`. Proof.
Let `E` be generated by `H` and the `c i`. So `H` is normal in `E`, and `Q = E ⧸ H` is generated by
the classes of the `c i`. So `Q` is countable, and the class of each `c i` commutes with all of `Q`.
Now `tendsto_of_extension` applies. -/
theorem tendsto_of_normalizing {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [LocallyCompactSpace P] [SecondCountableTopology P] [T2Space P]
    (H : Subgroup P) (hclosed : IsClosed (H : Set P))
    (hopen : ∀ K : Subgroup H, IsOpen (K : Set H) → ¬ IsCompact (K : Set H)) [MulAction H Ω]
    (hmp : ∀ h : H, MeasurePreserving (fun x : Ω => h • x) μ μ)
    (hcont : ContinuousTime (fun (h : H) (x : Ω) => h • x) μ)
    (hmix : MixingAlong (fun (h : H) (x : Ω) => h • x) μ (cocompact H))
    {k : ℕ} (d : ℕ → Fin k → H) (c : Fin k → P)
    (hfar : ∀ i j, i ≠ j → Tendsto (fun b => d b i * (d b j)⁻¹) atTop (cocompact H))
    (hnorm : ∀ i, ∀ h ∈ H, c i * h * (c i)⁻¹ ∈ H ∧ (c i)⁻¹ * h * c i ∈ H)
    (hcomm : ∀ i j, c i * c j * (c i)⁻¹ * (c j)⁻¹ ∈ H)
    (hcentral : ∀ i, ∀ g ∈ Subgroup.closure ((H : Set P) ∪ Set.range c),
      Tendsto (fun b => (c i)⁻¹ * (d b i : P) * g * ((c i)⁻¹ * (d b i : P))⁻¹) atTop (𝓝 g))
    {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun b => μ (⋂ i, (fun x => d b i • x) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))) := by
  have hHE : H ≤ Subgroup.closure ((H : Set P) ∪ Set.range c) := fun h hh =>
    Subgroup.subset_closure (Set.mem_union_left _ hh)
  have hcE : ∀ i, c i ∈ Subgroup.closure ((H : Set P) ∪ Set.range c) := fun i =>
    Subgroup.subset_closure (Set.mem_union_right _ (Set.mem_range_self i))
  have hN : (H.subgroupOf (Subgroup.closure ((H : Set P) ∪ Set.range c))).Normal := by
    refine (Subgroup.normal_subgroupOf_iff_le_normalizer hHE).2 ((Subgroup.closure_le _).2 ?_)
    refine Set.union_subset (SetLike.coe_subset_coe.2 Subgroup.le_normalizer) ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    refine fun h => ⟨fun hh => (hnorm i h hh).1, fun hh => ?_⟩
    have h1 := (hnorm i _ hh).2
    have h2 : (c i)⁻¹ * (c i * h * (c i)⁻¹) * c i = h := by group
    rwa [h2] at h1
  let C : Fin k → Subgroup.closure ((H : Set P) ∪ Set.range c) := fun i => ⟨c i, hcE i⟩
  let q := QuotientGroup.mk' (H.subgroupOf (Subgroup.closure ((H : Set P) ∪ Set.range c)))
  have hq : ∀ e : Subgroup.closure ((H : Set P) ∪ Set.range c), q e = 1 ↔ (e : P) ∈ H := fun e =>
    (QuotientGroup.eq_one_iff e).trans Subgroup.mem_subgroupOf
  have hgen : ∀ R : Subgroup (_ ⧸ H.subgroupOf (Subgroup.closure ((H : Set P) ∪ Set.range c))),
      (∀ i, q (C i) ∈ R) → ∀ e, q e ∈ R := fun R hR e =>
    map_closure_mem hcE q (fun e => (hq e).2) R hR e.1 e.2
  have hcomm' : ∀ i j, q (C i) * q (C j) = q (C j) * q (C i) := by
    intro i j
    have h1 : q (C i * C j * (C i)⁻¹ * (C j)⁻¹) = 1 := (hq _).2 (hcomm i j)
    simp only [map_mul, map_inv] at h1
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h1)
  have hcomm'' : ∀ i e, q (C i) * q e = q e * q (C i) := by
    intro i e
    have h1 : q e ∈ Subgroup.centralizer {q (C i)} := by
      refine hgen _ (fun j => Subgroup.mem_centralizer_iff.2 fun y hy => ?_) e
      rw [Set.mem_singleton_iff.1 hy]
      exact hcomm' i j
    exact Subgroup.mem_centralizer_iff.1 h1 _ (Set.mem_singleton _)
  have : Countable (FreeGroup (Fin k)) :=
    (Quot.mk_surjective : Function.Surjective
      (FreeGroup.mk : List (Fin k × Bool) → FreeGroup (Fin k))).countable
  have hsurj : Function.Surjective (FreeGroup.lift fun i => q (C i)) := by
    intro y
    obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective _ y
    exact MonoidHom.mem_range.1 (hgen (FreeGroup.lift fun i => q (C i)).range
      (fun i => ⟨FreeGroup.of i, FreeGroup.lift_apply_of⟩) e)
  have := hsurj.countable
  exact tendsto_of_extension H hclosed hopen hmp hcont hmix _ hHE q hq d C hfar hcomm''
    (fun i e => hcentral i e.1 e.2) hA

end MixingOfAllOrders
