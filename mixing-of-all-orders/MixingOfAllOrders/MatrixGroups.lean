module

public import MixingOfAllOrders.Euclidean
public import MixingOfAllOrders.Normalizing
public import MixingOfAllOrders.MatrixLimits
public import MixingOfAllOrders.Shear
public import MixingOfAllOrders.MatrixShear

/-! # Piece 14. Closed connected groups of real matrices -/

@[expose] public section

namespace MixingOfAllOrders

open MeasureTheory Filter Matrix
open scoped Topology

/-! ## The space of invertible matrices -/

theorem locallyCompactSpace_GL (n : ℕ) : LocallyCompactSpace (GL (Fin n) ℝ) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  infer_instance

theorem secondCountableTopology_GL (n : ℕ) : SecondCountableTopology (GL (Fin n) ℝ) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have : SecondCountableTopology (MulOpposite (Matrix (Fin n) (Fin n) ℝ)) :=
    (MulOpposite.opHomeomorph
      (M := Matrix (Fin n) (Fin n) ℝ)).symm.isEmbedding.secondCountableTopology
  exact (Units.isEmbedding_embedProduct
    (M := Matrix (Fin n) (Fin n) ℝ)).secondCountableTopology

/-- In a connected group in which some sequence goes far away, no open subgroup is compact, since
the only open subgroup is the whole group. -/
theorem not_isCompact_of_isOpen {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [ConnectedSpace L] {a : ℕ → L} (ha : Tendsto a atTop (cocompact L)) (K : Subgroup L)
    (hK : IsOpen (K : Set L)) : ¬ IsCompact (K : Set L) := by
  intro hKc
  have huniv : (K : Set L) = Set.univ :=
    IsClopen.eq_univ ⟨K.isClosed_of_isOpen hK, hK⟩ ⟨1, K.one_mem⟩
  obtain ⟨b, hb⟩ := (ha.eventually_mem hKc.compl_mem_cocompact).exists
  refine (Set.mem_compl_iff _ _).1 hb ?_
  rw [huniv]
  exact Set.mem_univ _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}

/-- The second case of 14.1: conjugation by all `d_i d_j⁻¹` is bounded on the Lie algebra. Proof.
Let `e_i = d_i d_0⁻¹`. The tuples `d` and `e` have the same correlations and the same quotients.
Conjugation by `e_i` and by its inverse is bounded on `H` by 12.5; so 11.3 and 10.2 with
`P = GL_n(ℝ)` apply to `e`. -/
theorem tendsto_of_bounded (H : Subgroup (GL (Fin n) ℝ))
    (hclosed : IsClosed (H : Set (GL (Fin n) ℝ))) (hconn : IsConnected (H : Set (GL (Fin n) ℝ)))
    [MulAction H Ω] (hmp : ∀ h : H, MeasurePreserving (fun x : Ω => h • x) μ μ)
    (hcont : ContinuousTime (fun (h : H) (x : Ω) => h • x) μ)
    (hmix : MixingAlong (fun (h : H) (x : Ω) => h • x) μ (cocompact H))
    (hopen : ∀ K : Subgroup H, IsOpen (K : Set H) → ¬ IsCompact (K : Set H))
    {k : ℕ} (d : ℕ → Fin k → H)
    (hfar : ∀ i j, i ≠ j → Tendsto (fun b => d b i * (d b j)⁻¹) atTop (cocompact H)) (i₀ : Fin k)
    (hbdd : ∀ i j, ∀ X ∈ oneParameter H, ∃ C : ℝ, ∀ b p q,
      |((((d b i * (d b j)⁻¹ : H) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
        (((d b j * (d b i)⁻¹ : H) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) p q| ≤ C)
    {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    ∃ φ : ℕ → ℕ, Tendsto (fun b => μ (⋂ i, (fun x => d (φ b) i • x) ⁻¹' A i)) atTop
      (𝓝 (∏ i, μ (A i))) := by
  have := locallyCompactSpace_GL n
  have := secondCountableTopology_GL n
  obtain ⟨e, he⟩ : ∃ e : ℕ → Fin k → H, ∀ b i, e b i = d b i * (d b i₀)⁻¹ :=
    ⟨fun b i => d b i * (d b i₀)⁻¹, fun _ _ => rfl⟩
  have he' : ∀ b i, (e b i)⁻¹ = d b i₀ * (d b i)⁻¹ := fun b i => by
    rw [he, _root_.mul_inv_rev, inv_inv]
  have hb1 : ∀ i, BoundedConj H fun b => (e b i : GL (Fin n) ℝ) := by
    intro i
    refine bounded_conj_of_oneParameter H hclosed hconn (fun b => (e b i : GL (Fin n) ℝ))
      fun X hX => ?_
    obtain ⟨C, hC⟩ := hbdd i i₀ X hX
    refine ⟨C, fun b p q => ?_⟩
    have h1 := hC b p q
    rw [← he b i, ← he' b i, Subgroup.coe_inv] at h1
    exact h1
  have hb2 : ∀ i, BoundedConj H fun b => (e b i : GL (Fin n) ℝ)⁻¹ := by
    intro i
    refine bounded_conj_of_oneParameter H hclosed hconn (fun b => (e b i : GL (Fin n) ℝ)⁻¹)
      fun X hX => ?_
    obtain ⟨C, hC⟩ := hbdd i₀ i X hX
    refine ⟨C, fun b p q => ?_⟩
    have h1 := hC b p q
    rw [← he b i, ← he' b i, Subgroup.coe_inv] at h1
    rw [inv_inv]
    exact h1
  obtain ⟨φ, c, hφ, hnorm, hcomm, hcentral⟩ := exists_correction H hclosed
    (fun b i => (e b i : GL (Fin n) ℝ)) (fun b i => (e b i).2) hb1 hb2
  have hfar' : ∀ i j, i ≠ j →
      Tendsto (fun b => e (φ b) i * (e (φ b) j)⁻¹) atTop (cocompact H) := by
    intro i j hij
    refine ((hfar i j hij).comp hφ.tendsto_atTop).congr fun b => ?_
    have h1 : d (φ b) i * (d (φ b) j)⁻¹ = e (φ b) i * (e (φ b) j)⁻¹ := by
      rw [he, he, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    exact h1
  have h1 : Tendsto (fun b => μ (⋂ i, (fun x : Ω => e (φ b) i • x) ⁻¹' A i)) atTop
      (𝓝 (∏ i, μ (A i))) :=
    tendsto_of_normalizing H hclosed hopen hmp hcont hmix (fun b i => e (φ b) i) c hfar' hnorm
      hcomm hcentral hA
  refine ⟨φ, h1.congr fun b => ?_⟩
  have h2 : MeasurableSet (⋂ i, (fun x : Ω => e (φ b) i • x) ⁻¹' A i) :=
    MeasurableSet.iInter fun i => (hmp _).measurable (hA i)
  refine ((hmp (d (φ b) i₀)).measure_preimage h2.nullMeasurableSet).symm.trans
    (congrArg μ (Set.ext fun x => ?_))
  have h3 : ∀ i, e (φ b) i • d (φ b) i₀ • x = d (φ b) i • x := fun i => by
    rw [he, smul_smul, inv_mul_cancel_right]
  constructor
  · intro hx
    have hx' : d (φ b) i₀ • x ∈ ⋂ i, (fun x : Ω => e (φ b) i • x) ⁻¹' A i := hx
    refine Set.mem_iInter.2 fun i => ?_
    have h4 : e (φ b) i • d (φ b) i₀ • x ∈ A i := Set.mem_iInter.1 hx' i
    rw [h3] at h4
    exact h4
  · intro hx
    have hx' : d (φ b) i₀ • x ∈ ⋂ i, (fun x : Ω => e (φ b) i • x) ⁻¹' A i := by
      refine Set.mem_iInter.2 fun i => ?_
      have h4 : d (φ b) i • x ∈ A i := Set.mem_iInter.1 hx i
      rw [← h3] at h4
      exact h4
    exact hx'

/-- 14.1 Along sequences. Proof, by strong induction on `k`. For `k ≤ 1` it is invariance; so let
`k ≥ 2`, and then `H` isn't compact. As `H` is connected, its only open subgroup is `H`.
It is enough to find a further subsequence with the right limit in every subsequence.
*Case 1.* For some `i, j` and some `X ∈ 𝔥` conjugation of `X` by `d_i d_j⁻¹` is unbounded along this
subsequence. Then 13.5 and 13.2 give one.
*Case 2.* Otherwise `tendsto_of_bounded` gives one. -/
theorem tendsto_of_connected (H : Subgroup (GL (Fin n) ℝ))
    (hclosed : IsClosed (H : Set (GL (Fin n) ℝ))) (hconn : IsConnected (H : Set (GL (Fin n) ℝ)))
    [MulAction H Ω] (hmp : ∀ h : H, MeasurePreserving (fun x : Ω => h • x) μ μ)
    (hcont : ContinuousTime (fun (h : H) (x : Ω) => h • x) μ)
    (hmix : MixingAlong (fun (h : H) (x : Ω) => h • x) μ (cocompact H))
    {k : ℕ} (d : ℕ → Fin k → H)
    (hfar : ∀ i j, i ≠ j → Tendsto (fun b => d b i * (d b j)⁻¹) atTop (cocompact H))
    {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun b => μ (⋂ i, (fun x => d b i • x) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))) := by
  have : ConnectedSpace H := isConnected_iff_connectedSpace.1 hconn
  have key : ∀ k : ℕ, ∀ d : ℕ → Fin k → H,
      (∀ i j, i ≠ j → Tendsto (fun b => d b i * (d b j)⁻¹) atTop (cocompact H)) →
      ∀ A : Fin k → Set Ω, (∀ i, MeasurableSet (A i)) →
        Tendsto (fun b => μ (⋂ i, (fun x => d b i • x) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d hfar A hA
      rcases subsingleton_or_nontrivial (Fin k) with hk | hk
      · exact tendsto_const_nhds.congr fun b => (measure_iInter_of_subsingleton
          (s := fun i x => d b i • x) (fun i => hmp (d b i)) hA).symm
      · obtain ⟨i₀, i₁, h01⟩ := exists_pair_ne (Fin k)
        have hopen : ∀ K : Subgroup H, IsOpen (K : Set H) → ¬ IsCompact (K : Set H) :=
          not_isCompact_of_isOpen (hfar i₀ i₁ h01)
        refine tendsto_of_subseq_tendsto fun ns hns => ?_
        have hfar' : ∀ i j, i ≠ j →
            Tendsto (fun b => d (ns b) i * (d (ns b) j)⁻¹) atTop (cocompact H) := fun i j hij =>
          (hfar i j hij).comp hns
        by_cases hcase : ∀ i j, ∀ X ∈ oneParameter H, ∃ C : ℝ, ∀ b p q,
            |((((d (ns b) i * (d (ns b) j)⁻¹ : H) : GL (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ) * X * (((d (ns b) j * (d (ns b) i)⁻¹ : H) :
              GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) p q| ≤ C
        · exact tendsto_of_bounded H hclosed hconn hmp hcont hmix hopen (fun b => d (ns b)) hfar'
            i₀ hcase hA
        · have hex : ∃ i j, ∃ X ∈ oneParameter H, ∀ C : ℝ, ∃ b p q,
              C < |((((d (ns b) i * (d (ns b) j)⁻¹ : H) : GL (Fin n) ℝ) :
                Matrix (Fin n) (Fin n) ℝ) * X * (((d (ns b) j * (d (ns b) i)⁻¹ : H) :
                GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) p q| := by
            by_contra hno
            refine hcase fun i j X hX => ?_
            by_contra hC
            refine hno ⟨i, j, X, hX, fun C => ?_⟩
            by_contra hC'
            exact hC ⟨C, fun b p q => not_lt.1 fun hlt => hC' ⟨b, p, q, hlt⟩⟩
          obtain ⟨i, j, X, hX, hunb⟩ := hex
          obtain ⟨φ, x, v, hφ, hv, hpow, hone, hne⟩ :=
            exists_shear H hclosed (fun b => d (ns b)) i j hX hunb
          exact ⟨φ, tendsto_of_shear hmp hcont hmix ih (fun b => d (ns (φ b)))
            (fun i j hij => (hfar' i j hij).comp hφ.tendsto_atTop) x v hv hpow hone hne hA⟩
  exact key k d hfar A hA

/-- 14.2 **Every continuous mixing action of a closed connected group of real matrices is mixing of
all orders.** The group is given by a closed embedding into `GL_n(ℝ)`. Proof. Carry the action over
to the image and use 14.1; sequences are enough, since `farApart` is countably generated. -/
theorem mixing_of_all_orders_of_matrices {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] (ρ : G →* GL (Fin n) ℝ)
    (hρ : Topology.IsClosedEmbedding ρ) [MulAction G Ω]
    (hmp : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    (hcont : ContinuousTime (fun (g : G) (x : Ω) => g • x) μ)
    (hmix : MixingAlong (fun (g : G) (x : Ω) => g • x) μ (cocompact G))
    {k : ℕ} {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun a : Fin k → G => μ (⋂ i, (fun x => a i • x) ⁻¹' A i))
      (farApart G k) (𝓝 (∏ i, μ (A i))) := by
  -- `G` and its image are the same topological group
  obtain ⟨e, he, he'⟩ : ∃ e : G ≃* ρ.range, (∀ g, ((e g : ρ.range) : GL (Fin n) ℝ) = ρ g) ∧
      ∀ h : ρ.range, ρ (e.symm h) = h :=
    ⟨MonoidHom.ofInjective hρ.injective, fun _ => MonoidHom.ofInjective_apply hρ.injective,
      MonoidHom.apply_ofInjective_symm hρ.injective⟩
  have hc1 : Continuous e :=
    continuous_induced_rng.2 (hρ.continuous.congr fun g => (he g).symm)
  have hc2 : Continuous e.symm :=
    hρ.isEmbedding.continuous_iff.2 (continuous_subtypeVal.congr fun h => (he' h).symm)
  let E : G ≃ₜ ρ.range :=
    { toEquiv := e.toEquiv
      continuous_toFun := hc1
      continuous_invFun := hc2 }
  have hT : Tendsto e (cocompact G) (cocompact ρ.range) := E.isClosedEmbedding.tendsto_cocompact
  have hT' : Tendsto e.symm (cocompact ρ.range) (cocompact G) :=
    E.symm.isClosedEmbedding.tendsto_cocompact
  have hclosed : IsClosed ((ρ.range : Subgroup (GL (Fin n) ℝ)) : Set (GL (Fin n) ℝ)) := by
    rw [MonoidHom.coe_range]
    exact hρ.isClosed_range
  have hconn : IsConnected ((ρ.range : Subgroup (GL (Fin n) ℝ)) : Set (GL (Fin n) ℝ)) := by
    rw [MonoidHom.coe_range]
    exact isConnected_range hρ.continuous
  -- the action of the image
  let : MulAction ρ.range Ω := MulAction.compHom Ω e.symm.toMonoidHom
  have hmp' : ∀ h : ρ.range, MeasurePreserving (fun x : Ω => h • x) μ μ := fun h =>
    hmp (e.symm h)
  have hcont' : ContinuousTime (fun (h : ρ.range) (x : Ω) => h • x) μ := by
    intro B hB
    have h1 : Tendsto e.symm (𝓝 1) (𝓝 1) := by
      have h2 := hc2.tendsto 1
      rw [map_one] at h2
      exact h2
    exact (hcont B hB).comp h1
  have hmix' : MixingAlong (fun (h : ρ.range) (x : Ω) => h • x) μ (cocompact ρ.range) := by
    intro B C hB hC
    exact (hmix B C hB hC).comp hT'
  -- sequences are enough
  have : LocallyCompactSpace G := by
    have := locallyCompactSpace_GL n
    exact hρ.locallyCompactSpace
  have : SecondCountableTopology G := by
    have := secondCountableTopology_GL n
    exact hρ.isEmbedding.secondCountableTopology
  have := isCountablyGenerated_farApart G k
  refine tendsto_of_seq_tendsto fun a ha => ?_
  unfold farApart at ha
  have hfar : ∀ i j, i ≠ j →
      Tendsto (fun b => e (a b i) * (e (a b j))⁻¹) atTop (cocompact ρ.range) := by
    intro i j hij
    have h1 : Tendsto (fun b => a b i * (a b j)⁻¹) atTop (cocompact G) :=
      tendsto_comap_iff.1 (tendsto_iInf.1 (tendsto_iInf.1 (tendsto_iInf.1 ha i) j) hij)
    refine (hT.comp h1).congr fun b => ?_
    have h2 : e (a b i * (a b j)⁻¹) = e (a b i) * (e (a b j))⁻¹ := by rw [map_mul, map_inv]
    exact h2
  have h1 := tendsto_of_connected ρ.range hclosed hconn hmp' hcont' hmix'
    (fun b i => e (a b i)) hfar hA
  refine h1.congr fun b => congrArg μ (Set.iInter_congr fun i => Set.ext fun x => ?_)
  have h2 : e (a b i) • x = a b i • x :=
    congrArg (fun g : G => g • x) (e.symm_apply_apply (a b i))
  exact iff_of_eq (congrArg (fun y => y ∈ A i) h2)

end MixingOfAllOrders
