module

public import MixingOfAllOrders.General

/-! # Piece 9. A mixing action of an open normal subgroup lives inside one of the whole group

`H` is open and normal in `G`, `Q = G ⧸ H`, `σ : Q → G` a choice of representatives with `σ 1 = 1`.
The new space is `Q → Ω` with the product measure, and `(g • y) q = (σ q)⁻¹ g σ (g⁻¹ q) • y (g⁻¹
q)`; the factor in front lies in `H`. This is the coinduced action.

Mixing is shown for boxes with finitely many conditions. They form a `π`-system, and the sets with
the right limit form a `λ`-system (`MixingAlong.of_isPiSystem`), so no approximation is needed. -/

@[expose] public section

namespace MixingOfAllOrders

open MeasureTheory Filter
open scoped Topology
universe u v

/-! ### Mixing on a part of the sets -/

section Generate

variable {Y : Type*} [mY : MeasurableSpace Y]

/-- Convergence of measures to a product may be checked in the real numbers. -/
theorem tendsto_measure_iff_real {ι : Type*} {F : Filter ι} {ν : Measure Y} [IsFiniteMeasure ν]
    {s : ι → Set Y} {a b : Set Y} :
    Tendsto (fun i => ν (s i)) F (𝓝 (ν a * ν b)) ↔
      Tendsto (fun i => ν.real (s i)) F (𝓝 (ν.real a * ν.real b)) := by
  have e : ν.real a * ν.real b = (ν a * ν b).toReal := ENNReal.toReal_mul.symm
  rw [e]
  exact (ENNReal.tendsto_toReal_iff (fun i => measure_ne_top ν (s i))
    (ENNReal.mul_ne_top (measure_ne_top ν a) (measure_ne_top ν b))).symm

/-- Measures below one finite measure converge on all measurable sets as soon as they converge on
the whole space and on a `π`-system that generates the σ-algebra. -/
theorem tendsto_of_isPiSystem {ι : Type*} {F : Filter ι} {ν ρ : Measure Y} [IsFiniteMeasure ν]
    {r : ι → Measure Y} (hr : ∀ i, r i ≤ ν) (hρ : ρ ≤ ν) {C : Set (Set Y)}
    (hgen : mY = MeasurableSpace.generateFrom C) (hC : IsPiSystem C)
    (huniv : Tendsto (fun i => r i Set.univ) F (𝓝 (ρ Set.univ)))
    (h : ∀ B ∈ C, Tendsto (fun i => r i B) F (𝓝 (ρ B))) (B : Set Y) (hB : MeasurableSet B) :
    Tendsto (fun i => r i B) F (𝓝 (ρ B)) := by
  have htop : ∀ m : Measure Y, m ≤ ν → ∀ D, m D ≠ ⊤ := fun m hm D =>
    ((Measure.le_iff'.1 hm D).trans_lt (measure_lt_top ν D)).ne
  induction B, hB using MeasurableSpace.induction_on_inter hgen hC with
  | empty => simpa only [measure_empty] using tendsto_const_nhds
  | basic D hD => exact h D hD
  | compl D hD ih =>
    rw [measure_compl hD (htop ρ hρ D)]
    refine Tendsto.congr (fun i => (measure_compl hD (htop (r i) (hr i) D)).symm) ?_
    exact ENNReal.Tendsto.sub huniv ih (Or.inl (htop ρ hρ _))
  | iUnion f hd hf ih =>
    have hs : Summable fun k => (ν (f k)).toReal := by
      refine ENNReal.summable_toReal ?_
      rw [← measure_iUnion (μ := ν) hd hf]
      exact measure_ne_top ν _
    have e : ∀ m : Measure Y, m ≤ ν → (m (⋃ k, f k)).toReal = ∑' k, (m (f k)).toReal := by
      intro m hm
      rw [measure_iUnion hd hf, ENNReal.tsum_toReal_eq fun k => htop m hm (f k)]
    refine (ENNReal.tendsto_toReal_iff (fun i => htop (r i) (hr i) _) (htop ρ hρ _)).1 ?_
    rw [e ρ hρ]
    refine Tendsto.congr (fun i => (e (r i) (hr i)).symm) ?_
    refine tendsto_tsum_of_dominated_convergence hs (fun k => ?_) (Eventually.of_forall ?_)
    · exact (ENNReal.tendsto_toReal_iff (fun i => htop (r i) (hr i) _) (htop ρ hρ _)).2 (ih k)
    · intro i k
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (measure_ne_top ν _) (Measure.le_iff'.1 (hr i) (f k))

/-- Mixing need only be checked on a `π`-system that generates the σ-algebra. -/
theorem MixingAlong.of_isPiSystem {Γ : Type*} {t : Γ → Y → Y} {ν : Measure Y}
    [IsProbabilityMeasure ν] (ht : ∀ g, MeasurePreserving (t g) ν ν) {F : Filter Γ}
    {C : Set (Set Y)} (hgen : mY = MeasurableSpace.generateFrom C) (hC : IsPiSystem C)
    (h : ∀ A ∈ C, ∀ B ∈ C, Tendsto (fun g => ν (A ∩ t g ⁻¹' B)) F (𝓝 (ν A * ν B))) :
    MixingAlong t ν F := by
  have hm : ∀ A ∈ C, MeasurableSet A := by
    intro A hA
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom hA
  have e : ∀ A D, (ν A • ν) D = ν A * ν D := by
    intro A D
    rw [smul_apply, smul_eq_mul]
  have hle : ∀ A, ν A • ν ≤ ν := by
    intro A
    refine Measure.le_iff'.2 fun D => ?_
    calc (ν A • ν) D = ν A * ν D := e A D
      _ ≤ 1 * ν D := mul_le_mul' prob_le_one le_rfl
      _ = ν D := one_mul _
  -- first the second set
  have h1 : ∀ A ∈ C, ∀ B, MeasurableSet B →
      Tendsto (fun g => ν (A ∩ t g ⁻¹' B)) F (𝓝 (ν A * ν B)) := by
    intro A hA B hB
    have e1 : ∀ g D, MeasurableSet D →
        (ν.restrict A).map (t g) D = ν (A ∩ t g ⁻¹' D) := by
      intro g D hD
      rw [Measure.map_apply (ht g).measurable hD,
        Measure.restrict_apply ((ht g).measurable hD), Set.inter_comm]
    have h2 : Tendsto (fun g => (ν.restrict A).map (t g) B) F (𝓝 ((ν A • ν) B)) := by
      refine tendsto_of_isPiSystem (fun g => ?_) (hle A) hgen hC ?_ (fun D hD => ?_) B hB
      · exact (Measure.map_mono Measure.restrict_le_self (ht g).measurable).trans_eq (ht g).map_eq
      · rw [e, measure_univ, mul_one]
        refine Tendsto.congr (fun g => ?_) tendsto_const_nhds
        rw [e1 g _ MeasurableSet.univ, Set.preimage_univ, Set.inter_univ]
      · rw [e]
        exact Tendsto.congr (fun g => (e1 g D (hm D hD)).symm) (h A hA D hD)
    rw [e] at h2
    exact Tendsto.congr (fun g => e1 g B hB) h2
  -- then the first
  intro A B hA hB
  have e1 : ∀ g D, MeasurableSet D → ν.restrict (t g ⁻¹' B) D = ν (D ∩ t g ⁻¹' B) :=
    fun g D hD => Measure.restrict_apply hD
  have h2 : Tendsto (fun g => ν.restrict (t g ⁻¹' B) A) F (𝓝 ((ν B • ν) A)) := by
    refine tendsto_of_isPiSystem (fun g => Measure.restrict_le_self) (hle B) hgen hC ?_
      (fun D hD => ?_) A hA
    · rw [e, measure_univ, mul_one]
      refine Tendsto.congr (fun g => ?_) tendsto_const_nhds
      rw [e1 g _ MeasurableSet.univ, Set.univ_inter,
        (ht g).measure_preimage hB.nullMeasurableSet]
    · rw [e, mul_comm]
      exact Tendsto.congr (fun g => (e1 g D (hm D hD)).symm) (h1 D hD B hB)
  rw [e, mul_comm] at h2
  exact Tendsto.congr (fun g => e1 g A hA) h2

/-- Two intersections differ by no more than their parts. -/
theorem real_inter_sub_le (ν : Measure Y) [IsFiniteMeasure ν] (A A' P P' : Set Y) :
    ν.real (A ∩ P) - ν.real (A' ∩ P') ≤ ν.real (symmDiff A A') + ν.real (symmDiff P P') := by
  have h : A ∩ P ⊆ (A' ∩ P') ∪ (symmDiff A A' ∪ symmDiff P P') := by
    intro y hy
    by_cases h1 : y ∈ A'
    · by_cases h2 : y ∈ P'
      · exact Set.mem_union_left _ (Set.mem_inter h1 h2)
      · exact Set.mem_union_right _
          (Set.mem_union_right _ (Set.mem_symmDiff.2 (Or.inl ⟨hy.2, h2⟩)))
    · exact Set.mem_union_right _
        (Set.mem_union_left _ (Set.mem_symmDiff.2 (Or.inl ⟨hy.1, h1⟩)))
  have h1 := measureReal_mono (μ := ν) h
  have h2 := measureReal_union_le (μ := ν) (A' ∩ P') (symmDiff A A' ∪ symmDiff P P')
  have h3 := measureReal_union_le (μ := ν) (symmDiff A A') (symmDiff P P')
  linarith

end Generate

/-- 9.1 Mixing need only be checked on sets that approximate all others. -/
theorem MixingAlong.of_approx {Γ Y : Type*} [MeasurableSpace Y] {t : Γ → Y → Y} {ν : Measure Y}
    [IsProbabilityMeasure ν] (ht : ∀ g, MeasurePreserving (t g) ν ν) {F : Filter Γ}
    {C : Set (Set Y)} (hC : ∀ A ∈ C, MeasurableSet A)
    (happrox : ∀ A, MeasurableSet A → ∀ ε : ENNReal, 0 < ε → ∃ A' ∈ C, ν (symmDiff A A') ≤ ε)
    (h : ∀ A ∈ C, ∀ B ∈ C, Tendsto (fun g => ν (A ∩ t g ⁻¹' B)) F (𝓝 (ν A * ν B))) :
    MixingAlong t ν F := by
  intro A B hA hB
  refine tendsto_measure_iff_real.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have hδ : 0 < ε / 8 := by positivity
  obtain ⟨A', hA', h1⟩ := happrox A hA _ (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨B', hB', h2⟩ := happrox B hB _ (ENNReal.ofReal_pos.2 hδ)
  have a1 : ν.real (symmDiff A A') ≤ ε / 8 := ENNReal.toReal_le_of_le_ofReal hδ.le h1
  have b1 : ν.real (symmDiff B B') ≤ ε / 8 := ENNReal.toReal_le_of_le_ofReal hδ.le h2
  have a2 : ν.real (symmDiff A' A) ≤ ε / 8 := by rwa [symmDiff_comm]
  have b2 : ν.real (symmDiff B' B) ≤ ε / 8 := by rwa [symmDiff_comm]
  have z : ν.real (symmDiff (Set.univ : Set Y) Set.univ) = 0 := by
    rw [symmDiff_self]
    exact measureReal_empty
  -- the measures of the sets themselves
  have k : ∀ S S' : Set Y, ν.real S - ν.real S' ≤ ν.real (symmDiff S S') := by
    intro S S'
    have k1 := real_inter_sub_le ν S S' Set.univ Set.univ
    rwa [z, add_zero, Set.inter_univ, Set.inter_univ] at k1
  have p1 : ν.real A * ν.real B - ν.real A' * ν.real B' ≤ ε / 8 + ε / 8 := by
    have q1 : (ν.real A - ν.real A') * ν.real B ≤ ε / 8 * 1 :=
      mul_le_mul ((k A A').trans a1) measureReal_le_one measureReal_nonneg hδ.le
    have q2 : (ν.real B - ν.real B') * ν.real A' ≤ ε / 8 * 1 :=
      mul_le_mul ((k B B').trans b1) measureReal_le_one measureReal_nonneg hδ.le
    linarith
  have p2 : ν.real A' * ν.real B' - ν.real A * ν.real B ≤ ε / 8 + ε / 8 := by
    have q1 : (ν.real A' - ν.real A) * ν.real B ≤ ε / 8 * 1 :=
      mul_le_mul ((k A' A).trans a2) measureReal_le_one measureReal_nonneg hδ.le
    have q2 : (ν.real B' - ν.real B) * ν.real A' ≤ ε / 8 * 1 :=
      mul_le_mul ((k B' B).trans b2) measureReal_le_one measureReal_nonneg hδ.le
    linarith
  have h3 := Metric.tendsto_nhds.1 (tendsto_measure_iff_real.1 (h A' hA' B' hB')) (ε / 8) hδ
  filter_upwards [h3] with g hg
  have t1 : ∀ S S' : Set Y, MeasurableSet S → MeasurableSet S' →
      ν.real (symmDiff (t g ⁻¹' S) (t g ⁻¹' S')) = ν.real (symmDiff S S') := by
    intro S S' hS hS'
    exact congrArg ENNReal.toReal
      ((ht g).measure_preimage (hS.symmDiff hS').nullMeasurableSet)
  have r1 := real_inter_sub_le ν A A' (t g ⁻¹' B) (t g ⁻¹' B')
  have r2 := real_inter_sub_le ν A' A (t g ⁻¹' B') (t g ⁻¹' B)
  rw [t1 B B' hB (hC B' hB')] at r1
  rw [t1 B' B (hC B' hB') hB] at r2
  rw [Real.dist_eq, abs_lt] at hg ⊢
  exact ⟨by linarith [hg.1], by linarith [hg.2]⟩

/-! ### Boxes -/

section Boxes

/-- Products of numbers in `[0, 1]` differ by no more than the sum of the differences. -/
theorem abs_prod_sub_prod_le_of_nonneg {ι : Type*} (S : Finset ι) {a b : ι → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (ha1 : ∀ i, a i ≤ 1) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) :
    |∏ i ∈ S, a i - ∏ i ∈ S, b i| ≤ ∑ i ∈ S, |a i - b i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have e : a i * ∏ j ∈ S, a j - b i * ∏ j ∈ S, b j =
        (a i - b i) * ∏ j ∈ S, a j + b i * (∏ j ∈ S, a j - ∏ j ∈ S, b j) := by ring
    have h0 : 0 ≤ ∏ j ∈ S, a j := Finset.prod_nonneg fun j _ => ha0 j
    have h1 : |∏ j ∈ S, a j| ≤ 1 := by
      rw [abs_of_nonneg h0]
      exact Finset.prod_le_one₀ (fun j _ => ha0 j) fun j _ => ha1 j
    have h2 : |b i| ≤ 1 := by
      rw [abs_of_nonneg (hb0 i)]
      exact hb1 i
    have h3 : |(a i - b i) * ∏ j ∈ S, a j| ≤ |a i - b i| * 1 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h4 : |b i * (∏ j ∈ S, a j - ∏ j ∈ S, b j)| ≤ 1 * |∏ j ∈ S, a j - ∏ j ∈ S, b j| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    have h5 : |(a i - b i) * ∏ j ∈ S, a j + b i * (∏ j ∈ S, a j - ∏ j ∈ S, b j)| ≤
        |(a i - b i) * ∏ j ∈ S, a j| + |b i * (∏ j ∈ S, a j - ∏ j ∈ S, b j)| := by
      simpa only [Real.norm_eq_abs] using
        norm_add_le ((a i - b i) * ∏ j ∈ S, a j) (b i * (∏ j ∈ S, a j - ∏ j ∈ S, b j))
    rw [e]
    linarith

variable {ι : Type*} {Ω : Type*} [MeasurableSpace Ω]

/-- The box with the condition `C p` at every place `p`. -/
def box (C : ι → Set Ω) : Set (ι → Ω) := {y | ∀ p, y p ∈ C p}

omit [MeasurableSpace Ω] in
theorem mem_box {C : ι → Set Ω} {y : ι → Ω} : y ∈ box C ↔ ∀ p, y p ∈ C p := Iff.rfl

omit [MeasurableSpace Ω] in
/-- A box with conditions in the finite set `S` only. -/
theorem box_eq_pi {S : Finset ι} {C : ι → Set Ω} (hS : ∀ p, p ∉ S → C p = Set.univ) :
    box C = (S : Set ι).pi C := by
  ext y
  constructor
  · intro h
    exact Set.mem_pi.2 fun p _ => mem_box.1 h p
  · intro h
    refine mem_box.2 fun p => ?_
    by_cases hp : p ∈ S
    · exact Set.mem_pi.1 h p (Finset.mem_coe.2 hp)
    · rw [hS p hp]
      exact Set.mem_univ _

theorem measurableSet_box {S : Finset ι} {C : ι → Set Ω} (hC : ∀ p, MeasurableSet (C p))
    (hS : ∀ p, p ∉ S → C p = Set.univ) : MeasurableSet (box C) := by
  rw [box_eq_pi hS]
  exact MeasurableSet.pi S.countable_toSet fun p _ => hC p

/-- The product measure of a box with conditions at finitely many places. -/
theorem infinitePi_real_box {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Finset ι}
    {C : ι → Set Ω} (hC : ∀ p, MeasurableSet (C p)) (hS : ∀ p, p ∉ S → C p = Set.univ) :
    (Measure.infinitePi fun _ : ι => μ).real (box C) = ∏ p ∈ S, μ.real (C p) := by
  have h1 : (Measure.infinitePi fun _ : ι => μ) ((S : Set ι).pi C) = ∏ p ∈ S, μ (C p) :=
    Measure.infinitePi_pi (fun _ : ι => μ) fun p _ => hC p
  rw [box_eq_pi hS]
  exact (congrArg ENNReal.toReal h1).trans (ENNReal.toReal_prod S fun p => μ (C p))

/-- A square cylinder is a box with conditions at finitely many places. -/
theorem exists_box {S : Set (ι → Ω)}
    (hS : S ∈ squareCylinders fun _ : ι => {s : Set Ω | MeasurableSet s}) :
    ∃ (E : Finset ι) (C : ι → Set Ω), (∀ p, MeasurableSet (C p)) ∧
      (∀ p, p ∉ E → C p = Set.univ) ∧ S = box C := by
  classical
  obtain ⟨E, A, hA, rfl⟩ := hS
  obtain ⟨C, hC⟩ : ∃ C : ι → Set Ω, ∀ p, C p = if p ∈ E then A p else Set.univ :=
    ⟨_, fun _ => rfl⟩
  have h1 : ∀ p, p ∈ E → C p = A p := fun p hp => by simp [hC p, hp]
  have h2 : ∀ p, p ∉ E → C p = Set.univ := fun p hp => by simp [hC p, hp]
  refine ⟨E, C, fun p => ?_, h2, ?_⟩
  · by_cases hp : p ∈ E
    · rw [h1 p hp]
      exact Set.mem_pi.1 hA p (Set.mem_univ p)
    · rw [h2 p hp]
      exact MeasurableSet.univ
  · rw [box_eq_pi h2]
    ext y
    constructor
    · intro h
      refine Set.mem_pi.2 fun p hp => ?_
      rw [h1 p (Finset.mem_coe.1 hp)]
      exact Set.mem_pi.1 h p hp
    · intro h
      refine Set.mem_pi.2 fun p hp => ?_
      rw [← h1 p (Finset.mem_coe.1 hp)]
      exact Set.mem_pi.1 h p hp

end Boxes

/-! ### The coinduced action -/

noncomputable section Coinduced

variable {G : Type u} [Group G]

/-- Representatives of the cosets, with `1` for the coset `H`. -/
theorem exists_representatives (H : Subgroup G) [H.Normal] :
    ∃ σ : G ⧸ H → G, (∀ q, ((σ q : G) : G ⧸ H) = q) ∧ σ 1 = 1 := by
  classical
  refine ⟨Function.update (fun q : G ⧸ H => (Quotient.out q : G)) 1 1, fun q => ?_,
    Function.update_self _ _ _⟩
  by_cases h : q = 1
  · have h1 : Function.update (fun q : G ⧸ H => (Quotient.out q : G)) 1 1 q = 1 := by
      rw [h, Function.update_self]
    have h2 : ((1 : G) : G ⧸ H) = 1 := (QuotientGroup.eq_one_iff (1 : G)).2 H.one_mem
    exact (congrArg (fun x : G => (x : G ⧸ H)) h1).trans (h2.trans h.symm)
  · rw [Function.update_of_ne h]
    exact QuotientGroup.out_eq' q

variable {H : Subgroup G} [H.Normal]

theorem mk_eq_one (h : H) : ((h : G) : G ⧸ H) = 1 := (QuotientGroup.eq_one_iff (h : G)).2 h.2

variable {σ : G ⧸ H → G} (hσ : ∀ q, ((σ q : G) : G ⧸ H) = q)

/-- The element of `H` by which `g` moves the coordinate `p` on its way to the place `g p`. -/
def cocycle (g : G) (p : G ⧸ H) : H :=
  ⟨(σ ((g : G ⧸ H) * p))⁻¹ * g * σ p, by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, hσ, hσ, mul_assoc, inv_mul_cancel]⟩

theorem coe_cocycle (g : G) (p : G ⧸ H) :
    (cocycle hσ g p : G) = (σ ((g : G ⧸ H) * p))⁻¹ * g * σ p := rfl

theorem cocycle_one (p : G ⧸ H) : cocycle hσ 1 p = 1 := by
  have h1 : ((1 : G) : G ⧸ H) = 1 := mk_eq_one (1 : H)
  have h2 : (cocycle hσ 1 p : G) = 1 := by
    rw [coe_cocycle, h1, one_mul p, mul_one, inv_mul_cancel]
  exact Subtype.ext h2

theorem cocycle_mul (g g' : G) (p : G ⧸ H) :
    cocycle hσ (g * g') p = cocycle hσ g ((g' : G ⧸ H) * p) * cocycle hσ g' p := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_cocycle, coe_cocycle, coe_cocycle, QuotientGroup.mk_mul,
    mul_assoc (g : G ⧸ H)]
  group

/-- For `h` in `H` the coset stays, and the factor is a conjugate of `h`. -/
theorem coe_cocycle_of_mem (h : H) (p : G ⧸ H) :
    (cocycle hσ (h : G) p : G) = (σ p)⁻¹ * h * σ p := by
  rw [coe_cocycle, mk_eq_one h, one_mul p]

variable {Ω : Type v} [MulAction H Ω]

/-- The coinduced action on `G ⧸ H → Ω`. -/
def coact (g : G) (y : G ⧸ H → Ω) : G ⧸ H → Ω := fun q =>
  cocycle hσ g ((g : G ⧸ H)⁻¹ * q) • y ((g : G ⧸ H)⁻¹ * q)

theorem coact_apply (g : G) (y : G ⧸ H → Ω) (p : G ⧸ H) :
    coact hσ g y ((g : G ⧸ H) * p) = cocycle hσ g p • y p := by
  have h : ∀ p', p' = p → cocycle hσ g p' • y p' = cocycle hσ g p • y p := by
    rintro _ rfl
    rfl
  exact h _ (inv_mul_cancel_left (g : G ⧸ H) p)

theorem coact_of_mem (h : H) (y : G ⧸ H → Ω) (p : G ⧸ H) :
    coact hσ (h : G) y p = cocycle hσ (h : G) p • y p := by
  have h1 := coact_apply hσ (h : G) y p
  rwa [mk_eq_one h, one_mul p] at h1

/-- The coinduced action is an action. -/
@[reducible]
def coindAction : MulAction G (G ⧸ H → Ω) where
  smul g y := coact hσ g y
  one_smul y := by
    funext q
    have h1 : ((1 : G) : G ⧸ H) = 1 := mk_eq_one (1 : H)
    have h := coact_apply hσ 1 y q
    rw [h1, one_mul q, cocycle_one, one_smul] at h
    exact h
  mul_smul g g' y := by
    funext q
    obtain ⟨p, rfl⟩ : ∃ p : G ⧸ H, q = (g : G ⧸ H) * ((g' : G ⧸ H) * p) :=
      ⟨(g' : G ⧸ H)⁻¹ * ((g : G ⧸ H)⁻¹ * q), by rw [mul_inv_cancel_left, mul_inv_cancel_left]⟩
    have h1 := coact_apply hσ (g * g') y p
    have h2 := coact_apply hσ g (coact hσ g' y) ((g' : G ⧸ H) * p)
    rw [coact_apply hσ g' y p, ← mul_smul, ← cocycle_mul] at h2
    rw [QuotientGroup.mk_mul, mul_assoc (g : G ⧸ H)] at h1
    exact h1.trans h2.symm

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The coinduced action preserves the product measure: `g` permutes the coordinates and moves each
of them by an element of `H`. -/
theorem measurePreserving_coact (hmp : ∀ h : H, MeasurePreserving (fun x : Ω => h • x) μ μ)
    (g : G) : MeasurePreserving (fun y : G ⧸ H → Ω => coact hσ g y)
      (Measure.infinitePi fun _ : G ⧸ H => μ) (Measure.infinitePi fun _ : G ⧸ H => μ) := by
  have hm : Measurable fun y : G ⧸ H → Ω => coact hσ g y :=
    measurable_pi_iff.2 fun q => (hmp (cocycle hσ g ((g : G ⧸ H)⁻¹ * q))).measurable.comp
      (measurable_pi_apply ((g : G ⧸ H)⁻¹ * q))
  refine ⟨hm, Measure.eq_infinitePi _ fun s B hB => ?_⟩
  have e : (fun y : G ⧸ H → Ω => coact hσ g y) ⁻¹' (s : Set (G ⧸ H)).pi B =
      ((s.map (Equiv.mulLeft (g : G ⧸ H)⁻¹).toEmbedding : Finset (G ⧸ H)) : Set (G ⧸ H)).pi
        fun p => (fun x : Ω => cocycle hσ g p • x) ⁻¹' B ((g : G ⧸ H) * p) := by
    ext y
    constructor
    · intro h
      have h0 : coact hσ g y ∈ (s : Set (G ⧸ H)).pi B := h
      refine Set.mem_pi.2 fun p hp => ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hp)
      have h1 : coact hσ g y q ∈ B q := Set.mem_pi.1 h0 q (Finset.mem_coe.2 hq)
      have h2 : coact hσ g y q ∈ B ((g : G ⧸ H) * ((g : G ⧸ H)⁻¹ * q)) := by
        rwa [mul_inv_cancel_left]
      exact h2
    · intro h
      have h0 : coact hσ g y ∈ (s : Set (G ⧸ H)).pi B := by
        refine Set.mem_pi.2 fun q hq => ?_
        have h1 : coact hσ g y q ∈ B ((g : G ⧸ H) * ((g : G ⧸ H)⁻¹ * q)) :=
          Set.mem_pi.1 h ((g : G ⧸ H)⁻¹ * q)
            (Finset.mem_coe.2 (Finset.mem_map.2 ⟨q, Finset.mem_coe.1 hq, rfl⟩))
        rwa [mul_inv_cancel_left] at h1
      exact h0
  have hB' : ∀ p ∈ s.map (Equiv.mulLeft (g : G ⧸ H)⁻¹).toEmbedding,
      MeasurableSet ((fun x : Ω => cocycle hσ g p • x) ⁻¹' B ((g : G ⧸ H) * p)) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
    refine (hmp _).measurable ?_
    have h1 : MeasurableSet (B ((g : G ⧸ H) * ((g : G ⧸ H)⁻¹ * q))) := by
      rw [mul_inv_cancel_left]
      exact hB q hq
    exact h1
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun q hq =>
      hB q (Finset.mem_coe.1 hq)), e, Measure.infinitePi_pi _ hB', Finset.prod_map]
  refine Finset.prod_congr rfl fun q hq => ?_
  have h1 : (g : G ⧸ H) * ((g : G ⧸ H)⁻¹ * q) = q := mul_inv_cancel_left _ _
  have h2 : MeasurableSet (B ((g : G ⧸ H) * ((g : G ⧸ H)⁻¹ * q))) := by
    rw [h1]
    exact hB q hq
  exact ((hmp (cocycle hσ g ((g : G ⧸ H)⁻¹ * q))).measure_preimage h2.nullMeasurableSet).trans
    (congrArg (fun r => μ (B r)) h1)

/-! ### Continuity -/

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem tendsto_cocycle (p : G ⧸ H) :
    Tendsto (fun h : H => cocycle hσ (h : G) p) (𝓝 1) (𝓝 1) := by
  have h1 : Continuous fun h : H => (cocycle hσ (h : G) p : G) := by
    have e : (fun h : H => (cocycle hσ (h : G) p : G)) = fun h : H => (σ p)⁻¹ * (h : G) * σ p :=
      funext fun h => coe_cocycle_of_mem hσ h p
    rw [e]
    exact (continuous_const.mul continuous_subtypeVal).mul continuous_const
  have h2 : Continuous fun h : H => cocycle hσ (h : G) p := continuous_induced_rng.2 h1
  have h3 : Tendsto (fun h : H => cocycle hσ (h : G) p) (𝓝 1)
      (𝓝 (cocycle hσ ((1 : H) : G) p)) := h2.tendsto 1
  have h4 : cocycle hσ ((1 : H) : G) p = 1 := cocycle_one hσ p
  rwa [h4] at h3

/-- The coinduced action is continuous: near `1` every coordinate is a factor of its own. -/
theorem continuousTime_coact (hH : IsOpen (H : Set G))
    (hmp : ∀ h : H, MeasurePreserving (fun x : Ω => h • x) μ μ)
    (hcont : ContinuousTime (fun (h : H) (x : Ω) => h • x) μ) :
    ContinuousTime (fun (g : G) (y : G ⧸ H → Ω) => coact hσ g y)
      (Measure.infinitePi fun _ : G ⧸ H => μ) := by
  have h1 : ContinuousTime (fun (h : H) (y : G ⧸ H → Ω) => coact hσ (h : G) y)
      (Measure.infinitePi fun _ : G ⧸ H => μ) := by
    refine ContinuousTime.of_generate (J := G ⧸ H) (Z := fun _ => Ω) (π := fun q y => y q)
      (s := fun q h x => cocycle hσ (h : G) q • x)
      (fun h => measurePreserving_coact hσ hmp (h : G)) (fun q => measurable_pi_apply q)
      (fun q h => (hmp (cocycle hσ (h : G) q)).measurable) (fun q h => ?_) (fun q => ?_) rfl
    · funext y
      exact coact_of_mem hσ h y q
    · have e : (Measure.infinitePi fun _ : G ⧸ H => μ).map (fun y => y q) = μ :=
        Measure.infinitePi_map_eval (fun _ : G ⧸ H => μ) q
      have h2 : ContinuousTime (fun (h : H) (x : Ω) => cocycle hσ (h : G) q • x)
          ((Measure.infinitePi fun _ : G ⧸ H => μ).map fun y => y q) := by
        rw [e]
        intro A hA
        exact (hcont A hA).comp (tendsto_cocycle hσ q)
      exact h2
  intro A hA
  have e : 𝓝 (1 : G) = Filter.map ((↑) : H → G) (𝓝 1) :=
    (hH.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : H)).symm
  rw [e]
  exact tendsto_map'_iff.2 (h1 A hA)

/-! ### Mixing -/

/-- If `g` goes to infinity in `G` and carries `p` to `q`, the factor goes to infinity in `H`. -/
theorem eventually_cocycle (p q : G ⧸ H) {P : H → Prop} (hP : ∀ᶠ h in cocompact H, P h) :
    ∀ᶠ g : G in cocompact G, (g : G ⧸ H) * p = q → P (cocycle hσ g p) := by
  obtain ⟨K, hK, h1⟩ := mem_cocompact.1 hP
  have hc : Continuous fun h : H => σ q * (h : G) * (σ p)⁻¹ :=
    (continuous_const.mul continuous_subtypeVal).mul continuous_const
  filter_upwards [(hK.image hc).compl_mem_cocompact] with g hg e
  by_contra h2
  have h3 : cocycle hσ g p ∈ K := by
    by_contra h4
    exact h2 (h1 (Set.mem_compl h4))
  refine hg ⟨cocycle hσ g p, h3, ?_⟩
  change σ q * (cocycle hσ g p : G) * (σ p)⁻¹ = g
  rw [coe_cocycle, e]
  group

/-- Mixing of the coinduced action on boxes with conditions in the finite set `E`. -/
theorem tendsto_box (hmp : ∀ h : H, MeasurePreserving (fun x : Ω => h • x) μ μ)
    (hmix : MixingAlong (fun (h : H) (x : Ω) => h • x) μ (cocompact H)) {A B : G ⧸ H → Set Ω}
    (hA : ∀ p, MeasurableSet (A p)) (hB : ∀ p, MeasurableSet (B p)) {E : Finset (G ⧸ H)}
    (hAE : ∀ p, p ∉ E → A p = Set.univ) (hBE : ∀ p, p ∉ E → B p = Set.univ) :
    Tendsto (fun g : G => (Measure.infinitePi fun _ : G ⧸ H => μ)
        (box A ∩ (fun y => coact hσ g y) ⁻¹' box B)) (cocompact G)
      (𝓝 ((Measure.infinitePi fun _ : G ⧸ H => μ) (box A) *
        (Measure.infinitePi fun _ : G ⧸ H => μ) (box B))) := by
  classical
  refine tendsto_measure_iff_real.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have hc : (0 : ℝ) < (E.card : ℝ) + 1 := by positivity
  have hδ : 0 < ε / ((E.card : ℝ) + 1) := div_pos hε hc
  -- the finitely many pairs of places in `E`
  have hev : ∀ᶠ g : G in cocompact G, ∀ p ∈ E, ∀ q ∈ E, (g : G ⧸ H) * p = q →
      dist (μ.real (A p ∩ (fun x : Ω => cocycle hσ g p • x) ⁻¹' B q))
        (μ.real (A p) * μ.real (B q)) < ε / ((E.card : ℝ) + 1) := by
    refine (eventually_all_finset E).2 fun p _ => (eventually_all_finset E).2 fun q _ => ?_
    have h1 := Metric.tendsto_nhds.1
      (tendsto_measure_iff_real.1 (hmix (A p) (B q) (hA p) (hB q))) _ hδ
    have h2 := eventually_cocycle hσ p q h1
    exact h2
  filter_upwards [hev] with g hg
  -- the condition that `g` carries back to the place `p`
  obtain ⟨B', hB'⟩ : ∃ B' : G ⧸ H → Set Ω, ∀ p,
      B' p = (fun x : Ω => cocycle hσ g p • x) ⁻¹' B ((g : G ⧸ H) * p) := ⟨_, fun p => rfl⟩
  have hBm : ∀ p, MeasurableSet (B' p) := by
    intro p
    rw [hB' p]
    exact (hmp (cocycle hσ g p)).measurable (hB _)
  have hBμ : ∀ p, μ.real (B' p) = μ.real (B ((g : G ⧸ H) * p)) := by
    intro p
    rw [hB' p]
    exact congrArg ENNReal.toReal
      ((hmp (cocycle hσ g p)).measure_preimage (hB ((g : G ⧸ H) * p)).nullMeasurableSet)
  obtain ⟨S, hS⟩ : ∃ S : Finset (G ⧸ H),
      S = E ∪ E.image fun q => (g : G ⧸ H)⁻¹ * q := ⟨_, rfl⟩
  have hES : E ⊆ S := by
    rw [hS]
    exact Finset.subset_union_left
  have hSA : ∀ p, p ∉ S → A p = Set.univ := fun p hp => hAE p fun h => hp (hES h)
  have hgS : ∀ p, p ∉ S → (g : G ⧸ H) * p ∉ E := by
    intro p hp h
    refine hp ?_
    rw [hS]
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(g : G ⧸ H) * p, h, ?_⟩)
    exact inv_mul_cancel_left _ _
  have hSB : ∀ p, p ∉ S → B' p = Set.univ := by
    intro p hp
    rw [hB' p, hBE _ (hgS p hp), Set.preimage_univ]
  have e1 : (fun y : G ⧸ H → Ω => coact hσ g y) ⁻¹' box B = box B' := by
    ext y
    constructor
    · intro h
      have h1 : coact hσ g y ∈ box B := h
      refine mem_box.2 fun p => ?_
      have h3 := mem_box.1 h1 ((g : G ⧸ H) * p)
      rw [coact_apply] at h3
      rw [hB' p]
      exact h3
    · intro h
      have h1 : coact hσ g y ∈ box B := by
        refine mem_box.2 fun q => ?_
        obtain ⟨p, rfl⟩ : ∃ p : G ⧸ H, q = (g : G ⧸ H) * p :=
          ⟨(g : G ⧸ H)⁻¹ * q, (mul_inv_cancel_left _ _).symm⟩
        have h3 := mem_box.1 h p
        rw [hB' p] at h3
        rw [coact_apply]
        exact h3
      exact h1
  have e2 : box A ∩ box B' = box fun p => A p ∩ B' p := by
    ext y
    constructor
    · intro h
      exact mem_box.2 fun p => Set.mem_inter (mem_box.1 h.1 p) (mem_box.1 h.2 p)
    · intro h
      exact Set.mem_inter (mem_box.2 fun p => (mem_box.1 h p).1)
        (mem_box.2 fun p => (mem_box.1 h p).2)
  -- all three measures are products over `S`
  have m1 : (Measure.infinitePi fun _ : G ⧸ H => μ).real (box fun p => A p ∩ B' p) =
      ∏ p ∈ S, μ.real (A p ∩ B' p) :=
    infinitePi_real_box (fun p => (hA p).inter (hBm p)) fun p hp => by
      rw [hSA p hp, hSB p hp, Set.inter_univ]
  have m2 : (Measure.infinitePi fun _ : G ⧸ H => μ).real (box A) = ∏ p ∈ S, μ.real (A p) :=
    infinitePi_real_box hA hSA
  have m3 : (Measure.infinitePi fun _ : G ⧸ H => μ).real (box B) =
      ∏ p ∈ S, μ.real (B' p) := by
    rw [← infinitePi_real_box hBm hSB, ← e1]
    exact (congrArg ENNReal.toReal ((measurePreserving_coact hσ hmp g).measure_preimage
      (measurableSet_box hB hBE).nullMeasurableSet)).symm
  rw [e1, e2, m1, m2, m3, ← Finset.prod_mul_distrib, Real.dist_eq]
  -- one place after the other
  have h1 : ∀ p, p ∉ E → |μ.real (A p ∩ B' p) - μ.real (A p) * μ.real (B' p)| = 0 := by
    intro p hp
    rw [hAE p hp, Set.univ_inter, probReal_univ, one_mul, sub_self, abs_zero]
  have h2 : ∀ p ∈ E, |μ.real (A p ∩ B' p) - μ.real (A p) * μ.real (B' p)| ≤
      ε / ((E.card : ℝ) + 1) := by
    intro p hp
    by_cases hq : (g : G ⧸ H) * p ∈ E
    · have h3 := hg p hp _ hq rfl
      rw [Real.dist_eq, ← hB' p, ← hBμ p] at h3
      exact h3.le
    · have h3 : B' p = Set.univ := by rw [hB' p, hBE _ hq, Set.preimage_univ]
      rw [h3, Set.inter_univ, probReal_univ, mul_one, sub_self, abs_zero]
      exact hδ.le
  calc |∏ p ∈ S, μ.real (A p ∩ B' p) - ∏ p ∈ S, μ.real (A p) * μ.real (B' p)|
      ≤ ∑ p ∈ S, |μ.real (A p ∩ B' p) - μ.real (A p) * μ.real (B' p)| :=
        abs_prod_sub_prod_le_of_nonneg S (fun _ => measureReal_nonneg)
          (fun _ => measureReal_le_one)
          (fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
          fun _ => (mul_le_of_le_one_left measureReal_nonneg measureReal_le_one).trans
            measureReal_le_one
    _ = ∑ p ∈ E, |μ.real (A p ∩ B' p) - μ.real (A p) * μ.real (B' p)| :=
        (Finset.sum_subset hES fun p _ hp => h1 p hp).symm
    _ ≤ E.card • (ε / ((E.card : ℝ) + 1)) := Finset.sum_le_card_nsmul E _ _ h2
    _ = (E.card : ℝ) * (ε / ((E.card : ℝ) + 1)) := nsmul_eq_mul _ _
    _ < ((E.card : ℝ) + 1) * (ε / ((E.card : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) hδ
    _ = ε := by field_simp

/-- The coinduced action is mixing. -/
theorem mixingAlong_coact (hmp : ∀ h : H, MeasurePreserving (fun x : Ω => h • x) μ μ)
    (hmix : MixingAlong (fun (h : H) (x : Ω) => h • x) μ (cocompact H)) :
    MixingAlong (fun (g : G) (y : G ⧸ H → Ω) => coact hσ g y)
      (Measure.infinitePi fun _ : G ⧸ H => μ) (cocompact G) := by
  classical
  refine MixingAlong.of_isPiSystem (measurePreserving_coact hσ hmp)
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      fun _ => MeasurableSet.univ) ?_
  intro S hS S' hS'
  obtain ⟨E, A, hA, hAE, rfl⟩ := exists_box hS
  obtain ⟨E', B, hB, hBE, rfl⟩ := exists_box hS'
  exact tendsto_box hσ hmp hmix hA hB (E := E ∪ E')
    (fun p hp => hAE p fun h => hp (Finset.mem_union_left _ h))
    fun p hp => hBE p fun h => hp (Finset.mem_union_right _ h)

end Coinduced

/-- 9.2 **Coinduction.** A continuous mixing action of an open normal subgroup is a factor of the
restriction of a continuous mixing action of the whole group. -/
theorem exists_coinduced {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] (H : Subgroup G) [H.Normal] (hH : IsOpen (H : Set G))
    {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [MulAction H Ω]
    (hmp : ∀ h : H, MeasurePreserving (fun x : Ω => h • x) μ μ)
    (hcont : ContinuousTime (fun (h : H) (x : Ω) => h • x) μ)
    (hmix : MixingAlong (fun (h : H) (x : Ω) => h • x) μ (cocompact H)) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (μ' : Measure Ω')
      (_ : IsProbabilityMeasure μ') (_ : MulAction G Ω') (π : Ω' → Ω),
      MeasurePreserving π μ' μ ∧ (∀ (h : H) (y : Ω'), π ((h : G) • y) = h • π y) ∧
      (∀ g : G, MeasurePreserving (fun y : Ω' => g • y) μ' μ') ∧
      ContinuousTime (fun (g : G) (y : Ω') => g • y) μ' ∧
      MixingAlong (fun (g : G) (y : Ω') => g • y) μ' (cocompact G) := by
  obtain ⟨σ, hσ, h1⟩ := exists_representatives H
  refine ⟨G ⧸ H → Ω, inferInstance, Measure.infinitePi fun _ : G ⧸ H => μ, inferInstance,
    coindAction hσ, fun y => y 1, measurePreserving_eval_infinitePi (fun _ : G ⧸ H => μ) 1,
    fun h y => ?_, measurePreserving_coact hσ hmp, continuousTime_coact hσ hH hmp hcont,
    mixingAlong_coact hσ hmp hmix⟩
  have h2 : cocycle hσ (h : G) 1 = h := by
    apply Subtype.ext
    rw [coe_cocycle_of_mem, h1, inv_one, one_mul, mul_one]
  have h3 := coact_of_mem hσ h y 1
  rw [h2] at h3
  exact h3

end MixingOfAllOrders
