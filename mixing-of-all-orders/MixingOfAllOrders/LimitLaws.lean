/-
Source: OpenAI, https://github.com/openai/math, commit d8a83e95f2784780115951f4e26343f0de305676,
file lean/OAI/Dynamics/MultipleMixing/WeakLimits.lean, written for Lean and Mathlib 4.34.1.
Apache License 2.0, see the file LICENSE.
Changed here: time is a group that needn't be commutative; the tuples are asymptotically central;
the invariance of the laws has a new proof; the parts about entropy are left out.
-/
module

public import MixingOfAllOrders.Defs
public import MixingOfAllOrders.Continuity

/-! # The limit laws of tuples that are asymptotically central

`X` is a compact space on which the group `Γ` acts by homeomorphisms, and `d b i`, for `i` in a
finite set `I`, are times. The law of level 0 is `μ`. The law of level `n + 1` is a limit, along
`b`, of the law of the array `(v 0, v') ↦ d b (v 0) (y v')`, where `y` has the law of level `n`.

* `weakLaw_consistent`, `weakLaw_proper`, `le_integral_weakLaw_one`: what one gets if the times
  `d b i` leave all these laws invariant. Nothing is said about the group there.
* `weakLaw_invariant`: the whole group leaves the laws invariant if the times are asymptotically
  central. For `a = d b i` one has `a g = g e a` with `e = g⁻¹ (a g a⁻¹)`, and `e` tends to 1.
  So a small time is all that is left when `g` is moved past `a`. Every single entry of an array
  has the law `μ`, and there a small time changes little.

This is the one place where OpenAI's proof uses that times commute (`firstDuplicate_amap`). -/

@[expose] public section

namespace OAI.Rokhlin.ArrayObjects

open MeasureTheory Filter TopologicalSpace MixingOfAllOrders
open scoped Topology
universe u v

namespace LimitLaws

section Push
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

lemma map_comp_map (μ : ProbabilityMeasure A) {f : A → B} {g : B → C} (hg : Measurable g)
    (hf : Measurable f) : (μ.map f).map g = μ.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

lemma map_id_eq (μ : ProbabilityMeasure A) : μ.map id = μ :=
  Subtype.ext Measure.map_id

lemma map_pi_map {J : Type*} [Fintype J] (ν : J → ProbabilityMeasure A) {f : A → B}
    (hf : Measurable f) :
    (ProbabilityMeasure.pi ν).map (fun (z : J → A) (j : J) => f (z j)) =
      ProbabilityMeasure.pi fun j => (ν j).map f :=
  Subtype.ext (Measure.pi_map_pi (μ := fun j => (ν j : Measure A)) (f := fun _ => f)
    fun _ => hf.aemeasurable)

lemma measurable_const_array {I X : Type u} [MeasurableSpace X] :
    Measurable fun (x : X) (_ : Index I 0) => x :=
  Measurable.of_eval fun _ => measurable_id

end Push

section Rectangles
variable {K Z : Type*} [Fintype K] [TopologicalSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- Laws on a finite product converge to a product law if they do so on all boxes. -/
lemma tendsto_pi_of_rectangles (ρ : ℕ → ProbabilityMeasure (K → Z))
    (μ : K → ProbabilityMeasure Z)
    (h : ∀ s : K → Set Z, (∀ k, MeasurableSet (s k)) →
      Tendsto (fun n => (ρ n : Measure (K → Z)) (Set.pi Set.univ s)) atTop
        (𝓝 (∏ k, (μ k : Measure Z) (s k)))) :
    Tendsto ρ atTop (𝓝 (ProbabilityMeasure.pi μ)) := by
  apply isPiSystem_pi.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨s, hs, rfl⟩
    exact MeasurableSet.univ_pi fun k => Set.mem_univ_pi.1 hs k
  · intro w hw x hx
    obtain ⟨s, hs, hsub⟩ := isOpen_pi_iff'.mp hw x hx
    refine ⟨Set.pi Set.univ s, Set.mem_image_of_mem _ ?_, ?_, hsub⟩
    · exact Set.mem_univ_pi.2 fun k => (hs k).1.measurableSet
    · exact set_pi_mem_nhds Set.finite_univ fun k _ => (hs k).1.mem_nhds (hs k).2
  · rintro _ ⟨s, hs, rfl⟩
    have hh := h s fun k => Set.mem_univ_pi.1 hs k
    have he : (∏ k, (μ k : Measure Z) (s k)) =
        (ProbabilityMeasure.pi μ : Measure (K → Z)) (Set.pi Set.univ s) :=
      (Measure.pi_pi _ _).symm
    rw [he] at hh
    exact (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp hh

end Rectangles

section Products

lemma abs_prod_sub_prod_le {K : Type*} (s : Finset K) {x y : K → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (hx : ∀ k, |x k| ≤ C) (hy : ∀ k, |y k| ≤ C) :
    |∏ k ∈ s, x k - ∏ k ∈ s, y k| ≤ C ^ s.card * ∑ k ∈ s, |x k - y k| := by
  classical
  have h0 : (0 : ℝ) ≤ C := zero_le_one.trans hC
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj,
      Finset.card_insert_of_notMem hj]
    have hP : |∏ k ∈ s, y k| ≤ C ^ (s.card + 1) := by
      rw [Finset.abs_prod]
      calc ∏ k ∈ s, |y k| ≤ ∏ _k ∈ s, C :=
            Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => hy k
        _ = C ^ s.card := Finset.prod_const C
        _ ≤ C ^ (s.card + 1) := pow_le_pow_right₀ hC (Nat.le_succ _)
    calc |x j * ∏ k ∈ s, x k - y j * ∏ k ∈ s, y k|
        = |x j * (∏ k ∈ s, x k - ∏ k ∈ s, y k) + (x j - y j) * ∏ k ∈ s, y k| := by
          congr 1
          ring
      _ ≤ |x j| * |∏ k ∈ s, x k - ∏ k ∈ s, y k| + |x j - y j| * |∏ k ∈ s, y k| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ C * (C ^ s.card * ∑ k ∈ s, |x k - y k|) + |x j - y j| * C ^ (s.card + 1) :=
          add_le_add (mul_le_mul (hx j) ih (abs_nonneg _) h0)
            (mul_le_mul_of_nonneg_left hP (abs_nonneg _))
      _ = C ^ (s.card + 1) * (|x j - y j| + ∑ k ∈ s, |x k - y k|) := by ring

variable {K Z : Type*} [Fintype K] [TopologicalSpace Z] [CompactSpace Z]
  [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]

omit [CompactSpace Z] in
/-- A law on a finite product is known if the integrals of all products of continuous functions
of the single coordinates are known. -/
lemma ext_of_integral_prod [MetrizableSpace Z] {ρ σ : ProbabilityMeasure (K → Z)}
    (h : ∀ f : K → C(Z, ℝ), ∫ z, ∏ k, f k (z k) ∂(ρ : Measure (K → Z)) =
      ∫ z, ∏ k, f k (z k) ∂(σ : Measure (K → Z))) : ρ = σ := by
  let e : (K → Z) → (K → Z) × (Empty → Z) := fun z => (z, fun j => j.elim)
  have he : Measurable e := measurable_id.prodMk measurable_const
  have hfst : Prod.fst ∘ e = id := rfl
  have key : (ρ : Measure (K → Z)).map e = (σ : Measure (K → Z)).map e := by
    refine _root_.Measure.ext_of_integral_prod_mul_prod_boundedContinuousFunction
      (X := fun _ : K => Z) (Y := fun _ : Empty => Z) fun f g => ?_
    have hF : Continuous fun p : (K → Z) × (Empty → Z) =>
        (∏ k, f k (p.1 k)) * ∏ j, g j (p.2 j) :=
      (continuous_finsetProd _ fun k _ =>
        (f k).continuous.comp ((continuous_apply k).comp continuous_fst)).mul
      (continuous_finsetProd _ fun j _ =>
        (g j).continuous.comp ((continuous_apply j).comp continuous_snd))
    have hint (τ : Measure (K → Z)) :
        ∫ p, (∏ k, f k (p.1 k)) * ∏ j, g j (p.2 j) ∂τ.map e =
          ∫ z, ∏ k, (f k).toContinuousMap (z k) ∂τ := by
      rw [integral_map_of_stronglyMeasurable he hF.stronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have h0 : ∏ j : Empty, g j ((e z).2 j) = 1 := Fintype.prod_empty _
      exact (congrArg (fun r => (∏ k, f k ((e z).1 k)) * r) h0).trans (mul_one _)
    exact (hint _).trans ((h fun k => (f k).toContinuousMap).trans (hint _).symm)
  have hρσ : (ρ : Measure (K → Z)) = σ := by
    calc (ρ : Measure (K → Z)) = ((ρ : Measure (K → Z)).map e).map Prod.fst := by
          rw [Measure.map_map measurable_fst he, hfst, Measure.map_id]
      _ = ((σ : Measure (K → Z)).map e).map Prod.fst := by rw [key]
      _ = σ := by rw [Measure.map_map measurable_fst he, hfst, Measure.map_id]
  exact Subtype.ext hρσ

/-- If every coordinate has the law `μ` and is moved by a map of its own, then the integral of a
product changes at most by the sum of the changes of the factors in the mean, up to a constant. -/
lemma abs_integral_prod_sub_le (ρ : ProbabilityMeasure (K → Z)) (μ : ProbabilityMeasure Z)
    (hρ : ∀ k, ρ.map (fun z => z k) = μ) (w : K → C(Z, ℝ)) {s : K → Z → Z}
    (hs : ∀ k, Continuous (s k)) {C : ℝ} (hC : 1 ≤ C) (hw : ∀ k x, |w k x| ≤ C) :
    |∫ z, ∏ k, w k (s k (z k)) ∂(ρ : Measure (K → Z)) -
        ∫ z, ∏ k, w k (z k) ∂(ρ : Measure (K → Z))| ≤
      C ^ (Finset.univ : Finset K).card *
        ∑ k, ∫ x, |w k (s k x) - w k x| ∂(μ : Measure Z) := by
  have hint {f : (K → Z) → ℝ} (hf : Continuous f) :
      Integrable f (ρ : Measure (K → Z)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hc1 : Continuous fun z : K → Z => ∏ k, w k (s k (z k)) :=
    continuous_finsetProd _ fun k _ => (w k).continuous.comp ((hs k).comp (continuous_apply k))
  have hc2 : Continuous fun z : K → Z => ∏ k, w k (z k) :=
    continuous_finsetProd _ fun k _ => (w k).continuous.comp (continuous_apply k)
  have hc3 (k : K) : Continuous fun x : Z => |w k (s k x) - w k x| :=
    (((w k).continuous.comp (hs k)).sub (w k).continuous).abs
  have hc4 (k : K) : Continuous fun z : K → Z => |w k (s k (z k)) - w k (z k)| :=
    (hc3 k).comp (continuous_apply k)
  rw [← integral_sub (hint hc1) (hint hc2)]
  calc |∫ z, (∏ k, w k (s k (z k)) - ∏ k, w k (z k)) ∂(ρ : Measure (K → Z))|
      ≤ ∫ z, |∏ k, w k (s k (z k)) - ∏ k, w k (z k)| ∂(ρ : Measure (K → Z)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, C ^ (Finset.univ : Finset K).card *
          ∑ k, |w k (s k (z k)) - w k (z k)| ∂(ρ : Measure (K → Z)) :=
        integral_mono (hint (hc1.sub hc2).abs)
          (hint (continuous_const.mul (continuous_finsetSum _ fun k _ => hc4 k)))
          fun z => abs_prod_sub_prod_le Finset.univ hC (fun k => hw k _) fun k => hw k _
    _ = C ^ (Finset.univ : Finset K).card *
          ∑ k, ∫ z, |w k (s k (z k)) - w k (z k)| ∂(ρ : Measure (K → Z)) := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ => hint (hc4 k)]
    _ = C ^ (Finset.univ : Finset K).card *
          ∑ k, ∫ x, |w k (s k x) - w k x| ∂(μ : Measure Z) := by
        refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
        have hk : Measurable fun z : K → Z => z k := measurable_pi_apply k
        rw [← hρ k]
        exact (integral_map_of_stronglyMeasurable hk (hc3 k).stronglyMeasurable).symm

end Products

section Arrays
variable {I X : Type u}

/-- One more index in front of the others. Its value `i` moves the array by the map `a i`. -/
def firstDuplicate (a : I → X → X) (n : ℕ) : Arr I X n → Arr I X (n + 1) :=
  fun y v => a (v 0) (y fun j => v j.succ)

lemma plane_firstDuplicate_zero (a : I → X → X) (n : ℕ) (i : I) :
    plane n 0 i ∘ firstDuplicate a n = amap (a i) n := by
  funext y v
  simp [plane, firstDuplicate, amap, Fin.insertNth_zero']

lemma plane_firstDuplicate_succ (a : I → X → X) (n : ℕ) (m : Fin (n + 1)) (i : I) :
    plane (n + 1) m.succ i ∘ firstDuplicate a (n + 1) = firstDuplicate a n ∘ plane n m i := by
  funext y v
  have hv : v = Fin.cons (v 0) (fun j => v j.succ) := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  conv_lhs => simp only [Function.comp_apply, plane, firstDuplicate]
  rw [hv, Fin.insertNth_succ_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

lemma planes_firstDuplicate_zero (a : I → X → X) (J : Finset I) :
    planes 0 J ∘ firstDuplicate a 0 = fun (y : Arr I X 0) (j : J) => amap (a j) 0 y := by
  funext y j
  exact congrFun (plane_firstDuplicate_zero a 0 j) y

lemma planes_firstDuplicate_succ (a : I → X → X) (n : ℕ) (J : Finset I) :
    planes (n + 1) J ∘ firstDuplicate a (n + 1) =
      (fun (z : J → Arr I X n) (j : J) => firstDuplicate a n (z j)) ∘ planes n J := by
  funext y j
  exact congrFun (plane_firstDuplicate_succ a n (Fin.last n) j) y

variable [TopologicalSpace X]

lemma continuous_firstDuplicate {a : I → X → X} (ha : ∀ i, Continuous (a i)) (n : ℕ) :
    Continuous (firstDuplicate a n) :=
  continuous_pi fun v => (ha (v 0)).comp (continuous_apply _)

lemma continuous_plane (n : ℕ) (m : Fin (n + 1)) (i : I) :
    Continuous (plane (Y := X) n m i) :=
  continuous_pi fun _ => continuous_apply _

lemma continuous_planes (n : ℕ) (J : Finset I) : Continuous (planes (Y := X) n J) :=
  continuous_pi fun _ => continuous_plane _ _ _

end Arrays

section Laws
variable {I X : Type u} [Fintype I] [TopologicalSpace X] [CompactSpace X]
  [SecondCountableTopology X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  (a : ℕ → I → X → X) (U : Ultrafilter ℕ) (μ : ProbabilityMeasure X)

/-- The law of level `n`. The innermost limit is taken first. -/
noncomputable def weakLaw : (n : ℕ) → ProbabilityMeasure (Arr I X n)
  | 0 => μ.map fun x _ => x
  | n + 1 => (U.map fun b => (weakLaw n).map (firstDuplicate (a b) n)).lim

lemma weakLaw_tendsto (n : ℕ) :
    Tendsto (fun b => (weakLaw a U μ n).map (firstDuplicate (a b) n)) U
      (𝓝 (weakLaw a U μ (n + 1))) :=
  (U.map _).le_nhds_lim

omit [CompactSpace X] [MetrizableSpace X] in
lemma weakLaw_zero_entry (v : Index I 0) : (weakLaw a U μ 0).map (fun y => y v) = μ := by
  change (μ.map fun (x : X) (_ : Index I 0) => x).map (fun y => y v) = μ
  rw [map_comp_map μ (measurable_pi_apply v) measurable_const_array]
  exact map_id_eq μ

omit [CompactSpace X] [MetrizableSpace X] in
lemma weakLaw_zero_zeroEquiv :
    (weakLaw a U μ 0 : Measure (Arr I X 0)).map (zeroEquiv I X) = (μ : Measure X) :=
  congrArg ProbabilityMeasure.toMeasure (weakLaw_zero_entry a U μ Fin.elim0)

variable {a U μ}

omit [CompactSpace X] [MetrizableSpace X] in
lemma map_firstDuplicate_entry {c : I → X → X} (hc : ∀ i, Continuous (c i))
    (hμ : ∀ i, μ.map (c i) = μ) {n : ℕ} {ν : ProbabilityMeasure (Arr I X n)}
    (hν : ∀ v, ν.map (fun y => y v) = μ) (v : Index I (n + 1)) :
    (ν.map (firstDuplicate c n)).map (fun y => y v) = μ := by
  rw [map_comp_map ν (measurable_pi_apply v) (continuous_firstDuplicate hc n).measurable]
  change ν.map (c (v 0) ∘ fun y => y fun j => v j.succ) = μ
  rw [← map_comp_map ν (hc (v 0)).measurable (measurable_pi_apply fun j => v j.succ), hν, hμ]

/-- Every single entry has the law `μ`. -/
lemma weakLaw_entry (ha : ∀ b i, Continuous (a b i)) (hμ : ∀ b i, μ.map (a b i) = μ) (n : ℕ)
    (v : Index I n) : (weakLaw a U μ n).map (fun y => y v) = μ := by
  induction n with
  | zero => exact weakLaw_zero_entry a U μ v
  | succ n ih =>
    have hv : Continuous fun y : Arr I X (n + 1) => y v := continuous_apply v
    have h := ((ProbabilityMeasure.continuous_map hv).tendsto (weakLaw a U μ (n + 1))).comp
      (weakLaw_tendsto a U μ n)
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun b =>
      (map_firstDuplicate_entry (ha b) (hμ b) ih v).symm)

/-- If the first index is fixed, the law of the level below is left. -/
lemma weakLaw_first (ha : ∀ b i, Continuous (a b i))
    (hinv : ∀ n b i, (weakLaw a U μ n).map (amap (a b i) n) = weakLaw a U μ n)
    (n : ℕ) (i : I) : (weakLaw a U μ (n + 1)).map (plane n 0 i) = weakLaw a U μ n := by
  have h := ((ProbabilityMeasure.continuous_map (continuous_plane (X := X) n 0 i)).tendsto
    (weakLaw a U μ (n + 1))).comp (weakLaw_tendsto a U μ n)
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun b => ?_)
  change weakLaw a U μ n = ((weakLaw a U μ n).map (firstDuplicate (a b) n)).map (plane n 0 i)
  rw [map_comp_map _ (measurable_plane n 0 i) (continuous_firstDuplicate (ha b) n).measurable,
    plane_firstDuplicate_zero, hinv]

/-- If any one index is fixed, the law of the level below is left. -/
theorem weakLaw_consistent (ha : ∀ b i, Continuous (a b i))
    (hinv : ∀ n b i, (weakLaw a U μ n).map (amap (a b i) n) = weakLaw a U μ n)
    (n : ℕ) (m : Fin (n + 1)) (i : I) :
    (weakLaw a U μ (n + 1)).map (plane n m i) = weakLaw a U μ n := by
  induction n with
  | zero =>
    have hm : m = 0 := by
      apply Fin.ext
      omega
    subst hm
    exact weakLaw_first ha hinv 0 i
  | succ n ih =>
    induction m using Fin.cases with
    | zero => exact weakLaw_first ha hinv (n + 1) i
    | succ m =>
      have h := ((ProbabilityMeasure.continuous_map
        (continuous_plane (X := X) (n + 1) m.succ i)).tendsto (weakLaw a U μ (n + 2))).comp
          (weakLaw_tendsto a U μ (n + 1))
      refine tendsto_nhds_unique h ((weakLaw_tendsto a U μ n).congr fun b => ?_)
      change (weakLaw a U μ n).map (firstDuplicate (a b) n) =
        ((weakLaw a U μ (n + 1)).map (firstDuplicate (a b) (n + 1))).map (plane (n + 1) m.succ i)
      rw [map_comp_map _ (measurable_plane (n + 1) m.succ i)
          (continuous_firstDuplicate (ha b) (n + 1)).measurable, plane_firstDuplicate_succ,
        ← map_comp_map _ (continuous_firstDuplicate (ha b) n).measurable (measurable_plane n m i),
        ih m]

omit [CompactSpace X] [MetrizableSpace X] in
/-- Mixing of lower order, carried to the arrays of level 1. -/
lemma tendsto_planes_zero (hU : (U : Filter ℕ) ≤ atTop) (ha : ∀ b i, Continuous (a b i))
    (J : Finset I)
    (hrect : ∀ s : J → Set X, (∀ j, MeasurableSet (s j)) →
      Tendsto (fun b => (μ : Measure X) (⋂ j : J, a b j ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, (μ : Measure X) (s j)))) :
    Tendsto (fun b => ((weakLaw a U μ 0).map (firstDuplicate (a b) 0)).map (planes 0 J)) U
      (𝓝 (ProbabilityMeasure.pi fun _ : J => weakLaw a U μ 0)) := by
  have hm (b : ℕ) : Measurable fun (x : X) (j : J) => a b j x :=
    Measurable.of_eval fun j => (ha b j).measurable
  have hρ : Tendsto (fun b => μ.map fun (x : X) (j : J) => a b j x) atTop
      (𝓝 (ProbabilityMeasure.pi fun _ : J => μ)) := by
    refine tendsto_pi_of_rectangles _ _ fun s hs => (hrect s hs).congr fun b => ?_
    change _ = (μ : Measure X).map (fun (x : X) (j : J) => a b j x) (Set.pi Set.univ s)
    rw [Measure.map_apply (hm b) (MeasurableSet.univ_pi hs)]
    congr 1
    ext x
    simp
  have hκ : Continuous fun (z : J → X) (j : J) (_ : Index I 0) => z j :=
    continuous_pi fun j => continuous_pi fun _ => continuous_apply j
  have h : Tendsto (fun b => (μ.map fun (x : X) (j : J) => a b j x).map
        fun (z : J → X) (j : J) (_ : Index I 0) => z j) atTop
      (𝓝 ((ProbabilityMeasure.pi fun _ : J => μ).map
        fun (z : J → X) (j : J) (_ : Index I 0) => z j)) :=
    ((ProbabilityMeasure.continuous_map hκ).tendsto _).comp hρ
  have h1 : (ProbabilityMeasure.pi fun _ : J => μ).map
      (fun (z : J → X) (j : J) (_ : Index I 0) => z j) =
      ProbabilityMeasure.pi fun _ : J => weakLaw a U μ 0 :=
    map_pi_map (fun _ : J => μ) (f := fun (x : X) (_ : Index I 0) => x) measurable_const_array
  rw [h1] at h
  refine (h.congr fun b => ?_).mono_left hU
  have h2 : Measurable fun (y : Arr I X 0) (j : J) => amap (I := I) (a b j) 0 y :=
    Measurable.of_eval fun j => measurable_amap (ha b j).measurable 0
  rw [map_comp_map μ hκ.measurable (hm b), map_comp_map _ (measurable_planes 0 J)
    (continuous_firstDuplicate (ha b) 0).measurable, planes_firstDuplicate_zero]
  change _ = (μ.map fun (x : X) (_ : Index I 0) => x).map _
  rw [map_comp_map μ h2 measurable_const_array]
  rfl

/-- Any planes that are not all of them are independent. -/
theorem weakLaw_proper (ha : ∀ b i, Continuous (a b i)) (J : Finset I)
    (h0 : Tendsto (fun b => ((weakLaw a U μ 0).map (firstDuplicate (a b) 0)).map (planes 0 J)) U
      (𝓝 (ProbabilityMeasure.pi fun _ : J => weakLaw a U μ 0))) (n : ℕ) :
    (weakLaw a U μ (n + 1)).map (planes n J) =
      ProbabilityMeasure.pi fun _ : J => weakLaw a U μ n := by
  induction n with
  | zero =>
    exact tendsto_nhds_unique (((ProbabilityMeasure.continuous_map
      (continuous_planes (X := X) 0 J)).tendsto (weakLaw a U μ 1)).comp
        (weakLaw_tendsto a U μ 0)) h0
  | succ n ih =>
    have h := ((ProbabilityMeasure.continuous_map
      (continuous_planes (X := X) (n + 1) J)).tendsto (weakLaw a U μ (n + 2))).comp
        (weakLaw_tendsto a U μ (n + 1))
    have hp := ((ProbabilityMeasure.continuous_pi (α := fun _ : J => Arr I X (n + 1))).tendsto
      fun _ : J => weakLaw a U μ (n + 1)).comp
        (tendsto_pi_nhds.mpr fun _ : J => weakLaw_tendsto a U μ n)
    refine tendsto_nhds_unique h (hp.congr fun b => ?_)
    have hd := (continuous_firstDuplicate (ha b) n).measurable
    have hd' : Measurable fun (z : J → Arr I X n) (j : J) => firstDuplicate (a b) n (z j) :=
      Measurable.of_eval fun j => hd.comp (measurable_pi_apply j)
    change (ProbabilityMeasure.pi fun _ : J =>
        (weakLaw a U μ n).map (firstDuplicate (a b) n)) =
      ((weakLaw a U μ (n + 1)).map (firstDuplicate (a b) (n + 1))).map (planes (n + 1) J)
    rw [map_comp_map _ (measurable_planes (n + 1) J)
        (continuous_firstDuplicate (ha b) (n + 1)).measurable, planes_firstDuplicate_succ,
      ← map_comp_map _ hd' (measurable_planes n J), ih]
    exact (map_pi_map (fun _ : J => weakLaw a U μ n) hd).symm

/-- A correlation that doesn't become small is seen in the law of level 1. -/
theorem le_integral_weakLaw_one (ha : ∀ b i, Continuous (a b i)) (f : I → C(X, ℝ)) (δ : ℝ)
    (hδ : ∀ b, δ ≤ ∫ x, ∏ i, f i (a b i x) ∂(μ : Measure X)) :
    δ ≤ ∫ y, ∏ i, f i (zeroEquiv I X (plane 0 0 i y))
      ∂(weakLaw a U μ 1 : Measure (Arr I X 1)) := by
  have hF : Continuous fun y : Arr I X 1 => ∏ i, f i (zeroEquiv I X (plane 0 0 i y)) :=
    continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply _)
  have hG (b : ℕ) : Continuous fun y : Arr I X 0 => ∏ i, f i (a b i (y Fin.elim0)) :=
    continuous_finsetProd _ fun i _ =>
      (f i).continuous.comp ((ha b i).comp (continuous_apply _))
  refine ge_of_tendsto (ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace hF
    (weakLaw_tendsto a U μ 0)) (Eventually.of_forall fun b => (hδ b).trans_eq ?_)
  symm
  calc ∫ y, ∏ i, f i (zeroEquiv I X (plane 0 0 i y))
        ∂((weakLaw a U μ 0).map (firstDuplicate (a b) 0) : Measure (Arr I X 1))
      = ∫ y, ∏ i, f i (zeroEquiv I X (plane 0 0 i (firstDuplicate (a b) 0 y)))
          ∂(weakLaw a U μ 0 : Measure (Arr I X 0)) :=
        integral_map_of_stronglyMeasurable (continuous_firstDuplicate (ha b) 0).measurable
          hF.stronglyMeasurable
    _ = ∫ y, ∏ i, f i (a b i (y Fin.elim0)) ∂(weakLaw a U μ 0 : Measure (Arr I X 0)) := by
        refine integral_congr_ae (Eventually.of_forall fun y =>
          Finset.prod_congr rfl fun i _ => ?_)
        exact congrArg (fun z => f i (zeroEquiv I X z))
          (congrFun (plane_firstDuplicate_zero (a b) 0 i) y)
    _ = ∫ x, ∏ i, f i (a b i x) ∂(μ : Measure X) :=
        integral_map_of_stronglyMeasurable measurable_const_array (hG b).stronglyMeasurable

end Laws

section Central
variable {I X : Type u} [Fintype I] [TopologicalSpace X] [CompactSpace X]
  [SecondCountableTopology X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  {Γ : Type v} [Group Γ]

/-- What is left when `g` is moved past `a`: `a g = g (twist g a) a`. -/
def twist (g a : Γ) : Γ := g⁻¹ * (a * g * a⁻¹)

omit [CompactSpace X] [SecondCountableTopology X] [MetrizableSpace X] [MeasurableSpace X]
  [BorelSpace X] in
lemma time_swap {T : Γ → X ≃ₜ X} (hmul : ∀ g h, ⇑(T (g * h)) = T g ∘ T h) (g a : Γ) (x : X) :
    T a (T g x) = T g (T (twist g a) (T a x)) := by
  have h : a * g = g * (twist g a * a) := by
    unfold twist
    group
  calc T a (T g x) = T (a * g) x := (congrFun (hmul a g) x).symm
    _ = T (g * (twist g a * a)) x := congrArg (fun p => T p x) h
    _ = T g (T (twist g a * a) x) := congrFun (hmul g _) x
    _ = T g (T (twist g a) (T a x)) := congrArg (T g) (congrFun (hmul _ a) x)

variable [TopologicalSpace Γ]

lemma tendsto_twist [IsTopologicalGroup Γ] {a : ℕ → Γ} (ha : AsymptoticallyCentral a) (g : Γ) :
    Tendsto (fun b => twist g (a b)) atTop (𝓝 1) := by
  have h : Tendsto (fun b => g⁻¹ * (a b * g * (a b)⁻¹)) atTop (𝓝 (g⁻¹ * g)) :=
    (ha g).const_mul g⁻¹
  rw [inv_mul_cancel g] at h
  exact h

variable {T : Γ → X ≃ₜ X} {μ : ProbabilityMeasure X}

omit [SecondCountableTopology X] [MetrizableSpace X] in
/-- A small time changes a continuous function little in the mean. -/
lemma tendsto_integral_abs_sub (hcont : ContinuousTime (fun g => ⇑(T g)) (μ : Measure X))
    (hμ : ∀ g, MeasurePreserving (T g) (μ : Measure X) (μ : Measure X)) (w : C(X, ℝ)) :
    Tendsto (fun h => ∫ x, |w (T h x) - w x| ∂(μ : Measure X)) (𝓝 1) (𝓝 0) := by
  have hm : Measurable fun x => ((w x : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp w.continuous.measurable
  have hb (x : X) : ‖((w x : ℝ) : ℂ)‖ ≤ ‖w‖ := by
    rw [Complex.norm_real]
    exact w.norm_coe_le_norm x
  refine (hcont.tendsto_integral_norm_sub hμ hm hb).congr fun h => ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ‖((w (T h x) : ℝ) : ℂ) - ((w x : ℝ) : ℂ)‖ = |w (T h x) - w x|
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

omit [TopologicalSpace Γ] [MetrizableSpace X] in
/-- One step of the induction before the limit: `g` changes the law of the new array only through
the small times that are left when it is moved past the times `c i`. -/
lemma abs_integral_firstDuplicate_sub_le (hmul : ∀ g h, ⇑(T (g * h)) = T g ∘ T h)
    (hμ : ∀ g, MeasurePreserving (T g) (μ : Measure X) (μ : Measure X)) (g : Γ) (c : I → Γ)
    {n : ℕ} {ν : ProbabilityMeasure (Arr I X n)} (hν : ∀ v, ν.map (fun y => y v) = μ)
    (hinv : ν.map (amap (T g) n) = ν) (f w : Index I (n + 1) → C(X, ℝ))
    (hfw : ∀ v x, w v x = f v (T g x)) {C : ℝ} (hC : 1 ≤ C) (hw : ∀ v x, |w v x| ≤ C) :
    |∫ z, ∏ v, w v (z v)
          ∂(ν.map (firstDuplicate (fun i => ⇑(T (c i))) n) : Measure (Arr I X (n + 1))) -
        ∫ z, ∏ v, f v (z v)
          ∂(ν.map (firstDuplicate (fun i => ⇑(T (c i))) n) : Measure (Arr I X (n + 1)))| ≤
      C ^ (Finset.univ : Finset (Index I (n + 1))).card *
        ∑ v : Index I (n + 1),
          ∫ x, |w v (T (twist g (c (v 0))) x) - w v x| ∂(μ : Measure X) := by
  have hc (i : I) : Continuous (T (c i)) := (T (c i)).continuous
  have hd := (continuous_firstDuplicate (a := fun i => ⇑(T (c i))) hc n).measurable
  have hg : Measurable (amap (I := I) (T g) n) := measurable_amap (T g).continuous.measurable n
  have hP : Continuous fun z : Arr I X (n + 1) => ∏ v, f v (z v) :=
    continuous_finsetProd _ fun v _ => (f v).continuous.comp (continuous_apply v)
  have hs : Measurable fun (z : Arr I X (n + 1)) (v : Index I (n + 1)) =>
      T g (T (twist g (c (v 0))) (z v)) :=
    Measurable.of_eval fun v => (T g).continuous.measurable.comp
      ((T (twist g (c (v 0)))).continuous.measurable.comp (measurable_pi_apply v))
  have hswap : (fun (z : Arr I X (n + 1)) (v : Index I (n + 1)) =>
        T g (T (twist g (c (v 0))) (z v))) ∘ firstDuplicate (fun i => ⇑(T (c i))) n =
      firstDuplicate (fun i => ⇑(T (c i))) n ∘ amap (T g) n := by
    funext y v
    exact (time_swap hmul g (c (v 0)) (y fun j => v j.succ)).symm
  have hlaw : (ν.map (firstDuplicate (fun i => ⇑(T (c i))) n)).map
      (fun (z : Arr I X (n + 1)) (v : Index I (n + 1)) => T g (T (twist g (c (v 0))) (z v))) =
      ν.map (firstDuplicate (fun i => ⇑(T (c i))) n) := by
    rw [map_comp_map ν hs hd, hswap, ← map_comp_map ν hd hg, hinv]
  have hint : ∫ z, ∏ v, f v (z v)
        ∂(ν.map (firstDuplicate (fun i => ⇑(T (c i))) n) : Measure (Arr I X (n + 1))) =
      ∫ z, ∏ v, w v (T (twist g (c (v 0))) (z v))
        ∂(ν.map (firstDuplicate (fun i => ⇑(T (c i))) n) : Measure (Arr I X (n + 1))) := by
    refine (congrArg (fun τ : ProbabilityMeasure (Arr I X (n + 1)) =>
      ∫ z, ∏ v, f v (z v) ∂(τ : Measure (Arr I X (n + 1)))) hlaw).symm.trans ?_
    refine (integral_map_of_stronglyMeasurable hs hP.stronglyMeasurable).trans ?_
    exact integral_congr_ae (Eventually.of_forall fun z =>
      Finset.prod_congr rfl fun v _ => (hfw v _).symm)
  rw [abs_sub_comm, hint]
  exact abs_integral_prod_sub_le _ μ
    (map_firstDuplicate_entry hc (fun i => Subtype.ext (hμ (c i)).map_eq) hν) w
    (s := fun v => ⇑(T (twist g (c (v 0))))) (fun v => (T _).continuous) hC hw

variable [IsTopologicalGroup Γ]

/-- The whole group leaves the limit laws invariant if the times are asymptotically central. -/
theorem weakLaw_invariant (hmul : ∀ g h, ⇑(T (g * h)) = T g ∘ T h)
    (hμ : ∀ g, MeasurePreserving (T g) (μ : Measure X) (μ : Measure X))
    (hcont : ContinuousTime (fun g => ⇑(T g)) (μ : Measure X)) {d : ℕ → I → Γ}
    (hcentral : ∀ i, AsymptoticallyCentral fun b => d b i) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (g : Γ) (n : ℕ) :
    (weakLaw (fun b i => ⇑(T (d b i))) U μ n).map (amap (T g) n) =
      weakLaw (fun b i => ⇑(T (d b i))) U μ n := by
  have hμ' (h : Γ) : μ.map (T h) = μ := Subtype.ext (hμ h).map_eq
  have hc (b : ℕ) (i : I) : Continuous (T (d b i)) := (T (d b i)).continuous
  have hg (m : ℕ) : Measurable (amap (I := I) (T g) m) :=
    measurable_amap (T g).continuous.measurable m
  induction n with
  | zero =>
    change (μ.map fun (x : X) (_ : Index I 0) => x).map (amap (T g) 0) =
      μ.map fun (x : X) (_ : Index I 0) => x
    rw [map_comp_map μ (hg 0) measurable_const_array]
    change μ.map ((fun (x : X) (_ : Index I 0) => x) ∘ T g) = _
    rw [← map_comp_map μ measurable_const_array (T g).continuous.measurable, hμ' g]
  | succ n ih =>
    refine ext_of_integral_prod fun f => ?_
    let w : Index I (n + 1) → C(X, ℝ) := fun v => (f v).comp ⟨T g, (T g).continuous⟩
    have hP : Continuous fun z : Arr I X (n + 1) => ∏ v, f v (z v) :=
      continuous_finsetProd _ fun v _ => (f v).continuous.comp (continuous_apply v)
    have hQ : Continuous fun z : Arr I X (n + 1) => ∏ v, w v (z v) :=
      continuous_finsetProd _ fun v _ => (w v).continuous.comp (continuous_apply v)
    refine (integral_map_of_stronglyMeasurable (hg (n + 1)) hP.stronglyMeasurable).trans ?_
    change ∫ z, ∏ v, w v (z v)
        ∂(weakLaw (fun b i => ⇑(T (d b i))) U μ (n + 1) : Measure (Arr I X (n + 1))) =
      ∫ z, ∏ v, f v (z v)
        ∂(weakLaw (fun b i => ⇑(T (d b i))) U μ (n + 1) : Measure (Arr I X (n + 1)))
    have hlim := weakLaw_tendsto (fun b i => ⇑(T (d b i))) U μ n
    have tQ := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace hQ hlim
    have tP := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace hP hlim
    have hC : (1 : ℝ) ≤ 1 + ∑ v, ‖w v‖ :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => norm_nonneg _)
    have hw (v : Index I (n + 1)) (x : X) : |w v x| ≤ 1 + ∑ v, ‖w v‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖w v x‖ ≤ ‖w v‖ := (w v).norm_coe_le_norm x
        _ ≤ ∑ v, ‖w v‖ :=
          Finset.single_le_sum (f := fun v => ‖w v‖) (fun v _ => norm_nonneg _)
            (Finset.mem_univ v)
        _ ≤ 1 + ∑ v, ‖w v‖ := le_add_of_nonneg_left zero_le_one
    have hsum : Tendsto (fun b => ∑ v : Index I (n + 1),
        ∫ x, |w v (T (twist g (d b (v 0))) x) - w v x| ∂(μ : Measure X)) U
        (𝓝 (∑ _v : Index I (n + 1), (0 : ℝ))) :=
      tendsto_finsetSum _ fun v _ => (tendsto_integral_abs_sub hcont hμ (w v)).comp
        ((tendsto_twist (hcentral (v 0)) g).mono_left hU)
    have hzero := hsum.const_mul
      ((1 + ∑ v, ‖w v‖) ^ (Finset.univ : Finset (Index I (n + 1))).card)
    rw [Finset.sum_const_zero, mul_zero] at hzero
    exact sub_eq_zero.1 (tendsto_nhds_unique (tQ.sub tP) (squeeze_zero_norm (fun b =>
      abs_integral_firstDuplicate_sub_le hmul hμ g (d b)
        (weakLaw_entry hc (fun b i => hμ' (d b i)) n) ih f w (fun _ _ => rfl) hC hw) hzero))

end Central

section Package
variable {I : Type u} [Fintype I] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  {X : StandardSpace.{u}} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MetrizableSpace X] [BorelSpace X]

/-- The limit laws as `InitialLaws`. The invariance under the group is a hypothesis here; nothing
else is used about how the times `d b i` lie in the group. -/
noncomputable def initialLaws (T : Γ → X ≃ₜ X) (hmul : ∀ g h, ⇑(T (g * h)) = T g ∘ T h)
    (μ : ProbabilityMeasure X) (hcont : ContinuousTime (fun g => ⇑(T g)) (μ : Measure X))
    (d : ℕ → I → Γ) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hinv : ∀ g n, (weakLaw (fun b i => ⇑(T (d b i))) U μ n).map (amap (T g) n) =
      weakLaw (fun b i => ⇑(T (d b i))) U μ n)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun b => (μ : Measure X) (⋂ j : J, T (d b j) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, (μ : Measure X) (s j)))) :
    InitialLaws I X (fun g => (T g).toMeasurableEquiv) where
  law n := (weakLaw (fun b i => ⇑(T (d b i))) U μ n : Measure (Arr I X n))
  probability _ := inferInstance
  time_mul := hmul
  invariant g n := ⟨measurable_amap (T g).continuous.measurable n,
    congrArg ProbabilityMeasure.toMeasure (hinv g n)⟩
  continuous_time := by
    change ContinuousTime (fun g => ⇑(T g))
      ((weakLaw (fun b i => ⇑(T (d b i))) U μ 0 : Measure (Arr I X 0)).map (zeroEquiv I X))
    rw [weakLaw_zero_zeroEquiv]
    exact hcont
  consistent n m i := congrArg ProbabilityMeasure.toMeasure
    (weakLaw_consistent (fun b i => (T (d b i)).continuous) (fun n b i => hinv (d b i) n) n m i)
  proper n J hJ := congrArg ProbabilityMeasure.toMeasure
    (weakLaw_proper (fun b i => (T (d b i)).continuous) J
      (tendsto_planes_zero hU (fun b i => (T (d b i)).continuous) J (hrect J hJ)) n)

end Package

end LimitLaws

variable {I : Type u} [Fintype I] [DecidableEq I]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {X : StandardSpace.{u}} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MetrizableSpace X] [BorelSpace X]

theorem exists_limitLaws (T : Γ → X ≃ₜ X) (hmul : ∀ g h, ⇑(T (g * h)) = T g ∘ T h)
    (μ : ProbabilityMeasure X)
    (hμ : ∀ g, MeasurePreserving (T g) (μ : Measure X) (μ : Measure X))
    (hcont : ContinuousTime (fun g => ⇑(T g)) (μ : Measure X))
    (d : ℕ → I → Γ) (hcentral : ∀ i, AsymptoticallyCentral fun b => d b i)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun b => (μ : Measure X) (⋂ j : J, T (d b j) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, (μ : Measure X) (s j)))) :
    ∃ base : InitialLaws I X (fun g => (T g).toMeasurableEquiv),
      (base.law 0).map (zeroEquiv I X) = (μ : Measure X) ∧
      ∀ (f : I → C(X, ℝ)) (δ : ℝ),
        (∀ b, δ ≤ ∫ x, ∏ i, f i (T (d b i) x) ∂(μ : Measure X)) →
        δ ≤ ∫ y, ∏ i, f i (zeroEquiv I X (plane 0 0 i y)) ∂base.law 1 :=
  ⟨LimitLaws.initialLaws T hmul μ hcont d (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)
      (LimitLaws.weakLaw_invariant hmul hμ hcont hcentral (Ultrafilter.of_le atTop)) hrect,
    LimitLaws.weakLaw_zero_zeroEquiv (fun b i => ⇑(T (d b i))) (Ultrafilter.of atTop) μ,
    fun f δ hδ => LimitLaws.le_integral_weakLaw_one (a := fun b i => ⇑(T (d b i)))
      (U := Ultrafilter.of atTop) (fun b i => (T (d b i)).continuous) f δ hδ⟩

end OAI.Rokhlin.ArrayObjects
