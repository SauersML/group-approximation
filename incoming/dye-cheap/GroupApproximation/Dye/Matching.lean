import GroupApproximation.Dye.Scales
import GroupApproximation.Dye.Walks

/-!
# Matchings of the odometer with a walk

Let `T` follow the walk `w`.  A `φ`-integrable orbit equivalence of the odometer and `T` gives a
`Matching`: a measure-preserving map `F` such that the walk comes from `F x` to `F (x + 1)` in
`β x` steps and from `F x` to `F (x + α x)` in one step, where `φ |α|` and `φ |β|` have finite
integrals.  The transformation `T` itself does not occur any more.

`Matching.measureReal_bad_le`: if `φ` is large at the scale of long intervals of the walk, then `F`
maps most tiles of the odometer into one interval.
-/

open Filter Finset MeasureTheory
open scoped ENNReal NNReal

namespace NoQuantitativeDye

variable {φ : ℝ≥0 → ℝ≥0} {h : ℕ → ℕ}

/-- An orbit equivalence of the odometer with the walk `w`, whose cocycles are `φ`-integrable. -/
structure Matching (φ : ℝ≥0 → ℝ≥0) (w : Walk h) where
  /-- the isomorphism -/
  F : ℤ_[2] → ℤ_[2]
  /-- one step of the walk leads from `F x` to `F (x + α x)` -/
  α : ℤ_[2] → ℤ
  /-- the walk leads from `F x` to `F (x + 1)` in `β x` steps -/
  β : ℤ_[2] → ℤ
  /-- a bound for the integrals -/
  A : ℝ≥0
  measurePreserving_F : MeasurePreserving F haar haar
  measurable_α : Measurable α
  measurable_β : Measurable β
  measurePreserving_next : MeasurePreserving (fun x ↦ x + (α x : ℤ_[2])) haar haar
  injective : ∀ᵐ x ∂haar, ∀ n : ℤ, F (x + n) = F x → n = 0
  rel_succ : ∀ᵐ x ∂haar, w.Rel (β x) (F x) (F (x + 1))
  rel_next : ∀ᵐ x ∂haar, w.Rel 1 (F x) (F (x + α x))
  lintegral_α_le : ∫⁻ x, φ (α x).natAbs ∂haar ≤ A
  lintegral_β_le : ∫⁻ x, φ (β x).natAbs ∂haar ≤ A

/-- The constant inside `φ` does not matter. -/
theorem IsRate.lintegral_lt_top (hφ : IsRate φ) {γ : ℤ_[2] → ℤ} {C : ℝ≥0} (hC : 0 < C)
    (hI : ∫⁻ x, φ ((γ x).natAbs / C) ∂haar < ∞) : ∫⁻ x, φ (γ x).natAbs ∂haar < ∞ := by
  have h1 : ∀ x, (φ (γ x).natAbs : ℝ≥0∞) ≤ (max 1 C : ℝ≥0) * φ ((γ x).natAbs / C) := by
    intro x
    rw [← ENNReal.coe_mul]
    refine ENNReal.coe_le_coe.2 (le_trans (hφ.mono ?_) (hφ.mul_le (le_max_left 1 C) _))
    rw [← mul_div_assoc, le_div_iff₀ hC, mul_comm]
    exact mul_le_mul_left (le_max_right 1 C) _
  refine (lintegral_mono h1).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hI

/-- **An orbit equivalence gives a matching.** -/
theorem exists_matching (hφ : IsRate φ) {w : Walk h} {T : ℤ_[2] ≃ᵐ ℤ_[2]} (hT : w.Follows T)
    (hOE : IntegrablyOrbitEquivalent φ haar odometer haar T) : Nonempty (Matching φ w) := by
  obtain ⟨F, G, α, β, C, hF, hG, hGF, -, hα, hβ, hC, hIα, hIβ⟩ := hOE
  simp only [odometer_zpow] at hα
  have hα' : ∀ᵐ x ∂haar, G (T (F x)) = x + α x := by
    filter_upwards [hα, ae_add_int hGF] with x h1 h2
    rw [h1, h2 (α x)]
  obtain ⟨α₁, hα₁, hαα⟩ := exists_measurable_int
    (f := fun x ↦ G (T (F x))) (g := fun x ↦ x) (γ := α)
    (hG.measurable.comp (T.measurable.comp hF.measurable)) measurable_id hα'
  have hrel : ∀ᵐ x ∂haar, w.Rel (β x) (F x) (F (x + 1)) := by
    filter_upwards [hβ, hF.quasiMeasurePreserving.ae hT.ae_rel_zpow] with x h1 h2
    have h3 : F (x + 1) = (T.toEquiv ^ β x) (F x) := h1
    rw [h3]
    exact h2 (β x)
  obtain ⟨β₁, hβ₁, hββ⟩ := exists_measurable_piecewise
    (fun n : ℤ ↦ {x | w.Rel n (F x) (F (x + 1))})
    (fun n ↦ Walk.measurableSet_rel n hF.measurable
      (hF.measurable.comp (measurePreserving_add 1).measurable))
    (fun n _ ↦ n) (fun _ ↦ measurable_const) fun _ _ _ _ hx ↦ hx.1.exponent_unique hx.2
  have hββ' : ∀ᵐ x ∂haar, β x = β₁ x := hrel.mono fun x hx ↦ (hββ (β x) hx).symm
  have hIα₁ := hφ.lintegral_lt_top hC hIα
  have hIβ₁ := hφ.lintegral_lt_top hC hIβ
  rw [lintegral_congr_ae (hαα.mono fun x hx ↦ by simp only [hx] :
    (fun x ↦ (φ (α x).natAbs : ℝ≥0∞)) =ᵐ[haar] fun x ↦ (φ (α₁ x).natAbs : ℝ≥0∞))] at hIα₁
  rw [lintegral_congr_ae (hββ'.mono fun x hx ↦ by simp only [hx] :
    (fun x ↦ (φ (β x).natAbs : ℝ≥0∞)) =ᵐ[haar] fun x ↦ (φ (β₁ x).natAbs : ℝ≥0∞))] at hIβ₁
  have hnext : (fun x ↦ G (T (F x))) =ᵐ[haar] fun x ↦ x + (α₁ x : ℤ_[2]) := by
    filter_upwards [hα', hαα] with x h1 h2
    rw [h1, h2]
  refine ⟨{
    F := F
    α := α₁
    β := β₁
    A := (∫⁻ x, φ (α₁ x).natAbs ∂haar + ∫⁻ x, φ (β₁ x).natAbs ∂haar).toNNReal
    measurePreserving_F := hF
    measurable_α := hα₁
    measurable_β := hβ₁
    measurePreserving_next := ⟨measurable_id.add
      ((Measurable.of_discrete (f := fun n : ℤ ↦ (n : ℤ_[2]))).comp hα₁),
      (Measure.map_congr hnext.symm).trans
        (hG.comp (hT.measurePreserving.comp hF)).map_eq⟩
    injective := ?_
    rel_succ := ?_
    rel_next := ?_
    lintegral_α_le := ?_
    lintegral_β_le := ?_ }⟩
  · filter_upwards [ae_add_int hGF, hGF] with x h1 h2 n h3
    have h4 := h1 n
    rw [h3, h2] at h4
    have h5 : (n : ℤ_[2]) = 0 := by linear_combination -h4
    exact Int.cast_eq_zero.1 h5
  · filter_upwards [hrel, hββ'] with x h1 h2
    rwa [← h2]
  · filter_upwards [hα, hαα, hF.quasiMeasurePreserving.ae hT.rel] with x h1 h2 h3
    rwa [h1, h2] at h3
  · rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hIα₁.ne, hIβ₁.ne⟩)]
    exact le_self_add
  · rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hIα₁.ne, hIβ₁.ne⟩)]
    exact le_add_self

namespace Matching

variable {w : Walk h} (E : Matching φ w)

/-- The point whose image is the next one of the walk. -/
noncomputable def next (x : ℤ_[2]) : ℤ_[2] := x + (E.α x : ℤ_[2])

theorem measurePreserving_iterate (a : ℕ) : MeasurePreserving (E.next^[a]) haar haar :=
  MeasurePreserving.iterate E.measurePreserving_next a

/-- The matching with `F (x - o)` in place of `F x`. -/
noncomputable def shift (o : ℤ_[2]) : Matching φ w where
  F x := E.F (x + -o)
  α x := E.α (x + -o)
  β x := E.β (x + -o)
  A := E.A
  measurePreserving_F := E.measurePreserving_F.comp (measurePreserving_add (-o))
  measurable_α := E.measurable_α.comp (measurePreserving_add (-o)).measurable
  measurable_β := E.measurable_β.comp (measurePreserving_add (-o)).measurable
  measurePreserving_next := by
    have h1 := (measurePreserving_add o).comp
      (E.measurePreserving_next.comp (measurePreserving_add (-o)))
    have h2 : (fun x ↦ x + (E.α (x + -o) : ℤ_[2])) =
        (fun x ↦ x + o) ∘ (fun x ↦ x + (E.α x : ℤ_[2])) ∘ fun x ↦ x + -o := by
      funext x
      simp only [Function.comp_apply]
      ring
    rw [h2]
    exact h1
  injective := by
    filter_upwards [(measurePreserving_add (-o)).quasiMeasurePreserving.ae E.injective]
      with x h1 n h2
    refine h1 n (Eq.trans (congrArg E.F ?_) h2)
    ring
  rel_succ := by
    filter_upwards [(measurePreserving_add (-o)).quasiMeasurePreserving.ae E.rel_succ] with x h1
    have h2 : x + 1 + -o = x + -o + 1 := by ring
    rw [h2]
    exact h1
  rel_next := by
    filter_upwards [(measurePreserving_add (-o)).quasiMeasurePreserving.ae E.rel_next] with x h1
    have h2 : x + (E.α (x + -o) : ℤ_[2]) + -o = x + -o + (E.α (x + -o) : ℤ_[2]) := by ring
    rw [h2]
    exact h1
  lintegral_α_le := by
    refine le_trans (le_of_eq ?_) E.lintegral_α_le
    exact (measurePreserving_add (-o)).lintegral_comp
      ((Measurable.of_discrete (f := fun n : ℤ ↦ (φ n.natAbs : ℝ≥0∞))).comp E.measurable_α)
  lintegral_β_le := by
    refine le_trans (le_of_eq ?_) E.lintegral_β_le
    exact (measurePreserving_add (-o)).lintegral_comp
      ((Measurable.of_discrete (f := fun n : ℤ ↦ (φ n.natAbs : ℝ≥0∞))).comp E.measurable_β)

/-! ## Good points -/

/-- What holds almost everywhere holds along the whole orbit of `x`. -/
structure Nice (x : ℤ_[2]) : Prop where
  injective : ∀ m n : ℤ, E.F (x + m) = E.F (x + n) → m = n
  rel_succ : ∀ n : ℤ, w.Rel (E.β (x + n)) (E.F (x + n)) (E.F (x + n + 1))
  rel_iterate : ∀ n : ℤ, ∀ a : ℕ, w.Rel a (E.F (x + n)) (E.F (E.next^[a] (x + n)))

theorem ae_nice : ∀ᵐ x ∂haar, E.Nice x := by
  have h1 : ∀ᵐ x ∂haar, ∀ a : ℕ, w.Rel 1 (E.F (E.next^[a] x)) (E.F (E.next^[a + 1] x)) := by
    refine ae_all_iff.2 fun a ↦ ?_
    filter_upwards [(E.measurePreserving_iterate a).quasiMeasurePreserving.ae E.rel_next] with x hx
    rw [Function.iterate_succ_apply']
    exact hx
  have h2 : ∀ᵐ x ∂haar, ∀ a : ℕ, w.Rel a (E.F x) (E.F (E.next^[a] x)) := by
    filter_upwards [h1] with x hx a
    induction a with
    | zero => exact Walk.rel_zero _
    | succ a ih =>
      rw [Nat.cast_succ]
      exact ih.trans (hx a)
  filter_upwards [ae_add_int E.injective, ae_add_int E.rel_succ, ae_add_int h2] with x h3 h4 h5
  refine ⟨fun m n h6 ↦ ?_, h4, h5⟩
  have h7 : x + (n : ℤ_[2]) + ((m - n : ℤ) : ℤ_[2]) = x + m := by
    push_cast
    ring
  have h8 := h3 n (m - n) (by rw [h7, h6])
  omega

variable {E}

theorem Nice.add_int {x : ℤ_[2]} (hx : E.Nice x) (l : ℤ) : E.Nice (x + l) := by
  have h1 : ∀ n : ℤ, x + (l : ℤ_[2]) + n = x + ((l + n : ℤ) : ℤ_[2]) := fun n ↦ by
    push_cast
    ring
  refine ⟨fun m n h2 ↦ ?_, fun n ↦ ?_, fun n a ↦ ?_⟩
  · rw [h1, h1] at h2
    have h3 := hx.injective _ _ h2
    omega
  · rw [h1]
    exact hx.rel_succ _
  · rw [h1]
    exact hx.rel_iterate _ a

/-- The number of steps of the walk along an interval of the odometer. -/
theorem Nice.rel_sum {x : ℤ_[2]} (hx : E.Nice x) (a : ℕ) :
    w.Rel (∑ s ∈ range a, E.β (x + (s : ℕ))) (E.F x) (E.F (x + (a : ℕ))) := by
  induction a with
  | zero =>
    rw [sum_range_zero, Nat.cast_zero, add_zero]
    exact Walk.rel_zero _
  | succ a ih =>
    have h1 := hx.rel_succ (a : ℤ)
    rw [Int.cast_natCast] at h1
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc]
    exact ih.trans h1

theorem natAbs_sum_sub_le (b : ℕ → ℤ) {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) :
    (∑ s ∈ range n, b s - ∑ s ∈ range m, b s).natAbs ≤ ∑ s ∈ range N, (b s).natAbs := by
  have key : ∀ {m n : ℕ}, m ≤ n → n ≤ N →
      (∑ s ∈ range n, b s - ∑ s ∈ range m, b s).natAbs ≤ ∑ s ∈ range N, (b s).natAbs := by
    intro m n hmn hn
    rw [← sum_Ico_eq_sub _ hmn]
    refine (Int.natAbs_sum_le _ _).trans (sum_le_sum_of_subset fun s hs ↦ ?_)
    rw [mem_range]
    exact (mem_Ico.1 hs).2.trans_le hn
  rcases le_total m n with hmn | hmn
  · exact key hmn hn
  · rw [← Int.natAbs_neg, neg_sub]
    exact key hmn hm

/-! ## Tiles that stay together -/

variable (E)

/-- The points whose tile of size `2 ^ U` is not mapped into one interval of length `2 ^ m` of a
block of level `j`. -/
def Bad (U m j : ℕ) : Set ℤ_[2] :=
  {x | ∃ q < 2 ^ U, ¬ (AgreeFrom (h j) (E.F x) (E.F (base U x + (q : ℕ))) ∧
    w.p j (E.F (base U x + (q : ℕ))) / 2 ^ m = w.p j (E.F x) / 2 ^ m)}

theorem measurableSet_bad (U m j : ℕ) : MeasurableSet (E.Bad U m j) := by
  have h1 : ∀ q : ℕ, Measurable fun x ↦ E.F (base U x + (q : ℕ)) := fun q ↦
    E.measurePreserving_F.measurable.comp
      ((measurePreserving_add (q : ℤ_[2])).measurable.comp (measurable_base U))
  have h2 : E.Bad U m j = ⋃ q, ⋃ (_ : q < 2 ^ U),
      ({x | AgreeFrom (h j) (E.F x) (E.F (base U x + (q : ℕ)))} ∩
        {x | w.p j (E.F (base U x + (q : ℕ))) / 2 ^ m = w.p j (E.F x) / 2 ^ m})ᶜ := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    exact Iff.rfl
  rw [h2]
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
    ((measurableSet_agreeFrom _ E.measurePreserving_F.measurable (h1 q)).inter ?_).compl
  have h3 : ∀ {f : ℤ_[2] → ℤ_[2]}, Measurable f → Measurable fun x ↦ w.p j (f x) / 2 ^ m :=
    fun hf ↦ (Measurable.of_discrete (f := fun v : ℕ ↦ v / 2 ^ m)).comp
      ((w.measurable_p j).comp hf)
  exact measurableSet_eq_fun (h3 (h1 q)) (h3 E.measurePreserving_F.measurable)

/-- The place in an interval of length `2 ^ m` is uniformly distributed. -/
theorem measureReal_mod_mem_le {j m : ℕ} (hm : m ≤ h j) (R : Finset ℕ) :
    haar.real {x | w.p j (E.F x) % 2 ^ m ∈ R} ≤ #R * (1 / 2) ^ m := by
  classical
  let A : Finset ℕ := {v ∈ range (2 ^ h j) | v % 2 ^ m ∈ R}
  have hA : #A ≤ #R * 2 ^ (h j - m) := by
    rw [← card_range (2 ^ (h j - m)), ← card_product]
    refine card_le_card_of_injOn (fun v ↦ (v % 2 ^ m, v / 2 ^ m)) (fun v hv ↦ ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hv
      refine mem_product.2 ⟨h2, mem_range.2 (Nat.div_lt_of_lt_mul ?_)⟩
      rw [← pow_add, Nat.add_sub_cancel' hm]
      exact mem_range.1 h1
    · intro v _ v' _ hvv
      have h1 := congrArg Prod.fst hvv
      have h2 := congrArg Prod.snd hvv
      simp only at h1 h2
      rw [← Nat.div_add_mod v (2 ^ m), ← Nat.div_add_mod v' (2 ^ m), h1, h2]
  have h1 : haar.real {x | w.p j (E.F x) % 2 ^ m ∈ R} = haar.real {z | w.p j z ∈ A} := by
    have h2 : {x | w.p j (E.F x) % 2 ^ m ∈ R} = E.F ⁻¹' {z | w.p j z ∈ A} := by
      ext x
      simp only [A, Set.mem_preimage, Set.mem_setOf_eq, mem_filter, mem_range, w.p_lt, true_and]
    rw [h2]
    exact E.measurePreserving_F.measureReal_preimage
      (w.measurable_p j (MeasurableSet.of_discrete (s := {v : ℕ | v ∈ A}))).nullMeasurableSet
  rw [h1]
  refine (w.measureReal_p_mem_le j A).trans ?_
  have h3 : ((#A : ℕ) : ℝ) ≤ #R * 2 ^ (h j - m) := by exact_mod_cast hA
  calc (#A : ℝ) * (1 / 2) ^ h j ≤ #R * 2 ^ (h j - m) * (1 / 2) ^ h j :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = #R * (1 / 2) ^ m * (2 ^ (h j - m) * (1 / 2) ^ (h j - m)) := by
        rw [show (1 / 2 : ℝ) ^ h j = (1 / 2) ^ m * (1 / 2) ^ (h j - m) by
          rw [← pow_add, Nat.add_sub_cancel' hm]]
        ring
    _ = #R * (1 / 2) ^ m := by
        rw [← mul_pow, mul_one_div_cancel (two_ne_zero' ℝ), one_pow, mul_one]

/-- The interval of `2 ^ U` steps to both sides of `x` is seldom expensive. -/
theorem measureReal_expensive_le {U n : ℕ} {y : ℝ≥0} (hy : 2 ^ (n + U) ≤ y) :
    haar.real {x | y ≤ ∑ s ∈ range (2 * 2 ^ U), φ (E.β (x + -(2 ^ U : ℕ) + (s : ℕ))).natAbs} ≤
      2 * E.A * (1 / 2) ^ n := by
  have hg : Measurable fun x ↦ (φ (E.β x).natAbs : ℝ≥0∞) :=
    (Measurable.of_discrete (f := fun n : ℤ ↦ (φ n.natAbs : ℝ≥0∞))).comp E.measurable_β
  have hgs : ∀ s : ℕ, MeasurePreserving
      (fun x : ℤ_[2] ↦ x + -((2 ^ U : ℕ) : ℤ_[2]) + (s : ℕ)) haar haar := fun s ↦
    (measurePreserving_add (s : ℤ_[2])).comp (measurePreserving_add (-((2 ^ U : ℕ) : ℤ_[2])))
  have hm : ∀ s ∈ range (2 * 2 ^ U), Measurable fun x : ℤ_[2] ↦
      (φ (E.β (x + -(2 ^ U : ℕ) + (s : ℕ))).natAbs : ℝ≥0∞) := fun s _ ↦
    hg.comp (hgs s).measurable
  have h1 : ∫⁻ x, ∑ s ∈ range (2 * 2 ^ U),
      (φ (E.β (x + -(2 ^ U : ℕ) + (s : ℕ))).natAbs : ℝ≥0∞) ∂haar ≤
        ((2 * 2 ^ U * E.A : ℝ≥0) : ℝ≥0∞) := by
    rw [lintegral_finsetSum _ hm]
    refine (sum_le_sum fun s _ ↦ ((hgs s).lintegral_comp hg).le.trans E.lintegral_β_le).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  have h2 := mul_meas_ge_le_lintegral (μ := haar)
    (Finset.measurable_sum (range (2 * 2 ^ U)) hm) (y : ℝ≥0∞)
  have h3 : (y : ℝ≥0∞) * haar {x | y ≤ ∑ s ∈ range (2 * 2 ^ U),
      φ (E.β (x + -(2 ^ U : ℕ) + (s : ℕ))).natAbs} ≤ ((2 * 2 ^ U * E.A : ℝ≥0) : ℝ≥0∞) := by
    refine le_trans (mul_le_mul_right (measure_mono fun x hx ↦ ?_) _) (h2.trans h1)
    have hx' : y ≤ ∑ s ∈ range (2 * 2 ^ U),
      φ (E.β (x + -(2 ^ U : ℕ) + (s : ℕ))).natAbs := hx
    change (y : ℝ≥0∞) ≤ ∑ s ∈ range (2 * 2 ^ U),
      (φ (E.β (x + -(2 ^ U : ℕ) + (s : ℕ))).natAbs : ℝ≥0∞)
    exact_mod_cast hx'
  have h4 := ENNReal.toReal_mono ENNReal.coe_ne_top h3
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, ← measureReal_def] at h4
  have h5 : (2 : ℝ) ^ (n + U) ≤ y := by exact_mod_cast hy
  have h0 := measureReal_nonneg (μ := haar) (s := {x | y ≤ ∑ s ∈ range (2 * 2 ^ U),
    φ (E.β (x + -(2 ^ U : ℕ) + (s : ℕ))).natAbs})
  generalize haar.real {x | y ≤ ∑ s ∈ range (2 * 2 ^ U),
    φ (E.β (x + -(2 ^ U : ℕ) + (s : ℕ))).natAbs} = ρ at h0 h4 ⊢
  have h6 := (mul_le_mul_of_nonneg_right h5 h0).trans h4
  push_cast at h6
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h7 : (0 : ℝ) < 2 ^ U := by positivity
  refine le_of_mul_le_mul_left (h6.trans_eq' ?_ |>.trans_eq ?_) h7
  · rw [pow_add]
    ring
  · ring

/-- **Most tiles stay together.**  The tiles of size `2 ^ U` are mapped into intervals of length
`2 ^ m`, up to a set of measure `(2 A + 2) / 2 ^ n`, if `φ (2 ^ (m - n)) ≥ 2 ^ (n + U)`. -/
theorem measureReal_bad_le (hφ : IsRate φ) {U m n j : ℕ} (hm : m ≤ h j) (hn : n ≤ m)
    (hU : 2 ^ (n + U) ≤ φ (2 ^ (m - n))) :
    haar.real (E.Bad U m j) ≤ (2 * E.A + 2) * (1 / 2) ^ n := by
  classical
  set D := 2 ^ (m - n) with hD
  let R : Finset ℕ := range D ∪ Ico (2 ^ m - D) (2 ^ m)
  have hDm : D ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (Nat.sub_le m n)
  have hR : #R ≤ 2 * D := by
    refine (card_union_le _ _).trans ?_
    rw [card_range, Nat.card_Ico]
    omega
  have h1 := E.measureReal_mod_mem_le hm R
  have h2 : (#R : ℝ) * (1 / 2) ^ m ≤ 2 * (1 / 2) ^ n := by
    have h3 : (#R : ℝ) ≤ 2 * 2 ^ (m - n) := by
      rw [hD] at hR
      exact_mod_cast hR
    calc (#R : ℝ) * (1 / 2) ^ m ≤ 2 * 2 ^ (m - n) * (1 / 2) ^ m :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 2 * (1 / 2) ^ n * (2 ^ (m - n) * (1 / 2) ^ (m - n)) := by
          rw [show (1 / 2 : ℝ) ^ m = (1 / 2) ^ n * (1 / 2) ^ (m - n) by
            rw [← pow_add, Nat.add_sub_cancel' hn]]
          ring
      _ = 2 * (1 / 2) ^ n := by
          rw [← mul_pow, mul_one_div_cancel (two_ne_zero' ℝ), one_pow, mul_one]
  have h3 := E.measureReal_expensive_le (n := n) (U := U) hU
  set B₁ : Set ℤ_[2] := {x | φ (2 ^ (m - n)) ≤
    ∑ s ∈ range (2 * 2 ^ U), φ (E.β (x + -(2 ^ U : ℕ) + (s : ℕ))).natAbs}
  have h4 : ∀ᵐ x ∂haar, x ∈ E.Bad U m j → x ∈ B₁ ∪ {x | w.p j (E.F x) % 2 ^ m ∈ R} := by
    filter_upwards [E.ae_nice] with x hx hbad
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨h5, h6⟩ := hcon
    obtain ⟨q, hq, h7⟩ := hbad
    refine h7 ?_
    -- the walk needs less than `D` steps from `F x` to the image of the point `q` of the tile
    obtain ⟨l, hl, hrel⟩ : ∃ l : ℤ, l.natAbs < D ∧
        w.Rel l (E.F x) (E.F (base U x + (q : ℕ))) := by
      have hx0 := hx.add_int (-(2 ^ U : ℕ))
      have h8 := pos_lt U x
      have h9 := hx0.rel_sum (2 ^ U)
      have h10 := hx0.rel_sum (2 ^ U - pos U x + q)
      have h11 : x + ((-(2 ^ U : ℕ) : ℤ) : ℤ_[2]) + ((2 ^ U : ℕ) : ℤ_[2]) = x := by
        push_cast
        ring
      have h12 : x + ((-(2 ^ U : ℕ) : ℤ) : ℤ_[2]) + ((2 ^ U - pos U x + q : ℕ) : ℤ_[2]) =
          base U x + (q : ℕ) := by
        unfold base
        rw [Nat.cast_add, Nat.cast_sub h8.le]
        push_cast
        ring
      rw [h11] at h9
      rw [h12] at h10
      refine ⟨_, ?_, h9.symm.trans h10⟩
      rw [neg_add_eq_sub]
      have h13 := natAbs_sum_sub_le
        (fun s : ℕ ↦ E.β (x + ((-(2 ^ U : ℕ) : ℤ) : ℤ_[2]) + (s : ℕ)))
        (m := 2 ^ U) (n := 2 ^ U - pos U x + q) (N := 2 * 2 ^ U) (by omega) (by omega)
      refine h13.trans_lt ?_
      by_contra h14
      refine h5 ?_
      change φ (2 ^ (m - n)) ≤ _
      have h15 : (2 ^ (m - n) : ℝ≥0) ≤ ∑ s ∈ range (2 * 2 ^ U),
          ((E.β (x + -(2 ^ U : ℕ) + (s : ℕ))).natAbs : ℝ≥0) := by
        have h16 := not_lt.1 h14
        rw [hD, Int.cast_neg, Int.cast_natCast] at h16
        exact_mod_cast h16
      exact (hφ.mono h15).trans (hφ.sum_le _ _)
    -- and `F x` is not that near to an end of its interval
    have h8 : D ≤ w.p j (E.F x) % 2 ^ m ∧ w.p j (E.F x) % 2 ^ m < 2 ^ m - D := by
      have h9 := Nat.mod_lt (w.p j (E.F x)) (Nat.two_pow_pos m)
      have h10 : w.p j (E.F x) % 2 ^ m ∉ R := h6
      simp only [R, mem_union, mem_range, mem_Ico, not_or, not_and, not_lt] at h10
      omega
    have h9 := Nat.div_add_mod (w.p j (E.F x)) (2 ^ m)
    have h10 : 2 ^ m * (w.p j (E.F x) / 2 ^ m) + 2 ^ m ≤ 2 ^ h j := by
      have h11 : w.p j (E.F x) / 2 ^ m < 2 ^ (h j - m) := by
        refine Nat.div_lt_of_lt_mul ?_
        rw [← pow_add, Nat.add_sub_cancel' hm]
        exact w.p_lt j _
      have h12 := Nat.mul_le_mul_left (2 ^ m) h11
      rwa [← pow_add, Nat.add_sub_cancel' hm, Nat.mul_succ] at h12
    obtain ⟨z', h11, h12, h13⟩ := Walk.exists_rel_of_lt (w := w) (i := j) (z := E.F x) (n := l)
      (by omega) (by
        have h14 : ((2 ^ h j : ℕ) : ℤ) = 2 ^ h j := by push_cast; rfl
        rw [← h14]
        omega)
    rw [hrel.unique h13]
    refine ⟨h11, ?_⟩
    generalize w.p j (E.F x) % 2 ^ m = r at h8 h9
    have h14 : w.p j z' = 2 ^ m * (w.p j (E.F x) / 2 ^ m) + ((r : ℤ) + l).toNat := by omega
    have h15 : ((r : ℤ) + l).toNat < 2 ^ m := by omega
    rw [h14, Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt h15, add_zero]
  calc haar.real (E.Bad U m j) ≤ haar.real (B₁ ∪ {x | w.p j (E.F x) % 2 ^ m ∈ R}) :=
        measureReal_le_of_ae h4
    _ ≤ haar.real B₁ + haar.real {x | w.p j (E.F x) % 2 ^ m ∈ R} := measureReal_union_le _ _
    _ ≤ 2 * E.A * (1 / 2) ^ n + 2 * (1 / 2) ^ n := add_le_add h3 (h1.trans h2)
    _ = (2 * E.A + 2) * (1 / 2) ^ n := by ring

end Matching

end NoQuantitativeDye
