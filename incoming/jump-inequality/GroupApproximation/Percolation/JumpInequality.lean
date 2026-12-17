import Mathlib

/-!
# Randomness is paid for by jumps

Finitely many edges open at independent exponential times.  For every real function `f` of the
set of open edges, the variance of `f`, integrated over the logarithm of time, is at most the mean
of the sum of the squares of the jumps of `f`.

* `Percolation.efron_stein`: the inequality of Efron and Stein for finitely many independent
  edges, each open with its own probability.
* `Percolation.lintegral_variance_le_sum_sq_jumps`: the inequality for the process in time.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GroupApproximation.Percolation

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ### Finitely many independent edges -/

/-- The probability that exactly the edges of `S` are open, if the edge `e` is open with
probability `q e`, independently of the others. -/
def weight (q : E → ℝ) (S : Finset E) : ℝ := (∏ e ∈ S, q e) * ∏ e ∈ Sᶜ, (1 - q e)

/-- The mean of `h` over the set of open edges. -/
def mean (q : E → ℝ) (h : Finset E → ℝ) : ℝ := ∑ S : Finset E, weight q S * h S

/-- The change of `h` when the edge `e` is switched from closed to open. -/
def diff (e : E) (h : Finset E → ℝ) (S : Finset E) : ℝ := h (insert e S) - h (S.erase e)

/-- The mean of `h` over the state of the edge `e` alone. -/
def avg (q : E → ℝ) (e : E) (h : Finset E → ℝ) (S : Finset E) : ℝ :=
  q e * h (insert e S) + (1 - q e) * h (S.erase e)

lemma sum_weight (q : E → ℝ) : ∑ S : Finset E, weight q S = 1 := by
  have h := Finset.prod_add q (fun e => 1 - q e) (Finset.univ : Finset E)
  have h1 : ∏ e : E, (q e + (1 - q e)) = 1 := Finset.prod_eq_one fun e _ => by ring
  rw [h1, Finset.powerset_univ] at h
  rw [h]
  exact Finset.sum_congr rfl fun S _ => by rw [weight, Finset.compl_eq_univ_sdiff]

lemma weight_nonneg {q : E → ℝ} (h0 : ∀ e, 0 ≤ q e) (h1 : ∀ e, q e ≤ 1) (S : Finset E) :
    0 ≤ weight q S :=
  mul_nonneg (Finset.prod_nonneg fun e _ => h0 e)
    (Finset.prod_nonneg fun e _ => sub_nonneg.2 (h1 e))

lemma mean_nonneg {q : E → ℝ} (h0 : ∀ e, 0 ≤ q e) (h1 : ∀ e, q e ≤ 1) {h : Finset E → ℝ}
    (hh : ∀ S, 0 ≤ h S) : 0 ≤ mean q h :=
  Finset.sum_nonneg fun S _ => mul_nonneg (weight_nonneg h0 h1 S) (hh S)

lemma mean_const (q : E → ℝ) (c : ℝ) : mean q (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, sum_weight, one_mul]

lemma mean_comb (q : E → ℝ) (a b : ℝ) (g h : Finset E → ℝ) :
    mean q (fun S => a * g S + b * h S) = a * mean q g + b * mean q h := by
  rw [mean, mean, mean, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

lemma sum_split (e : E) (F : Finset E → ℝ) :
    ∑ S : Finset E, F S
      = ∑ T ∈ ((Finset.univ : Finset E).erase e).powerset, (F T + F (insert e T)) := by
  have h := Finset.sum_powerset_insert (Finset.notMem_erase e (Finset.univ : Finset E)) F
  rw [Finset.insert_erase (Finset.mem_univ e), Finset.powerset_univ] at h
  rw [h, Finset.sum_add_distrib]

lemma weight_insert (q : E → ℝ) {e : E} {T : Finset E} (he : e ∉ T) :
    weight q (insert e T) = q e * ((∏ x ∈ T, q x) * ∏ x ∈ (insert e T)ᶜ, (1 - q x)) := by
  rw [weight, Finset.prod_insert he]
  ring

lemma weight_of_notMem (q : E → ℝ) {e : E} {T : Finset E} (he : e ∉ T) :
    weight q T = (1 - q e) * ((∏ x ∈ T, q x) * ∏ x ∈ (insert e T)ᶜ, (1 - q x)) := by
  have h : Tᶜ = insert e (insert e T)ᶜ := by
    ext x
    by_cases hx : x = e
    · subst hx
      simp [he]
    · simp [hx]
  have h' : e ∉ (insert e T)ᶜ := by simp
  rw [weight, h, Finset.prod_insert h']
  ring

/-- The state of one edge can be averaged first. -/
lemma mean_avg (q : E → ℝ) (e : E) (h : Finset E → ℝ) : mean q (avg q e h) = mean q h := by
  rw [mean, mean, sum_split e (fun S => weight q S * avg q e h S),
    sum_split e (fun S => weight q S * h S)]
  refine Finset.sum_congr rfl fun T hT => ?_
  have he : e ∉ T := fun h' => Finset.notMem_erase e _ (Finset.mem_powerset.1 hT h')
  have h1 : insert e (insert e T) = insert e T := Finset.insert_idem e T
  have h2 : (insert e T).erase e = T := Finset.erase_insert he
  have h3 : T.erase e = T := Finset.erase_eq_of_notMem he
  simp only [avg, h1, h2, h3]
  rw [weight_insert q he, weight_of_notMem q he]
  ring

lemma mean_sq (q : E → ℝ) (e : E) (h : Finset E → ℝ) :
    mean q (fun S => h S ^ 2)
      = mean q (fun S => avg q e h S ^ 2)
        + q e * (1 - q e) * mean q (fun S => diff e h S ^ 2) := by
  rw [← mean_avg q e (fun S => h S ^ 2)]
  have h1 := mean_comb q 1 (q e * (1 - q e)) (fun S => avg q e h S ^ 2) (fun S => diff e h S ^ 2)
  rw [one_mul] at h1
  rw [← h1]
  congr 1
  funext S
  simp only [avg, diff]
  ring

lemma mean_avg_sq_le {q : E → ℝ} (h0 : ∀ e, 0 ≤ q e) (h1 : ∀ e, q e ≤ 1) (e : E)
    (h : Finset E → ℝ) :
    mean q (fun S => avg q e h S ^ 2) ≤ mean q (fun S => h S ^ 2) := by
  rw [mean_sq q e h]
  have h2 : 0 ≤ q e * (1 - q e) * mean q (fun S => diff e h S ^ 2) :=
    mul_nonneg (mul_nonneg (h0 e) (sub_nonneg.2 (h1 e))) (mean_nonneg h0 h1 fun S => sq_nonneg _)
  linarith

omit [Fintype E] in
lemma diff_avg (q : E → ℝ) {e e' : E} (hne : e' ≠ e) (h : Finset E → ℝ) :
    diff e' (avg q e h) = avg q e (diff e' h) := by
  funext S
  have h1 : insert e (insert e' S) = insert e' (insert e S) := Finset.insert_comm e e' S
  have h2 : (insert e' S).erase e = insert e' (S.erase e) := Finset.erase_insert_of_ne hne
  have h3 : insert e (S.erase e') = (insert e S).erase e' :=
    (Finset.erase_insert_of_ne hne.symm).symm
  have h4 : (S.erase e').erase e = (S.erase e).erase e' := Finset.erase_right_comm
  simp only [diff, avg, h1, h2, h3, h4]
  ring

lemma efron_stein_aux {q : E → ℝ} (h0 : ∀ e, 0 ≤ q e) (h1 : ∀ e, q e ≤ 1) (A : Finset E) :
    ∀ h : Finset E → ℝ, (∀ S, h S = h (S ∩ A)) →
      mean q (fun S => h S ^ 2) - mean q h ^ 2
        ≤ ∑ e ∈ A, q e * (1 - q e) * mean q (fun S => diff e h S ^ 2) := by
  induction A using Finset.induction_on with
  | empty =>
    intro h hh
    have hc : h = fun _ => h ∅ := by
      funext S
      rw [hh S, Finset.inter_empty]
    rw [hc, mean_const, mean_const, Finset.sum_empty, sub_self]
  | insert e A he ih =>
    intro h hh
    have hdep : ∀ S, avg q e h S = avg q e h (S ∩ A) := by
      intro S
      have e1 : h (insert e S) = h (insert e (S ∩ A)) := by
        rw [hh (insert e S), hh (insert e (S ∩ A))]
        congr 1
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        tauto
      have e2 : h (S.erase e) = h ((S ∩ A).erase e) := by
        rw [hh (S.erase e), hh ((S ∩ A).erase e)]
        congr 1
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [avg, avg, e1, e2]
    have h2 := ih (avg q e h) hdep
    rw [mean_avg] at h2
    have h3 : ∑ e' ∈ A, q e' * (1 - q e') * mean q (fun S => diff e' (avg q e h) S ^ 2)
        ≤ ∑ e' ∈ A, q e' * (1 - q e') * mean q (fun S => diff e' h S ^ 2) := by
      refine Finset.sum_le_sum fun e' he' => ?_
      have hne : e' ≠ e := fun h' => he (h' ▸ he')
      rw [diff_avg q hne h]
      exact mul_le_mul_of_nonneg_left (mean_avg_sq_le h0 h1 e (diff e' h))
        (mul_nonneg (h0 e') (sub_nonneg.2 (h1 e')))
    rw [Finset.sum_insert he, mean_sq q e h]
    linarith

/-- **The inequality of Efron and Stein** for finitely many independent edges. -/
theorem efron_stein {q : E → ℝ} (h0 : ∀ e, 0 ≤ q e) (h1 : ∀ e, q e ≤ 1) (h : Finset E → ℝ) :
    mean q (fun S => h S ^ 2) - mean q h ^ 2
      ≤ ∑ e, q e * (1 - q e) * mean q (fun S => diff e h S ^ 2) :=
  efron_stein_aux h0 h1 Finset.univ h fun S => by rw [Finset.inter_univ]

/-! ### Edges that open at random times -/

/-- The edges that are open at time `t`, if the edge `e` opens at time `τ e`. -/
noncomputable def openAt (τ : E → ℝ) (t : ℝ) : Finset E := Finset.univ.filter fun e => τ e ≤ t

/-- The edges that are open just before time `t`. -/
noncomputable def openBefore (τ : E → ℝ) (t : ℝ) : Finset E :=
  Finset.univ.filter fun e => τ e < t

/-- Independent exponential opening times; the edge `e` has the rate `w e`. -/
noncomputable def clocks (w : E → ℝ) : Measure (E → ℝ) := Measure.pi fun e => expMeasure (w e)

/-- The sum of the squares of the jumps of `f` along the process.  At its opening time `τ e` the
edge `e` changes the set of open edges from `openBefore τ (τ e)` to `openAt τ (τ e)`. -/
noncomputable def sumSqJumps (f : Finset E → ℝ) (τ : E → ℝ) : ℝ :=
  ∑ e, (f (openAt τ (τ e)) - f (openBefore τ (τ e))) ^ 2

lemma measurable_comp_filter {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (g : Finset E → β) (p : Ω → E → Prop) [∀ x, DecidablePred (p x)]
    (hp : ∀ e, MeasurableSet {x | p x e}) :
    Measurable fun x => g (Finset.univ.filter (p x)) := by
  letI : MeasurableSpace (Finset E) := ⊤
  have h1 : Measurable fun x => Finset.univ.filter (p x) := by
    refine measurable_to_countable' fun S => ?_
    have h2 : (fun x => Finset.univ.filter (p x)) ⁻¹' {S} = ⋂ e, {x | p x e ↔ e ∈ S} := by
      ext x
      simp [Finset.ext_iff]
    rw [h2]
    refine MeasurableSet.iInter fun e => ?_
    by_cases he : e ∈ S
    · have h3 : {x | p x e ↔ e ∈ S} = {x | p x e} := by
        ext x
        simp [he]
      rw [h3]
      exact hp e
    · have h3 : {x | p x e ↔ e ∈ S} = {x | p x e}ᶜ := by
        ext x
        simp [he]
      rw [h3]
      exact (hp e).compl
  exact measurable_from_top.comp h1

omit [DecidableEq E] in
lemma abs_le_sum (g : Finset E → ℝ) (S : Finset E) : |g S| ≤ ∑ T : Finset E, |g T| :=
  Finset.single_le_sum (f := fun T => |g T|) (fun T _ => abs_nonneg (g T)) (Finset.mem_univ S)

section Product

variable (ν : E → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]

lemma measurable_openAt (g : Finset E → ℝ) (t : ℝ) :
    Measurable fun τ : E → ℝ => g (openAt τ t) :=
  measurable_comp_filter g (fun (τ : E → ℝ) e => τ e ≤ t)
    fun e => measurableSet_le (measurable_pi_apply e) measurable_const

lemma integrable_openAt (g : Finset E → ℝ) (t : ℝ) :
    Integrable (fun τ => g (openAt τ t)) (Measure.pi ν) :=
  Integrable.of_bound (measurable_openAt g t).aestronglyMeasurable (∑ T : Finset E, |g T|)
    (Filter.Eventually.of_forall fun τ => by
      rw [Real.norm_eq_abs]
      exact abs_le_sum g _)

lemma prod_ite_eq_weight (q : E → ℝ) (S : Finset E) :
    ∏ e, (if e ∈ S then q e else 1 - q e) = weight q S := by
  rw [weight, Finset.prod_ite]
  congr 1
  · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

lemma measureReal_openAt_eq (t : ℝ) (S : Finset E) :
    (Measure.pi ν).real {τ | openAt τ t = S} = weight (fun e => (ν e).real (Iic t)) S := by
  have h1 : {τ : E → ℝ | openAt τ t = S}
      = Set.univ.pi fun e => if e ∈ S then Iic t else Ioi t := by
    ext τ
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, openAt,
      Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun e => ?_
    by_cases he : e ∈ S
    · simp [he]
    · simp [he]
  rw [h1, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, ← prod_ite_eq_weight]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ S
  · simp only [he, if_true, measureReal_def]
  · simp only [he, if_false]
    rw [← Set.compl_Iic, ← measureReal_def, probReal_compl_eq_one_sub measurableSet_Iic]

/-- The mean of a function of the open edges at one time is a finite sum. -/
lemma integral_openAt (g : Finset E → ℝ) (t : ℝ) :
    ∫ τ, g (openAt τ t) ∂Measure.pi ν = mean (fun e => (ν e).real (Iic t)) g := by
  have hm : ∀ S : Finset E, MeasurableSet {τ : E → ℝ | openAt τ t = S} := by
    intro S
    have h2 := measurable_openAt (fun T => if T = S then (1 : ℝ) else 0) t
    have h3 : {τ : E → ℝ | openAt τ t = S}
        = (fun τ : E → ℝ => if openAt τ t = S then (1 : ℝ) else 0) ⁻¹' {1} := by
      ext τ
      simp
    rw [h3]
    exact h2 (measurableSet_singleton 1)
  have h1 : ∀ τ : E → ℝ, g (openAt τ t)
      = ∑ S : Finset E, Set.indicator {τ : E → ℝ | openAt τ t = S} (fun _ => g S) τ := by
    intro τ
    rw [Finset.sum_eq_single (openAt τ t)]
    · simp
    · intro S _ hS
      exact Set.indicator_of_notMem (fun h' => hS (Set.mem_setOf_eq ▸ h').symm) _
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  simp_rw [h1]
  rw [integral_finsetSum _ fun S _ => (integrable_const (g S)).indicator (hm S), mean]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_indicator_const _ (hm S), smul_eq_mul, measureReal_openAt_eq]

lemma variance_openAt (g : Finset E → ℝ) (t : ℝ) :
    variance (fun τ => g (openAt τ t)) (Measure.pi ν)
      = mean (fun e => (ν e).real (Iic t)) (fun S => g S ^ 2)
        - mean (fun e => (ν e).real (Iic t)) g ^ 2 := by
  have h1 : MemLp (fun τ => g (openAt τ t)) 2 (Measure.pi ν) :=
    MemLp.of_bound (measurable_openAt g t).aestronglyMeasurable (∑ T : Finset E, |g T|)
      (Filter.Eventually.of_forall fun τ => by
        rw [Real.norm_eq_abs]
        exact abs_le_sum g _)
  rw [variance_eq_sub h1, ← integral_openAt ν g t, ← integral_openAt ν (fun S => g S ^ 2) t]
  rfl

/-- One coordinate of a product measure can be drawn anew. -/
lemma lintegral_update (e : E) {F : (E → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ τ, F τ ∂Measure.pi ν
      = ∫⁻ τ, ∫⁻ u, F (Function.update τ e u) ∂ν e ∂Measure.pi ν := by
  have h1 : (∫⋯∫⁻_{e}, F ∂ν) = ∫⋯∫⁻_{e}, (∫⋯∫⁻_{e}, F ∂ν) ∂ν := by
    rw [lmarginal_singleton (μ := ν) (∫⋯∫⁻_{e}, F ∂ν) e]
    funext x
    simp_rw [lmarginal_update_of_mem (μ := ν) (Finset.mem_singleton_self e) F x]
    rw [lintegral_const, measure_univ, mul_one]
  rw [lintegral_eq_of_lmarginal_eq {e} hF (hF.lmarginal ν) h1, lmarginal_singleton]

lemma openAt_update (τ : E → ℝ) (e : E) (u : ℝ) :
    openAt (Function.update τ e u) u = insert e (openAt τ u) := by
  ext x
  by_cases hx : x = e
  · subst hx
    simp [openAt]
  · simp [openAt, hx]

lemma openBefore_update (τ : E → ℝ) (e : E) (u : ℝ) :
    openBefore (Function.update τ e u) u = (openBefore τ u).erase e := by
  ext x
  by_cases hx : x = e
  · subst hx
    simp [openBefore]
  · simp [openBefore, hx]

/-- The mean squared jump at the opening of `e`: the opening time of `e` is drawn first. -/
lemma lintegral_jump [∀ e, NullSingletonClass (ν e)] (f : Finset E → ℝ) (e : E) :
    ∫⁻ τ, ENNReal.ofReal ((f (openAt τ (τ e)) - f (openBefore τ (τ e))) ^ 2) ∂Measure.pi ν
      = ∫⁻ u, ENNReal.ofReal
          (mean (fun e' => (ν e').real (Iic u)) (fun S => diff e f S ^ 2)) ∂ν e := by
  have hF : Measurable fun τ : E → ℝ =>
      ENNReal.ofReal ((f (openAt τ (τ e)) - f (openBefore τ (τ e))) ^ 2) := by
    refine ENNReal.measurable_ofReal.comp (((?_ : Measurable _).sub ?_).pow_const 2)
    · exact measurable_comp_filter f (fun (τ : E → ℝ) e' => τ e' ≤ τ e)
        fun e' => measurableSet_le (measurable_pi_apply e') (measurable_pi_apply e)
    · exact measurable_comp_filter f (fun (τ : E → ℝ) e' => τ e' < τ e)
        fun e' => measurableSet_lt (measurable_pi_apply e') (measurable_pi_apply e)
  rw [lintegral_update ν e hF]
  simp only [Function.update_self, openAt_update, openBefore_update]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun u => ?_
    have h1 : ∀ᵐ τ ∂Measure.pi ν, openBefore τ u = openAt τ u := by
      have h2 : ∀ᵐ τ ∂Measure.pi ν, ∀ e' : E, τ e' ≠ u :=
        ae_all_iff.2 fun e' => Measure.ae_eval_ne ν e' u
      filter_upwards [h2] with τ hτ
      ext x
      simp only [openBefore, openAt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' (hτ x)⟩
    have h3 : ∫⁻ τ, ENNReal.ofReal
          ((f (insert e (openAt τ u)) - f ((openBefore τ u).erase e)) ^ 2) ∂Measure.pi ν
        = ∫⁻ τ, ENNReal.ofReal (diff e f (openAt τ u) ^ 2) ∂Measure.pi ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [h1] with τ hτ
      rw [hτ, diff]
    rw [h3, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_openAt ν (fun S => diff e f S ^ 2) u)
      (Filter.Eventually.of_forall fun τ => sq_nonneg _),
      integral_openAt ν (fun S => diff e f S ^ 2) u]
  · refine Measurable.aemeasurable ?_
    refine ENNReal.measurable_ofReal.comp (((?_ : Measurable _).sub ?_).pow_const 2)
    · exact measurable_comp_filter (fun S => f (insert e S))
        (fun (x : (E → ℝ) × ℝ) e' => x.1 e' ≤ x.2)
        fun e' => measurableSet_le ((measurable_pi_apply e').comp measurable_fst) measurable_snd
    · exact measurable_comp_filter (fun S => f (S.erase e))
        (fun (x : (E → ℝ) × ℝ) e' => x.1 e' < x.2)
        fun e' => measurableSet_lt ((measurable_pi_apply e').comp measurable_fst) measurable_snd

lemma measurable_mean (g : Finset E → ℝ) :
    Measurable fun t => mean (fun e => (ν e).real (Iic t)) g := by
  have hq : ∀ e, Measurable fun t => (ν e).real (Iic t) := fun e =>
    Monotone.measurable fun s t hst => measureReal_mono (Iic_subset_Iic.2 hst)
  unfold mean weight
  fun_prop

end Product

/-! ### Exponential times -/

lemma expMeasure_real_Iic {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (expMeasure r).real (Iic t) = 1 - Real.exp (-(r * t)) := by
  haveI := isProbabilityMeasure_expMeasure hr
  rw [← cdf_eq_real, cdf_expMeasure_eq hr, if_pos ht]

lemma expMeasure_eq (r : ℝ) : expMeasure r = volume.withDensity (exponentialPDF r) := rfl

lemma nullSingletonClass_expMeasure (r : ℝ) : NullSingletonClass (expMeasure r) :=
  ⟨fun x => by
    rw [expMeasure_eq]
    exact withDensity_absolutelyContinuous volume (exponentialPDF r) (measure_singleton x)⟩

lemma setLIntegral_le_lintegral_expMeasure {r : ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(r * t)) * g t)
      ≤ ∫⁻ t, ENNReal.ofReal (g t) ∂expMeasure r := by
  have hm : Measurable (exponentialPDF r) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r)
  rw [expMeasure_eq, lintegral_withDensity_eq_lintegral_mul _ hm hg.ennreal_ofReal]
  refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (Ioi (0 : ℝ)) _)
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h1 : (0 : ℝ) ≤ t := le_of_lt ht
  simp only [Pi.mul_apply]
  rw [exponentialPDF_eq, if_pos h1, ENNReal.ofReal_mul (by positivity)]

/-- **Randomness is paid for by jumps.**  Finitely many edges open at independent exponential
times.  For every real function `f` of the set of open edges, the variance of `f` at time `t`,
integrated against `dt / t`, is at most the mean of the sum of the squares of the jumps of `f`. -/
theorem lintegral_variance_le_sum_sq_jumps (w : E → ℝ) (hw : ∀ e, 0 < w e) (f : Finset E → ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (variance (fun τ => f (openAt τ t)) (clocks w) / t)
      ≤ ∫⁻ τ, ENNReal.ofReal (sumSqJumps f τ) ∂clocks w := by
  haveI : ∀ e, IsProbabilityMeasure (expMeasure (w e)) :=
    fun e => isProbabilityMeasure_expMeasure (hw e)
  haveI : ∀ e, NullSingletonClass (expMeasure (w e)) := fun e => nullSingletonClass_expMeasure (w e)
  set ν : E → Measure ℝ := fun e => expMeasure (w e) with hν
  set M : E → ℝ → ℝ := fun e t =>
    mean (fun e' => (ν e').real (Iic t)) (fun S => diff e f S ^ 2) with hM
  have hMm : ∀ e, Measurable (M e) := fun e => measurable_mean ν _
  have h0 : ∀ t e, 0 ≤ (ν e).real (Iic t) := fun t e => measureReal_nonneg
  have h1 : ∀ t e, (ν e).real (Iic t) ≤ 1 := fun t e => measureReal_le_one
  have hM0 : ∀ e t, 0 ≤ M e t := fun e t => mean_nonneg (h0 t) (h1 t) fun S => sq_nonneg _
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (variance (fun τ => f (openAt τ t)) (clocks w) / t)
        ≤ ∑ e, ENNReal.ofReal (w e * Real.exp (-(w e * t)) * M e t) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ =>
      mul_nonneg (mul_nonneg (hw e).le (Real.exp_pos _).le) (hM0 e t)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ ht0, Finset.sum_mul]
    have h2 : variance (fun τ => f (openAt τ t)) (clocks w)
        ≤ ∑ e, (ν e).real (Iic t) * (1 - (ν e).real (Iic t)) * M e t := by
      have h3 := variance_openAt ν f t
      have h4 := efron_stein (h0 t) (h1 t) f
      rw [clocks, h3]
      exact h4
    refine h2.trans (Finset.sum_le_sum fun e _ => ?_)
    have h5 : (ν e).real (Iic t) = 1 - Real.exp (-(w e * t)) :=
      expMeasure_real_Iic (hw e) ht0.le
    have h6 : 1 - Real.exp (-(w e * t)) ≤ w e * t := by
      have := Real.add_one_le_exp (-(w e * t))
      linarith
    rw [h5, sub_sub_cancel]
    calc (1 - Real.exp (-(w e * t))) * Real.exp (-(w e * t)) * M e t
        ≤ (w e * t) * Real.exp (-(w e * t)) * M e t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le) (hM0 e t)
      _ = w e * Real.exp (-(w e * t)) * M e t * t := by ring
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (variance (fun τ => f (openAt τ t)) (clocks w) / t)
      ≤ ∫⁻ t in Ioi (0 : ℝ), ∑ e, ENNReal.ofReal (w e * Real.exp (-(w e * t)) * M e t) :=
        setLIntegral_mono' measurableSet_Ioi hpoint
    _ = ∑ e, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (w e * Real.exp (-(w e * t)) * M e t) := by
        refine lintegral_finsetSum _ fun e _ => ?_
        have := hMm e
        fun_prop
    _ ≤ ∑ e, ∫⁻ t, ENNReal.ofReal (M e t) ∂ν e :=
        Finset.sum_le_sum fun e _ => setLIntegral_le_lintegral_expMeasure (hMm e) (hw e)
    _ = ∑ e, ∫⁻ τ, ENNReal.ofReal ((f (openAt τ (τ e)) - f (openBefore τ (τ e))) ^ 2)
          ∂Measure.pi ν := Finset.sum_congr rfl fun e _ => (lintegral_jump ν f e).symm
    _ = ∫⁻ τ, ∑ e, ENNReal.ofReal ((f (openAt τ (τ e)) - f (openBefore τ (τ e))) ^ 2)
          ∂Measure.pi ν := by
        refine (lintegral_finsetSum _ fun e _ => ?_).symm
        refine ENNReal.measurable_ofReal.comp (((?_ : Measurable _).sub ?_).pow_const 2)
        · exact measurable_comp_filter f (fun (τ : E → ℝ) e' => τ e' ≤ τ e)
            fun e' => measurableSet_le (measurable_pi_apply e') (measurable_pi_apply e)
        · exact measurable_comp_filter f (fun (τ : E → ℝ) e' => τ e' < τ e)
            fun e' => measurableSet_lt (measurable_pi_apply e') (measurable_pi_apply e)
    _ = ∫⁻ τ, ENNReal.ofReal (sumSqJumps f τ) ∂clocks w := by
        refine lintegral_congr fun τ => ?_
        rw [sumSqJumps, ENNReal.ofReal_sum_of_nonneg fun e _ => sq_nonneg _]

end GroupApproximation.Percolation
