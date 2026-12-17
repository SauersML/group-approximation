import GroupApproximation.JewettKrieger.Necessary
import GroupApproximation.JewettKrieger.Action

/-!
# The Jewett-Krieger theorem fails for the free group on two generators

* `freeGroup_exists_action_without_model`: there is a free ergodic measure-preserving action of the
  free group on two generators on a standard probability space that has no uniquely ergodic
  topological model, not even on a compact Hausdorff space (with isomorphisms that are measurable
  point maps in both directions).
* `freeGroup_not_everyErgodicActionHasModel`: so the answer to the question is no.

**Idea of the proof.** The levels of the space are asymptotically invariant, and on far levels the
action is close to the action of two matrices on a torus, which has a spectral gap. If there were
a uniquely ergodic model, then every level `m` would have a copy in the level `n`, for all large
`n`: a set `C` of nearly the same measure `q` that is nearly as invariant. The spectral gap in the
level `n` gives `q (1 - q) ≤ 64 q d`, where `d` is the relative change of the level `m` under the
generators. So `d ≥ 1 / 128` for every `m`. But `d` tends to zero.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped Pointwise symmDiff ENNReal

noncomputable section

namespace JewettKrieger

/-! ### The levels -/

/-- The level with number `n`. -/
def level (n : ℕ) : Set Space := {x | x.1 = n}

theorem measurableSet_level (n : ℕ) : MeasurableSet (level n) :=
  measurable_fst (measurableSet_singleton n)

theorem mu_inter_level {S : Set Space} (hS : MeasurableSet S) (n : ℕ) :
    mu (S ∩ level n) = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * lam (lev n S) := by
  rw [mu_apply (hS.inter (measurableSet_level n)), tsum_eq_single n]
  · have h : lev n (S ∩ level n) = lev n S :=
      Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
    rw [h]
  · intro m hm
    have h : lev m (S ∩ level n) = ∅ := Set.eq_empty_of_forall_notMem fun _ hz => hm hz.2
    rw [h, measure_empty, mul_zero]

theorem mu_level (n : ℕ) : mu (level n) = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
  have h := mu_inter_level MeasurableSet.univ n
  have h1 : lam (lev n (Set.univ : Set Space)) = 1 := measure_univ
  rw [h1, mul_one, Set.univ_inter] at h
  exact h

theorem mu_level_ne_zero (n : ℕ) : mu (level n) ≠ 0 := by
  rw [mu_level]
  exact weight_ne_zero n

theorem real_level_pos (n : ℕ) : 0 < mu.real (level n) :=
  ENNReal.toReal_pos (mu_level_ne_zero n) (measure_ne_top _ _)

theorem real_level_le (n : ℕ) : mu.real (level n) ≤ 1 / 2 := by
  have h : ((2 : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [measureReal_def, mu_level, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    pow_succ]
  linarith

theorem real_inter_level {S : Set Space} (hS : MeasurableSet S) (n : ℕ) :
    mu.real (S ∩ level n) = mu.real (level n) * lam.real (lev n S) := by
  rw [measureReal_def, measureReal_def, measureReal_def, mu_inter_level hS, ENNReal.toReal_mul,
    mu_level]

/-- The normalised restriction of the measure to a level is Haar measure. -/
theorem cond_level {S : Set Space} (hS : MeasurableSet S) (n : ℕ) :
    (mu[|level n]).real S = lam.real (lev n S) := by
  rw [cond_real_eq mu (measurableSet_level n), Set.inter_comm, real_inter_level hS,
    mul_div_cancel_left₀ _ (real_level_pos n).ne']

/-! ### The levels are asymptotically invariant -/

/-- Few points of a level leave it. -/
theorem escape_le (g : F2) (n : ℕ) :
    mu.real {x : Space | x.1 = n ∧ (g • x).1 ≠ n} ≤ mu.real (level n) * lam.real (dev g n) := by
  have hm : MeasurableSet {x : Space | (g • x).1 ≠ n} :=
    ((measurable_fst.comp (measurePreserving_action g).measurable)
      (measurableSet_singleton n)).compl
  have e : {x : Space | x.1 = n ∧ (g • x).1 ≠ n} = {x : Space | (g • x).1 ≠ n} ∩ level n :=
    Set.ext fun _ => and_comm
  have hsub : lev n {x : Space | (g • x).1 ≠ n} ⊆ dev g n :=
    fun _ hz h => hz (congrArg Prod.fst h)
  rw [e, real_inter_level hm]
  exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) measureReal_nonneg

/-- The relative change of the level `n` under `g`, up to a factor. -/
def defect (g : F2) (n : ℕ) : ℝ := lam.real (dev g n) + lam.real (dev g⁻¹ n)

theorem measurableSet_preimage_smul (g : F2) {S : Set Space} (hS : MeasurableSet S) :
    MeasurableSet ((fun x : Space => g • x) ⁻¹' S) := (measurePreserving_action g).measurable hS

theorem level_change (g : F2) (n : ℕ) :
    mu.real (((fun x : Space => g • x) ⁻¹' level n) ∆ level n) ≤
      mu.real (level n) * defect g n := by
  have hm := measurableSet_preimage_smul g (measurableSet_level n)
  have h1 : mu.real (level n \ (fun x : Space => g • x) ⁻¹' level n) ≤
      mu.real (level n) * lam.real (dev g n) := escape_le g n
  have h2 : mu.real (((fun x : Space => g • x) ⁻¹' level n) \ level n) ≤
      mu.real (level n) * lam.real (dev g⁻¹ n) := by
    rw [← (measurePreserving_action g⁻¹).measureReal_preimage
      (hm.diff (measurableSet_level n)).nullMeasurableSet]
    refine le_trans (measureReal_mono ?_) (escape_le g⁻¹ n)
    rintro x ⟨hx1, hx2⟩
    refine ⟨?_, hx2⟩
    have h4 : (g • g⁻¹ • x).1 = n := hx1
    rw [smul_inv_smul] at h4
    exact h4
  rw [measureReal_symmDiff_eq hm (measurableSet_level n), defect, mul_add]
  linarith

theorem tendsto_real_dev (g : F2) : Tendsto (fun n => lam.real (dev g n)) atTop (𝓝 0) :=
  (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).mpr (tendsto_lam_dev g)

theorem tendsto_defect (g : F2) : Tendsto (defect g) atTop (𝓝 0) := by
  have h := (tendsto_real_dev g).add (tendsto_real_dev g⁻¹)
  rw [add_zero] at h
  exact h

/-- **The levels are asymptotically invariant.** -/
theorem asymptoticallyInvariant_level : AsymptoticallyInvariant F2 mu level := by
  refine ⟨measurableSet_level, mu_level_ne_zero, fun g => ?_⟩
  refine squeeze_zero (fun _ => div_nonneg measureReal_nonneg measureReal_nonneg) (fun n => ?_)
    (tendsto_defect g⁻¹)
  rw [div_le_iff₀ (real_level_pos n), mul_comm, ← Set.preimage_smul_inv g (level n)]
  exact level_change g⁻¹ n

/-! ### Copies of a level in far levels -/

theorem fin_two_ne_iff : ∀ a b : Fin 2,
    a ≠ b ↔ (b = 1 ∧ ¬a = 1) ∨ (a = 1 ∧ ¬b = 1) := by decide

/-- If the action reappears in its almost invariant parts, then for every level `m` and all large
`n` the level `n` contains a set of nearly the same measure that is nearly as invariant under the
two generators. -/
theorem eventually_copy (h : ReappearsInAlmostInvariantParts F2 mu) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ C : Set Space, MeasurableSet C ∧
      |(mu[|level n]).real C - mu.real (level m)| ≤ ε ∧
      ∀ i : Fin 2, |(mu[|level n]).real (((fun x : Space => (FreeGroup.of i : F2) • x) ⁻¹' C) ∆ C)
        - mu.real (((fun x : Space => (FreeGroup.of i : F2) • x) ⁻¹' level m) ∆ level m)| ≤ ε := by
  classical
  let α : Space → Fin 2 := fun x => if x.1 = m then 1 else 0
  have hα : Measurable α :=
    (measurable_of_countable fun k : ℕ => if k = m then (1 : Fin 2) else 0).comp measurable_fst
  let F : Finset F2 := insert 1 (Finset.univ.image fun i : Fin 2 => (FreeGroup.of i : F2)⁻¹)
  have h1 : (1 : F2) ∈ F := Finset.mem_insert_self _ _
  have hi : ∀ i : Fin 2, (FreeGroup.of i : F2)⁻¹ ∈ F := fun i =>
    Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun i : Fin 2 => (FreeGroup.of i : F2)⁻¹) (Finset.mem_univ i))
  let W₁ : Finset ({g // g ∈ F} → Fin 2) := Finset.univ.filter fun w => w ⟨1, h1⟩ = 1
  let W : Fin 2 → Finset ({g // g ∈ F} → Fin 2) := fun i =>
    Finset.univ.filter fun w => w ⟨1, h1⟩ ≠ w ⟨(FreeGroup.of i : F2)⁻¹, hi i⟩
  have e1 : ∀ γ : Space → Fin 2, {x | patternAt F γ x ∈ W₁} = γ ⁻¹' {1} := by
    intro γ
    ext x
    have h3 : patternAt F γ x ∈ W₁ ↔ patternAt F γ x ⟨1, h1⟩ = 1 := Finset.mem_filter_univ _
    have h4 : patternAt F γ x ⟨1, h1⟩ = γ x := by
      change γ ((1 : F2)⁻¹ • x) = γ x
      rw [inv_one, one_smul]
    rw [h4] at h3
    exact h3
  have e2 : ∀ (γ : Space → Fin 2) (i : Fin 2), {x | patternAt F γ x ∈ W i} =
      ((fun x : Space => (FreeGroup.of i : F2) • x) ⁻¹' (γ ⁻¹' {1})) ∆ (γ ⁻¹' {1}) := by
    intro γ i
    ext x
    have h3 : patternAt F γ x ∈ W i ↔ patternAt F γ x ⟨1, h1⟩ ≠
        patternAt F γ x ⟨(FreeGroup.of i : F2)⁻¹, hi i⟩ := Finset.mem_filter_univ _
    have h4 : patternAt F γ x ⟨1, h1⟩ = γ x := by
      change γ ((1 : F2)⁻¹ • x) = γ x
      rw [inv_one, one_smul]
    have h5 : patternAt F γ x ⟨(FreeGroup.of i : F2)⁻¹, hi i⟩ = γ ((FreeGroup.of i : F2) • x) := by
      change γ (((FreeGroup.of i : F2)⁻¹)⁻¹ • x) = γ ((FreeGroup.of i : F2) • x)
      rw [inv_inv]
    rw [h4, h5] at h3
    exact h3.trans (fin_two_ne_iff _ _)
  have hα1 : α ⁻¹' {1} = level m := by
    ext x
    change (if x.1 = m then (1 : Fin 2) else 0) = 1 ↔ x.1 = m
    by_cases h' : x.1 = m <;> simp [h']
  filter_upwards [h.eventually_exists asymptoticallyInvariant_level hα F hε] with n hn
  obtain ⟨γ, hγ, hW⟩ := hn
  refine ⟨γ ⁻¹' {1}, hγ (measurableSet_singleton 1), ?_, fun i => ?_⟩
  · have h2 := hW W₁
    rw [e1 γ, e1 α, hα1] at h2
    exact h2
  · have h2 := hW (W i)
    rw [e2 γ i, e2 α i, hα1] at h2
    exact h2

/-! ### The contradiction -/

/-- The first generator preserves every level. -/
theorem level_change_zero (m : ℕ) :
    mu.real (((fun x : Space => (FreeGroup.of 0 : F2) • x) ⁻¹' level m) ∆ level m) = 0 := by
  have e : (fun x : Space => (FreeGroup.of 0 : F2) • x) = levelwise (gen 0) := funext of_zero_smul
  have e' : levelwise (gen 0) ⁻¹' level m = level m := rfl
  rw [e, e', symmDiff_self]
  exact measureReal_empty

/-- The change of a set in one level under the first generator. -/
theorem lev_change_zero (C : Set Space) (n : ℕ) :
    lev n (((fun x : Space => (FreeGroup.of 0 : F2) • x) ⁻¹' C) ∆ C) =
      (act (gen 0) ⁻¹' lev n C) ∆ lev n C := by
  have e : (fun x : Space => (FreeGroup.of 0 : F2) • x) = levelwise (gen 0) := funext of_zero_smul
  rw [e]
  rfl

/-- The change of a set in one level under the second matrix is, up to few points, its change under
the second generator. -/
theorem lev_change_one (C : Set Space) (n : ℕ) : (act (gen 1) ⁻¹' lev n C) ∆ lev n C ⊆
    lev n (((fun x : Space => (FreeGroup.of 1 : F2) • x) ⁻¹' C) ∆ C) ∪ dev (FreeGroup.of 1) n := by
  intro z hz
  by_cases hd : z ∈ dev (FreeGroup.of 1) n
  · exact Or.inr hd
  · left
    have e := smul_eq_of_notMem_dev hd
    rw [rho_of] at e
    change ((FreeGroup.of 1 : F2) • ((n, z) : Space) ∈ C ∧ ((n, z) : Space) ∉ C) ∨
      (((n, z) : Space) ∈ C ∧ (FreeGroup.of 1 : F2) • ((n, z) : Space) ∉ C)
    rw [e]
    exact hz

/-- The elementary estimate at the end: `p` is near `q`, and `p (1 - p)` is small. -/
theorem estimate {p q D δ c₀ c₁ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : |p - q| ≤ δ) (hgap : p * (1 - p) ≤ 64 * (c₀ + c₁)) (h0 : c₀ ≤ δ)
    (h1 : c₁ ≤ q * D + 2 * δ) : q * (1 - q) ≤ 64 * (q * D) + 193 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hpq
  have t : (q - p) * (1 - p - q) ≤ δ := by
    calc (q - p) * (1 - p - q) ≤ |(q - p) * (1 - p - q)| := le_abs_self _
      _ = |p - q| * |1 - p - q| := by rw [abs_mul, abs_sub_comm q p]
      _ ≤ δ * 1 := mul_le_mul hpq (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) hδ
      _ = δ := mul_one δ
  have e : q * (1 - q) = p * (1 - p) + (q - p) * (1 - p - q) := by ring
  rw [e]
  linarith

/-- If the action reappears in its almost invariant parts, then no level is almost invariant. -/
theorem defect_ge (h : ReappearsInAlmostInvariantParts F2 mu) (m : ℕ) :
    1 / 128 ≤ defect (FreeGroup.of 1) m := by
  have hq0 := real_level_pos m
  have hq1 := real_level_le m
  have key : mu.real (level m) * (1 - mu.real (level m)) ≤
      64 * (mu.real (level m) * defect (FreeGroup.of 1) m) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ : 0 < ε / 193 := div_pos hε (by norm_num)
    have hd : ∀ᶠ n in atTop, lam.real (dev (FreeGroup.of 1) n) < ε / 193 :=
      (tendsto_real_dev (FreeGroup.of 1)) (Iio_mem_nhds hδ)
    obtain ⟨n, ⟨C, hC, h1, h2⟩, h3⟩ := ((eventually_copy h m hδ).and hd).exists
    have a0 := h2 0
    have a1 := (abs_le.mp (h2 1)).2
    rw [cond_level hC] at h1
    rw [cond_level ((measurableSet_preimage_smul _ hC).symmDiff hC), lev_change_zero,
      level_change_zero, sub_zero] at a0
    rw [cond_level ((measurableSet_preimage_smul _ hC).symmDiff hC)] at a1
    have s1 : lam.real ((act (gen 1) ⁻¹' lev n C) ∆ lev n C) ≤
        lam.real (lev n (((fun x : Space => (FreeGroup.of 1 : F2) • x) ⁻¹' C) ∆ C)) +
          lam.real (dev (FreeGroup.of 1) n) :=
      (measureReal_mono (lev_change_one C n)).trans (measureReal_union_le _ _)
    have s2 := level_change (FreeGroup.of 1) m
    have s3 := estimate measureReal_nonneg measureReal_le_one hq0.le (by linarith) h1
      (gap (measurableSet_lev n hC)) ((le_abs_self _).trans a0)
      (D := defect (FreeGroup.of 1) m) (by linarith)
    have e : 193 * (ε / 193) = ε := mul_div_cancel₀ ε (by norm_num)
    rw [e] at s3
    exact s3
  have h5 : 1 - mu.real (level m) ≤ 64 * defect (FreeGroup.of 1) m := by
    refine le_of_mul_le_mul_left ?_ hq0
    calc mu.real (level m) * (1 - mu.real (level m))
        ≤ 64 * (mu.real (level m) * defect (FreeGroup.of 1) m) := key
      _ = mu.real (level m) * (64 * defect (FreeGroup.of 1) m) := by ring
  linarith

/-- **The action does not reappear in its almost invariant parts.** -/
theorem not_reappears : ¬ReappearsInAlmostInvariantParts F2 mu := by
  intro h
  have h1 : ∀ᶠ m in atTop, defect (FreeGroup.of 1) m < 1 / 128 :=
    (tendsto_defect (FreeGroup.of 1)) (Iio_mem_nhds (by norm_num))
  obtain ⟨m, hm⟩ := h1.exists
  exact absurd (defect_ge h m) (not_le.mpr hm)

universe v

/-- **The Jewett-Krieger theorem fails for the free group on two generators.** There is a free
ergodic measure-preserving action of this group on a standard probability space that has no
uniquely ergodic topological model, on a compact metrizable or only compact Hausdorff space.
Isomorphisms are measurable point maps in both directions. -/
theorem freeGroup_exists_action_without_model :
    ExistsFreeErgodicActionWithoutModel.{0, v} (FreeGroup (Fin 2)) :=
  ⟨Space, inferInstance, inferInstance, inferInstance, inferInstance, mu, inferInstance,
    ergodic_action, essentiallyFree_action, fun h => not_reappears h.compact.reappears,
    fun h => not_reappears h.reappears⟩

/-- **The answer to the question is no.** Not every ergodic measure-preserving action of the free
group on two generators has a uniquely ergodic topological model. -/
theorem freeGroup_not_everyErgodicActionHasModel :
    ¬EveryErgodicActionHasModel.{0, v} (FreeGroup (Fin 2)) :=
  fun h => not_reappears (h Space mu ergodic_action).compact.reappears

end JewettKrieger
