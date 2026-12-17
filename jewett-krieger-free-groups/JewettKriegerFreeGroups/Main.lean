/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JewettKriegerFreeGroups.Necessary
public import JewettKriegerFreeGroups.Action

/-!
# The free action does not reappear in its almost invariant parts

* `not_reappears`: the action from the file `Action` violates the necessary condition from the file
  `Necessary`, also if only a subgroup acts that contains the generators `0` and `1`. So it has no
  uniquely ergodic model.
* `exists_free_action`: every countable free group on at least two generators is such a subgroup.

**Idea of the proof.** The levels of the space are asymptotically invariant, and on far levels the
action is close to the action of two matrices on a torus, which has a spectral gap. If there were
a uniquely ergodic model, then every level `m` would have a copy in the level `n`, for all large
`n`: a set `C` of nearly the same measure `q` that is nearly as invariant. The spectral gap in the
level `n` gives `q (1 - q) ≤ 32 q d`, where `d` is the relative change of the level `m` under the
generators. So `d ≥ 1 / 64` for every `m`. But `d` tends to zero.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology ProbabilityTheory
open scoped Pointwise symmDiff ENNReal

noncomputable section

namespace JewettKriegerFreeGroups

universe u v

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
theorem escape_le (g : FN) (n : ℕ) :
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
def defect (g : FN) (n : ℕ) : ℝ := lam.real (dev g n) + lam.real (dev g⁻¹ n)

theorem measurableSet_preimage_smul (g : FN) {S : Set Space} (hS : MeasurableSet S) :
    MeasurableSet ((fun x : Space => g • x) ⁻¹' S) := (measurePreserving_action g).measurable hS

theorem level_change (g : FN) (n : ℕ) :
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

theorem tendsto_real_dev (g : FN) : Tendsto (fun n => lam.real (dev g n)) atTop (𝓝 0) :=
  (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).mpr (tendsto_lam_dev g)

theorem tendsto_defect (g : FN) : Tendsto (defect g) atTop (𝓝 0) := by
  have h := (tendsto_real_dev g).add (tendsto_real_dev g⁻¹)
  rw [add_zero] at h
  exact h

/-- **The levels are asymptotically invariant.** -/
theorem asymptoticallyInvariant_level : AsymptoticallyInvariant FN mu level := by
  refine ⟨measurableSet_level, mu_level_ne_zero, fun g => ?_⟩
  refine squeeze_zero (fun _ => div_nonneg measureReal_nonneg measureReal_nonneg) (fun n => ?_)
    (tendsto_defect g⁻¹)
  rw [div_le_iff₀ (real_level_pos n), mul_comm, ← Set.preimage_smul_inv g (level n)]
  exact level_change g⁻¹ n

/-! ### Copies of a level in far levels -/

section Through

variable {H : Type u} [Group H] (q : H →* FN)

/-- A group with a homomorphism to the free group acts on the space through it. -/
@[reducible] def actionThrough : MulAction H Space := MulAction.compHom Space q

theorem asymptoticallyInvariant_through :
    letI := actionThrough q
    AsymptoticallyInvariant H mu level :=
  ⟨measurableSet_level, mu_level_ne_zero, fun h => asymptoticallyInvariant_level.2.2 (q h)⟩

/-- If the action of `H` reappears in its almost invariant parts, then for every level `m` and all
large `n` the level `n` contains a set of nearly the same measure that is nearly as invariant under
the generators `0` and `1`. -/
theorem eventually_copy {a b : H} (ha : q a = FreeGroup.of 1) (hb : q b = FreeGroup.of 0)
    (h : letI := actionThrough q; ReappearsInAlmostInvariantParts H mu) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ C : Set Space, MeasurableSet C ∧
      |(mu[|level n]).real C - mu.real (level m)| ≤ ε ∧
      |(mu[|level n]).real (((fun x : Space => (FreeGroup.of 1 : FN) • x) ⁻¹' C) ∆ C)
        - mu.real (((fun x : Space => (FreeGroup.of 1 : FN) • x) ⁻¹' level m) ∆ level m)| ≤ ε ∧
      |(mu[|level n]).real (((fun x : Space => (FreeGroup.of 0 : FN) • x) ⁻¹' C) ∆ C)
        - mu.real (((fun x : Space => (FreeGroup.of 0 : FN) • x) ⁻¹' level m) ∆ level m)| ≤ ε := by
  let := actionThrough q
  have : MeasurableConstSMul H Space := ⟨fun g => (measurePreserving_action (q g)).measurable⟩
  have ea : (fun x : Space => a • x) = fun x => (FreeGroup.of 1 : FN) • x :=
    funext fun x => congrArg (fun g : FN => g • x) ha
  have eb : (fun x : Space => b • x) = fun x => (FreeGroup.of 0 : FN) • x :=
    funext fun x => congrArg (fun g : FN => g • x) hb
  filter_upwards [h.eventually_exists_set (asymptoticallyInvariant_through q)
    (measurableSet_level m) ![a, b] hε] with n hn
  obtain ⟨C, hC, h1, h2⟩ := hn
  refine ⟨C, hC, h1, ?_, ?_⟩
  · rw [← ea]
    exact h2 0
  · rw [← eb]
    exact h2 1

end Through

/-! ### The contradiction -/

/-- The generator `1` preserves every level. -/
theorem level_change_one (m : ℕ) :
    mu.real (((fun x : Space => (FreeGroup.of 1 : FN) • x) ⁻¹' level m) ∆ level m) = 0 := by
  have e : (fun x : Space => (FreeGroup.of 1 : FN) • x) = levelwise (gen 1) := funext of_one_smul
  have e' : levelwise (gen 1) ⁻¹' level m = level m := rfl
  rw [e, e', symmDiff_self, Set.bot_eq_empty, measureReal_empty]

/-- The change of a set in one level under the generator `1`. -/
theorem lev_change_one (C : Set Space) (n : ℕ) :
    lev n (((fun x : Space => (FreeGroup.of 1 : FN) • x) ⁻¹' C) ∆ C) =
      (act (gen 1) ⁻¹' lev n C) ∆ lev n C := by
  have e : (fun x : Space => (FreeGroup.of 1 : FN) • x) = levelwise (gen 1) := funext of_one_smul
  rw [e]
  rfl

/-- The change of a set in one level under the matrix `gen 0` is, up to few points, its change under
the generator `0`. -/
theorem lev_change_zero (C : Set Space) (n : ℕ) : (act (gen 0) ⁻¹' lev n C) ∆ lev n C ⊆
    lev n (((fun x : Space => (FreeGroup.of 0 : FN) • x) ⁻¹' C) ∆ C) ∪ dev (FreeGroup.of 0) n := by
  intro z hz
  by_cases hd : z ∈ dev (FreeGroup.of 0) n
  · exact Or.inr hd
  · left
    have e := smul_eq_of_notMem_dev hd
    rw [rho_of] at e
    change ((FreeGroup.of 0 : FN) • ((n, z) : Space) ∈ C ∧ ((n, z) : Space) ∉ C) ∨
      (((n, z) : Space) ∈ C ∧ (FreeGroup.of 0 : FN) • ((n, z) : Space) ∉ C)
    rw [e]
    exact hz

/-- The elementary estimate at the end: `p` is near `q`, and `p (1 - p)` is small. -/
theorem estimate {p q D δ c₀ c₁ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : |p - q| ≤ δ) (hgap : p * (1 - p) ≤ 32 * (c₀ + c₁)) (h0 : c₀ ≤ δ)
    (h1 : c₁ ≤ q * D + 2 * δ) : q * (1 - q) ≤ 32 * (q * D) + 97 * δ := by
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
theorem defect_ge {H : Type u} [Group H] (q : H →* FN) {a b : H} (ha : q a = FreeGroup.of 1)
    (hb : q b = FreeGroup.of 0)
    (h : letI := actionThrough q; ReappearsInAlmostInvariantParts H mu) (m : ℕ) :
    1 / 64 ≤ defect (FreeGroup.of 0) m := by
  have hq0 := real_level_pos m
  have hq1 := real_level_le m
  have key : mu.real (level m) * (1 - mu.real (level m)) ≤
      32 * (mu.real (level m) * defect (FreeGroup.of 0) m) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ : 0 < ε / 97 := div_pos hε (by norm_num)
    have hd : ∀ᶠ n in atTop, lam.real (dev (FreeGroup.of 0) n) < ε / 97 :=
      (tendsto_real_dev (FreeGroup.of 0)).eventually_lt_const hδ
    obtain ⟨n, ⟨C, hC, h1, a0, h2⟩, h3⟩ := ((eventually_copy q ha hb h m hδ).and hd).exists
    have a1 := (abs_le.mp h2).2
    rw [cond_level hC] at h1
    rw [cond_level ((measurableSet_preimage_smul _ hC).symmDiff hC), lev_change_one,
      level_change_one, sub_zero] at a0
    rw [cond_level ((measurableSet_preimage_smul _ hC).symmDiff hC)] at a1
    have s1 : lam.real ((act (gen 0) ⁻¹' lev n C) ∆ lev n C) ≤
        lam.real (lev n (((fun x : Space => (FreeGroup.of 0 : FN) • x) ⁻¹' C) ∆ C)) +
          lam.real (dev (FreeGroup.of 0) n) :=
      (measureReal_mono (lev_change_zero C n)).trans (measureReal_union_le _ _)
    have s2 := level_change (FreeGroup.of 0) m
    have s3 := estimate measureReal_nonneg measureReal_le_one hq0.le (by linarith) h1
      (gap (measurableSet_lev n hC)) ((le_abs_self _).trans a0)
      (D := defect (FreeGroup.of 0) m) (by linarith)
    have e : 97 * (ε / 97) = ε := mul_div_cancel₀ ε (by norm_num)
    rw [e] at s3
    exact s3
  have h5 : 1 - mu.real (level m) ≤ 32 * defect (FreeGroup.of 0) m := by
    refine le_of_mul_le_mul_left ?_ hq0
    calc mu.real (level m) * (1 - mu.real (level m))
        ≤ 32 * (mu.real (level m) * defect (FreeGroup.of 0) m) := key
      _ = mu.real (level m) * (32 * defect (FreeGroup.of 0) m) := by ring
  linarith

/-- **The action does not reappear in its almost invariant parts**, for every group that acts
through a homomorphism `q` with the generators `0` and `1` in its image. -/
theorem not_reappears {H : Type u} [Group H] (q : H →* FN) {a b : H} (ha : q a = FreeGroup.of 1)
    (hb : q b = FreeGroup.of 0) :
    letI := actionThrough q
    ¬ReappearsInAlmostInvariantParts H mu := by
  intro h
  have h1 : ∀ᶠ m in atTop, defect (FreeGroup.of 0) m < 1 / 64 :=
    (tendsto_defect (FreeGroup.of 0)).eventually_lt_const (by norm_num)
  obtain ⟨m, hm⟩ := h1.exists
  exact absurd (defect_ge q ha hb h m) (not_le.mpr hm)

/-! ### All countable free groups -/

/-- Let `q` be an injective homomorphism from `H` to the free group with the generators
`0, 1, 2, ...`, with the generators `0` and `1` in its image. Then `H` has an ergodic and
essentially free action without a uniquely ergodic model. -/
theorem exists_action_of_injective {H : Type u} [Group H] (q : H →* FN)
    (hq : Function.Injective q) {a b : H} (ha : q a = FreeGroup.of 1)
    (hb : q b = FreeGroup.of 0) :
    ∃ (_ : MulAction H Space) (_ : MeasurableConstSMul H Space),
      ErgodicSMul H Space mu ∧ EssentiallyFree H mu ∧
      ¬HasUniquelyErgodicModel.{u, v, 0} H mu ∧ ¬HasUniquelyErgodicCompactModel.{u, v, 0} H mu := by
  let A : MulAction H Space := actionThrough q
  have M : MeasurableConstSMul H Space := ⟨fun g => (measurePreserving_action (q g)).measurable⟩
  have I : SMulInvariantMeasure H Space mu :=
    ⟨fun g _ hs => (measurePreserving_action (q g)).measure_preimage hs.nullMeasurableSet⟩
  have ea : (fun x : Space => a • x) = fun x => (FreeGroup.of 1 : FN) • x :=
    funext fun x => congrArg (fun g : FN => g • x) ha
  have eb : (fun x : Space => b • x) = fun x => (FreeGroup.of 0 : FN) • x :=
    funext fun x => congrArg (fun g : FN => g • x) hb
  have herg : ErgodicSMul H Space mu := by
    refine ⟨fun {s} hs hinv => null_or_conull_of_invariant hs ?_ ?_⟩
    · rw [← ea]
      exact hinv a
    · rw [← eb]
      exact hinv b
  have hfree : EssentiallyFree H mu := fun h hh =>
    essentiallyFree_action (q h) fun h' => hh (hq (h'.trans (map_one q).symm))
  have hno : ¬HasUniquelyErgodicCompactModel.{u, v, 0} H mu := fun h =>
    not_reappears q ha hb h.reappears
  exact ⟨A, M, herg, hfree, fun h => hno h.compact, hno⟩

/-- The elements of a countable set with at least two elements can be numbered such that the numbers
`0` and `1` occur. -/
theorem exists_numbering (S : Type u) [Countable S] [Nontrivial S] :
    ∃ (f : S → ℕ) (a b : S), Function.Injective f ∧ f a = 1 ∧ f b = 0 := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let σ : Equiv.Perm ℕ := Equiv.swap (f b) 0
  let τ : Equiv.Perm ℕ := Equiv.swap (σ (f a)) 1
  have hσ : σ (f b) = 0 := Equiv.swap_apply_left _ _
  have hne : σ (f a) ≠ 0 := fun h => hab (hf (σ.injective (h.trans hσ.symm)))
  exact ⟨fun s => τ (σ (f s)), a, b, τ.injective.comp (σ.injective.comp hf),
    Equiv.swap_apply_left _ _,
    (congrArg τ hσ).trans (Equiv.swap_apply_of_ne_of_ne hne.symm zero_ne_one)⟩

/-- **The main theorem.** Every countable free group on at least two generators has an ergodic and
essentially free action without a uniquely ergodic model. -/
theorem exists_free_action (S : Type u) [Countable S] [Nontrivial S] :
    ∃ (_ : MulAction (FreeGroup S) Space) (_ : MeasurableConstSMul (FreeGroup S) Space),
      ErgodicSMul (FreeGroup S) Space mu ∧ EssentiallyFree (FreeGroup S) mu ∧
      ¬HasUniquelyErgodicModel.{u, v, 0} (FreeGroup S) mu ∧
      ¬HasUniquelyErgodicCompactModel.{u, v, 0} (FreeGroup S) mu := by
  obtain ⟨f, a, b, hf, ha, hb⟩ := exists_numbering S
  exact exists_action_of_injective.{u, v} (FreeGroup.map f) (FreeGroup.map_injective hf)
    (a := FreeGroup.of a) (b := FreeGroup.of b)
    (FreeGroup.map.of.trans (congrArg FreeGroup.of ha))
    (FreeGroup.map.of.trans (congrArg FreeGroup.of hb))

end JewettKriegerFreeGroups
