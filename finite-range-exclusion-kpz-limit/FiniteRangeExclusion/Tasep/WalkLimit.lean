/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.WalkExpect
public import FiniteRangeExclusion.Tasep.Hitting
public import FiniteRangeExclusion.Tasep.ContinuousMapping
public import FiniteRangeExclusion.Donsker.Brownian
public import FiniteRangeExclusion.Donsker.Equilibrium

/-!
# The walk expectation converges to a Brownian expectation

The mean of the value at the stopping level of the geometric walk converges to the mean of the
limit value at the hitting time of Brownian motion of diffusivity `2`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace FiniteRangeExclusion.Tasep

open Donsker

/-- Geometric steps indexed by `ℤ`. -/
noncomputable def stepsZ : Measure (ℤ → ℕ) := Measure.infinitePi fun _ => geo

instance : IsProbabilityMeasure stepsZ := by unfold stepsZ; infer_instance

/-- The centred step. -/
def xi (y : ℤ) (u : ℤ → ℕ) : ℝ := 1 - (u y : ℝ)

theorem hasSum_half_pow_mul (f : ℕ → ℝ) {s : ℝ}
    (h : HasSum (fun n : ℕ => f n * (1 / 2) ^ n) (2 * s)) :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * f n) s := by
  have := h.mul_left (1 / 2)
  have e : (1 / 2 : ℝ) * (2 * s) = s := by ring
  rw [e] at this
  refine this.congr_fun fun n => ?_
  rw [pow_succ]
  ring

theorem hasSum_geo_one : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * 1) 1 := by
  refine hasSum_half_pow_mul _ ?_
  simpa only [one_mul, mul_one] using hasSum_geometric_two

theorem hasSum_geo_id : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * n) 1 := by
  refine hasSum_half_pow_mul _ ?_
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  norm_num at h ⊢
  exact h

theorem hasSum_geo_sq : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * (n : ℝ) ^ 2) 3 := by
  refine hasSum_half_pow_mul _ ?_
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ)) (by norm_num)
  have h := ((h2.mul_left 2).sub (h1.mul_left 3)).sub (hasSum_geometric_two.mul_left 2)
  norm_num at h ⊢
  refine h.congr_fun fun n => ?_
  rw [Nat.cast_choose_two]
  push_cast
  ring

theorem integral_geo {f : ℕ → ℝ} (hf : Integrable f geo) {s : ℝ}
    (h : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * f n) s) : ∫ n, f n ∂geo = s := by
  rw [integral_countable hf, ← h.tsum_eq]
  exact tsum_congr fun n => by rw [geo_real_singleton, smul_eq_mul]

theorem integrable_geo_pow (k : ℕ) : Integrable (fun n : ℕ => (1 - (n : ℝ)) ^ k) geo := by
  unfold geo
  rw [integrable_geometricMeasure_iff halfI_ne_zero]
  have h0 : (halfI : ℝ) = 1 / 2 := rfl
  rw [h0]
  have hs : Summable fun n : ℕ => (((n : ℝ) ^ k) * (1 / 2) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
  have h1 : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * 2 ^ k * ((n : ℝ) ^ k + 1) := by
    refine ((hs.add summable_geometric_two).mul_left (2 ^ k)).congr fun n => ?_
    ring
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h1
  · norm_num
  have h2 : ‖(1 - (n : ℝ)) ^ k‖ ≤ 2 ^ k * ((n : ℝ) ^ k + 1) := by
    rw [norm_pow, Real.norm_eq_abs]
    have h3 : |1 - (n : ℝ)| ≤ 2 * max (n : ℝ) 1 := by
      rw [abs_le]
      have := le_max_left (n : ℝ) 1
      have := le_max_right (n : ℝ) 1
      constructor <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine (pow_le_pow_left₀ (abs_nonneg _) h3 k).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total (n : ℝ) 1 with h | h
    · rw [max_eq_right h, one_pow]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right zero_le_one
  have h4 : (1 - (1 / 2 : ℝ)) ^ n * (1 / 2) ≤ (1 / 2) ^ n := by
    have e : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  refine (mul_le_mul h4 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem isStep_xi : IsStep stepsZ xi 2 := by
  have hm : ∀ y, Measurable (xi y) := fun y =>
    measurable_const.sub ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp
      (measurable_pi_apply y))
  set f : ℕ → ℝ := fun n => 1 - (n : ℝ) with hf
  have hfm : Measurable f := measurable_from_nat
  have hmp : ∀ y : ℤ, MeasurePreserving (Function.eval y) stepsZ geo := fun y =>
    measurePreserving_eval_infinitePi (fun _ : ℤ => geo) y
  have hint : ∀ k : ℕ, ∫ u, xi 0 u ^ k ∂stepsZ = ∫ n, f n ^ k ∂geo := by
    intro k
    rw [← (hmp 0).map_eq, integral_map (hmp 0).measurable.aemeasurable
      (hfm.pow_const k).aestronglyMeasurable]
    rfl
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℤ => geo) (X := fun _ => f) fun _ => hfm
  · intro y
    refine ⟨(hm y).aemeasurable, (hm 0).aemeasurable, ?_⟩
    have e : ∀ z : ℤ, stepsZ.map (xi z) = geo.map f := by
      intro z
      rw [← (hmp z).map_eq, Measure.map_map hfm (hmp z).measurable]
      rfl
    rw [e, e]
  · have h4 : MemLp f 4 geo := by
      rw [← integrable_norm_rpow_iff hfm.aestronglyMeasurable (by norm_num) (by norm_num)]
      have e : (fun n : ℕ => ‖f n‖ ^ (4 : ℝ≥0∞).toReal)
          = fun n : ℕ => (1 - (n : ℝ)) ^ 4 := by
        funext n
        rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs,
          (show Even 4 by decide).pow_abs]
      rw [e]
      exact integrable_geo_pow 4
    exact h4.comp_measurePreserving (hmp 0)
  · rw [show (∫ u, xi 0 u ∂stepsZ) = ∫ n, f n ∂geo by simpa only [pow_one] using hint 1]
    refine integral_geo (by simpa using integrable_geo_pow 1) ?_
    have h2 := hasSum_geo_one.sub hasSum_geo_id
    rw [sub_self] at h2
    refine h2.congr_fun fun n => ?_
    change (1 / 2 : ℝ) ^ (n + 1) * (1 - (n : ℝ)) = _
    ring
  · rw [hint 2]
    refine integral_geo (integrable_geo_pow 2) ?_
    have h2 := (hasSum_geo_one.sub (hasSum_geo_id.mul_left 2)).add hasSum_geo_sq
    have e : (1 : ℝ) - 2 * 1 + 3 = 2 := by norm_num
    rw [e] at h2
    refine h2.congr_fun fun n => ?_
    change (1 / 2 : ℝ) ^ (n + 1) * (1 - (n : ℝ)) ^ 2 = _
    ring

theorem measurePreserving_restrict_steps :
    MeasurePreserving (fun (u : ℤ → ℕ) (k : ℕ) => u k) stepsZ steps := by
  have hm : Measurable fun (u : ℤ → ℕ) (k : ℕ) => u k :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (k : ℤ)
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  set e : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩ with he
  have hpre : (fun (u : ℤ → ℕ) (k : ℕ) => u k) ⁻¹' Set.pi s t
      = Set.pi (s.map e) fun z => t z.toNat := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map]
    constructor
    · rintro h z ⟨k, hk, rfl⟩
      simpa [he] using h k hk
    · intro h k hk
      simpa [he] using h (e k) ⟨k, hk, rfl⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht), hpre, stepsZ,
    Measure.infinitePi_pi, prod_map]
  · simp [he]
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hz
    simpa [he] using ht k hk

theorem pos_eq_walk (w : ℤ) (u : ℤ → ℕ) (j : ℕ) :
    (pos w (fun k : ℕ => u k) j : ℝ) = w - 2 * j + walk (fun y => xi y u) j := by
  have h : ∀ j : ℕ, walk (fun y => xi y u) j = ∑ k ∈ range j, (1 - (u k : ℝ)) := by
    intro j
    induction j with
    | zero => simp [walk]
    | succ j ih =>
      rw [Nat.cast_add, Nat.cast_one, walk_add_one, ih, sum_range_succ]
      rfl
  rw [h, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  unfold pos
  push_cast
  ring

theorem linear_natCast (f : ℤ → ℝ) (j : ℕ) : linear f j = f j := by
  unfold linear
  have e : ⌊(j : ℝ)⌋ = (j : ℤ) := Int.floor_natCast j
  rw [e]
  push_cast
  ring

/-- The scaled path at a grid time. -/
theorem scaledWalk_grid (u : ℤ → ℕ) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    scaledWalk xi 1 (δ⁻¹ ^ 2) u (j * δ ^ 2) = δ * walk (fun y => xi y u) j := by
  unfold scaledWalk
  have e1 : (√(δ⁻¹ ^ 2))⁻¹ = δ := by
    rw [Real.sqrt_sq (inv_nonneg.2 hδ.le), inv_inv]
  have e2 : 1 * δ⁻¹ ^ 2 * (j * δ ^ 2) = (j : ℝ) := by
    field_simp
  rw [e1, e2, linear_natCast]

/-- The value of the limit: the limit function at the hitting point of the path. -/
noncomputable def limitVal (h : ℝ → ℝ) (Bl : ℝ → ℝ → ℝ) (a : ℝ) (b : ℝ → ℝ) : ℝ :=
  if hit (fun σ : ℝ≥0 => b σ - h σ) (-a) < ⊤ then
    Bl (hit (fun σ : ℝ≥0 => b σ - h σ) (-a)).toReal
      (a + b (hit (fun σ : ℝ≥0 => b σ - h σ) (-a)).toReal)
  else 0

/-- The scaling of the walk data. -/
structure WalkScaling {α : Type*} (l : Filter α) (δ : α → ℝ) (n : α → ℕ) (y : α → ℕ → ℤ)
    (w c : α → ℤ) (B : α → ℕ → ℤ → ℝ) (h : ℝ → ℝ) (Bl : ℝ → ℝ → ℝ) (a M : ℝ) : Prop where
  pos : ∀ i, 0 < δ i
  zero : Tendsto δ l (𝓝 0)
  levels : Tendsto (fun i => δ i ^ 2 * n i) l atTop
  start : Tendsto (fun i => δ i * (w i - c i)) l (𝓝 a)
  boundary : ∀ b : ℝ, ∀ e > 0, ∀ᶠ i in l, ∀ j : ℕ, δ i ^ 2 * j ≤ b →
    |δ i * (y i j + 2 * j - c i) - h (δ i ^ 2 * j)| < e
  bound : ∀ i j z, |B i j z| ≤ M
  near : ∀ σ z : ℝ, ∀ e > 0, ∃ r > 0, ∀ᶠ i in l, ∀ (j : ℕ) (v : ℤ), y i j < v →
    |δ i ^ 2 * j - σ| < r → |δ i * (v + 2 * j - c i) - z| < r → |B i j v - Bl σ z| ≤ e
  far : ∀ e > 0, ∃ L : ℝ, ∀ᶠ i in l, ∀ (j : ℕ) (v : ℤ), y i j < v →
    (0 < j → v < y i (j - 1)) → L ≤ δ i ^ 2 * j → |B i j v| ≤ e
  contH : Continuous h
  contB : Continuous fun q : ℝ × ℝ => Bl q.1 q.2
  boundB : ∀ σ z, |Bl σ z| ≤ M

variable {α : Type*} {l : Filter α} {δ : α → ℝ} {n : α → ℕ} {y : α → ℕ → ℤ} {w c : α → ℤ}
  {B : α → ℕ → ℤ → ℝ} {h : ℝ → ℝ} {Bl : ℝ → ℝ → ℝ} {a M : ℝ}

/-- The path of the walk, read off the weighted function. -/
def pathOf (x : ℝ →ᵇ ℝ) (σ : ℝ) : ℝ := x σ * (1 + |σ|)

theorem continuous_pathOf (x : ℝ →ᵇ ℝ) : Continuous (pathOf x) :=
  x.continuous.mul (continuous_const.add continuous_abs)

theorem abs_pathOf_sub_le (x x' : ℝ →ᵇ ℝ) (σ : ℝ) :
    |pathOf x σ - pathOf x' σ| ≤ dist x x' * (1 + |σ|) := by
  unfold pathOf
  rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |σ|)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Real.dist_eq]
  exact BoundedContinuousFunction.dist_coe_le_dist σ

/-- The value of the walk on the shared sample space. -/
noncomputable def walkVal (y : α → ℕ → ℤ) (B : α → ℕ → ℤ → ℝ) (n : α → ℕ) (w : α → ℤ)
    (i : α) (u : ℤ → ℕ) : ℝ :=
  stopVal (y i) (B i) (n i) 0 (w i) fun k : ℕ => u k

theorem lintegral_coe_bcf {A E : Type*} [MeasurableSpace A] [TopologicalSpace E]
    (ν : Measure A) [IsProbabilityMeasure ν] (Φ : E →ᵇ ℝ≥0) (Ψ : E →ᵇ ℝ)
    (hΨ : ∀ x, Ψ x = (Φ x : ℝ)) (X : A → E) (mX : AEStronglyMeasurable X ν) :
    ∫⁻ z, (Φ (X z) : ℝ≥0∞) ∂ν = ENNReal.ofReal (∫ z, Ψ (X z) ∂ν) := by
  have i : Integrable (fun z => Ψ (X z)) ν :=
    Integrable.of_bound (Ψ.continuous.comp_aestronglyMeasurable mX) ‖Ψ‖
      (ae_of_all _ fun z => Ψ.norm_coe_le_norm _)
  have h0 : ∀ z, 0 ≤ Ψ (X z) := fun z => by rw [hΨ]; exact NNReal.coe_nonneg _
  rw [ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ h0)]
  refine lintegral_congr fun z => ?_
  rw [hΨ, ENNReal.ofReal_coe_nnreal]

set_option maxHeartbeats 6000000 in
/-- **Continuous convergence of the stopped values.** -/
theorem tendsto_walkVal (H : WalkScaling l δ n y w c B h Bl a M) {β : Type*} {m : Filter β}
    {i : β → α} (hi : Tendsto i m l) {u : β → ℤ → ℕ} {x : ℝ →ᵇ ℝ} {p : β → ℝ →ᵇ ℝ}
    (hp : Tendsto p m (𝓝 x))
    (hpath : ∀ b (j : ℕ), pathOf (p b) (j * δ (i b) ^ 2)
      = δ (i b) * walk (fun z => xi z (u b)) j)
    (hc : ContinuousAt (hit fun σ : ℝ≥0 => pathOf x σ - h σ) (-a)) :
    Tendsto (fun b => walkVal y B n w (i b) (u b)) m (𝓝 (limitVal h Bl a (pathOf x))) := by
  set g : ℝ≥0 → ℝ := fun σ => pathOf x σ - h σ with hg
  set δ' : β → ℝ≥0 := fun b => ⟨δ (i b), (H.pos _).le⟩ with hδ'
  set grid : β → ℕ → ℝ≥0 := fun b j => j * δ' b ^ 2 with hgrid
  set S : β → Set ℝ≥0 := fun b => {σ | ∃ j < n (i b), σ = grid b j} with hS
  set gn : β → ℝ≥0 → ℝ := fun b σ => pathOf (p b) σ
    - δ (i b) * (y (i b) ⌊(σ : ℝ) / δ (i b) ^ 2⌋₊ + 2 * ⌊(σ : ℝ) / δ (i b) ^ 2⌋₊ - c (i b))
    with hgn
  set v : β → ℝ := fun b => -(δ (i b) * (w (i b) - c (i b))) with hv
  have hcoe : ∀ b j, ((grid b j : ℝ≥0) : ℝ) = j * δ (i b) ^ 2 := by
    intro b j
    simp only [hgrid, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow]
    rfl
  have hδ0 : Tendsto (fun b => δ (i b)) m (𝓝 0) := H.zero.comp hi
  have hfloor : ∀ b (j : ℕ), ⌊((grid b j : ℝ≥0) : ℝ) / δ (i b) ^ 2⌋₊ = j := by
    intro b j
    have : δ (i b) ^ 2 ≠ 0 := pow_ne_zero _ (H.pos _).ne'
    rw [hcoe, mul_div_assoc, div_self this, mul_one, Nat.floor_natCast]
  have hunif : ∀ T : ℝ≥0, ∀ e > 0, ∀ᶠ b in m, ∀ σ ∈ S b, σ ≤ T → |gn b σ - g σ| < e := by
    intro T e he
    have h1 := hi.eventually (H.boundary T (e / 2) (half_pos he))
    have h2 : ∀ᶠ b in m, dist (p b) x * (1 + T) < e / 2 := by
      have := (tendsto_iff_dist_tendsto_zero.1 hp).mul_const (1 + (T : ℝ))
      rw [zero_mul] at this
      exact this.eventually_lt_const (half_pos he)
    filter_upwards [h1, h2] with b hb1 hb2 σ hσ hσT
    obtain ⟨j, _, rfl⟩ := hσ
    have hle : (j : ℝ) * δ (i b) ^ 2 ≤ T := by
      rw [← hcoe]
      exact_mod_cast hσT
    have h3 := hb1 j (by rwa [mul_comm])
    have h4 := abs_pathOf_sub_le (p b) x (j * δ (i b) ^ 2)
    have h5 : |(j : ℝ) * δ (i b) ^ 2| = j * δ (i b) ^ 2 := abs_of_nonneg (by positivity)
    rw [h5] at h4
    have h6 : dist (p b) x * (1 + j * δ (i b) ^ 2) ≤ dist (p b) x * (1 + T) :=
      mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
    have e1 : δ (i b) ^ 2 * (j : ℝ) = j * δ (i b) ^ 2 := mul_comm _ _
    rw [e1] at h3
    simp only [hgn, hg, hfloor]
    rw [hcoe]
    have := abs_sub_lt_iff.1 h3
    have := abs_le.1 (h4.trans h6)
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  have hdense : ∀ σ : ℝ≥0, ∃ z : β → ℝ≥0, (∀ᶠ b in m, z b ∈ S b) ∧ Tendsto z m (𝓝 σ) := by
    intro σ
    refine ⟨fun b => grid b ⌊(σ : ℝ) / δ (i b) ^ 2⌋₊, ?_, ?_⟩
    · have h1 := (H.levels.comp hi).eventually_gt_atTop (σ : ℝ)
      filter_upwards [h1] with b hb
      refine ⟨_, ?_, rfl⟩
      have h2 : (σ : ℝ) / δ (i b) ^ 2 < n (i b) := by
        rw [div_lt_iff₀ (pow_pos (H.pos _) 2), mul_comm]
        exact hb
      exact (Nat.floor_lt (div_nonneg σ.coe_nonneg (sq_nonneg _))).2 h2
    · rw [← NNReal.tendsto_coe]
      have hlow : Tendsto (fun b => (σ : ℝ) - δ (i b) ^ 2) m (𝓝 σ) := by
        simpa using (hδ0.pow 2).const_sub (σ : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun b => ?_)
        fun b => ?_
      · have hd := pow_pos (H.pos (i b)) 2
        have h1 := Nat.lt_floor_add_one ((σ : ℝ) / δ (i b) ^ 2)
        rw [div_lt_iff₀ hd] at h1
        change (σ : ℝ) - δ (i b) ^ 2 ≤ ((grid b _ : ℝ≥0) : ℝ)
        rw [hcoe]
        linarith
      · have hd := pow_pos (H.pos (i b)) 2
        have h1 := Nat.floor_le (div_nonneg σ.coe_nonneg hd.le)
        rw [le_div_iff₀ hd] at h1
        change ((grid b _ : ℝ≥0) : ℝ) ≤ σ
        rw [hcoe]
        exact h1
  have hvt : Tendsto v m (𝓝 (-a)) := (H.start.comp hi).neg
  have hgc : Continuous g :=
    ((continuous_pathOf x).comp NNReal.continuous_coe).sub (H.contH.comp NNReal.continuous_coe)
  have hhit := tendsto_hitOn hunif hdense hvt hc hgc
  set P : β → ℕ → Prop := fun b j => y (i b) j < pos (w (i b)) (fun k : ℕ => u b k) j with hP
  have hPiff : ∀ b j, P b j ↔ v b < gn b (grid b j) := by
    intro b j
    have hd := H.pos (i b)
    have e : gn b (grid b j) - v b = δ (i b)
        * ((pos (w (i b)) (fun k : ℕ => u b k) j : ℝ) - y (i b) j) := by
      simp only [hgn, hv, hfloor]
      rw [hcoe, hpath, pos_eq_walk]
      ring
    rw [← sub_pos (a := gn b _), e, mul_pos_iff_of_pos_left hd, sub_pos, Int.cast_lt]
  -- the stopped value when the grid hitting time is below a bound
  have hfirst : ∀ b (T : ℝ≥0), hitOn (S b) (gn b) (v b) < T → ∃ j < n (i b), P b j
      ∧ (∀ k < j, ¬ P b k) ∧ hitOn (S b) (gn b) (v b) = (grid b j : ℝ≥0∞) := by
    intro b T hT
    classical
    obtain ⟨σ, hσ, hlt, _⟩ := hitOn_lt_iff.1 hT
    obtain ⟨j, hj, rfl⟩ := hσ
    have hex : ∃ j, P b j := ⟨j, (hPiff b j).2 hlt⟩
    set j0 := Nat.find hex with hj0
    have hj0P : P b j0 := Nat.find_spec hex
    have hj0le : j0 ≤ j := Nat.find_min' hex ((hPiff b j).2 hlt)
    refine ⟨j0, hj0le.trans_lt hj, hj0P, fun k hk => Nat.find_min hex hk, le_antisymm ?_ ?_⟩
    · exact sInf_le ⟨grid b j0, ⟨⟨j0, hj0le.trans_lt hj, rfl⟩, (hPiff b j0).1 hj0P⟩, rfl⟩
    · refine le_sInf ?_
      rintro _ ⟨z, ⟨⟨k, hk, rfl⟩, hz⟩, rfl⟩
      have : j0 ≤ k := Nat.find_min' hex ((hPiff b k).2 hz)
      refine ENNReal.coe_le_coe.2 ?_
      simp only [hgrid]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) zero_le
  have hval : ∀ b j, j < n (i b) → P b j → (∀ k < j, ¬ P b k) →
      walkVal y B n w (i b) (u b)
        = B (i b) j (pos (w (i b)) (fun k : ℕ => u b k) j) := by
    intro b j hj hPj hmin
    have h := stopVal_eq_of_first (y (i b)) (B (i b)) (n (i b)) 0 (w (i b))
      (fun k : ℕ => u b k) j hj (by simpa only [Nat.zero_add] using hPj)
      (fun k hk => by simpa only [Nat.zero_add] using not_lt.1 (hmin k hk))
    rwa [Nat.zero_add] at h
  unfold limitVal
  split_ifs with htop
  · set τ := hit g (-a) with hτ
    obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, τ < T := by
      lift τ to ℝ≥0 using htop.ne with τ0
      obtain ⟨T, hT⟩ := exists_gt τ0
      exact ⟨T, ENNReal.coe_lt_coe.2 hT⟩
    have hev := hhit.eventually_lt_const hT
    classical
    set J : β → ℕ := fun b => if hb : hitOn (S b) (gn b) (v b) < T then
      (hfirst b T hb).choose else 0 with hJ
    have hJs : ∀ᶠ b in m, J b < n (i b) ∧ P b (J b) ∧ (∀ k < J b, ¬ P b k)
        ∧ hitOn (S b) (gn b) (v b) = (grid b (J b) : ℝ≥0∞) := by
      filter_upwards [hev] with b hb
      have := (hfirst b T hb).choose_spec
      simp only [hJ, dif_pos hb]
      exact this
    have htime : Tendsto (fun b => (J b : ℝ) * δ (i b) ^ 2) m (𝓝 τ.toReal) := by
      have h1 := (ENNReal.tendsto_toReal htop.ne).comp hhit
      refine h1.congr' (hJs.mono fun b hb => ?_)
      simp only [Function.comp, hb.2.2.2, ENNReal.coe_toReal, hcoe]
    have hposL : Tendsto (fun b => δ (i b)
        * ((pos (w (i b)) (fun k : ℕ => u b k) (J b) : ℝ) + 2 * J b - c (i b))) m
        (𝓝 (a + pathOf x τ.toReal)) := by
      have h1 : Tendsto (fun b => pathOf (p b) (J b * δ (i b) ^ 2)) m
          (𝓝 (pathOf x τ.toReal)) := by
        have h2 : Tendsto (fun b => pathOf x (J b * δ (i b) ^ 2)) m (𝓝 (pathOf x τ.toReal)) :=
          ((continuous_pathOf x).tendsto _).comp htime
        have h3 : Tendsto (fun b => pathOf (p b) (J b * δ (i b) ^ 2)
            - pathOf x (J b * δ (i b) ^ 2)) m (𝓝 0) := by
          refine squeeze_zero_norm (a := fun b => dist (p b) x * (1 + |(J b : ℝ) * δ (i b) ^ 2|))
            (fun b => abs_pathOf_sub_le _ _ _) ?_
          have := (tendsto_iff_dist_tendsto_zero.1 hp).mul (htime.abs.const_add 1)
          rwa [zero_mul] at this
        have := h3.add h2
        rw [zero_add] at this
        exact this.congr fun b => by ring
      have h4 := (H.start.comp hi).add h1
      refine h4.congr fun b => ?_
      simp only [Function.comp]
      rw [hpath, pos_eq_walk]
      ring
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨r, hr, hnear⟩ := H.near τ.toReal (a + pathOf x τ.toReal) (e / 2) (half_pos he)
    have h1 := Metric.tendsto_nhds.1 htime r hr
    have h2 := Metric.tendsto_nhds.1 hposL r hr
    filter_upwards [hJs, h1, h2, hi.eventually hnear] with b hb hb1 hb2 hb3
    rw [Real.dist_eq, hval b (J b) hb.1 hb.2.1 hb.2.2.1]
    refine (hb3 (J b) _ hb.2.1 ?_ ?_).trans_lt (half_lt_self he)
    · rwa [mul_comm, ← Real.dist_eq]
    · rwa [← Real.dist_eq]
  · have htop' : hit g (-a) = ⊤ := not_lt_top_iff.1 htop
    rw [htop'] at hhit
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨L, hL⟩ := H.far (e / 2) (half_pos he)
    have h1 : ∀ᶠ b in m, (L.toNNReal : ℝ≥0∞) < hitOn (S b) (gn b) (v b) :=
      (tendsto_order.1 hhit).1 _ ENNReal.coe_lt_top
    filter_upwards [h1, hi.eventually hL] with b hb hb2
    rw [Real.dist_eq, sub_zero]
    by_cases hex : ∃ j < n (i b), P b j
    swap
    · have : walkVal y B n w (i b) (u b) = 0 := by
        refine stopVal_eq_zero _ _ _ _ _ _ fun k hk => ?_
        rw [Nat.zero_add]
        exact not_lt.1 fun hlt => hex ⟨k, hk, hlt⟩
      rwa [this, abs_zero]
    classical
    obtain ⟨j, hj, hPj⟩ := hex
    have hex' : ∃ j, P b j := ⟨j, hPj⟩
    set j0 := Nat.find hex' with hj0
    have hj0n : j0 < n (i b) := (Nat.find_min' hex' hPj).trans_lt hj
    have hj0P : P b j0 := Nat.find_spec hex'
    have hmin : ∀ k < j0, ¬ P b k := fun k hk => Nat.find_min hex' hk
    rw [hval b j0 hj0n hj0P hmin]
    refine (hb2 j0 _ hj0P (fun hpos => ?_) ?_).trans_lt (half_lt_self he)
    · have h2 := not_lt.1 (hmin (j0 - 1) (by omega))
      have e1 : j0 = (j0 - 1) + 1 := by omega
      have h3 : pos (w (i b)) (fun k : ℕ => u b k) j0
          < pos (w (i b)) (fun k : ℕ => u b k) (j0 - 1) := by
        conv_lhs => rw [e1]
        unfold pos
        rw [sum_range_succ]
        push_cast
        have : (0 : ℤ) ≤ (u b ((j0 - 1 : ℕ) : ℤ) : ℤ) := Int.natCast_nonneg _
        omega
      omega
    · have h2 : hitOn (S b) (gn b) (v b) ≤ (grid b j0 : ℝ≥0∞) :=
        sInf_le ⟨grid b j0, ⟨⟨j0, hj0n, rfl⟩, (hPiff b j0).1 hj0P⟩, rfl⟩
      have h3 := ENNReal.coe_lt_coe.1 (hb.trans_le h2)
      have h4 : (L.toNNReal : ℝ) ≤ ((grid b j0 : ℝ≥0) : ℝ) := by exact_mod_cast h3.le
      rw [hcoe] at h4
      rw [mul_comm]
      exact (Real.le_coe_toNNReal L).trans h4

theorem hit_le_iff {g : ℝ≥0 → ℝ} (hg : Continuous g) (v : ℝ) (b : ℝ≥0) :
    hit g v ≤ b ↔ ∃ y ≤ b, v ≤ g y := by
  constructor
  · intro h
    have hne : {y | v ≤ g y}.Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      unfold hit at h
      rw [hc, Set.image_empty, sInf_empty] at h
      exact absurd h (not_le.2 ENNReal.coe_lt_top)
    have hmem : sInf {y | v ≤ g y} ∈ {y | v ≤ g y} :=
      (isClosed_le continuous_const hg).csInf_mem hne (OrderBot.bddBelow _)
    have e : hit g v = ((sInf {y | v ≤ g y} : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_sInf hne).symm ▸
      (by rw [hit, sInf_image])
    rw [e, ENNReal.coe_le_coe] at h
    exact ⟨_, h, hmem⟩
  · rintro ⟨y, hy, hv⟩
    exact (hit_le hv).trans (ENNReal.coe_le_coe.2 hy)

/-- The hitting time of the path of a weighted function is a measurable function of it. -/
theorem measurable_hit_path [MeasurableSpace (ℝ →ᵇ ℝ)] [BorelSpace (ℝ →ᵇ ℝ)]
    {h : ℝ → ℝ} (hh : Continuous h) (v : ℝ) :
    Measurable fun x : ℝ →ᵇ ℝ => hit (fun σ : ℝ≥0 => pathOf x σ - h σ) v := by
  borelize (ℝ →ᵇ ℝ)
  refine measurable_of_Iic fun b => ?_
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift b to ℝ≥0 using hb
  have hg : ∀ x : ℝ →ᵇ ℝ, Continuous fun σ : ℝ≥0 => pathOf x σ - h σ := fun x =>
    ((continuous_pathOf x).comp NNReal.continuous_coe).sub (hh.comp NNReal.continuous_coe)
  have hj : Continuous fun q : (ℝ →ᵇ ℝ) × Set.Iic b =>
      pathOf q.1 (q.2 : ℝ≥0) - h (q.2 : ℝ≥0) := by
    have h2 : Continuous fun q : (ℝ →ᵇ ℝ) × Set.Iic b => (((q.2 : ℝ≥0)) : ℝ) :=
      NNReal.continuous_coe.comp (continuous_subtype_val.comp continuous_snd)
    have h3 : Continuous fun q : (ℝ →ᵇ ℝ) × Set.Iic b => q.1 (((q.2 : ℝ≥0)) : ℝ) :=
      continuous_eval.comp (continuous_fst.prodMk h2)
    exact (h3.mul (continuous_const.add h2.abs)).sub (hh.comp h2)
  have hK : CompactSpace (Set.Iic b) := by
    refine isCompact_iff_compactSpace.1 ?_
    rw [← Set.Icc_bot]
    exact isCompact_Icc
  have hcl : IsClosed ((fun q : (ℝ →ᵇ ℝ) × Set.Iic b => q.1) ''
      {q | v ≤ pathOf q.1 (q.2 : ℝ≥0) - h (q.2 : ℝ≥0)}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le continuous_const hj)
  have e : (fun x : ℝ →ᵇ ℝ => hit (fun σ : ℝ≥0 => pathOf x σ - h σ) v) ⁻¹' Set.Iic (b : ℝ≥0∞)
      = (fun q : (ℝ →ᵇ ℝ) × Set.Iic b => q.1) ''
        {q | v ≤ pathOf q.1 (q.2 : ℝ≥0) - h (q.2 : ℝ≥0)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, hit_le_iff (hg x), Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨z, hz, hv⟩
      exact ⟨(x, ⟨z, hz⟩), hv, rfl⟩
    · rintro ⟨⟨x', z⟩, hv, rfl⟩
      exact ⟨z, z.2, hv⟩
  rw [e]
  exact hcl.measurableSet

theorem abs_stopVal_le_of_bound {y : ℕ → ℤ} {B : ℕ → ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ j z, |B j z| ≤ M) : ∀ (n j : ℕ) (w : ℤ) (ω : ℕ → ℕ), |stopVal y B n j w ω| ≤ M := by
  intro n
  induction n with
  | zero => intro j w ω; simpa [stopVal] using hM
  | succ n ih =>
    intro j w ω
    unfold stopVal
    split_ifs
    · exact hB _ _
    · exact ih _ _ _

set_option maxHeartbeats 1600000 in
/-- **The walk expectation converges to the Brownian expectation.** -/
theorem tendsto_walkSum [l.IsCountablyGenerated] (H : WalkScaling l δ n y w c B h Bl a M)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : StandardBM P W)
    (hcont : ∀ᵐ ω ∂(P.prod P),
      ContinuousAt (hit fun σ : ℝ≥0 => twoSided (√2) W ω σ - h σ) (-a)) :
    Tendsto (fun i => walkSum (y i) (B i) (n i) 0 (w i)) l
      (𝓝 (∫ ω, limitVal h Bl a (twoSided (√2) W ω) ∂(P.prod P))) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (H.boundB 0 0)
  set f : α → (ℤ → ℕ) → ℝ → ℝ := fun i => scaledWalk xi 1 ((δ i)⁻¹ ^ 2) with hf
  have hfl : ∀ i, ∀ᵐ u ∂stepsZ, ∀ x, wdiv (f i u) x = f i u x / (1 + |x|) := fun i =>
    ae_wdiv_apply (isRandomPath_scaledWalk isStep_xi _ _) (walkConst_nonneg _ _ _ _)
      (fluct_scaledWalk isStep_xi one_pos _)
  set bad : α → Set (ℤ → ℕ) := fun i =>
    toMeasurable stepsZ {u | ¬ ∀ x, wdiv (f i u) x = f i u x / (1 + |x|)} with hbad
  have hbad0 : ∀ i, stepsZ (bad i) = 0 := by
    intro i
    simp only [hbad]
    rw [measure_toMeasurable]
    exact ae_iff.1 (hfl i)
  set G : α → Set (ℤ → ℕ) := fun i => (bad i)ᶜ with hG
  have hGm : ∀ i, MeasurableSet (G i) := fun i => (measurableSet_toMeasurable _ _).compl
  have hGgood : ∀ i, ∀ u ∈ G i, ∀ x, wdiv (f i u) x = f i u x / (1 + |x|) := by
    intro i u hu
    by_contra hc
    exact hu (subset_toMeasurable _ _ hc)
  have hGae : ∀ i, stepsZ.restrict (G i) = stepsZ := by
    intro i
    refine Measure.restrict_eq_self_of_ae_mem (ae_iff.2 ?_)
    simp only [hG, Set.mem_compl_iff, not_not, Set.setOf_mem_eq]
    exact hbad0 i
  set μ : ∀ i, Measure (G i) := fun i => stepsZ.comap Subtype.val with hμ
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := by
    intro i
    constructor
    simp only [hμ]
    rw [comap_subtype_coe_apply (hGm i), Set.image_univ, Subtype.range_coe,
      ← Measure.restrict_apply_univ, hGae i, measure_univ]
  set φ : ∀ i, G i → (ℝ →ᵇ ℝ) := fun i u => wdiv (f i u.1) with hφ
  set g : ∀ i, G i → ℝ := fun i u => walkVal y B n w i u.1 with hg
  set Z : Ω × Ω → (ℝ →ᵇ ℝ) := fun ω => wdiv (twoSided (√2) W ω) with hZ
  have path := isRandomPath_twoSided hW (√2)
  have fl := fluct_twoSided hW (√2)
  have hC : (0 : ℝ) ≤ 272 * (√2) ^ 4 * (gaussFour + 3) := by
    have : 0 ≤ gaussFour := gaussFour_nonneg
    positivity
  have mZ : AEStronglyMeasurable Z (P.prod P) := aestronglyMeasurable_wdiv path hC fl
  have hZpath : ∀ᵐ ω ∂(P.prod P), pathOf (Z ω) = twoSided (√2) W ω := by
    filter_upwards [ae_wdiv_apply path hC fl] with ω hω
    funext x
    have : (0 : ℝ) < 1 + |x| := by positivity
    simp only [pathOf, hZ, hω x]
    field_simp
  have hwm : ∀ i, Measurable (walkVal y B n w i) := fun i =>
    (measurable_stopVal _ _ _ _ _).comp measurePreserving_restrict_steps.measurable
  have hint : ∀ i, walkSum (y i) (B i) (n i) 0 (w i) = ∫ u, g i u ∂(μ i) := by
    intro i
    simp only [hg, hμ]
    rw [integral_subtype_comap (hGm i) (walkVal y B n w i), hGae i, walkSum_eq_integral]
    have hmp := measurePreserving_restrict_steps
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable
      (measurable_stopVal _ _ _ _ _).aestronglyMeasurable]
    rfl
  borelize (ℝ →ᵇ ℝ)
  set g₀ : (ℝ →ᵇ ℝ) → ℝ := fun x => limitVal h Bl a (pathOf x) with hg₀
  have hg₀m : Measurable g₀ := by
    have hτ := measurable_hit_path H.contH (-a)
    have hτr : Measurable fun x : ℝ →ᵇ ℝ =>
        (hit (fun σ : ℝ≥0 => pathOf x σ - h σ) (-a)).toReal := hτ.ennreal_toReal
    have hev : Continuous fun q : (ℝ →ᵇ ℝ) × ℝ => pathOf q.1 q.2 :=
      continuous_eval.mul (continuous_const.add continuous_snd.abs)
    simp only [hg₀, limitVal]
    refine Measurable.ite (hτ measurableSet_Iio) ?_ measurable_const
    have h1 : Measurable fun x : ℝ →ᵇ ℝ => pathOf x
        (hit (fun σ : ℝ≥0 => pathOf x σ - h σ) (-a)).toReal := by
      have h2 : StronglyMeasurable fun x : ℝ →ᵇ ℝ => pathOf x
          (hit (fun σ : ℝ≥0 => pathOf x σ - h σ) (-a)).toReal := by
        refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
          (u := fun (s : ℝ) (x : ℝ →ᵇ ℝ) => pathOf x s) (fun x => continuous_pathOf x)
          (fun s => ?_) |>.comp_measurable (hτr.prodMk measurable_id)
        exact (hev.comp (continuous_id.prodMk continuous_const)).stronglyMeasurable
      exact h2.measurable
    exact H.contB.measurable.comp (hτr.prodMk (measurable_const.add h1))
  have hg₀b : ∀ x, |g₀ x| ≤ M := by
    intro x
    simp only [hg₀, limitVal]
    split_ifs
    · exact H.boundB _ _
    · simpa using hM
  have hlim : ∫ ω, g₀ (Z ω) ∂(P.prod P)
      = ∫ ω, limitVal h Bl a (twoSided (√2) W ω) ∂(P.prod P) := by
    refine integral_congr_ae (hZpath.mono fun ω hω => ?_)
    simp only [hg₀, hω]
  rw [← hlim]
  simp only [hint]
  have hδ : Tendsto (fun i => (δ i)⁻¹ ^ 2) l atTop := by
    have h1 : Tendsto (fun i => (δ i)⁻¹) l atTop := by
      have : Tendsto δ l (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨H.zero, .of_forall H.pos⟩
      exact this.inv_tendsto_nhdsGT_zero
    exact (tendsto_pow_atTop two_ne_zero).comp h1
  refine tendsto_integral_of_ae_convergence (M := M) (μ := μ) (φ := φ) (g := g) (g₀ := g₀)
    (Z₀ := Z) (fun i u => abs_stopVal_le_of_bound hM (H.bound i) _ _ _ _)
    (fun i => ((hwm i).comp measurable_subtype_coe).aestronglyMeasurable) (fun Φ => ?_) ?_ mZ
    (hg₀m.comp_aemeasurable mZ.aemeasurable).aestronglyMeasurable hg₀b
  · set Ψ : (ℝ →ᵇ ℝ) →ᵇ ℝ := Φ.comp _ (NNReal.isometry_coe.lipschitz) with hΨ
    have conv := donsker_brownian (P := P) isStep_xi one_pos hδ hW Ψ
    rw [one_mul] at conv
    have mW : ∀ i, AEStronglyMeasurable (fun u => wdiv (f i u)) stepsZ := fun i =>
      aestronglyMeasurable_wdiv (isRandomPath_scaledWalk isStep_xi _ _)
        (walkConst_nonneg _ _ _ _) (fluct_scaledWalk isStep_xi one_pos _)
    have e : ∀ i, ∫⁻ u, (Φ (φ i u) : ℝ≥0∞) ∂(μ i)
        = ENNReal.ofReal (∫ u, Ψ (wdiv (f i u)) ∂stepsZ) := by
      intro i
      simp only [hμ, hφ]
      rw [lintegral_subtype_comap (hGm i) (fun u => (Φ (wdiv (f i u)) : ℝ≥0∞)), hGae i,
        lintegral_coe_bcf stepsZ Φ Ψ (fun _ => rfl) _ (mW i)]
    rw [lintegral_coe_bcf (P.prod P) Φ Ψ (fun _ => rfl) Z mZ]
    simp only [e]
    exact ENNReal.tendsto_ofReal conv
  · filter_upwards [hcont, hZpath] with ω hω hp ε hε
    set x := Z ω with hx
    set m : Filter (Σ i, G i) := comap Sigma.fst l
      ⊓ comap (fun q : Σ i, G i => dist (φ q.1 q.2) x) (𝓝 0) with hm
    have hp' : Tendsto (fun q : Σ i, G i => φ q.1 q.2) m (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact tendsto_comap.mono_left inf_le_right
    have hcx : ContinuousAt (hit fun σ : ℝ≥0 => pathOf x σ - h σ) (-a) := by
      rw [hp]
      exact hω
    have ht := tendsto_walkVal H (m := m) (i := Sigma.fst) (u := fun q => q.2.1)
      (p := fun q => φ q.1 q.2) (x := x) (tendsto_comap.mono_left inf_le_left) hp' (by
        intro q j
        have hd := H.pos q.1
        have h1 := hGgood q.1 q.2.1 q.2.2 (j * δ q.1 ^ 2)
        have h2 : (0 : ℝ) < 1 + |(j : ℝ) * δ q.1 ^ 2| := by positivity
        have h3 := scaledWalk_grid q.2.1 hd j
        simp only [pathOf, hφ, hf] at h1 h3 ⊢
        rw [h1, div_mul_cancel₀ _ h2.ne']
        exact h3) hcx
    have hev := Metric.tendsto_nhds.1 ht ε hε
    have hbas := (l.basis_sets.comap (Sigma.fst : (Σ i, G i) → α)).inf
      ((Metric.nhds_basis_ball (x := (0 : ℝ))).comap fun q : Σ i, G i => dist (φ q.1 q.2) x)
    obtain ⟨⟨s, r⟩, ⟨hs, hr⟩, hsub⟩ := hbas.eventually_iff.1 hev
    refine ⟨r, hr, Filter.mem_of_superset hs fun i hi u hu => ?_⟩
    have hq : (⟨i, u⟩ : Σ i, G i) ∈ Sigma.fst ⁻¹' s
        ∩ (fun q : Σ i, G i => dist (φ q.1 q.2) x) ⁻¹' Metric.ball 0 r := by
      refine ⟨hi, ?_⟩
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
      exact hu
    have := hsub hq
    rw [Real.dist_eq] at this
    exact this.le

end FiniteRangeExclusion.Tasep
