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
  rw [integral_countable' hf, ← h.tsum_eq]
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
      have e : (fun n => ‖f n‖ ^ (4 : ℝ≥0∞).toReal) = fun n => (1 - (n : ℝ)) ^ 4 := by
        funext n
        rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs,
          (show Even 4 by decide).pow_abs]
      rw [e]
      exact integrable_geo_pow 4
    exact h4.comp_measurePreserving (hmp 0)
  · have h := hint 1
    simp only [pow_one] at h
    rw [h]
    refine integral_geo (by simpa using integrable_geo_pow 1) ?_
    have h2 := hasSum_geo_one.sub hasSum_geo_id
    rw [sub_self] at h2
    exact h2.congr_fun fun n => by simp only [hf]; ring
  · rw [hint 2]
    refine integral_geo (integrable_geo_pow 2) ?_
    have h2 := (hasSum_geo_one.sub (hasSum_geo_id.mul_left 2)).add hasSum_geo_sq
    have e : (1 : ℝ) - 2 * 1 + 3 = 2 := by norm_num
    rw [e] at h2
    exact h2.congr_fun fun n => by simp only [hf]; ring

theorem measurePreserving_restrict_steps :
    MeasurePreserving (fun (u : ℤ → ℕ) (k : ℕ) => u k) stepsZ steps := by
  have hm : Measurable fun (u : ℤ → ℕ) (k : ℕ) => u k :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (k : ℤ)
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  set e : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩ with he
  have hpre : (fun (u : ℤ → ℕ) (k : ℕ) => u k) ⁻¹' Set.pi s t
      = Set.pi (s.map e) fun z => t z.toNat := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, mem_coe, mem_map]
    constructor
    · rintro h z ⟨k, hk, rfl⟩
      simpa [he] using h k hk
    · intro h k hk
      simpa [he] using h (e k) ⟨k, hk, rfl⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht), hpre, stepsZ,
    Measure.infinitePi_pi, prod_map]
  · simp [he]
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := mem_map.1 hz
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
    simp only [hgrid, hδ', NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_mk]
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
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) (zero_le _)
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

end FiniteRangeExclusion.Tasep
