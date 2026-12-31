/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.FastPaths

/-!
# The rate `mu` exists and is larger than one
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Linear ProximityRoutesKPZ.Rate
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Fast

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  [IsProbabilityMeasure P]

/-- Many bad squares near a short walk are improbable. -/
lemma measure_many_bad (h : IsPoissonProcess P ω) {k : ℕ} (hk : 0 < k) {p : ℝ≥0∞} (hp1 : p ≤ 1)
    (hp : ∀ q, P {a | Bad k (ω a) q} ≤ p) (n τ : ℕ) :
    P {a | ∃ W, Grown 5 (big k 0) W ∧ W.card = n ∧ ∃ T ⊆ around W 1,
        (T : Set (ℤ × ℤ)).Pairwise (fun a b => ¬ Near 16 a b) ∧ τ ≤ T.card ∧
          ∀ q ∈ T, Bad k (ω a) q}
      ≤ (2 ^ 23) ^ n * p ^ τ := by
  classical
  obtain ⟨F, hF, hmem, hFc⟩ := exists_finset_grown 5 n (big k 0)
  set good : Finset (ℤ × ℤ) → Prop := fun T =>
    (T : Set (ℤ × ℤ)).Pairwise (fun a b => ¬ Near 16 a b) ∧ τ ≤ T.card with hgood
  set I : Finset (ℤ × ℤ) → Finset (Finset (ℤ × ℤ)) := fun W =>
    (around W 1).powerset.filter good with hI
  refine (measure_mono (t := ⋃ W ∈ F, ⋃ T ∈ I W, ⋂ q ∈ T, {a | Bad k (ω a) q}) ?_).trans ?_
  · rintro a ⟨W, hW, hc, T, hT, h1, h2, h3⟩
    refine mem_iUnion₂.2 ⟨W, hmem W hW hc, mem_iUnion₂.2 ⟨T, ?_, mem_iInter₂.2 h3⟩⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hT, h1, h2⟩
  have term : ∀ W ∈ F, P (⋃ T ∈ I W, ⋂ q ∈ T, {a | Bad k (ω a) q})
      ≤ (2 ^ 9) ^ n * p ^ τ := by
    intro W hW
    have one : ∀ T ∈ I W, P (⋂ q ∈ T, {a | Bad k (ω a) q}) ≤ p ^ τ := by
      intro T hT
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hT
      refine (measure_far h (region8 k) (fun q => {a | Bad k (ω a) q}) (seen_Bad h hk) hp T
        fun a ha b hb hab => disjoint_region8 k (h1 ha hb hab)).trans
        (pow_le_pow_of_le_one zero_le hp1 h2)
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ one).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    have hc : (I W).card ≤ (2 ^ 9) ^ n := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_powerset, ← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have := card_around (C := W) 1
      rw [hFc W hW] at this
      omega
    exact_mod_cast hc
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ term).trans ?_)
  rw [nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hc : F.card ≤ (2 ^ 14) ^ n := by
    refine hF.trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) n
  have : F.card * (2 ^ 9) ^ n ≤ (2 ^ 23) ^ n := by
    refine (Nat.mul_le_mul_right _ hc).trans (le_of_eq ?_)
    rw [← mul_pow, ← pow_add]
  exact_mod_cast this

/-- The distance to the nearest point. -/
lemma measurable_infDist (h : IsPoissonProcess P ω) (y : ℂ) :
    Measurable fun a => infDist y (ω a) := by
  have hr : Meas.RandomPoints ω := ⟨h.locallyFinite, h.measurable_count⟩
  have ex : ∀ G : Set ℂ, MeasurableSet G → MeasurableSet {a | ∃ w ∈ ω a, w ∈ G} := by
    intro G hG
    exact hr.meas_exists (f := id) measurable_id (G := Prod.snd ⁻¹' G) (hG.preimage measurable_snd)
  refine measurable_of_Iio fun u => ?_
  have e : (fun a => infDist y (ω a)) ⁻¹' Iio u =
      {a | ∃ w ∈ ω a, w ∈ ball y u} ∪ ({a | ∃ w ∈ ω a, w ∈ (univ : Set ℂ)}ᶜ ∩ {_a | 0 < u}) := by
    ext a
    change infDist y (ω a) < u ↔ (∃ w ∈ ω a, w ∈ ball y u) ∨
      (¬ (∃ w ∈ ω a, w ∈ (univ : Set ℂ)) ∧ 0 < u)
    rcases (ω a).eq_empty_or_nonempty with h0 | hne
    · simp [h0]
    · rw [infDist_lt_iff hne]
      simp only [mem_univ, and_true, mem_ball']
      exact ⟨Or.inl, fun h => h.resolve_right fun h' => h'.1 hne⟩
  rw [e]
  exact (ex _ measurableSet_ball).union
    ((ex _ MeasurableSet.univ).compl.inter (MeasurableSet.const _))

lemma void_ball (h : IsPoissonProcess P ω) (y : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    P {a | (ω a ∩ ball y u).ncard = 0} = ENNReal.ofReal (Real.exp (-(u ^ 2 * Real.pi))) := by
  rw [h.void measurableSet_ball isBounded_ball, Complex.volume_ball, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hu, ENNReal.coe_toReal, NNReal.coe_real_pi]

/-- The mean distance to the nearest point is bounded. -/
lemma exists_infDist_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ y : ℂ,
      Integrable (fun a => infDist y (ω a)) P ∧ ∫ a, infDist y (ω a) ∂P ≤ C := by
  have hS : 0 ≤ ∑' n : ℕ, Real.exp (-1) ^ (n + 1) := tsum_nonneg fun n => by positivity
  refine ⟨2 + ∑' n : ℕ, Real.exp (-1) ^ (n + 1), by positivity, ?_⟩
  intro Ω _ P _ ω h y
  have tail : ∀ t : ℝ, 1 ≤ t → P {a | 1 * (1 + t) < infDist y (ω a)}
      ≤ ENNReal.ofReal (1 * Real.exp (-1 * t)) := by
    intro t ht
    have hu : 0 ≤ 1 + t := by linarith
    refine (measure_mono (t := {a | (ω a ∩ ball y (1 + t)).ncard = 0}) fun a ha => ?_).trans ?_
    · have e : ω a ∩ ball y (1 + t) = ∅ := by
        refine eq_empty_of_forall_notMem fun w hw => ?_
        have h1 := infDist_le_dist_of_mem (x := y) hw.1
        have h2 := mem_ball'.1 hw.2
        change 1 * (1 + t) < infDist y (ω a) at ha
        linarith
      change (ω a ∩ ball y (1 + t)).ncard = 0
      rw [e, ncard_empty]
    · rw [void_ball h y hu, one_mul, neg_one_mul]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
      have h1 : t ≤ (1 + t) ^ 2 := by nlinarith
      exact h1.trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith [Real.pi_gt_three]))
  have m := moments_of_tail (measurable_infDist h y) (fun a => infDist_nonneg) one_pos zero_le_one
    one_pos le_rfl tail
  refine ⟨m.1.integrable one_le_two, m.2.trans (le_of_eq (by ring))⟩

/-- **The route from `0` to `r` is longer than `r` by a fixed proportion.** -/
theorem exists_longer {E : Set ℂ → ℂ → ℂ → Prop} (hE : IsNetworkRule E)
    (h : IsPoissonProcess P ω) :
    ∃ c C r₀ : ℝ, 0 < c ∧ ∀ r ≥ r₀, (1 + c) * r - C ≤ f P ω E r := by
  classical
  obtain ⟨K, B, c, hK, hB, hc, hlin⟩ := exists_linear_route
  obtain ⟨C0, hC0, hinf⟩ := exists_infDist_bound.{u}
  set M : ℕ := ⌈2 * K⌉₊ + 5 with hM
  set e : ℕ := 8712 * (25 * M + 1) with he
  have he0 : 0 < e := by
    rw [he]
    positivity
  set ε : ℝ := (1 / 2) ^ e with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨k, hk, hbad⟩ := exists_badBound_lt hε0
  have hk0 : 0 < k := by omega
  have hkr : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hL := side_pos hk0
  set l := side k with hl
  have hl1 : (1 : ℝ) ≤ l := by
    rw [hl]
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (le_trans (by norm_num) hkr))
  set p : ℝ≥0∞ := ENNReal.ofReal ε with hp
  have hp1 : p ≤ 1 := by
    rw [hp, ENNReal.ofReal_le_one, hε]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hpbad : ∀ q, P {a | Bad k (ω a) q} ≤ p := fun q =>
    (measure_Bad_le h hk0 q).trans (ENNReal.ofReal_le_ofReal hbad)
  set c1 : ℝ := 1 / (16 * l ^ 9) with hc1
  have hc10 : 0 < c1 := by positivity
  -- the four failures
  set Z1 : Set Ω := {a | (ω a ∩ ball 0 l).ncard = 0} with hZ1
  set Z2 : ℝ → Set Ω := fun r => {a | (ω a ∩ ball (r : ℂ) l).ncard = 0} with hZ2
  set Z3 : ℝ → Set Ω := fun r => {a | ¬ ∃ γ, Connects E (ω a) (nearest (ω a) 0)
    (nearest (ω a) (r : ℂ)) γ ∧ pathLength γ ≤ K * (dist (0 : ℂ) r + r)} with hZ3
  set n : ℝ → ℕ := fun r => M * (⌊r / l⌋₊ + 1) with hn
  set τ : ℝ → ℕ := fun r => ⌊r / l⌋₊ / 8712 with hτ
  set Z4 : ℝ → Set Ω := fun r => {a | ∃ W, Grown 5 (big k 0) W ∧ W.card = n r ∧
    ∃ T ⊆ around W 1, (T : Set (ℤ × ℤ)).Pairwise (fun a b => ¬ Near 16 a b) ∧ τ r ≤ T.card ∧
      ∀ q ∈ T, Bad k (ω a) q} with hZ4
  have small : ∀ y : ℂ, P {a | (ω a ∩ ball y l).ncard = 0} ≤ ENNReal.ofReal (1 / 8) := by
    intro y
    rw [void_ball h y (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 3 ≤ l ^ 2 * Real.pi := by
      have : 1 * Real.pi ≤ l ^ 2 * Real.pi :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ hl1) Real.pi_pos.le
      linarith [Real.pi_gt_three]
    refine (Real.exp_le_exp.2 (neg_le_neg h1)).trans ?_
    have h2 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
    rw [← Real.exp_nat_mul] at h2
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    norm_num at h2 ⊢
    exact h2
  have lim3 : Tendsto (fun r => P (Z3 r)) atTop (𝓝 0) := by
    have t : Tendsto (fun r : ℝ => ENNReal.ofReal (B * Real.exp (-c * r))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero, ← mul_zero B]
      refine ENNReal.tendsto_ofReal (Tendsto.const_mul B ?_)
      refine Real.tendsto_exp_atBot.comp ?_
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hc) tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    exact hlin Ω P ω h E hE 0 (r : ℂ) r hr
  have lim4 : Tendsto (fun r => P (Z4 r)) atTop (𝓝 0) := by
    have key : ∀ r, 0 ≤ r → P (Z4 r) ≤ ENNReal.ofReal
        ((2 : ℝ) ^ (23 * M + 8712 * (25 * M + 1)) * (1 / 2) ^ ⌊r / l⌋₊) := by
      intro r _
      refine (measure_many_bad h hk0 hp1 hpbad (n r) (τ r)).trans ?_
      have e2 : ((2 : ℝ≥0∞) ^ 23) ^ n r * p ^ τ r
          = ENNReal.ofReal ((2 ^ 23) ^ n r * ε ^ τ r) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), hp]
        norm_num
      rw [e2]
      refine ENNReal.ofReal_le_ofReal ?_
      set R := ⌊r / l⌋₊ with hR
      have hτR : R ≤ 8712 * τ r + 8712 := by
        have := Nat.lt_div_mul_add (a := R) (b := 8712) (by norm_num)
        simp only [hτ, ← hR]
        omega
      have h1 : ((2 : ℝ) ^ 23) ^ n r = 2 ^ (23 * M * (R + 1)) := by
        rw [← pow_mul]
        congr 1
        simp only [hn, ← hR]
        ring
      have h2 : ε ^ τ r = (1 / 2) ^ (e * τ r) := by rw [hε, ← pow_mul]
      rw [h1, h2]
      have h3 : (2 : ℕ) ^ 0 = 1 := rfl
      have hexp : 23 * M * (R + 1) + R ≤ 23 * M + 8712 * (25 * M + 1) + e * τ r := by
        have a1 : (23 * M + 1) * R ≤ (23 * M + 1) * (8712 * τ r + 8712) :=
          Nat.mul_le_mul_left _ hτR
        have a2 : (23 * M + 1) * (8712 * τ r + 8712) ≤ (25 * M + 1) * (8712 * τ r + 8712) :=
          Nat.mul_le_mul_right _ (by omega)
        have a3 : (25 * M + 1) * (8712 * τ r + 8712) = e * τ r + 8712 * (25 * M + 1) := by
          rw [he]
          ring
        have a4 : 23 * M * (R + 1) + R = (23 * M + 1) * R + 23 * M := by ring
        omega
      have half : ∀ m : ℕ, ((1 : ℝ) / 2) ^ m = (2 ^ m)⁻¹ := fun m => by rw [one_div, inv_pow]
      rw [half, half, ← div_eq_mul_inv, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_two hexp
    have t : Tendsto (fun r : ℝ => ENNReal.ofReal
        ((2 : ℝ) ^ (23 * M + 8712 * (25 * M + 1)) * (1 / 2) ^ ⌊r / l⌋₊)) atTop (𝓝 0) := by
      have t1 : Tendsto (fun r : ℝ => ⌊r / l⌋₊) atTop atTop :=
        tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hL)
      have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp t1
      have t3 := ENNReal.tendsto_ofReal (t2.const_mul ((2 : ℝ) ^ (23 * M + 8712 * (25 * M + 1))))
      rwa [mul_zero, ENNReal.ofReal_zero] at t3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    exact key r hr
  have ev3 := lim3.eventually (eventually_le_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 8) by
    rw [ENNReal.ofReal_pos]; norm_num))
  have ev4 := lim4.eventually (eventually_le_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 8) by
    rw [ENNReal.ofReal_pos]; norm_num))
  obtain ⟨r1, hr1⟩ := eventually_atTop.1 (ev3.and ev4)
  refine ⟨c1 / 2, 2 * C0, max r1 (20000 * l), by positivity, fun r hr => ?_⟩
  obtain ⟨h3, h4⟩ := hr1 r (le_trans (le_max_left _ _) hr)
  have hrl : 20000 * l ≤ r := le_trans (le_max_right _ _) hr
  have hr0 : 0 < r := by linarith
  set Z : Set Ω := toMeasurable P (Z1 ∪ Z2 r ∪ Z3 r ∪ Z4 r) with hZ
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZP : P.real Z ≤ 1 / 2 := by
    have : P Z ≤ ENNReal.ofReal (1 / 2) := by
      rw [hZ, measure_toMeasurable]
      refine (measure_union_le _ _).trans ?_
      refine (add_le_add_left (measure_union_le _ _) _).trans ?_
      refine (add_le_add_left (add_le_add_left (measure_union_le _ _) _) _).trans ?_
      refine (add_le_add (add_le_add (add_le_add (small 0) (small r)) h3) h4).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) this
  -- the pointwise bound
  have point : ∀ᵐ a ∂P, r - infDist 0 (ω a) - infDist (r : ℂ) (ω a)
      + Zᶜ.indicator (fun _ => c1 * r) a ≤ T E (ω a) 0 r := by
    filter_upwards [h.ae_exists_shortest hE, h.ae_nearest] with a ha hnear
    have hex := ha ∅ finite_empty (nearest (ω a) 0) (nearest (ω a) (r : ℂ)) (hnear 0).2
      (fun w hw => Or.inl hw.1) (fun w hw => Or.inl hw.1) (hnear 0).1 (hnear r).1
    rw [union_empty] at hex
    obtain ⟨γ0, hγ0, hlen0⟩ := hex
    obtain ⟨γ, hγc, hγn, hγh, hγl, hγs, hγlen⟩ := exists_nodup_chain γ0 hγ0.chain
    have hcon : Connects E (ω a) (nearest (ω a) 0) (nearest (ω a) (r : ℂ)) γ :=
      ⟨fun v hv => hγ0.mem v (hγs v hv), hγc, hγh ▸ hγ0.head, hγl ▸ hγ0.last⟩
    have hbdd : BddBelow (pathLength '' {l | Connects E (ω a) (nearest (ω a) 0)
        (nearest (ω a) (r : ℂ)) l}) :=
      ⟨0, by rintro _ ⟨l, -, rfl⟩; exact pathLength_nonneg l⟩
    have hT : pathLength γ = T E (ω a) 0 r :=
      le_antisymm (hγlen.trans hlen0.le) (csInf_le hbdd ⟨γ, hcon, rfl⟩)
    obtain ⟨s, hs, hsh⟩ := hcon.head
    obtain ⟨t, ht, htl⟩ := hcon.last
    have near0 : ∀ (y w : ℂ), w ∈ nearest (ω a) y → dist y w = infDist y (ω a) := by
      intro y w hw
      refine le_antisymm ?_ (infDist_le_dist_of_mem hw.1)
      exact (le_infDist ⟨w, hw.1⟩).2 hw.2
    have d0 := near0 0 s hs
    have dr := near0 r t ht
    have hr' : dist (0 : ℂ) (r : ℂ) = r := by
      rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have base : r - infDist 0 (ω a) - infDist (r : ℂ) (ω a) ≤ dist s t := by
      have h1 := dist_triangle4 (0 : ℂ) s t r
      rw [hr', d0, dist_comm t, dr] at h1
      linarith
    have low : dist s t ≤ pathLength γ := dist_le_pathLength γ s t hsh htl
    by_cases haZ : a ∈ Z
    · rw [indicator_of_notMem (by simpa using haZ), add_zero, ← hT]
      exact base.trans low
    rw [indicator_of_mem (by simpa using haZ), ← hT]
    have hnot : a ∉ Z1 ∪ Z2 r ∪ Z3 r ∪ Z4 r := fun h' => haZ (subset_toMeasurable _ _ h')
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hnot
    have close : ∀ (y w : ℂ), w ∈ nearest (ω a) y → ¬ (ω a ∩ ball y l).ncard = 0 →
        dist y w < l := by
      intro y w hw hne
      obtain ⟨v, hv⟩ := nonempty_of_ncard_ne_zero hne
      exact lt_of_le_of_lt (hw.2 v hv.1) (mem_ball'.1 hv.2)
    have hs0 := close 0 s hs n1
    have htr := close r t ht n2
    have htre : r - l < t.re := by
      have h1 : r - t.re ≤ dist (r : ℂ) t := by
        rw [dist_eq_norm]
        refine le_trans (le_abs_self _) (le_of_eq_of_le ?_ (Complex.abs_re_le_norm _))
        simp
      linarith
    have hlenγ : pathLength γ ≤ 2 * K * r := by
      have : ∃ γ', Connects E (ω a) (nearest (ω a) 0) (nearest (ω a) (r : ℂ)) γ' ∧
          pathLength γ' ≤ K * (dist (0 : ℂ) r + r) := not_not.1 n3
      obtain ⟨γ', hγ', hle⟩ := this
      rw [hT]
      refine (csInf_le hbdd ⟨γ', hγ', rfl⟩).trans (hle.trans (le_of_eq ?_))
      rw [hr']
      ring
    set R := ⌊r / l⌋₊ with hR
    have hRle : (R : ℝ) * l ≤ r := by
      have := Nat.floor_le (div_nonneg hr0.le hL.le)
      rwa [← hR, le_div_iff₀ hL] at this
    have hRlt : r < (R + 1) * l := by
      have := Nat.lt_floor_add_one (r / l)
      rwa [← hR, div_lt_iff₀ hL] at this
    have hRbig : 19999 ≤ R := by
      have : (19999 : ℝ) < R := by
        have h1 : 20000 * l < (R + 1) * l := lt_of_le_of_lt hrl hRlt
        have := lt_of_mul_lt_mul_right h1 hL.le
        linarith
      have : 19999 < R := by exact_mod_cast this
      omega
    set J : ℕ := R / 2 - 1 with hJ
    have hJ2 : 2 * J + 2 ≤ R := by omega
    have hJr : ((2 : ℝ) * J + 2) * l ≤ r := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hL.le) hRle
      exact_mod_cast hJ2
    obtain ⟨q, -, hq, hexc⟩ := excess hE hk γ hγc hγn hcon.mem s t hsh htl hs0 r htre J
      (hl ▸ hJr)
    have hnW : pathLength γ / side k + 3 ≤ n r := by
      rw [← hl]
      have h1 : pathLength γ / l ≤ 2 * K * (R + 1) := by
        rw [div_le_iff₀ hL]
        refine hlenγ.trans ?_
        have := mul_le_mul_of_nonneg_left hRlt.le (show 0 ≤ 2 * K by positivity)
        linarith
      have h2 : 2 * K + 5 ≤ (M : ℝ) := by
        rw [hM]
        push_cast
        linarith [Nat.le_ceil (2 * K)]
      have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ R + 1 by positivity)
      have h4 : (n r : ℝ) = M * (R + 1) := by
        simp only [hn, ← hR]
        push_cast
        ring
      have h5 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      rw [h4]
      linarith
    obtain ⟨W, hW, hWc, hWm⟩ := exists_walk_squares hk0 γ s hsh (hl ▸ hs0.le) (n r) hnW
    -- not many squares on the lines are bad
    set Bd := (Finset.Icc 1 J).filter fun j => Bad k (ω a) (q j) with hBd
    set G := (Finset.Icc 1 J).filter fun j => ¬ Bad k (ω a) (q j) with hG
    have hsplit : Bd.card + G.card = J := by
      rw [hBd, hG, Finset.card_filter_add_card_filter_not, Nat.card_Icc]
      omega
    have hfew : Bd.card ≤ J / 2 := by
      by_contra hmany
      refine n4 ⟨W, hW, hWc, ?_⟩
      have qinj : Set.InjOn q Bd := by
        intro i hi j hj e
        have h1 := (hq i (Finset.mem_filter.1 hi).1).1
        have h2 := (hq j (Finset.mem_filter.1 hj).1).1
        rw [e, h2] at h1
        omega
      set Q := Bd.image q with hQ
      have hQc : Q.card = Bd.card := Finset.card_image_of_injOn qinj
      obtain ⟨T', hT', hsep, hcard⟩ := exists_separated 16 Q
      refine ⟨T', fun x hx => ?_, hsep, ?_, fun x hx => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hT' hx)
        obtain ⟨-, i, hi, z, hz, e⟩ := hq j (Finset.mem_filter.1 hj).1
        rw [e]
        exact hWm i hi z hz
      · have h1 : Q.card ≤ T'.card * 1089 := hcard
        simp only [hτ, ← hR]
        omega
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hT' hx)
        exact (Finset.mem_filter.1 hj).2
    have hGbig : R / 8 ≤ G.card := by omega
    have hex := hexc G (Finset.filter_subset _ _) fun j hj => (Finset.mem_filter.1 hj).2
    have hgain : c1 * r ≤ G.card * (1 / side k ^ 8) := by
      rw [← hl]
      have h1 : r ≤ 16 * l * (G.card : ℝ) := by
        have h2 : R + 1 ≤ 16 * G.card := by omega
        have h3 : ((R : ℝ) + 1) ≤ 16 * G.card := by exact_mod_cast h2
        have := mul_le_mul_of_nonneg_right h3 hL.le
        linarith
      have h4 : c1 * r ≤ c1 * (16 * l * (G.card : ℝ)) := mul_le_mul_of_nonneg_left h1 hc10.le
      refine h4.trans (le_of_eq ?_)
      rw [hc1]
      field_simp
    linarith
  -- integrate
  obtain ⟨i0, m0⟩ := hinf Ω P ω h 0
  obtain ⟨ir, mr⟩ := hinf Ω P ω h (r : ℂ)
  have iZ : Integrable (Zᶜ.indicator fun _ => c1 * r) P := (integrable_const _).indicator hZm.compl
  have ic : Integrable (fun _ : Ω => r) P := integrable_const _
  have i1 : Integrable (fun a => r - infDist 0 (ω a)) P := ic.sub i0
  have i2 : Integrable (fun a => r - infDist 0 (ω a) - infDist (r : ℂ) (ω a)) P := i1.sub ir
  have key := integral_mono_ae (i2.add iZ) (integrable_T h hE 0 r) point
  have e : ∫ a, (r - infDist 0 (ω a) - infDist (r : ℂ) (ω a)
      + Zᶜ.indicator (fun _ => c1 * r) a) ∂P
      = r - ∫ a, infDist 0 (ω a) ∂P - ∫ a, infDist (r : ℂ) (ω a) ∂P
        + P.real Zᶜ * (c1 * r) := by
    rw [integral_add i2 iZ, integral_sub i1 ir, integral_sub ic i0, integral_const,
      integral_indicator_const _ hZm.compl]
    simp
  simp only [Pi.add_apply] at key
  rw [e] at key
  have hPc : 1 / 2 ≤ P.real Zᶜ := by
    rw [probReal_compl_eq_one_sub hZm]
    linarith
  have h5 := mul_le_mul_of_nonneg_right hPc (show 0 ≤ c1 * r by positivity)
  unfold f
  linarith

/-- **The rate `mu` exists, is larger than one, and is the same for all processes.** -/
theorem exists_mu (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
        Tendsto (fun r => f P ω E r / r) atTop (𝓝 μ) ∧ ∀ r : ℝ, 0 < r → μ * r ≤ f P ω E r := by
  -- one process
  have h0 := PoissonConstruction.isPoisson
  obtain ⟨μ, hlim, hle⟩ := exists_rate h0 hE
  have same : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
      f P ω E = f PoissonConstruction.configLaw PoissonConstruction.points E := by
    intro Ω _ P _ ω h
    funext r
    exact integral_T_eq h h0 hE 0 r
  refine ⟨μ, ?_, fun Ω _ P _ ω h => by rw [same Ω P ω h]; exact ⟨hlim, hle⟩⟩
  obtain ⟨c, C, r₀, hc, h⟩ := exists_longer hE h0
  have t : Tendsto (fun r : ℝ => (1 + c) - C / r) atTop (𝓝 (1 + c)) := by
    have := (tendsto_const_nhds (x := C)).div_atTop (tendsto_id (α := ℝ) (x := atTop))
    simpa using (tendsto_const_nhds (x := 1 + c)).sub this
  have : 1 + c ≤ μ := by
    refine le_of_tendsto_of_tendsto t hlim ?_
    filter_upwards [eventually_ge_atTop r₀, eventually_gt_atTop 0] with r hr hr0
    rw [le_div_iff₀ hr0, sub_mul, div_mul_cancel₀ _ hr0.ne']
    exact h r hr
  linarith

end Fast
end ProximityRoutesKPZ
