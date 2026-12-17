import GroupApproximation.Growth.Line.Balance
import GroupApproximation.Growth.Line.LineRule
import GroupApproximation.Growth.Line.Reach

/-!
# The front after the rings of infinitely many clocks

Let `R` be a rule with countably many slow and local clocks (`IsShort`).  Almost surely the height at each
site, up to each time, is determined by the rings of finitely many clocks (`ae_exists_chains`).  So the
fronts for growing finite sets of clocks become constant at each site, from some set on and for all times
up to `T` at once.  Their limit is the front after the rings of all clocks (`exists_limit_front`).
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace GroupApproximation.Growth.Line

variable {J : Type*} {R : Rings Front J} {b l : ℕ} {M : ℝ}

/-! ### All chains end -/

/-- An exponential weight outweighs the rings of one clock. -/
theorem lintegral_exp_le (hR : R.Nonneg) (hM : ∀ j, R.rate j ≤ M) (h0 : 0 ≤ M) {a : ℝ} (ha : 0 < a)
    (e : J × ℕ) (t : ℝ) :
    ∫⁻ v, (if v ≤ t then ENNReal.ofReal (Real.exp (a * v)) else 0) ∂times R e ≤
      ENNReal.ofReal (M / a) * ENNReal.ofReal (Real.exp (a * t)) := by
  have h1 : (fun v : ℝ ↦ if v ≤ t then ENNReal.ofReal (Real.exp (a * v)) else 0) =
      (Iic t).indicator fun v ↦ ENNReal.ofReal (Real.exp (a * v)) := by
    funext v
    by_cases hv : v ≤ t
    · rw [if_pos hv, indicator_of_mem (mem_Iic.2 hv)]
    · have hv' : v ∉ Iic t := fun h ↦ hv (mem_Iic.1 h)
      rw [if_neg hv, indicator_of_notMem hv']
  have h2 : ∫⁻ v, (Iic t).indicator (fun v ↦ ENNReal.ofReal (Real.exp (a * v))) v =
      ENNReal.ofReal (Real.exp (a * t) / a) := by
    rw [lintegral_indicator measurableSet_Iic, ← integral_exp_mul_Iic ha t]
    exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic ha t)
      (Eventually.of_forall fun v ↦ (Real.exp_pos _).le)).symm
  have h3 : M * (Real.exp (a * t) / a) = M / a * Real.exp (a * t) := by ring
  rw [h1, times, lintegral_smul_measure, smul_eq_mul]
  calc ENNReal.ofReal (R.rate e.1) * ∫⁻ v in Ioc (e.2 : ℝ) ((e.2 + 1 : ℕ) : ℝ),
        (Iic t).indicator (fun v ↦ ENNReal.ofReal (Real.exp (a * v))) v
      ≤ ENNReal.ofReal M * ∫⁻ v, (Iic t).indicator (fun v ↦ ENNReal.ofReal (Real.exp (a * v))) v :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (hM e.1))
          (lintegral_mono' Measure.restrict_le_self le_rfl)
    _ = ENNReal.ofReal (M / a) * ENNReal.ofReal (Real.exp (a * t)) := by
        rw [h2, ← ENNReal.ofReal_mul h0, h3, ENNReal.ofReal_mul (div_nonneg h0 ha.le)]

/-- **Almost surely all chains that begin before the time `T` end.** -/
theorem ae_exists_chains [DecidableEq J] (hR : R.Nonneg) (hM : ∀ j, R.rate j ≤ M) (h0 : 0 ≤ M)
    {near : ℤ → Finset J} (hn : ∀ x, (near x).card ≤ b) {L : ℤ → J × ℕ → Finset ℤ}
    (hL : ∀ x e, (L x e).card ≤ l) (T : ℕ) (x : ℤ) :
    ∀ᵐ ω ∂field (times R), ∃ k,
      chains (fun x ↦ near x ×ˢ Finset.range T) L k x ((T : ℝ), true) ω = 0 := by
  -- the exponent of the weight
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 0 < a ∧ ((b * T : ℕ) : ℝ) * (l * (M / a)) ≤ 1 / 2 := by
    have h1 : 0 ≤ ((b * T : ℕ) : ℝ) * (l * M) := by positivity
    refine ⟨2 * (((b * T : ℕ) : ℝ) * (l * M)) + 1, by linarith, ?_⟩
    have h2 : ((b * T : ℕ) : ℝ) * (l * (M / (2 * (((b * T : ℕ) : ℝ) * (l * M)) + 1))) =
        ((b * T : ℕ) : ℝ) * (l * M) / (2 * (((b * T : ℕ) : ℝ) * (l * M)) + 1) := by ring
    rw [h2, div_le_iff₀ (by linarith)]
    linarith
  have h2 : ((b * T : ℕ) : ℝ≥0∞) * (l * ENNReal.ofReal (M / a)) ≤ ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_natCast (b * T), ← ENNReal.ofReal_natCast l,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ha'
  have h3 : ∀ x, (near x ×ˢ Finset.range T).card ≤ b * T := fun x ↦ by
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_right T (hn x)
  have h4 : ∀ t : ℝ, 0 ≤ t → 1 ≤ ENNReal.ofReal (Real.exp (a * t)) := fun t ht ↦
    ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg ha.le ht))
  have h5 : ∀ e, ∀ᵐ v ∂times R e, 0 ≤ v := fun e ↦
    (ae_times_mem R e).mono fun v hv ↦ (Nat.cast_nonneg _).trans hv.1.le
  have h6 : Measurable fun v : ℝ ↦ ENNReal.ofReal (Real.exp (a * v)) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  refine ae_exists_chains_eq_zero (w := fun v ↦ ENNReal.ofReal (Real.exp (a * v)))
    (q := ENNReal.ofReal (1 / 2)) (fun k ↦ ?_) (ENNReal.ofReal_lt_one.2 (by norm_num))
    ENNReal.ofReal_ne_top
  exact lintegral_chains_le h6 h3 hL h4 h5 (lintegral_exp_le hR hM h0 ha) h2 k x _ (Nat.cast_nonneg T)

/-! ### The limit -/

/-- The clocks ring at times when they may ring, no two of them at once, and all chains end. -/
structure Good (near : ℤ → Finset J) (L : ℤ → J × ℕ → Finset ℤ) (ω : J × ℕ → Reading) : Prop where
  simple : Simple ω
  mem : ∀ e v, Rung ω e v → (e.2 : ℝ) < v
  ends : ∀ (T : ℕ) (x : ℤ), ∃ k,
    chains (fun x ↦ near x ×ˢ Finset.range T) L k x ((T : ℝ), true) ω = 0

theorem ae_good [Countable J] [DecidableEq J] (hR : R.Nonneg) (hM : ∀ j, R.rate j ≤ M) (h0 : 0 ≤ M)
    {near : ℤ → Finset J} (hn : ∀ x, (near x).card ≤ b) {L : ℤ → J × ℕ → Finset ℤ}
    (hL : ∀ x e, (L x e).card ≤ l) : ∀ᵐ ω ∂field (times R), Good near L ω := by
  have h1 : ∀ e, ∀ᵐ ω ∂field (times R), ∀ i, (e.2 : ℝ) < (ω e).2 i := fun e ↦
    ae_forall_ring (times R) e (Q := fun v _ ↦ (e.2 : ℝ) < v)
      (measurableSet_lt measurable_const measurable_fst)
      ((ae_times_mem R e).mono fun v hv ↦ Eventually.of_forall fun _ ↦ hv.1)
  filter_upwards [ae_simple (times_singleton R), ae_all_iff.2 h1,
    ae_all_iff.2 fun T ↦ ae_all_iff.2 fun x ↦ ae_exists_chains hR hM h0 hn hL T x] with ω h2 h3 h4
  refine ⟨h2, ?_, h4⟩
  rintro e _ ⟨i, rfl⟩
  exact h3 e i

/-- **The front after the rings of all clocks.**  There are finite sets `A n` of clocks, which contain
each clock from some `n` on, such that the front after the rings of the clocks in `A n` up to the time `n`
becomes constant at each site as `n` grows, for all times up to `T` at once. -/
theorem exists_limit_front [Countable J] [DecidableEq J] (hR : IsShort R b l M) (h₀ : Front) :
    ∃ (A : ℕ → Finset J) (Y : ℕ → ℝ × Bool → (J × ℕ → Reading) → Front)
      (Z : (ℝ × Bool) × (J × ℕ → Reading) → Front) (S : Set (J × ℕ → Reading)),
      (∀ B : Finset J, ∀ᶠ n in atTop, B ⊆ A n) ∧
      (∀ n, IsState (fun e : J × ℕ ↦ R.move e.1) h₀ (A n ×ˢ Finset.range n) (Y n)) ∧ Measurable Z ∧
      MeasurableSet S ∧ (∀ᵐ ω ∂field (times R), ω ∈ S) ∧
      (∀ ω ∈ S, Simple ω ∧ ∀ e v, Rung ω e v → (e.2 : ℝ) < v) ∧
      ∀ ω ∈ S, ∀ (T : ℕ) (x : ℤ), ∀ᶠ n in atTop, ∀ c : ℝ × Bool, c.1 ≤ T →
        Y n c ω x = Z (c, ω) x := by
  obtain ⟨near, hn, hn'⟩ := hR.near
  obtain ⟨look, hl, hl'⟩ := hR.look
  have hmv : ∀ e : J × ℕ, Measurable (R.move e.1) := fun e ↦ hR.measurable_move e.1
  choose Y hY using exists_state (mv := fun e : J × ℕ ↦ R.move e.1) hmv h₀
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat J
  have hfin : ∀ n : ℕ, (f ⁻¹' {i | i < n}).Finite := fun n ↦ (finite_lt_nat n).preimage hf.injOn
  have hA : ∀ B : Finset J, ∀ᶠ n in atTop, B ⊆ (hfin n).toFinset := fun B ↦ by
    filter_upwards [(eventually_all_finset B).2 fun j _ ↦ eventually_gt_atTop (f j)] with n h j hj
    exact (hfin n).mem_toFinset.2 (h j hj)
  have hA' : ∀ B : Finset (J × ℕ), ∀ᶠ n in atTop, B ⊆ (hfin n).toFinset ×ˢ Finset.range n :=
    fun B ↦ by
      filter_upwards [(eventually_all_finset B).2 fun e _ ↦
        (eventually_gt_atTop (f e.1)).and (eventually_gt_atTop e.2)] with n h e he
      exact Finset.mem_product.2 ⟨(hfin n).mem_toFinset.2 (h e he).1, Finset.mem_range.2 (h e he).2⟩
  have hL : ∀ (x : ℤ) (e : J × ℕ), (insert x (look e.1)).card ≤ l + 1 := fun x e ↦
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hl e.1) 1)
  obtain ⟨S, hS, hSm, hSg⟩ := (ae_good hR.rate_nonneg hR.rate_le hR.nonneg hn hL).exists_measurable_mem
  -- from some set of clocks on, nothing changes up to the time `T`
  have h1 : ∀ ω ∈ S, ∀ (T : ℕ) (x : ℤ), ∃ N, ∀ n ≥ N, ∀ c : ℝ × Bool, c.1 ≤ T →
      Y ((hfin n).toFinset ×ˢ Finset.range n) c ω x =
        Y ((hfin N).toFinset ×ˢ Finset.range N) c ω x := by
    intro ω hω T x
    have hg := hSg ω hω
    obtain ⟨k, hk⟩ := hg.ends T x
    obtain ⟨B, hB⟩ := exists_determining (T := (T : ℝ)) hY hg.simple
      (fun x e he v hv hvT h ↦ hn' e.1 h x fun h2 ↦ he (Finset.mem_product.2
        ⟨h2, Finset.mem_range.2 (Nat.cast_lt.1 ((hg.mem e v hv).trans_le hvT))⟩))
      (fun x e h g h2 ↦ hl' e.1 h g x (h2 x (Finset.mem_insert_self _ _)) fun y hy ↦
        h2 y (Finset.mem_insert_of_mem hy)) k x ((T : ℝ), true) le_rfl hk
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hA' B)
    exact ⟨N, fun n hn c hc ↦ hB _ _ (hN n hn) (hN N le_rfl) c fun v hv ↦
      before_true.2 (hv.le.trans hc)⟩
  obtain ⟨Z, hZ, hZ'⟩ := exists_limit fun n ↦
    (hY ((hfin n).toFinset ×ˢ Finset.range n)).measurable
  refine ⟨fun n ↦ (hfin n).toFinset, fun n ↦ Y ((hfin n).toFinset ×ˢ Finset.range n), Z, S, hA,
    fun n ↦ hY _, hZ, hSm, hS, fun ω hω ↦ ⟨(hSg ω hω).simple, (hSg ω hω).mem⟩, fun ω hω T x ↦ ?_⟩
  obtain ⟨N, hN⟩ := h1 ω hω T x
  filter_upwards [eventually_ge_atTop N] with n hn c hc
  -- the limit at this moment
  have h2 : ∀ y : ℤ, ∃ N, ∀ n ≥ N, Y ((hfin n).toFinset ×ˢ Finset.range n) c ω y =
      Y ((hfin N).toFinset ×ˢ Finset.range N) c ω y := fun y ↦ by
    obtain ⟨T', hT'⟩ := exists_nat_ge c.1
    obtain ⟨N', hN'⟩ := h1 ω hω T' y
    exact ⟨N', fun n hn ↦ hN' n hn c hT'⟩
  obtain ⟨n', h3, h4⟩ := ((hZ' (c, ω) h2 x).and (eventually_ge_atTop N)).exists
  exact (hN n hn c hc).trans ((hN n' h4 c hc).symm.trans h3)

end GroupApproximation.Growth.Line
