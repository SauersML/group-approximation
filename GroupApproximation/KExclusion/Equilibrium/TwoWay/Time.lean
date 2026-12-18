import GroupApproximation.KExclusion.Equilibrium.TwoWay.Joined
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Line
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Statement

/-!
# The process on the line in time, with jumps in both directions

* `mean_pairAfter_add`: after the time `s` the process on the line goes on with fresh clocks.
* `continuous_mean_time`: the means are continuous in the time.

The plan is that of `KExclusion/Equilibrium/Line`, which has one clock at each bond: the statement
is known for finitely many clocks, where the means form a semigroup, and passes to the limit of
large boxes.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

open Growth (Rings)
open Growth.Line (Reading Simple IsLast IsRecord Rung Before)

variable {K : ℕ} {p q : ℝ}

/-! ### The list of the rings at nearby moments -/

/-- If the same rings lie before two moments, then the lists at these moments are the same. -/
theorem record_congr_moment {J : Type*} {A : Finset J} {N : ℕ}
    {L : ℝ × Bool → (J × ℕ → Reading) → List A} (hL : IsRecord A N L) {ω : J × ℕ → Reading}
    (hω : Simple ω) {c c' : ℝ × Bool}
    (h : ∀ e ∈ A ×ˢ Finset.range N, ∀ v, Rung ω e v → (Before c v ↔ Before c' v)) :
    L c ω = L c' ω := by
  rcases Growth.Line.none_or_last (A ×ˢ Finset.range N) c ω with h₀ | ⟨e, v, h'⟩
  · exact (hL.none c ω hω h₀).trans
      (hL.none c' ω hω fun e he v hv hb ↦ h₀ e he v hv ((h e he v hv).2 hb)).symm
  · have h'' : IsLast (A ×ˢ Finset.range N) c' ω e v :=
      ⟨h'.mem, h'.rung, (h e h'.mem v h'.rung).1 h'.before,
        fun e₁ he₁ w hw hb ↦ h'.le e₁ he₁ w hw ((h e₁ he₁ w hw).2 hb)⟩
    exact (hL.last c ω hω e v h').trans (hL.last c' ω hω e v h'').symm

/-- It doesn't matter how many units of time are heard, if all rings before the moment `c` are
among them. -/
theorem record_longer {J : Type*} {A : Finset J} {M N : ℕ} (hMN : M ≤ N)
    {L L' : ℝ × Bool → (J × ℕ → Reading) → List A} (hL : IsRecord A M L) (hL' : IsRecord A N L')
    {ω : J × ℕ → Reading} (hω : Simple ω) {c : ℝ × Bool}
    (h : ∀ e v, Rung ω e v → Before c v → e.2 < M) : L c ω = L' c ω := by
  have hs : A ×ˢ Finset.range M ⊆ A ×ˢ Finset.range N :=
    Finset.product_subset_product_right (Finset.range_mono hMN)
  revert h
  refine Growth.Line.ring_induction (A ×ˢ Finset.range N) ω
    (motive := fun c ↦ (∀ e v, Rung ω e v → Before c v → e.2 < M) → L c ω = L' c ω)
    (fun c ih h ↦ ?_) c
  rcases Growth.Line.none_or_last (A ×ˢ Finset.range N) c ω with h₀ | ⟨e, v, h'⟩
  · exact (hL.none c ω hω fun e he ↦ h₀ e (hs he)).trans (hL'.none c ω hω h₀).symm
  · have h'' : IsLast (A ×ˢ Finset.range M) c ω e v :=
      ⟨Finset.mem_product.2 ⟨(Finset.mem_product.1 h'.mem).1,
        Finset.mem_range.2 (h e v h'.rung h'.before)⟩, h'.rung, h'.before,
        fun e₁ he₁ ↦ h'.le e₁ (hs he₁)⟩
    rw [hL.last c ω hω e v h'', hL'.last c ω hω e v h',
      ih e h'.mem v h'.rung h'.before fun e₁ w hw hb ↦ h e₁ w hw (h'.before.trans hb)]

/-! ### Fresh clocks -/

section Means

variable (f : (ℤ → ℕ) × (ℤ → ℕ) →ᵇ ℝ)

/-- The mean in a box is a measurable function of the start. -/
theorem stronglyMeasurable_mean (K : ℕ) (p q : ℝ) (n : ℕ) (t : ℝ≥0) :
    StronglyMeasurable fun z ↦ ∫ ω, f (pairBox K p q n t (z, ω)) ∂law p q :=
  (f.continuous.stronglyMeasurable.comp_measurable
    (measurable_pairBox K p q n t)).integral_prod_right'

/-- In a box the process goes on with fresh clocks after the time `s`. -/
theorem mean_pairBox_add (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) (s t : ℝ≥0)
    (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    ∫ ω, f (pairBox K p q n (s + t) (z, ω)) ∂law p q =
      ∫ ω, ∫ ω', f (pairBox K p q n t (pairBox K p q n s (z, ω), ω')) ∂law p q ∂law p q := by
  have hb : ∀ z, |f z| ≤ ‖f‖ := abs_apply_le f
  have hb' : ∀ z, |(pairRings K p q (box n)).semi t f z| ≤ ‖f‖ := fun z ↦ by
    rw [← mean_pairBox hp hq n t z hb]
    exact abs_integral_le_of_abs_le fun ω ↦ hb _
  calc ∫ ω, f (pairBox K p q n (s + t) (z, ω)) ∂law p q
      = (pairRings K p q (box n)).semi ((s + t : ℝ≥0) : ℝ) f z :=
        mean_pairBox hp hq n (s + t) z hb
    _ = (pairRings K p q (box n)).semi s ((pairRings K p q (box n)).semi t f) z := by
        rw [NNReal.coe_add, Rings.semi_add (Rings.tame_of_bounded hb)]
    _ = ∫ ω, (pairRings K p q (box n)).semi t f (pairBox K p q n s (z, ω)) ∂law p q :=
        (mean_pairBox hp hq n s z hb').symm
    _ = ∫ ω, ∫ ω', f (pairBox K p q n t (pairBox K p q n s (z, ω), ω')) ∂law p q ∂law p q :=
        integral_congr_ae (ae_of_all _ fun ω ↦ (mean_pairBox hp hq n t _ hb).symm)

/-- **After the time `s` the process on the line goes on with fresh clocks.** -/
theorem mean_pairAfter_add (hp : 0 ≤ p) (hq : 0 ≤ q) (s t : ℝ≥0) (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    ∫ ω, f (pairAfter K p q (s + t) (z, ω)) ∂law p q =
      ∫ ω, ∫ ω', f (pairAfter K p q t (pairAfter K p q s (z, ω), ω')) ∂law p q ∂law p q := by
  have h1 := tendsto_mean K p q (s + t) f (tendsto_const_nhds (x := z) (f := atTop))
  simp only [mean_pairBox_add f hp hq] at h1
  refine tendsto_nhds_unique h1 ?_
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) (fun n ↦ ?_) (integrable_const _)
    (fun n ↦ ae_of_all _ fun ω ↦ abs_integral_le_of_abs_le fun ω' ↦ abs_apply_le f _)
    (ae_of_all _ fun ω ↦ tendsto_mean K p q t f (tendsto_pairBox tendsto_const_nhds K p q s ω))
  exact ((stronglyMeasurable_mean f K p q n t).comp_measurable
    ((measurable_pairBox K p q n s).comp measurable_prodMk_left)).aestronglyMeasurable

end Means

/-! ### Continuity in the time -/

/-- Almost surely every ring comes after the beginning of its unit of time. -/
theorem ae_late (p q : ℝ) :
    ∀ᵐ ω ∂law p q, ∀ (e : (ℤ × Bool) × ℕ) (v : ℝ), Rung ω e v → (e.2 : ℝ) < v := by
  filter_upwards [Growth.Line.ae_rates_mem (rate p q)] with ω h e v hv
  obtain ⟨i, rfl⟩ := hv
  exact (h e i).1

/-- A given time is no time of a ring. -/
theorem ae_not_rung (p q t : ℝ) : ∀ᵐ ω ∂law p q, ∀ e : (ℤ × Bool) × ℕ, ¬ Rung ω e t := by
  have hz : volume {t} = 0 := measure_singleton _
  have h₀ : ∀ᵐ v : ℝ, v ≠ t :=
    (measure_eq_zero_iff_ae_notMem.1 hz).mono fun v hv h ↦ hv (mem_singleton_iff.2 h)
  have h : ∀ᵐ ω ∂law p q, ∀ (e : (ℤ × Bool) × ℕ) (k : Fin (ω e).1), (ω e).2 k ≠ t := by
    unfold law
    refine ae_all_iff.2 fun e ↦ ?_
    have h₁ : ∀ᵐ v ∂Growth.Line.rates (rate p q) e, v ≠ t :=
      Measure.ae_smul_measure (ae_restrict_of_ae h₀) _
    exact Growth.Line.ae_forall_ring _ e (Q := fun v _ ↦ v ≠ t)
      (measurable_fst (measurableSet_singleton t).compl)
      (h₁.mono fun _ hv ↦ ae_of_all _ fun _ ↦ hv)
  filter_upwards [h] with ω hω e he
  obtain ⟨k, hk⟩ := he
  exact hω e k hk

/-- **One box is large enough for all times up to `N`**, as far as the place `j` is concerned. -/
theorem rowAfter_eq_run {ω : Readings} (hω : ω ∈ good p q)
    (hl : ∀ (e : (ℤ × Bool) × ℕ) (v : ℝ), Rung ω e v → (e.2 : ℝ) < v) (N : ℕ) (j : ℤ) :
    ∃ n : ℕ, ∀ t : ℝ≥0, (t : ℝ) ≤ N → ∀ x : ℤ → ℕ,
      rowAfter K p q t (x, ω) j =
        (rowRings K p q (box n)).run x (heard (box n) N ((t : ℝ), true) ω) j := by
  obtain ⟨n₀, h⟩ := exists_box (touchesBond_hop K) (R := fun n ↦ rowRings K p q (box n))
    (fun _ _ _ ↦ rfl) (L := fun n ↦ heard (box n) N) (fun n ↦ isRecord_heard (box n) N)
    (isGood_of_mem hω).1 ((isGood_of_mem hω).2 N j)
  refine ⟨n₀, fun t ht x ↦ ?_⟩
  obtain ⟨n₁, h₁⟩ := rowAfter_eq_rowBox K p q t ω j
  have h₂ : heard (box (max n₀ n₁)) ⌈(t : ℝ)⌉₊ ((t : ℝ), true) ω =
      heard (box (max n₀ n₁)) N ((t : ℝ), true) ω :=
    record_longer (Nat.ceil_le.2 ht) (isRecord_heard _ _) (isRecord_heard _ _)
      (isGood_of_mem hω).1 fun e v hv hb ↦
        Nat.cast_lt.1 (((hl e v hv).trans_le hb.le).trans_le (Nat.le_ceil (t : ℝ)))
  rw [h₁ _ (le_max_right n₀ n₁) x, rowBox_of_good hω, h₂]
  exact h _ (le_max_left n₀ n₁) x _

/-- **If no clock rings at the time `t₀`, then the row is continuous in the time there.** -/
theorem tendsto_rowAfter_time {ω : Readings} (hω : ω ∈ good p q)
    (hl : ∀ (e : (ℤ × Bool) × ℕ) (v : ℝ), Rung ω e v → (e.2 : ℝ) < v) {t₀ : ℝ≥0}
    (h₀ : ∀ e : (ℤ × Bool) × ℕ, ¬ Rung ω e t₀) (x : ℤ → ℕ) :
    Tendsto (fun t ↦ rowAfter K p q t (x, ω)) (𝓝 t₀) (𝓝 (rowAfter K p q t₀ (x, ω))) := by
  refine tendsto_pi_nhds.2 fun j ↦ tendsto_const_nhds.congr' ?_
  obtain ⟨n, h⟩ := rowAfter_eq_run (K := K) hω hl (⌈(t₀ : ℝ)⌉₊ + 1) j
  have hN : (t₀ : ℝ) < ((⌈(t₀ : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have coe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝 t₀) (𝓝 (t₀ : ℝ)) :=
    NNReal.continuous_coe.tendsto t₀
  have e₁ : ∀ᶠ t : ℝ≥0 in 𝓝 t₀, ∀ e ∈ box n ×ˢ Finset.range (⌈(t₀ : ℝ)⌉₊ + 1), ∀ v,
      Rung ω e v → (Before ((t₀ : ℝ), true) v ↔ Before ((t : ℝ), true) v) := by
    refine (Finset.eventually_all _).2 fun e _ ↦ ?_
    refine (eventually_all_finite (finite_range (ω e).2)).2 fun v hv ↦ ?_
    have hne : v ≠ t₀ := fun hv' ↦ h₀ e (hv' ▸ hv)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [coe.eventually (eventually_gt_nhds hlt)] with t ht
      exact iff_of_true (Or.inl hlt) (Or.inl ht)
    · filter_upwards [coe.eventually (eventually_lt_nhds hgt)] with t ht
      exact iff_of_false (fun hb ↦ absurd hb.le (not_le.2 hgt))
        fun hb ↦ absurd hb.le (not_le.2 ht)
  filter_upwards [e₁, coe.eventually (eventually_lt_nhds hN)] with t h₁ h₂
  rw [h t₀ hN.le x, h t h₂.le x,
    record_congr_moment (isRecord_heard (box n) _) (isGood_of_mem hω).1 h₁]

/-- **The mean is a continuous function of the time.** -/
theorem continuous_mean_time (K : ℕ) (p q : ℝ) (f : (ℤ → ℕ) × (ℤ → ℕ) →ᵇ ℝ)
    (z : (ℤ → ℕ) × (ℤ → ℕ)) :
    Continuous fun t ↦ ∫ ω, f (pairAfter K p q t (z, ω)) ∂law p q := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (Eventually.of_forall fun t ↦ ?_)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
    (integrable_const _) ?_
  · exact (f.continuous.stronglyMeasurable.comp_measurable
      ((measurable_pairAfter K p q t).comp measurable_prodMk_left)).aestronglyMeasurable
  · filter_upwards [ae_good p q, ae_late p q, ae_not_rung p q t₀] with ω h₁ h₂ h₃
    exact (f.continuous.tendsto _).comp
      ((tendsto_rowAfter_time h₁ h₂ h₃ z.1).prodMk_nhds (tendsto_rowAfter_time h₁ h₂ h₃ z.2))

/-! ### The motions -/

/-- **Two rows with the same clocks are a motion.** -/
theorem motion_pair (K : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Motion (law p q) (atMost K ×ˢ atMost K) (pairAfter K p q) where
  measurable := measurable_pairAfter K p q
  mem t _ hz := ae_of_all _ fun ω ↦ ⟨rowAfter_le hz.1 t ω, rowAfter_le hz.2 t ω⟩
  cont t f := (continuous_mean K p q t f).continuousOn
  time z _ f := continuous_mean_time K p q f z
  add s t z _ f := mean_pairAfter_add f hp hq s t z

/-- **One row is a motion.** -/
theorem motion_row (K : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Motion (law p q) (atMost K) (rowAfter K p q) where
  measurable := measurable_rowAfter K p q
  mem t _ hx := ae_of_all _ fun ω ↦ rowAfter_le hx t ω
  cont t f := ((continuous_mean K p q t (f.compContinuous ⟨Prod.fst, continuous_fst⟩)).comp
    (continuous_id.prodMk continuous_id)).continuousOn
  time x _ f := continuous_mean_time K p q (f.compContinuous ⟨Prod.fst, continuous_fst⟩) (x, x)
  add s t x _ f :=
    mean_pairAfter_add (f.compContinuous ⟨Prod.fst, continuous_fst⟩) hp hq s t (x, x)

/-! ### All places are alike -/

/-- **The row seen from the next place.**  Between two silent bonds it is the row that starts from
the moved start and hears the moved clocks. -/
theorem run_moved {A B : Finset (ℤ × Bool)} {N : ℕ} {L : ℝ × Bool → Readings → List A}
    {L' : ℝ × Bool → Readings → List B} (hL : IsRecord A N L) (hL' : IsRecord B N L')
    {ω : Readings} (hω : Simple ω) (hω' : Simple (moveClocks ω)) {a b : ℤ}
    (ha : Silent (moveClocks ω) N a) (hb : Silent (moveClocks ω) N b)
    (hAB : ∀ (i : ℤ) (d : Bool), a < i → i < b → ((i + 1, d) ∈ A ↔ (i, d) ∈ B)) (x : ℤ → ℕ)
    (c : ℝ × Bool) :
    ∀ l, a < l → l ≤ b → shift ((rowRings K p q A).run x (L c ω)) l =
      (rowRings K p q B).run (shift x) (L' c (moveClocks ω)) l := by
  let C : Finset (ℤ × Bool) := B ∪ A.image fun e ↦ (e.1 - 1, e.2)
  let D : Finset (ℤ × Bool) := C.image fun e ↦ (e.1 + 1, e.2)
  have hA : A ×ˢ Finset.range N ⊆ D ×ˢ Finset.range N := by
    refine Finset.product_subset_product_left fun e he ↦
      Finset.mem_image.2 ⟨(e.1 - 1, e.2), ?_, Prod.ext (sub_add_cancel e.1 1) rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, he, rfl⟩)
  have hB : B ×ˢ Finset.range N ⊆ C ×ˢ Finset.range N :=
    Finset.product_subset_product_left Finset.subset_union_left
  have back : ∀ e ∈ D ×ˢ Finset.range N, ∃ e' ∈ C ×ˢ Finset.range N,
      ∀ v, Rung ω e v → Rung (moveClocks ω) e' v := by
    rintro ⟨e, m⟩ he
    obtain ⟨he₁, he₂⟩ := Finset.mem_product.1 he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he₁
    exact ⟨(u, m), Finset.mem_product.2 ⟨hu, he₂⟩, fun _ hv ↦ hv⟩
  refine Growth.Line.ring_induction (C ×ˢ Finset.range N) (moveClocks ω)
    (motive := fun c ↦ ∀ l, a < l → l ≤ b → shift ((rowRings K p q A).run x (L c ω)) l =
      (rowRings K p q B).run (shift x) (L' c (moveClocks ω)) l) (fun c ih ↦ ?_) c
  rcases Growth.Line.none_or_last (C ×ˢ Finset.range N) c (moveClocks ω) with
    h | ⟨⟨⟨i, d⟩, n⟩, v, h⟩
  · have h₀ : ∀ e ∈ A ×ˢ Finset.range N, ∀ v, Rung ω e v → ¬ Before c v := by
      intro e he v hv
      obtain ⟨e', he', hr⟩ := back e (hA he)
      exact h e' he' v (hr v hv)
    intro l _ _
    rw [hL.none c ω hω h₀, hL'.none c _ hω' fun e he ↦ h e (hB he)]
    rfl
  · have hm := Finset.mem_product.1 h.mem
    have hn : n < N := Finset.mem_range.1 hm.2
    have h₁ : IsLast (D ×ˢ Finset.range N) c ω ((i + 1, d), n) v := by
      refine ⟨Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨(i, d), hm.1, rfl⟩, hm.2⟩, h.rung,
        h.before, fun e he w hw hc ↦ ?_⟩
      obtain ⟨e', he', hr⟩ := back e he
      exact h.le e' he' w (hr w hw) hc
    have hia : i ≠ a := fun hi ↦ ha.not_rung d hn v (by rw [← hi]; exact h.rung)
    have hib : i ≠ b := fun hi ↦ hb.not_rung d hn v (by rw [← hi]; exact h.rung)
    have ih' : ∀ l, a < l → l ≤ b →
        shift ((rowRings K p q A).run x (L (v, false) ω)) l =
          (rowRings K p q B).run (shift x) (L' (v, false) (moveClocks ω)) l :=
      ih ((i, d), n) h.mem v h.rung h.before
    intro l hl₁ hl₂
    have hl := ih' l hl₁ hl₂
    change (rowRings K p q A).run x (L c ω) (l + 1) = _
    rw [run_ring (move := hop K) (R := rowRings K p q A) (fun _ _ ↦ rfl) hL hA hω h₁ hn x,
      run_ring (move := hop K) (R := rowRings K p q B) (fun _ _ ↦ rfl) hL' hB hω' h hn (shift x)]
    by_cases hi : a < i ∧ i < b
    · by_cases hiB : (i, d) ∈ B
      · rw [if_pos hiB, if_pos ((hAB i d hi.1 hi.2).2 hiB)]
        exact (congrFun (hop_shift K (i, d) _) l).symm.trans
          (hop_congr (ih' i hi.1 hi.2.le) (ih' (i + 1) (by omega) (by omega)) hl)
      · rw [if_neg hiB, if_neg fun h' ↦ hiB ((hAB i d hi.1 hi.2).1 h')]
        exact hl
    · have h₂ : l ≠ i := by omega
      have h₃ : l ≠ i + 1 := by omega
      have h₄ : l + 1 ≠ i + 1 := by omega
      have h₅ : l + 1 ≠ i + 1 + 1 := by omega
      have out : ∀ (E : Finset (ℤ × Bool)) (k m : ℤ) (y : ℤ → ℕ), m ≠ k → m ≠ k + 1 →
          (if (k, d) ∈ E then hop K (k, d) y else y) m = y m := by
        intro E k m y hk hk'
        split_ifs
        · exact hop_of_ne (c := (k, d)) hk hk'
        · rfl
      rw [out A (i + 1) (l + 1) _ h₄ h₅, out B i l _ h₂ h₃]
      exact hl

theorem shift_rowAfter {ω : Readings} (hω : ω ∈ good p q) (hω' : moveClocks ω ∈ good p q)
    (t : ℝ≥0) (x : ℤ → ℕ) :
    shift (rowAfter K p q t (x, ω)) = rowAfter K p q t (shift x, moveClocks ω) := by
  funext j
  obtain ⟨⟨a, ha, sa⟩, b, hb, sb⟩ := (isGood_of_mem hω').2 ⌈(t : ℝ)⌉₊ j
  obtain ⟨n₁, h₁⟩ := rowAfter_eq_rowBox K p q t ω (j + 1)
  obtain ⟨n₂, h₂⟩ := rowAfter_eq_rowBox K p q t (moveClocks ω) j
  obtain ⟨n, hn₁, hn₂, hn⟩ : ∃ n : ℕ, n₁ ≤ n ∧ n₂ ≤ n ∧ a.natAbs + b.natAbs + 1 ≤ n :=
    ⟨n₁ + n₂ + (a.natAbs + b.natAbs + 1), by omega, by omega, by omega⟩
  have e₁ := h₁ n hn₁ x
  have e₂ := h₂ n hn₂ (shift x)
  rw [rowBox_of_good hω] at e₁
  rw [rowBox_of_good hω'] at e₂
  have hAB : ∀ (i : ℤ) (d : Bool), a < i → i < b → ((i + 1, d) ∈ box n ↔ (i, d) ∈ box n) := by
    intro i d hi hi'
    rw [mem_box, mem_box]
    omega
  have key := run_moved (K := K) (p := p) (q := q) (isRecord_heard (box n) ⌈(t : ℝ)⌉₊)
    (isRecord_heard (box n) ⌈(t : ℝ)⌉₊) (isGood_of_mem hω).1 (isGood_of_mem hω').1 sa sb hAB x
    ((t : ℝ), true) j ha hb.le
  exact e₁.trans (key.trans e₂.symm)

/-- **The motion of two rows looks the same from the next place.** -/
theorem integral_shift_pairAfter (K : ℕ) (p q : ℝ) (t : ℝ≥0) (z : (ℤ → ℕ) × (ℤ → ℕ))
    (f : (ℤ → ℕ) × (ℤ → ℕ) →ᵇ ℝ) :
    ∫ ω, f (Prod.map shift shift (pairAfter K p q t (z, ω))) ∂law p q =
      ∫ ω, f (pairAfter K p q t (Prod.map shift shift z, ω)) ∂law p q := by
  have hm : Measurable fun ω ↦ pairAfter K p q t (Prod.map shift shift z, ω) :=
    (measurable_pairAfter K p q t).comp measurable_prodMk_left
  have h₁ : ∫ ω, f (pairAfter K p q t (Prod.map shift shift z, ω)) ∂law p q =
      ∫ ω, f (pairAfter K p q t (Prod.map shift shift z, moveClocks ω)) ∂law p q := by
    have h₂ := integral_map (μ := law p q)
      (measurePreserving_moveClocks p q).measurable.aemeasurable
      (f := fun ω ↦ f (pairAfter K p q t (Prod.map shift shift z, ω)))
      (f.continuous.stronglyMeasurable.comp_measurable hm).aestronglyMeasurable
    rwa [(measurePreserving_moveClocks p q).map_eq] at h₂
  rw [h₁]
  refine integral_congr_ae ?_
  filter_upwards [ae_good p q,
    (measurePreserving_moveClocks p q).quasiMeasurePreserving.ae (ae_good p q)] with ω h₂ h₃
  exact congrArg f (Prod.ext (shift_rowAfter h₂ h₃ t z.1) (shift_rowAfter h₂ h₃ t z.2))

/-- The motion of one row looks the same from the next place. -/
theorem integral_shift_rowAfter (K : ℕ) (p q : ℝ) (t : ℝ≥0) (x : ℤ → ℕ) (f : (ℤ → ℕ) →ᵇ ℝ) :
    ∫ ω, f (shift (rowAfter K p q t (x, ω))) ∂law p q =
      ∫ ω, f (rowAfter K p q t (shift x, ω)) ∂law p q :=
  integral_shift_pairAfter K p q t (x, x) (f.compContinuous ⟨Prod.fst, continuous_fst⟩)

end GroupApproximation.KExclusion.Equilibrium.TwoWay
