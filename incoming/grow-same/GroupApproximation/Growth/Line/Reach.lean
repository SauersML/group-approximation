import GroupApproximation.Growth.Line.Flow

/-!
# Each height depends on finitely many rings

The height at `x` is changed by the clocks in `D x` only, and the new height after a ring of the clock `e`
depends on the old heights at the sites in `L x e`.  A *chain* from `(x, c)` is a ring of a clock in `D x`
before the moment `c`, then a site in `L x e`, then an earlier ring that changes the height there, and so
on.  `chains D L k` counts the chains with `k` rings.

* `lintegral_chains_le`: by Mecke's formula the mean number of chains with `k` rings is at most
  `q ^ k * w t`, if the weight `w` grows fast enough.
* `ae_exists_chains_eq_zero`: so for `q < 1` there is almost surely a `k` without chains.
* `exists_determining`: then finitely many clocks determine the height at `x` up to the moment `c`.

This is Harris's argument for the existence of infinite particle systems (T. E. Harris 1972), with all
chains counted at once instead of short intervals of time.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology
open scoped ENNReal

namespace GroupApproximation.Growth.Line

variable {E : Type*}

open Classical in
/-- The number of chains with `k` rings that lead back from the site `x` and the moment `c`. -/
noncomputable def chains (D : ℤ → Finset E) (L : ℤ → E → Finset ℤ) :
    ℕ → ℤ → ℝ × Bool → (E → Reading) → ℝ≥0∞
  | 0, _, _, _ => 1
  | k + 1, x, c, ω => ∑ e ∈ D x, ∑ i, if Before c ((ω e).2 i) then
      ∑ y ∈ L x e, chains D L k y ((ω e).2 i, false) ω else 0

variable {D : ℤ → Finset E} {L : ℤ → E → Finset ℤ}

/-! ### Measurability -/

theorem measurable_sum_rungs {A : Type*} [MeasurableSpace A] {f : A → Reading} (hf : Measurable f)
    {H : A × ℝ → ℝ≥0∞} (hH : Measurable H) : Measurable fun a ↦ ∑ i, H (a, (f a).2 i) := by
  have h1 : Measurable fun p : Reading × A ↦ ∑ i, H (p.2, p.1.2 i) := by
    refine measurable_rings_prod fun k ↦ ?_
    have h2 : Measurable fun p : (Fin k → ℝ) × A ↦ ∑ i : Fin k, H (p.2, p.1 i) :=
      Finset.measurable_fun_sum _ fun i _ ↦
        hH.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
    exact h2
  exact h1.comp (hf.prodMk measurable_id)

open Classical in
theorem measurable_chains (k : ℕ) : ∀ x : ℤ,
    Measurable fun z : (ℝ × Bool) × (E → Reading) ↦ chains D L k x z.1 z.2 := by
  induction k with
  | zero => exact fun _ ↦ measurable_const
  | succ k ih =>
    intro x
    change Measurable fun z : (ℝ × Bool) × (E → Reading) ↦ ∑ e ∈ D x, ∑ i,
      if Before z.1 ((z.2 e).2 i) then ∑ y ∈ L x e, chains D L k y ((z.2 e).2 i, false) z.2 else 0
    refine Finset.measurable_fun_sum _ fun e _ ↦ ?_
    refine measurable_sum_rungs (f := fun z : (ℝ × Bool) × (E → Reading) ↦ z.2 e)
      (H := fun p ↦ if Before p.1.1 p.2 then ∑ y ∈ L x e, chains D L k y (p.2, false) p.1.2 else 0)
      ((measurable_pi_apply e).comp measurable_snd) ?_
    refine Measurable.ite ?_ (Finset.measurable_fun_sum _ fun y _ ↦ ?_) measurable_const
    · exact ((measurable_fst.comp measurable_fst).prodMk measurable_snd) measurableSet_before
    · exact (ih y).comp
        ((measurable_snd.prodMk measurable_const).prodMk (measurable_snd.comp measurable_fst))

/-! ### Chains do not see later rings -/

theorem sum_dropRing (r : Reading) (i : Fin r.1) (f : ℝ → ℝ≥0∞) (h : f (r.2 i) = 0) :
    ∑ j, f ((dropRing r i).2 j) = ∑ j, f (r.2 j) := by
  obtain ⟨k, g⟩ := r
  cases k with
  | zero => exact i.elim0
  | succ k =>
    change ∑ j : Fin k, f (g (Fin.succAbove i j)) = ∑ j : Fin (k + 1), f (g j)
    have h1 : f (g i) = 0 := h
    rw [Fin.sum_univ_succAbove (fun j ↦ f (g j)) i, h1, zero_add]

section Drop

variable [DecidableEq E] {ω : E → Reading} {e : E} {i : Fin (ω e).1}

theorem sum_drop (e' : E) (f : ℝ → ℝ≥0∞) (h : f ((ω e).2 i) = 0) :
    ∑ j, f ((drop ω e i e').2 j) = ∑ j, f ((ω e').2 j) := by
  unfold drop
  by_cases h1 : e' = e
  · subst h1
    rw [Function.update_self]
    exact sum_dropRing _ _ f h
  · rw [Function.update_of_ne h1]

open Classical in
theorem chains_drop (k : ℕ) : ∀ (x : ℤ) (c : ℝ × Bool), ¬ Before c ((ω e).2 i) →
    chains D L k x c (drop ω e i) = chains D L k x c ω := by
  induction k with
  | zero => exact fun _ _ _ ↦ rfl
  | succ k ih =>
    intro x c hc
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (sum_drop e' (fun v ↦ if Before c v then
      ∑ y ∈ L x e', chains D L k y (v, false) ω else 0) (if_neg hc))
    by_cases hb : Before c ((drop ω e i e').2 j)
    · refine (if_pos hb).trans (Eq.trans ?_ (Eq.symm (if_pos hb)))
      exact Finset.sum_congr rfl fun y _ ↦ ih y _ fun h ↦ hc (hb.trans h)
    · exact (if_neg hb).trans (Eq.symm (if_neg hb))

end Drop

/-! ### The mean number of chains -/

open Classical in
/-- **The mean number of chains decreases geometrically.** -/
theorem lintegral_chains_le [DecidableEq E] {ν : E → Measure ℝ} [∀ e, IsFiniteMeasure (ν e)]
    {w : ℝ → ℝ≥0∞} {δ q : ℝ≥0∞} {n l : ℕ} (hw : Measurable w) (hD : ∀ x, (D x).card ≤ n)
    (hL : ∀ x e, (L x e).card ≤ l) (h1 : ∀ t, 0 ≤ t → 1 ≤ w t) (h0 : ∀ e, ∀ᵐ v ∂ν e, 0 ≤ v)
    (hδ : ∀ e t, ∫⁻ v, (if v ≤ t then w v else 0) ∂ν e ≤ δ * w t) (hq : n * (l * δ) ≤ q) (k : ℕ) :
    ∀ (x : ℤ) (c : ℝ × Bool), 0 ≤ c.1 →
      ∫⁻ ω, chains D L k x c ω ∂field ν ≤ q ^ k * w c.1 := by
  induction k with
  | zero =>
    intro x c hc
    change ∫⁻ _, 1 ∂field ν ≤ _
    rw [lintegral_one, measure_univ, pow_zero, one_mul]
    exact h1 _ hc
  | succ k ih =>
    intro x c _
    -- one ring of the clock `e`, and the chains that go on from it
    have h2 : ∀ e, Measurable (Function.uncurry fun (v : ℝ) (ω : E → Reading) ↦
        if Before c v then ∑ y ∈ L x e, chains D L k y (v, false) ω else 0) := fun e ↦ by
      change Measurable fun p : ℝ × (E → Reading) ↦
        if Before c p.1 then ∑ y ∈ L x e, chains D L k y (p.1, false) p.2 else 0
      refine Measurable.ite ?_ (Finset.measurable_fun_sum _ fun y _ ↦ ?_) measurable_const
      · exact (measurable_const.prodMk measurable_fst) measurableSet_before
      · exact (measurable_chains k y).comp ((measurable_fst.prodMk measurable_const).prodMk
          measurable_snd)
    have h3 : ∀ (e : E) (ω : E → Reading), (∑ i, if Before c ((ω e).2 i) then
        ∑ y ∈ L x e, chains D L k y ((ω e).2 i, false) ω else 0) =
        ∑ i, if Before c ((ω e).2 i) then
          ∑ y ∈ L x e, chains D L k y ((ω e).2 i, false) (drop ω e i) else 0 := fun e ω ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h4 : ¬ Before ((ω e).2 i, false) ((ω e).2 i) := fun h ↦ lt_irrefl _ (before_false.1 h)
      rw [Finset.sum_congr rfl fun y _ ↦ chains_drop (D := D) (L := L) k y _ h4]
    have h5 : ∀ e, ∀ᵐ v ∂ν e, ∫⁻ ω, (if Before c v then
        ∑ y ∈ L x e, chains D L k y (v, false) ω else 0) ∂field ν ≤
        l * q ^ k * (if v ≤ c.1 then w v else 0) := fun e ↦ by
      filter_upwards [h0 e] with v hv
      by_cases hb : Before c v
      · simp only [if_pos hb, if_pos hb.le]
        have h6 : ∀ y ∈ L x e, Measurable fun ω : E → Reading ↦ chains D L k y (v, false) ω :=
          fun y _ ↦ (measurable_chains k y).comp measurable_prodMk_left
        rw [lintegral_finsetSum _ h6]
        calc ∑ y ∈ L x e, ∫⁻ ω, chains D L k y (v, false) ω ∂field ν
            ≤ (L x e).card • (q ^ k * w v) :=
              Finset.sum_le_card_nsmul _ _ _ fun y _ ↦ ih y (v, false) hv
          _ ≤ l * (q ^ k * w v) := by
              rw [nsmul_eq_mul]
              exact mul_le_mul' (Nat.cast_le.2 (hL x e)) le_rfl
          _ = l * q ^ k * w v := (mul_assoc _ _ _).symm
      · simp only [if_neg hb, lintegral_zero]
        exact zero_le
    have h6 : ∀ e, ∫⁻ ω, (∑ i, if Before c ((ω e).2 i) then
        ∑ y ∈ L x e, chains D L k y ((ω e).2 i, false) ω else 0) ∂field ν ≤
        l * q ^ k * (δ * w c.1) := fun e ↦ by
      rw [lintegral_congr (h3 e)]
      refine (lintegral_ring_sum ν e (h2 e)).trans_le ((lintegral_mono_ae (h5 e)).trans ?_)
      have h7 : Measurable fun v ↦ if v ≤ c.1 then w v else 0 :=
        Measurable.ite measurableSet_Iic hw measurable_const
      rw [lintegral_const_mul _ h7]
      exact mul_le_mul' le_rfl (hδ e c.1)
    have h7 : ∀ e ∈ D x, Measurable fun ω : E → Reading ↦ ∑ i, if Before c ((ω e).2 i) then
        ∑ y ∈ L x e, chains D L k y ((ω e).2 i, false) ω else 0 := fun e _ ↦ by
      have h8 := measurable_ring_sum (h2 e) e
      have h9 : (fun ω : E → Reading ↦ ∑ i, if Before c ((ω e).2 i) then
          ∑ y ∈ L x e, chains D L k y ((ω e).2 i, false) ω else 0) = _ := funext (h3 e)
      rw [h9]
      exact h8
    calc ∫⁻ ω, chains D L (k + 1) x c ω ∂field ν
        = ∑ e ∈ D x, ∫⁻ ω, (∑ i, if Before c ((ω e).2 i) then
            ∑ y ∈ L x e, chains D L k y ((ω e).2 i, false) ω else 0) ∂field ν :=
          lintegral_finsetSum _ h7
      _ ≤ (D x).card • (l * q ^ k * (δ * w c.1)) := Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ h6 e
      _ ≤ n * (l * q ^ k * (δ * w c.1)) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul' (Nat.cast_le.2 (hD x)) le_rfl
      _ = n * (l * δ) * (q ^ k * w c.1) := by ring
      _ ≤ q * (q ^ k * w c.1) := mul_le_mul' hq le_rfl
      _ = q ^ (k + 1) * w c.1 := by ring

theorem one_le_chains (ω : E → Reading) (k : ℕ) : ∀ (x : ℤ) (c : ℝ × Bool),
    chains D L k x c ω ≠ 0 → 1 ≤ chains D L k x c ω := by
  classical
  induction k with
  | zero => exact fun _ _ _ ↦ le_rfl
  | succ k ih =>
    intro x c h
    obtain ⟨e, he, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨i, hi, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    by_cases hb : Before c ((ω e).2 i)
    · rw [if_pos hb] at h2
      obtain ⟨y, hy, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      have h4 : 1 ≤ if Before c ((ω e).2 i) then
          ∑ y ∈ L x e, chains D L k y ((ω e).2 i, false) ω else 0 := by
        rw [if_pos hb]
        exact (ih y _ h3).trans (Finset.single_le_sum
          (f := fun y ↦ chains D L k y ((ω e).2 i, false) ω) (fun _ _ ↦ zero_le) hy)
      refine h4.trans ((Finset.single_le_sum (f := fun i ↦ if Before c ((ω e).2 i) then
        ∑ y ∈ L x e, chains D L k y ((ω e).2 i, false) ω else 0) (fun _ _ ↦ zero_le) hi).trans ?_)
      exact Finset.single_le_sum (f := fun e ↦ ∑ i, if Before c ((ω e).2 i) then
        ∑ y ∈ L x e, chains D L k y ((ω e).2 i, false) ω else 0) (fun _ _ ↦ zero_le) he
    · rw [if_neg hb] at h2
      exact (h2 rfl).elim

/-- **Almost surely all chains end.** -/
theorem ae_exists_chains_eq_zero {ν : E → Measure ℝ} {w : ℝ → ℝ≥0∞} {q : ℝ≥0∞} {x : ℤ}
    {c : ℝ × Bool}
    (h : ∀ k, ∫⁻ ω, chains D L k x c ω ∂field ν ≤ q ^ k * w c.1) (hq : q < 1) (hc : w c.1 ≠ ∞) :
    ∀ᵐ ω ∂field ν, ∃ k, chains D L k x c ω = 0 := by
  have h1 : Tendsto (fun k : ℕ ↦ q ^ k * w c.1) atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.mul_const (b := w c.1)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inr hc)
    rwa [zero_mul] at h2
  have h3 : ∫⁻ ω, ⨅ k, chains D L k x c ω ∂field ν = 0 :=
    le_antisymm (ge_of_tendsto' h1 fun k ↦
      (lintegral_mono fun ω ↦ iInf_le (fun k ↦ chains D L k x c ω) k).trans (h k)) zero_le
  have h4 : Measurable fun ω : E → Reading ↦ ⨅ k, chains D L k x c ω :=
    Measurable.iInf fun k ↦ (measurable_chains k x).comp measurable_prodMk_left
  filter_upwards [(lintegral_eq_zero_iff h4).1 h3] with ω hω
  by_contra h5
  have h6 : (1 : ℝ≥0∞) ≤ ⨅ k, chains D L k x c ω :=
    le_iInf fun k ↦ one_le_chains ω k x c fun h7 ↦ h5 ⟨k, h7⟩
  have h7 : ⨅ k, chains D L k x c ω = 0 := hω
  rw [h7] at h6
  exact one_ne_zero (le_antisymm h6 zero_le)

/-! ### What the end of all chains means -/

/-- **If there are no chains with `k` rings, then finitely many clocks determine the height.** -/
theorem exists_determining {mv : E → Front → Front} {h₀ : Front}
    {Y : Finset E → ℝ × Bool → (E → Reading) → Front} (hY : ∀ Λ, IsState mv h₀ Λ (Y Λ))
    {ω : E → Reading} (hω : Simple ω) {T : ℝ}
    (hout : ∀ x, ∀ e ∉ D x, ∀ v, Rung ω e v → v ≤ T → ∀ h : Front, mv e h x = h x)
    (hin : ∀ (x : ℤ) (e : E) (h g : Front), (∀ y ∈ L x e, h y = g y) → mv e h x = mv e g x) (k : ℕ) :
    ∀ (x : ℤ) (c : ℝ × Bool), c.1 ≤ T → chains D L k x c ω = 0 →
      ∃ A : Finset E, ∀ Λ Λ' : Finset E, A ⊆ Λ → A ⊆ Λ' →
        ∀ c', (∀ v, Before c' v → Before c v) → Y Λ c' ω x = Y Λ' c' ω x := by
  classical
  induction k with
  | zero => exact fun _ _ _ h ↦ (one_ne_zero (α := ℝ≥0∞) h).elim
  | succ k ih =>
    intro x c hc h
    choose! A hA using ih
    refine ⟨D x ∪ (D x).biUnion fun e ↦ (Finset.univ : Finset (Fin (ω e).1)).biUnion fun i ↦
      (L x e).biUnion fun y ↦ A y ((ω e).2 i, false), fun Λ Λ' h1 h2 c' hc' ↦ ?_⟩
    refine (hY Λ).agree (hY Λ') hω (Finset.subset_union_left.trans h1)
      (Finset.subset_union_left.trans h2)
      (fun e he v hv hb ↦ hout x e he v hv ((hc' v hb).le.trans hc)) ?_
    rintro e he _ ⟨i, rfl⟩ hb
    refine hin x e _ _ fun y hy ↦ ?_
    have h3 : A y ((ω e).2 i, false) ⊆ D x ∪ (D x).biUnion fun e ↦
        (Finset.univ : Finset (Fin (ω e).1)).biUnion fun i ↦
          (L x e).biUnion fun y ↦ A y ((ω e).2 i, false) := fun a ha ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ i, Finset.mem_biUnion.2 ⟨y, hy, ha⟩⟩⟩)
    have h4 : chains D L k y ((ω e).2 i, false) ω = 0 := by
      have h5 := Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 h e he) i (Finset.mem_univ i)
      rw [if_pos (hc' _ hb)] at h5
      exact Finset.sum_eq_zero_iff.1 h5 y hy
    exact hA y _ ((hc' _ hb).le.trans hc) h4 Λ Λ' (h3.trans h1) (h3.trans h2) _ fun _ h5 ↦ h5

end GroupApproximation.Growth.Line
