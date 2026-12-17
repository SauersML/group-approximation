import GroupApproximation.SmoothCAT.Charts

/-!
# Spheres are flat at the points that are served by a translation

`isFlatAt_of_serves`: let the translation by a vector `u` of a chart decrease the distance from `o` at a positive
rate near a point `x`. Then the sphere around `o` through `x` has a collar near `x` (`IsFlatAt`). The collar takes
`(q, s)` to the point with the coordinates `(v q - s σ u, pr q)`. It is open by the intermediate value theorem: each
line in the direction `u` near `x` meets the sphere.
-/

open Set Metric Filter Topology

namespace SmoothCAT

set_option linter.unusedSectionVars false

section

variable {D : ℝ → ℝ → ℝ → ℝ} {m k : ℕ} {Y V Λ : Type} [MetricSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MetricSpace Λ] {U : Set Y} {v : Y → V} {pr : Y → Λ} {C : ℝ}

theorem IsChart.inj (h : IsChart D m k U v pr C) {y q : Y} (hy : y ∈ U) (hq : q ∈ U) (e1 : v y = v q)
    (e2 : pr y = pr q) : y = q := by
  have k := h.le y hy q hq
  rw [e1, e2, sub_self, norm_zero, dist_self, add_zero, mul_zero] at k
  exact dist_le_zero.1 k

/-- A local inverse `S` of the chart. The distance from `o` decreases along `u` at the rate `a`. -/
theorem IsChart.exists_box (h : IsChart D m k U v pr C) {u : V} {g : ℝ → Y → Y} {o x : Y} {a : ℝ} (xU : x ∈ U)
    (hg : IsShift U v pr u g x) (hs : Serves g x a fun y => dist y o) :
    ∃ ε > 0, ∃ η > 0, ∃ S : V × Λ → Y,
      (∀ w, dist w (v x, pr x) < ε → S w ∈ U ∧ v (S w) = w.1 ∧ pr (S w) = w.2) ∧
      ∀ (w : V × Λ) (s : ℝ), 0 ≤ s → s ≤ η → dist w (v x, pr x) < ε →
        dist (w.1 + s • u, w.2) (v x, pr x) < ε → dist (S (w.1 + s • u, w.2)) o ≤ dist (S w) o - a * s := by
  have C0 : 0 < C := one_pos.trans_le h.one_le
  obtain ⟨ε₂, e2, s2⟩ := Metric.isOpen_iff.1 h.image (v x, pr x) ⟨x, xU, rfl⟩
  have ex : ∀ w : V × Λ, ∃ y, dist w (v x, pr x) < ε₂ → y ∈ U ∧ v y = w.1 ∧ pr y = w.2 := fun w => by
    by_cases k : dist w (v x, pr x) < ε₂
    · obtain ⟨y, y1, y2⟩ := s2 (mem_ball.2 k)
      exact ⟨y, fun _ => ⟨y1, congrArg Prod.fst y2, congrArg Prod.snd y2⟩⟩
    · exact ⟨x, fun k' => absurd k' k⟩
  choose S hS using ex
  obtain ⟨η1, p1, k1⟩ := hg
  obtain ⟨η2, p2, k2⟩ := hs
  obtain ⟨ε₁, e1, near⟩ := Metric.eventually_nhds_iff.1 (k1.and k2)
  have C2 : 0 < 2 * C := by linarith
  have q1 : ∀ w : V × Λ, dist w (v x, pr x) < min ε₂ (ε₁ / (2 * C)) → dist w (v x, pr x) < ε₂ := fun w hw =>
    hw.trans_le (min_le_left _ _)
  refine ⟨min ε₂ (ε₁ / (2 * C)), lt_min e2 (div_pos e1 C2), min η1 η2, lt_min p1 p2, S,
    fun w hw => hS w (q1 w hw), fun w s s0 s1 hw hw' => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hS w (q1 w hw)
  obtain ⟨b1, b2, b3⟩ := hS _ (q1 _ hw')
  have d : dist (S w) x < ε₁ := by
    have c1 := h.le (S w) a1 x xU
    rw [a2, a3, ← dist_eq_norm] at c1
    have c2 : dist w.1 (v x) ≤ dist w (v x, pr x) := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have c3 : dist w.2 (pr x) ≤ dist w (v x, pr x) := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have c4 := (lt_div_iff₀ C2).1 (hw.trans_le (min_le_right _ _))
    have c5 := mul_le_mul_of_nonneg_left (add_le_add c2 c3) C0.le
    linarith
  obtain ⟨n1, n2⟩ := near d
  obtain ⟨m1, m2, m3, -⟩ := n1 s s0 (s1.trans (min_le_left _ _))
  have e : S (w.1 + s • u, w.2) = g s (S w) :=
    h.inj b1 m1 (by rw [b2, m2, a2]) (by rw [b3, m3, a3])
  rw [e]
  exact n2 s s0 (s1.trans (min_le_right _ _))

end

/-- **A sphere is flat at a point that is served by a translation.** -/
theorem isFlatAt_of_serves {m m' : ℕ} {D : ℝ → ℝ → ℝ → ℝ} {Y : Type} [MetricSpace Y] {o : Y} {r : ℝ}
    {x : sphere o r} {g : ℝ → Y → Y} (hg : g ∈ Translations m m' D Y (x : Y)) {a : ℝ} (a0 : 0 < a)
    (hs : Serves g (x : Y) a fun y => dist y o) : IsFlatAt o r x := by
  obtain ⟨k, V, Λ, i1, i2, i3, U, v, pr, C, u, -, h, xU, hg'⟩ := hg
  have C1 : 1 ≤ C := h.one_le
  have C0 : 0 < C := one_pos.trans_le C1
  have C2 : 0 < 2 * C := by linarith
  obtain ⟨ε, ε0, η, η0, S, hS, mono⟩ := h.exists_box xU hg' hs
  obtain ⟨N, hN⟩ : ∃ N, N = ‖u‖ + 1 := ⟨_, rfl⟩
  have uN : ‖u‖ ≤ N := by linarith
  have N0 : 0 < N := by linarith [norm_nonneg u]
  have nu : ∀ t : ℝ, ‖t • u‖ ≤ |t| * N := fun t => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left uN (abs_nonneg t)
  obtain ⟨σ, σ0, σ1, σ2⟩ : ∃ σ > 0, 2 * σ ≤ η ∧ 2 * σ * N ≤ ε / 2 := by
    have N4 : 0 < 4 * N := by linarith
    have k1 := min_le_left (η / 2) (ε / (4 * N))
    have k2 := (le_div_iff₀ N4).1 (min_le_right (η / 2) (ε / (4 * N)))
    exact ⟨min (η / 2) (ε / (4 * N)), lt_min (half_pos η0) (div_pos ε0 N4), by linarith, by linarith⟩
  -- the inverse of the chart
  have lipS : ∀ w w' : V × Λ, dist w (v x, pr x) < ε → dist w' (v x, pr x) < ε →
      dist (S w) (S w') ≤ C * (‖w.1 - w'.1‖ + dist w.2 w'.2) := fun w w' hw hw' => by
    obtain ⟨a1, a2, a3⟩ := hS w hw
    obtain ⟨b1, b2, b3⟩ := hS w' hw'
    have k := h.le _ a1 _ b1
    rwa [a2, a3, b2, b3] at k
  have back : ∀ q ∈ U, ∀ w : V × Λ, dist w (v x, pr x) < ε → v q = w.1 → pr q = w.2 → S w = q :=
    fun q hq w hw e1 e2 => by
      obtain ⟨a1, a2, a3⟩ := hS w hw
      exact h.inj a1 hq (a2.trans e1.symm) (a3.trans e2.symm)
  have inb : ∀ q ∈ U, dist q (x : Y) < ε / (2 * C) → ∀ t : ℝ, |t| ≤ 2 * σ →
      dist (v q + t • u, pr q) (v x, pr x) < ε := fun q hq hx t ht => by
    have k1 := (lt_div_iff₀ C2).1 hx
    have k2 := h.v_le q hq x xU
    have k3 := h.pr_le q hq x xU
    have k4 := (nu t).trans (mul_le_mul_of_nonneg_right ht N0.le)
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · show dist (v q + t • u) (v x) < ε
      have e : v q + t • u - v x = (v q - v x) + t • u := by abel
      rw [dist_eq_norm, e]
      have k5 := norm_add_le (v q - v x) (t • u)
      linarith
    · show dist (pr q) (pr x) < ε
      linarith
  have zero : ∀ q ∈ U, dist q (x : Y) < ε / (2 * C) → ∀ t : ℝ, t = 0 → S (v q + t • u, pr q) = q :=
    fun q hq hx t ht => by
      refine back q hq _ (inb q hq hx t ?_) ?_ rfl
      · rw [ht, abs_zero]
        linarith
      · show v q = v q + t • u
        rw [ht, zero_smul, add_zero]
  have down : ∀ q ∈ U, dist q (x : Y) < ε / (2 * C) → ∀ t t' : ℝ, |t| ≤ 2 * σ → |t'| ≤ 2 * σ → t ≤ t' →
      t' - t ≤ 2 * σ → dist (S (v q + t' • u, pr q)) o ≤ dist (S (v q + t • u, pr q)) o - a * (t' - t) :=
    fun q hq hx t t' ht ht' le le' => by
      have e : v q + t • u + (t' - t) • u = v q + t' • u := by
        have e' : t + (t' - t) = t' := by ring
        rw [add_assoc, ← add_smul, e']
      have k := mono (v q + t • u, pr q) (t' - t) (sub_nonneg.2 le) (le'.trans σ1) (inb q hq hx t ht)
      have e2 : ((v q + t • u, pr q) : V × Λ).1 + (t' - t) • u = v q + t' • u := e
      rw [e2] at k
      exact k (inb q hq hx t' ht')
  -- the collar
  obtain ⟨W, hW⟩ : ∃ W : Set (sphere o r), W =
      {q : sphere o r | dist (q : Y) (x : Y) < ε / (2 * C) ∧ (q : Y) ∈ U} := ⟨_, rfl⟩
  have Wo : IsOpen W := by
    rw [hW]
    exact ((isOpen_ball (x := (x : Y)) (ε := ε / (2 * C))).preimage continuous_subtype_val).inter
      (h.isOpen.preimage continuous_subtype_val)
  have mW : ∀ q : sphere o r, q ∈ W → dist (q : Y) (x : Y) < ε / (2 * C) ∧ (q : Y) ∈ U := fun q hq => by
    rw [hW] at hq
    exact hq
  have W1 : ∀ q : W, dist ((q : sphere o r) : Y) (x : Y) < ε / (2 * C) := fun q => (mW _ q.2).1
  have W2 : ∀ q : W, ((q : sphere o r) : Y) ∈ U := fun q => (mW _ q.2).2
  have W3 : ∀ q : W, dist ((q : sphere o r) : Y) o = r := fun q => (q : sphere o r).2
  have xW : x ∈ W := by
    rw [hW]
    refine ⟨?_, xU⟩
    rw [dist_self]
    exact div_pos ε0 C2
  have small : ∀ s : Ioo (-1 : ℝ) 1, |-((s : ℝ) * σ)| < σ := fun s => by
    have k1 := mul_lt_mul_of_pos_right s.2.1 σ0
    have k2 := mul_lt_mul_of_pos_right s.2.2 σ0
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have small' : ∀ s : Ioo (-1 : ℝ) 1, |-((s : ℝ) * σ)| ≤ 2 * σ := fun s => by linarith [small s]
  have σ3 : |(0 : ℝ)| ≤ 2 * σ := by
    rw [abs_zero]
    linarith
  obtain ⟨c, hc⟩ : ∃ c : W × Ioo (-1 : ℝ) 1 → Y, ∀ p, c p =
      S (v ((p.1 : sphere o r) : Y) + (-((p.2 : ℝ) * σ)) • u, pr ((p.1 : sphere o r) : Y)) :=
    ⟨_, fun _ => rfl⟩
  have inW : ∀ p : W × Ioo (-1 : ℝ) 1, dist (v ((p.1 : sphere o r) : Y) + (-((p.2 : ℝ) * σ)) • u,
      pr ((p.1 : sphere o r) : Y)) (v x, pr x) < ε := fun p => inb _ (W2 p.1) (W1 p.1) _ (small' p.2)
  have c0 : ∀ p : W × Ioo (-1 : ℝ) 1, (p.2 : ℝ) = 0 → c p = ((p.1 : sphere o r) : Y) := fun p hp => by
    rw [hc]
    exact zero _ (W2 p.1) (W1 p.1) _ (by rw [hp, zero_mul, neg_zero])
  have cpos : ∀ p : W × Ioo (-1 : ℝ) 1, 0 < (p.2 : ℝ) → r < dist (c p) o := fun p hp => by
    have k1 := mul_pos hp σ0
    have k2 := abs_lt.1 (small p.2)
    have k := down _ (W2 p.1) (W1 p.1) (-((p.2 : ℝ) * σ)) 0 (small' p.2) σ3 (by linarith) (by linarith)
    rw [zero _ (W2 p.1) (W1 p.1) 0 rfl, W3 p.1, ← hc p] at k
    have k3 := mul_pos a0 k1
    linarith
  have cneg : ∀ p : W × Ioo (-1 : ℝ) 1, (p.2 : ℝ) < 0 → dist (c p) o < r := fun p hp => by
    have k1 := mul_pos (neg_pos.2 hp) σ0
    have k2 := abs_lt.1 (small p.2)
    have k := down _ (W2 p.1) (W1 p.1) 0 (-((p.2 : ℝ) * σ)) σ3 (small' p.2) (by linarith) (by linarith)
    rw [zero _ (W2 p.1) (W1 p.1) 0 rfl, W3 p.1, ← hc p] at k
    have k3 := mul_pos a0 k1
    linarith
  have czero : ∀ p : W × Ioo (-1 : ℝ) 1, (p.2 : ℝ) = 0 → dist (c p) o = r := fun p hp => by
    rw [c0 p hp]
    exact W3 p.1
  -- continuity
  have cont : Continuous c := by
    refine continuous_iff_continuousAt.2 fun p₀ => tendsto_iff_dist_tendsto_zero.2 ?_
    have bound : ∀ p, dist (c p) (c p₀) ≤
        C * ((C * dist ((p.1 : sphere o r) : Y) ((p₀.1 : sphere o r) : Y) + |(p.2 : ℝ) - (p₀.2 : ℝ)| * (σ * N)) +
          C * dist ((p.1 : sphere o r) : Y) ((p₀.1 : sphere o r) : Y)) := fun p => by
      have k1 := lipS _ _ (inW p) (inW p₀)
      rw [← hc p, ← hc p₀] at k1
      have k2 := h.v_le _ (W2 p.1) _ (W2 p₀.1)
      have k3 := h.pr_le _ (W2 p.1) _ (W2 p₀.1)
      have e : v ((p.1 : sphere o r) : Y) + (-((p.2 : ℝ) * σ)) • u -
          (v ((p₀.1 : sphere o r) : Y) + (-((p₀.2 : ℝ) * σ)) • u) =
          (v ((p.1 : sphere o r) : Y) - v ((p₀.1 : sphere o r) : Y)) +
            (-(((p.2 : ℝ) - (p₀.2 : ℝ)) * σ)) • u := by module
      have k4 := norm_add_le (v ((p.1 : sphere o r) : Y) - v ((p₀.1 : sphere o r) : Y))
        ((-(((p.2 : ℝ) - (p₀.2 : ℝ)) * σ)) • u)
      have k5 := nu (-(((p.2 : ℝ) - (p₀.2 : ℝ)) * σ))
      rw [abs_neg, abs_mul, abs_of_pos σ0, mul_assoc] at k5
      have k6 : ‖v ((p.1 : sphere o r) : Y) + (-((p.2 : ℝ) * σ)) • u -
          (v ((p₀.1 : sphere o r) : Y) + (-((p₀.2 : ℝ) * σ)) • u)‖ ≤
          C * dist ((p.1 : sphere o r) : Y) ((p₀.1 : sphere o r) : Y) + |(p.2 : ℝ) - (p₀.2 : ℝ)| * (σ * N) := by
        rw [e]
        linarith
      exact k1.trans (mul_le_mul_of_nonneg_left (add_le_add k6 k3) C0.le)
    have c1 : Continuous fun p : W × Ioo (-1 : ℝ) 1 =>
        dist ((p.1 : sphere o r) : Y) ((p₀.1 : sphere o r) : Y) :=
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).dist continuous_const
    have c2 : Continuous fun p : W × Ioo (-1 : ℝ) 1 => |(p.2 : ℝ) - (p₀.2 : ℝ)| :=
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const).abs
    have cC : Continuous fun _ : W × Ioo (-1 : ℝ) 1 => C := continuous_const
    have cN : Continuous fun _ : W × Ioo (-1 : ℝ) 1 => σ * N := continuous_const
    have c3 := cC.mul (((cC.mul c1).add (c2.mul cN)).add (cC.mul c1))
    refine squeeze_zero (fun _ => dist_nonneg) bound (c3.tendsto' p₀ 0 ?_)
    show C * ((C * dist ((p₀.1 : sphere o r) : Y) ((p₀.1 : sphere o r) : Y) +
      |(p₀.2 : ℝ) - (p₀.2 : ℝ)| * (σ * N)) + C * dist ((p₀.1 : sphere o r) : Y) ((p₀.1 : sphere o r) : Y)) = 0
    rw [dist_self, sub_self, abs_zero]
    ring
  -- injectivity
  have inj : Function.Injective c := by
    intro p p' e
    rw [hc, hc] at e
    obtain ⟨-, a2, a3⟩ := hS _ (inW p)
    obtain ⟨-, b2, b3⟩ := hS _ (inW p')
    rw [e] at a2 a3
    have e1 : v ((p.1 : sphere o r) : Y) + (-((p.2 : ℝ) * σ)) • u =
        v ((p'.1 : sphere o r) : Y) + (-((p'.2 : ℝ) * σ)) • u := a2.symm.trans b2
    have e2 : pr ((p.1 : sphere o r) : Y) = pr ((p'.1 : sphere o r) : Y) := a3.symm.trans b3
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = ((p'.2 : ℝ) - (p.2 : ℝ)) * σ := ⟨_, rfl⟩
    have e3 : v ((p'.1 : sphere o r) : Y) = v ((p.1 : sphere o r) : Y) + τ • u := by
      have e4 : v ((p'.1 : sphere o r) : Y) = v ((p'.1 : sphere o r) : Y) + (-((p'.2 : ℝ) * σ)) • u +
          ((p'.2 : ℝ) * σ) • u := by module
      rw [e4, ← e1, hτ]
      module
    have k1 := abs_lt.1 (small p.2)
    have k2 := abs_lt.1 (small p'.2)
    have e5 : ((p'.2 : ℝ) - (p.2 : ℝ)) * σ = (p'.2 : ℝ) * σ - (p.2 : ℝ) * σ := by ring
    have τ1 : |τ| ≤ 2 * σ := abs_le.2 ⟨by linarith, by linarith⟩
    have τ2 := abs_le.1 τ1
    have k3 : S (v ((p.1 : sphere o r) : Y) + τ • u, pr ((p.1 : sphere o r) : Y)) = ((p'.1 : sphere o r) : Y) :=
      back _ (W2 p'.1) _ (inb _ (W2 p.1) (W1 p.1) τ τ1) e3 e2.symm
    have τ0 : τ = 0 := by
      rcases lt_trichotomy τ 0 with lt | eq | lt
      · have k := down _ (W2 p.1) (W1 p.1) τ 0 τ1 σ3 lt.le (by linarith)
        rw [zero _ (W2 p.1) (W1 p.1) 0 rfl, k3, W3, W3] at k
        have k4 := mul_pos a0 (neg_pos.2 lt)
        linarith
      · exact eq
      · have k := down _ (W2 p.1) (W1 p.1) 0 τ σ3 τ1 lt.le (by linarith)
        rw [zero _ (W2 p.1) (W1 p.1) 0 rfl, k3, W3, W3] at k
        have k4 := mul_pos a0 lt
        linarith
    have e6 : (p.2 : ℝ) = (p'.2 : ℝ) := by
      rw [τ0] at hτ
      rcases mul_eq_zero.1 hτ.symm with k | k
      · linarith
      · exact absurd k σ0.ne'
    have e7 : ((p.1 : sphere o r) : Y) = ((p'.1 : sphere o r) : Y) := by
      rw [← k3]
      exact (zero _ (W2 p.1) (W1 p.1) τ τ0).symm
    exact Prod.ext (Subtype.ext (Subtype.ext e7)) (Subtype.ext e6)
  -- the collar is open
  have op : IsOpenMap c := by
    refine isOpenMap_iff_nhds_le.2 fun p₀ A hA => ?_
    obtain ⟨ε₃, e3, hε⟩ := Metric.mem_nhds_iff.1 (Filter.mem_map.1 hA)
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : Y, q₀ = ((p₀.1 : sphere o r) : Y) := ⟨_, rfl⟩
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = (p₀.2 : ℝ) := ⟨_, rfl⟩
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Y, y₀ = c p₀ := ⟨_, rfl⟩
    have q1 : dist q₀ (x : Y) < ε / (2 * C) := by
      rw [hq₀]
      exact W1 p₀.1
    have q2 : q₀ ∈ U := by
      rw [hq₀]
      exact W2 p₀.1
    have q3 : dist q₀ o = r := by
      rw [hq₀]
      exact W3 p₀.1
    have s1 : |s₀| < 1 := by
      rw [hs₀]
      exact abs_lt.2 p₀.2.2
    obtain ⟨y1, y2, y3⟩ : y₀ ∈ U ∧ v y₀ = v q₀ + (-(s₀ * σ)) • u ∧ pr y₀ = pr q₀ := by
      rw [hy₀, hc, hq₀, hs₀]
      exact hS _ (inW p₀)
    rw [← hy₀]
    -- the bounds
    obtain ⟨ℓ, ℓ0, l1, l2⟩ : ∃ ℓ > 0, ℓ ≤ ε₃ ∧ ℓ ≤ ε / (2 * C) - dist q₀ (x : Y) :=
      ⟨min ε₃ (ε / (2 * C) - dist q₀ (x : Y)), lt_min e3 (sub_pos.2 q1), min_le_left _ _, min_le_right _ _⟩
    obtain ⟨μ, μ0, m1, m2⟩ : ∃ μ > 0, μ ≤ ε₃ ∧ μ ≤ 1 - |s₀| :=
      ⟨min ε₃ (1 - |s₀|), lt_min e3 (sub_pos.2 s1), min_le_left _ _, min_le_right _ _⟩
    have CN : 0 < 2 * (C * N) := by linarith [mul_pos C0 N0]
    have N4 : 0 < 4 * N := by linarith
    obtain ⟨β, β0, b1, b2, b3, b4⟩ : ∃ β > 0, β ≤ η ∧ β < μ * σ ∧ β * (2 * (C * N)) ≤ ℓ ∧ β * (4 * N) ≤ ε := by
      have μσ : 0 < μ * σ := mul_pos μ0 σ0
      have k1 := min_le_left (min η (μ * σ / 2)) (min (ℓ / (2 * (C * N))) (ε / (4 * N)))
      have k2 := min_le_right (min η (μ * σ / 2)) (min (ℓ / (2 * (C * N))) (ε / (4 * N)))
      exact ⟨min (min η (μ * σ / 2)) (min (ℓ / (2 * (C * N))) (ε / (4 * N))),
        lt_min (lt_min η0 (half_pos μσ)) (lt_min (div_pos ℓ0 CN) (div_pos ε0 N4)),
        k1.trans (min_le_left _ _), (k1.trans (min_le_right _ _)).trans_lt (half_lt_self μσ),
        (le_div_iff₀ CN).1 (k2.trans (min_le_left _ _)), (le_div_iff₀ N4).1 (k2.trans (min_le_right _ _))⟩
    have CC : 0 < 2 * (C * C) := by linarith [mul_pos C0 C0]
    have C4 : 0 < 4 * C := by linarith
    have aβ : 0 < a * β := mul_pos a0 β0
    obtain ⟨δ, δ0, d1, d2, d3⟩ : ∃ δ > 0, δ * (2 * (C * C)) ≤ a * β ∧ δ * (2 * (C * C)) ≤ ℓ / 2 ∧
        δ * (4 * C) ≤ ε := by
      have k1 := min_le_left (min (a * β) (ℓ / 2) / (2 * (C * C))) (ε / (4 * C))
      have k2 := min_le_right (min (a * β) (ℓ / 2) / (2 * (C * C))) (ε / (4 * C))
      have k3 := (le_div_iff₀ CC).1 k1
      exact ⟨min (min (a * β) (ℓ / 2) / (2 * (C * C))) (ε / (4 * C)),
        lt_min (div_pos (lt_min aβ (half_pos ℓ0)) CC) (div_pos ε0 C4), k3.trans (min_le_left _ _),
        k3.trans (min_le_right _ _), (le_div_iff₀ C4).1 k2⟩
    filter_upwards [h.isOpen.mem_nhds y1, ball_mem_nhds y₀ δ0] with y yU yd
    have yd' : dist y y₀ < δ := yd
    have d0 : 0 ≤ dist y y₀ := dist_nonneg
    have f1 := h.v_le y yU y₀ y1
    have f2 := h.pr_le y yU y₀ y1
    have f3 := mul_lt_mul_of_pos_right yd' CC
    have f4 := mul_lt_mul_of_pos_right yd' C4
    obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = s₀ * σ := ⟨_, rfl⟩
    -- the coordinates near those of `q₀`
    have near : ∀ y' ∈ U, C * dist y' y₀ ≤ C * dist y y₀ → ∀ t, |t - t₀| ≤ β →
        ‖v y' + t • u - v q₀‖ ≤ C * dist y' y₀ + β * N ∧ dist (pr y') (pr q₀) ≤ C * dist y' y₀ ∧
          dist (v y' + t • u, pr y') (v x, pr x) < ε := fun y' hy' le t ht => by
      have g1 := h.v_le y' hy' y₀ y1
      have g2 := h.pr_le y' hy' y₀ y1
      have g3 := (nu (t - t₀)).trans (mul_le_mul_of_nonneg_right ht N0.le)
      have e : v y' + t • u - v q₀ = (v y' - v y₀) + (t - t₀) • u := by
        rw [y2, ht₀]
        module
      have g4 := norm_add_le (v y' - v y₀) ((t - t₀) • u)
      rw [← e] at g4
      have g5 : ‖v y' + t • u - v q₀‖ ≤ C * dist y' y₀ + β * N := by linarith
      have g6 : dist (pr y') (pr q₀) ≤ C * dist y' y₀ := by rwa [← y3]
      refine ⟨g5, g6, ?_⟩
      have g7 := (lt_div_iff₀ C2).1 q1
      have g8 := h.v_le q₀ q2 x xU
      have g9 := h.pr_le q₀ q2 x xU
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · show dist (v y' + t • u) (v x) < ε
        have g10 := dist_triangle (v y' + t • u) (v q₀) (v x)
        rw [dist_eq_norm (v y' + t • u) (v q₀), dist_eq_norm (v q₀) (v x)] at g10
        linarith
      · show dist (pr y') (pr x) < ε
        have g10 := dist_triangle (pr y') (pr q₀) (pr x)
        have g11 := mul_pos β0 N0
        linarith
    have near0 := near y₀ y1 (by rw [dist_self, mul_zero]; exact mul_nonneg C0.le d0)
    have near1 := near y yU le_rfl
    have t1 : |t₀ - t₀| ≤ β := by
      rw [sub_self, abs_zero]
      exact β0.le
    have t2 : |t₀ + β - t₀| ≤ β := by
      rw [add_sub_cancel_left, abs_of_pos β0]
    have t3 : |t₀ - β - t₀| ≤ β := by
      have e : t₀ - β - t₀ = -β := by ring
      rw [e, abs_neg, abs_of_pos β0]
    -- the values on the line through `y₀`
    have h0 : S (v y₀ + t₀ • u, pr y₀) = q₀ := by
      refine back q₀ q2 _ (near0 t₀ t1).2.2 ?_ y3.symm
      show v q₀ = v y₀ + t₀ • u
      rw [y2, ht₀]
      module
    have h1 : dist (S (v y₀ + (t₀ + β) • u, pr y₀)) o ≤ r - a * β := by
      have k := mono (v y₀ + t₀ • u, pr y₀) β β0.le b1 (near0 t₀ t1).2.2
      have e : ((v y₀ + t₀ • u, pr y₀) : V × Λ).1 + β • u = v y₀ + (t₀ + β) • u := by
        show v y₀ + t₀ • u + β • u = v y₀ + (t₀ + β) • u
        module
      rw [e, h0, q3] at k
      exact k (near0 _ t2).2.2
    have h2 : r + a * β ≤ dist (S (v y₀ + (t₀ - β) • u, pr y₀)) o := by
      have k := mono (v y₀ + (t₀ - β) • u, pr y₀) β β0.le b1 (near0 _ t3).2.2
      have e : ((v y₀ + (t₀ - β) • u, pr y₀) : V × Λ).1 + β • u = v y₀ + t₀ • u := by
        show v y₀ + (t₀ - β) • u + β • u = v y₀ + t₀ • u
        module
      rw [e] at k
      have k' : dist (S (v y₀ + t₀ • u, pr y₀)) o ≤ _ := k (near0 t₀ t1).2.2
      rw [h0, q3] at k'
      linarith
    -- the values on the line through `y`
    have close : ∀ t, |t - t₀| ≤ β →
        |dist (S (v y + t • u, pr y)) o - dist (S (v y₀ + t • u, pr y₀)) o| < a * β := fun t ht => by
      have k1 := lipS _ _ (near1 t ht).2.2 (near0 t ht).2.2
      have e : v y + t • u - (v y₀ + t • u) = v y - v y₀ := by abel
      have k2 : dist (S (v y + t • u, pr y)) (S (v y₀ + t • u, pr y₀)) ≤
          C * (‖v y - v y₀‖ + dist (pr y) (pr y₀)) := by
        rw [← e]
        exact k1
      have k3 := mul_le_mul_of_nonneg_left (add_le_add f1 f2) C0.le
      have k4 := abs_dist_sub_le (S (v y + t • u, pr y)) (S (v y₀ + t • u, pr y₀)) o
      have e2 : C * (C * dist y y₀ + C * dist y y₀) = dist y y₀ * (2 * (C * C)) := by ring
      rw [e2] at k3
      linarith
    have contF : ContinuousOn (fun t : ℝ => dist (S (v y + t • u, pr y)) o) (Icc (t₀ - β) (t₀ + β)) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (C * N)) fun t ht t' ht' => ?_).continuousOn
      have k1 := lipS _ _ (near1 t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.2
        (near1 t' (abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)).2.2
      have e : v y + t • u - (v y + t' • u) = (t - t') • u := by module
      have k2 : dist (S (v y + t • u, pr y)) (S (v y + t' • u, pr y)) ≤ C * (‖(t - t') • u‖ + 0) := by
        rw [← e, ← dist_self (pr y)]
        exact k1
      have k3 := mul_le_mul_of_nonneg_left (nu (t - t')) C0.le
      have k4 := abs_dist_sub_le (S (v y + t • u, pr y)) (S (v y + t' • u, pr y)) o
      have k5 := mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal (C * N)) (abs_nonneg (t - t'))
      show dist (dist (S (v y + t • u, pr y)) o) (dist (S (v y + t' • u, pr y)) o) ≤
        (Real.toNNReal (C * N) : ℝ) * dist t t'
      rw [Real.dist_eq, Real.dist_eq]
      have e3 : C * (|t - t'| * N) = C * N * |t - t'| := by ring
      rw [add_zero] at k2
      linarith
    obtain ⟨t, ht, htr⟩ := intermediate_value_Icc' (by linarith : t₀ - β ≤ t₀ + β) contF (show r ∈ _ from
      ⟨by
        show dist (S (v y + (t₀ + β) • u, pr y)) o ≤ r
        linarith [(abs_lt.1 (close _ t2)).2], by
        show r ≤ dist (S (v y + (t₀ - β) • u, pr y)) o
        linarith [(abs_lt.1 (close _ t3)).1]⟩)
    have ht' : |t - t₀| ≤ β := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨g1, g2, g3⟩ := near1 t ht'
    obtain ⟨q, hq⟩ : ∃ q, q = S (v y + t • u, pr y) := ⟨_, rfl⟩
    obtain ⟨z1, z2, z3⟩ : q ∈ U ∧ v q = v y + t • u ∧ pr q = pr y := by
      rw [hq]
      exact hS _ g3
    have z4 : dist q o = r := by
      rw [hq]
      exact htr
    have z5 : dist q q₀ < ℓ := by
      have k := h.le q z1 q₀ q2
      rw [z2, z3] at k
      have k2 := mul_le_mul_of_nonneg_left (add_le_add g1 g2) C0.le
      have e : C * (C * dist y y₀ + β * N + C * dist y y₀) =
          dist y y₀ * (2 * (C * C)) + β * (2 * (C * N)) / 2 := by ring
      rw [e] at k2
      linarith
    obtain ⟨s, hs'⟩ : ∃ s, s = t / σ := ⟨_, rfl⟩
    have w1 : s * σ = t := by
      rw [hs']
      exact div_mul_cancel₀ t σ0.ne'
    have w2 : |s - s₀| < μ := by
      have k : |s - s₀| * σ = |t - t₀| := by
        rw [← w1, ht₀, ← sub_mul, abs_mul, abs_of_pos σ0]
      by_contra k'
      have k2 := mul_le_mul_of_nonneg_right (not_lt.1 k') σ0.le
      linarith
    have w3 : |s| < 1 := by
      have k := abs_add_le (s - s₀) s₀
      rw [sub_add_cancel] at k
      linarith
    have qW : (⟨q, z4⟩ : sphere o r) ∈ W := by
      rw [hW]
      refine ⟨?_, z1⟩
      show dist q (x : Y) < ε / (2 * C)
      have k := dist_triangle q q₀ (x : Y)
      linarith
    have close' : dist ((⟨⟨q, z4⟩, qW⟩, ⟨s, abs_lt.1 w3⟩) : W × Ioo (-1 : ℝ) 1) p₀ < ε₃ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · show dist q ((p₀.1 : sphere o r) : Y) < ε₃
        rw [← hq₀]
        exact z5.trans_le l1
      · show dist s (p₀.2 : ℝ) < ε₃
        rw [← hs₀, Real.dist_eq]
        exact w2.trans_le m1
    have e : c (⟨⟨q, z4⟩, qW⟩, ⟨s, abs_lt.1 w3⟩) = y := by
      have k := inW (⟨⟨q, z4⟩, qW⟩, ⟨s, abs_lt.1 w3⟩)
      rw [hc]
      refine back y yU _ k ?_ z3.symm
      show v y = v q + (-(s * σ)) • u
      rw [z2, w1]
      module
    have final : c (⟨⟨q, z4⟩, qW⟩, ⟨s, abs_lt.1 w3⟩) ∈ A := hε (mem_ball.2 close')
    rw [e] at final
    exact final
  refine ⟨W, Wo, xW, c, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap cont inj op, c0,
    fun p => ?_, fun p => ?_⟩
  · rcases lt_trichotomy (p.2 : ℝ) 0 with k | k | k
    · exact ⟨fun _ => k.le, fun _ => (cneg p k).le⟩
    · exact ⟨fun _ => k.le, fun _ => (czero p k).le⟩
    · exact ⟨fun k' => absurd k' (not_le.2 (cpos p k)), fun k' => absurd k' (not_le.2 k)⟩
  · rcases lt_trichotomy (p.2 : ℝ) 0 with k | k | k
    · exact ⟨fun k' => absurd k' (not_le.2 (cneg p k)), fun k' => absurd k' (not_le.2 k)⟩
    · exact ⟨fun _ => k.ge, fun _ => (czero p k).ge⟩
    · exact ⟨fun _ => k.le, fun _ => (cpos p k).le⟩

end SmoothCAT
