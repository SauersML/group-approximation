import GroupApproximation.NetworkMemory.Statement

/-!
# Long averages shrink small sets

Let `a v w` be symmetric nonnegative weights with row sums at most `D`.  One step of averaging replaces
a function `h` by

  `avg a D h v = h v - (1 / (2 D)) ∑ w, a v w (h v - h w)`.

It keeps the bounds `0 ≤ h ≤ 1` and the sum of `h`, and the sum of the squares drops by at least
`(1 / (4 D)) ∑ v w, a v w (h v - h w)²`.

`card_heavy_le`: suppose that the weights live on a set `U` that cannot be split in two large parts with
little weight between them.  Start with the indicator function of a small subset `S` of `U` and average
`K` times.  If `K` is large, then the result is at least `ρ` at no more than half as many vertices as `S`
is allowed to have.

If this were false, the sum of the squares would stay large for all `K` steps.  So it would hardly drop
in one of them, the function before this step would be almost constant along the edges, and one of its
level sets would split `U`.
-/

namespace GroupApproximation.NetworkMemory

open Finset MeasureTheory

variable {V : Type*} [Fintype V]

/-- The weighted sum of the differences between `h v` and the values of `h` at the neighbours. -/
noncomputable def lap (a : V → V → ℝ) (h : V → ℝ) (v : V) : ℝ := ∑ w, a v w * (h v - h w)

/-- One step of averaging. -/
noncomputable def avg (a : V → V → ℝ) (D : ℝ) (h : V → ℝ) (v : V) : ℝ :=
  h v - (2 * D)⁻¹ * lap a h v

/-- The sum of the squares of all differences along edges; each edge counts in both directions. -/
noncomputable def energy (a : V → V → ℝ) (h : V → ℝ) : ℝ := ∑ v, ∑ w, a v w * (h v - h w) ^ 2

/-- Symmetric nonnegative weights with row sums at most `D`. -/
structure IsWeight (a : V → V → ℝ) (D : ℝ) : Prop where
  nonneg : ∀ v w, 0 ≤ a v w
  symm : ∀ v w, a v w = a w v
  sum_le : ∀ v, ∑ w, a v w ≤ D
  pos : 0 < D

namespace IsWeight

variable {a : V → V → ℝ} {D : ℝ}

theorem inv_pos (ha : IsWeight a D) : 0 < (2 * D)⁻¹ := _root_.inv_pos.mpr (by linarith [ha.pos])

theorem inv_mul (ha : IsWeight a D) : (2 * D)⁻¹ * D = 1 / 2 := by
  rw [_root_.mul_inv, mul_assoc, inv_mul_cancel₀ ha.pos.ne']
  norm_num

theorem energy_nonneg (ha : IsWeight a D) (h : V → ℝ) : 0 ≤ energy a h :=
  sum_nonneg fun v _ => sum_nonneg fun w _ => mul_nonneg (ha.nonneg v w) (sq_nonneg _)

/-- Averaging keeps nonnegative functions nonnegative. -/
theorem avg_nonneg (ha : IsWeight a D) {h : V → ℝ} (h0 : ∀ v, 0 ≤ h v) (v : V) :
    0 ≤ avg a D h v := by
  have h1 : lap a h v ≤ D * h v := by
    calc lap a h v ≤ ∑ w, a v w * h v :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [h0 w]) (ha.nonneg v w)
      _ = (∑ w, a v w) * h v := (sum_mul _ _ _).symm
      _ ≤ D * h v := mul_le_mul_of_nonneg_right (ha.sum_le v) (h0 v)
  have h2 := mul_le_mul_of_nonneg_left h1 ha.inv_pos.le
  rw [← mul_assoc, ha.inv_mul] at h2
  have h3 := h0 v
  unfold avg
  linarith

/-- Averaging commutes with `h ↦ 1 - h`. -/
theorem avg_one_sub (a : V → V → ℝ) (D : ℝ) (h : V → ℝ) (v : V) :
    avg a D (fun w => 1 - h w) v = 1 - avg a D h v := by
  have h1 : lap a (fun w => 1 - h w) v = -lap a h v := by
    unfold lap
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun w _ => by ring
  simp only [avg, h1]
  ring

/-- Averaging keeps the bound `h ≤ 1`. -/
theorem avg_le_one (ha : IsWeight a D) {h : V → ℝ} (h1 : ∀ v, h v ≤ 1) (v : V) :
    avg a D h v ≤ 1 := by
  have h2 := ha.avg_nonneg (h := fun w => 1 - h w) (fun w => by linarith [h1 w]) v
  rw [avg_one_sub] at h2
  linarith

/-- Averaging keeps the sum of all values. -/
theorem sum_avg (ha : IsWeight a D) (h : V → ℝ) : ∑ v, avg a D h v = ∑ v, h v := by
  have h1 : ∑ v, lap a h v = -∑ v, lap a h v := by
    calc ∑ v, lap a h v = ∑ v, ∑ w, a w v * (h w - h v) := by
          change ∑ v, ∑ w, a v w * (h v - h w) = _
          exact sum_comm
      _ = -∑ v, lap a h v := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun v _ => ?_
        unfold lap
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun w _ => ?_
        rw [ha.symm w v]
        ring
  have h2 : ∑ v, lap a h v = 0 := by linarith
  unfold avg
  rw [sum_sub_distrib, ← mul_sum, h2, mul_zero, sub_zero]

theorem sum_mul_lap (ha : IsWeight a D) (h : V → ℝ) :
    2 * ∑ v, h v * lap a h v = energy a h := by
  have h1 : ∑ v, h v * lap a h v = ∑ v, ∑ w, a v w * (h v * (h v - h w)) :=
    sum_congr rfl fun v _ => by
      unfold lap
      rw [mul_sum]
      exact sum_congr rfl fun w _ => by ring
  have h2 : ∑ v, ∑ w, a v w * (h v * (h v - h w)) = ∑ v, ∑ w, a v w * (h w * (h w - h v)) := by
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [ha.symm w v]
  have h3 : energy a h = ∑ v, ∑ w, a v w * (h v * (h v - h w)) +
      ∑ v, ∑ w, a v w * (h w * (h w - h v)) := by
    unfold energy
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun w _ => by ring
  linarith

theorem sum_sq_lap_le (ha : IsWeight a D) (h : V → ℝ) :
    ∑ v, lap a h v ^ 2 ≤ D * energy a h := by
  unfold energy
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  have h1 : lap a h v ^ 2 ≤ (∑ w, a v w) * ∑ w, a v w * (h v - h w) ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun w _ => ha.nonneg v w)
      (fun w _ => mul_nonneg (ha.nonneg v w) (sq_nonneg _)) (fun w _ => le_of_eq (by ring))
  exact h1.trans (mul_le_mul_of_nonneg_right (ha.sum_le v)
    (sum_nonneg fun w _ => mul_nonneg (ha.nonneg v w) (sq_nonneg _)))

/-- One step of averaging lowers the sum of the squares by at least `energy a h / (4 D)`. -/
theorem sum_sq_avg_le (ha : IsWeight a D) (h : V → ℝ) :
    ∑ v, avg a D h v ^ 2 ≤ ∑ v, h v ^ 2 - (2 * D)⁻¹ / 2 * energy a h := by
  have h1 : ∑ v, avg a D h v ^ 2 = ∑ v, h v ^ 2 - (2 * D)⁻¹ * (2 * ∑ v, h v * lap a h v) +
      (2 * D)⁻¹ ^ 2 * ∑ v, lap a h v ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    unfold avg
    ring
  have h2 := mul_le_mul_of_nonneg_left (ha.sum_sq_lap_le h) (sq_nonneg (2 * D)⁻¹)
  have h3 : (2 * D)⁻¹ ^ 2 * (D * energy a h) = (2 * D)⁻¹ * ((2 * D)⁻¹ * D) * energy a h := by ring
  rw [ha.inv_mul] at h3
  rw [h1, ha.sum_mul_lap]
  linarith

/-- The differences along the edges, summed, are small if the energy is. -/
theorem sq_sum_diff_le (ha : IsWeight a D) (h : V → ℝ) :
    (2 * ∑ p : V × V, a p.1 p.2 * max (h p.1 - h p.2) 0) ^ 2 ≤
      Fintype.card V * D * energy a h := by
  have e1 : ∑ p : V × V, a p.1 p.2 * max (h p.1 - h p.2) 0 =
      ∑ v, ∑ w, a v w * max (h v - h w) 0 := Fintype.sum_prod_type _
  have e2 : ∑ p : V × V, a p.1 p.2 * |h p.1 - h p.2| = ∑ v, ∑ w, a v w * |h v - h w| :=
    Fintype.sum_prod_type _
  have e3 : ∑ p : V × V, a p.1 p.2 = ∑ v, ∑ w, a v w := Fintype.sum_prod_type _
  have e4 : ∑ p : V × V, a p.1 p.2 * (h p.1 - h p.2) ^ 2 = energy a h := Fintype.sum_prod_type _
  have h2 : ∑ v, ∑ w, a v w * max (h v - h w) 0 = ∑ v, ∑ w, a v w * max (h w - h v) 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by rw [ha.symm w v]
  have h3 : ∑ v, ∑ w, a v w * |h v - h w| = ∑ v, ∑ w, a v w * max (h v - h w) 0 +
      ∑ v, ∑ w, a v w * max (h w - h v) 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_add]
    congr 1
    rcases le_total (h v) (h w) with hle | hle
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  have h4 : 2 * ∑ p : V × V, a p.1 p.2 * max (h p.1 - h p.2) 0 =
      ∑ p : V × V, a p.1 p.2 * |h p.1 - h p.2| := by linarith
  have h5 : (∑ p : V × V, a p.1 p.2 * |h p.1 - h p.2|) ^ 2 ≤
      (∑ p : V × V, a p.1 p.2) * ∑ p : V × V, a p.1 p.2 * (h p.1 - h p.2) ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun p _ => ha.nonneg _ _)
      (fun p _ => mul_nonneg (ha.nonneg _ _) (sq_nonneg _))
      (fun p _ => le_of_eq (by rw [mul_pow, sq_abs]; ring))
  have h6 : ∑ v, ∑ w, a v w ≤ Fintype.card V * D := by
    calc ∑ v, ∑ w, a v w ≤ ∑ _v : V, D := sum_le_sum fun v _ => ha.sum_le v
      _ = Fintype.card V * D := by rw [sum_const, card_univ, nsmul_eq_mul]
  rw [h4]
  rw [e3, e4] at h5
  exact h5.trans (mul_le_mul_of_nonneg_right h6 (ha.energy_nonneg h))

end IsWeight

/-! ## Level sets -/

/-- If at each level `t` between `p` and `q` the intervals `[lo i, hi i)` that contain `t` have total
weight at least `c`, then the weighted sum of the lengths is at least `c (q - p)`. -/
theorem mul_le_sum_of_levels {ι : Type*} (s : Finset ι) {a lo hi : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {p q c : ℝ} (hpq : p ≤ q)
    (h : ∀ t ∈ Set.Icc p q, c ≤ ∑ i ∈ s, a i * (Set.Ico (lo i) (hi i)).indicator (1 : ℝ → ℝ) t) :
    c * (q - p) ≤ ∑ i ∈ s, a i * max (hi i - lo i) 0 := by
  have hint : ∀ i, Integrable (fun t => a i * (Set.Ico (lo i) (hi i)).indicator (1 : ℝ → ℝ) t)
      (volume.restrict (Set.Icc p q)) := fun i =>
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ico).const_mul _
  have h1 : ∫ _ in Set.Icc p q, c = c * (q - p) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le hpq, smul_eq_mul, mul_comm]
  have h2 : ∫ _ in Set.Icc p q, c ≤ ∫ t in Set.Icc p q,
      ∑ i ∈ s, a i * (Set.Ico (lo i) (hi i)).indicator (1 : ℝ → ℝ) t :=
    setIntegral_mono_on (integrable_const c) (integrable_finsetSum _ fun i _ => hint i)
      measurableSet_Icc h
  have h3 : ∫ t in Set.Icc p q, ∑ i ∈ s, a i * (Set.Ico (lo i) (hi i)).indicator (1 : ℝ → ℝ) t =
      ∑ i ∈ s, a i * (volume.restrict (Set.Icc p q)).real (Set.Ico (lo i) (hi i)) := by
    rw [integral_finsetSum _ fun i _ => hint i]
    exact sum_congr rfl fun i _ => by
      rw [integral_const_mul, integral_indicator_one measurableSet_Ico]
  have h4 : ∀ i, (volume.restrict (Set.Icc p q)).real (Set.Ico (lo i) (hi i)) ≤
      max (hi i - lo i) 0 := fun i => by
    rw [← Real.volume_real_Ico]
    refine ENNReal.toReal_mono ?_ (Measure.le_iff'.mp Measure.restrict_le_self _)
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  rw [← h1]
  refine h2.trans (h3.le.trans ?_)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h4 i) (ha i)

/-! ## Averaging many times -/

/-- `avg` commutes with `h ↦ 1 - h` also when it is repeated. -/
theorem iterate_one_sub (a : V → V → ℝ) (D : ℝ) (h : V → ℝ) (k : ℕ) :
    (avg a D)^[k] (fun w => 1 - h w) = fun v => 1 - (avg a D)^[k] h v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, IsWeight.avg_one_sub]

theorem avg_congr {a : V → V → ℝ} (D : ℝ) {g g' : V → ℝ} {v : V} (hv : g v = g' v)
    (hw : ∀ w, a v w ≠ 0 → g w = g' w) : avg a D g v = avg a D g' v := by
  have h1 : lap a g v = lap a g' v := sum_congr rfl fun w _ => by
    by_cases h : a v w = 0
    · rw [h, zero_mul, zero_mul]
    · rw [hv, hw w h]
  unfold avg
  rw [h1, hv]

/-- If no weight leads out of `A`, the averages on `A` depend only on the values on `A`. -/
theorem iterate_congr_on {a : V → V → ℝ} (D : ℝ) {g g' : V → ℝ} {A : Finset V}
    (hA : ∀ v ∈ A, ∀ w, a v w ≠ 0 → w ∈ A) (hg : ∀ v ∈ A, g v = g' v) (k : ℕ) :
    ∀ v ∈ A, (avg a D)^[k] g v = (avg a D)^[k] g' v := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    intro v hv
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact avg_congr D (ih v hv) fun w hw => ih w (hA v hv w hw)

/-- The size of a level set.  Let `0 ≤ g ≤ 1`, let the sum of `g` be at most `A`, and let the sum of the
squares be more than `θ A`.  Then for `θ / 4 ≤ t ≤ θ / 2` the set where `g` exceeds `t` has at least
`θ A / 2` and at most `4 A / θ` elements. -/
theorem level_card {g : V → ℝ} {θ A t : ℝ} (h0 : ∀ v, 0 ≤ g v) (h1 : ∀ v, g v ≤ 1)
    (hsum : ∑ v, g v ≤ A) (hlarge : θ * A < ∑ v, g v ^ 2) (hθ : 0 < θ) (ht1 : θ / 4 ≤ t)
    (ht2 : t ≤ θ / 2) :
    θ / 2 * A ≤ #{v | t < g v} ∧ θ / 4 * #{v | t < g v} ≤ A := by
  have ht0 : 0 < t := by linarith
  have hsum0 : 0 ≤ ∑ v, g v := sum_nonneg fun v _ => h0 v
  constructor
  · have h2 : ∑ v, g v ^ 2 ≤ ∑ v, ((if t < g v then (1 : ℝ) else 0) + t * g v) := by
      refine sum_le_sum fun v _ => ?_
      have h3 := h0 v
      have h4 := h1 v
      by_cases hv : t < g v
      · rw [if_pos hv]
        have h5 := mul_nonneg ht0.le h3
        have h6 := mul_nonneg h3 (sub_nonneg.mpr h4)
        nlinarith
      · rw [if_neg hv, zero_add]
        have h5 := mul_le_mul_of_nonneg_right (not_lt.mp hv) h3
        nlinarith
    rw [sum_add_distrib, sum_boole, ← mul_sum] at h2
    have h3 : t * ∑ v, g v ≤ θ / 2 * A := mul_le_mul ht2 hsum hsum0 (by linarith)
    linarith
  · calc θ / 4 * #{v | t < g v} ≤ t * #{v | t < g v} :=
          mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg _)
      _ = ∑ v ∈ univ.filter (fun v => t < g v), t := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ univ.filter (fun v => t < g v), g v :=
          sum_le_sum fun v hv => (mem_filter.mp hv).2.le
      _ ≤ ∑ v, g v := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => h0 v
      _ ≤ A := hsum

/-- **A level set splits `U`.**  In the situation of `level_card`, with `A = θ η n / 8`, let `g` vanish
outside `U`, and let `U` have more than `η n` elements.  If between two large parts of `U` there is always
at least the weight `c`, then the edges on which `g` crosses the level `t` have at least the weight `c`. -/
theorem le_sum_level [DecidableEq V] {a : V → V → ℝ} (ha : ∀ v w, 0 ≤ a v w) {η θ n c t : ℝ}
    (hη : 0 < η) (hn : 0 < n) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 8) {U : Finset V} (hU : η * n < #U)
    (hsplit : ∀ T ⊆ U, θ ^ 2 * η / 16 * n ≤ #T → θ ^ 2 * η / 16 * n ≤ #(U \ T) →
      c ≤ ∑ v ∈ T, ∑ w ∈ U \ T, a v w)
    {g : V → ℝ} (h0 : ∀ v, 0 ≤ g v) (h1 : ∀ v, g v ≤ 1) (hsupp : ∀ v, v ∉ U → g v = 0)
    (hsum : ∑ v, g v ≤ θ * η / 8 * n) (hlarge : θ * (θ * η / 8 * n) < ∑ v, g v ^ 2)
    (ht : t ∈ Set.Icc (θ / 4) (θ / 2)) :
    c ≤ ∑ p : V × V, a p.1 p.2 * (Set.Ico (g p.2) (g p.1)).indicator (1 : ℝ → ℝ) t := by
  obtain ⟨hlow, hup⟩ := level_card h0 h1 hsum hlarge hθ ht.1 ht.2
  have ht0 : 0 < t := by linarith [ht.1]
  obtain ⟨L, hLdef⟩ : ∃ L : Finset V, L = univ.filter fun v => t < g v := ⟨_, rfl⟩
  have hL : ∀ v, v ∈ L ↔ t < g v := fun v => by
    rw [hLdef, mem_filter]
    exact and_iff_right (mem_univ v)
  rw [← hLdef] at hlow hup
  have hLU : L ⊆ U := fun v hv => by
    by_contra hvU
    have h2 := (hL v).mp hv
    rw [hsupp v hvU] at h2
    linarith
  have hηn : 0 < η * n := mul_pos hη hn
  have hlow' : θ ^ 2 * η / 16 * n ≤ #L := by
    have h2 : θ ^ 2 * η / 16 * n = θ / 2 * (θ * η / 8 * n) := by ring
    rw [h2]
    exact hlow
  have hup' : (#L : ℝ) ≤ η * n / 2 := by
    have h2 : θ / 4 * #L ≤ θ / 4 * (η * n / 2) := by
      have h3 : θ / 4 * (η * n / 2) = θ * η / 8 * n := by ring
      rw [h3]
      exact hup
    exact le_of_mul_le_mul_left h2 (by linarith)
  have hrest : θ ^ 2 * η / 16 * n ≤ #(U \ L) := by
    have h2 : (#(U \ L) : ℝ) + #L = #U := by exact_mod_cast card_sdiff_add_card_eq_card hLU
    have h3 : θ ^ 2 ≤ 1 := by nlinarith
    have h4 : θ ^ 2 * (η * n) ≤ 1 * (η * n) := mul_le_mul_of_nonneg_right h3 hηn.le
    have h5 : θ ^ 2 * η / 16 * n = θ ^ 2 * (η * n) / 16 := by ring
    rw [h5]
    linarith
  refine (hsplit L hLU hlow' hrest).trans ?_
  rw [← sum_product' L (U \ L) a]
  have h2 : ∀ p ∈ L ×ˢ (U \ L), a p.1 p.2 =
      a p.1 p.2 * (Set.Ico (g p.2) (g p.1)).indicator (1 : ℝ → ℝ) t := fun p hp => by
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    have h3 : t ∈ Set.Ico (g p.2) (g p.1) :=
      ⟨not_lt.mp fun h4 => (mem_sdiff.mp hp2).2 ((hL _).mpr h4), (hL _).mp hp1⟩
    rw [Set.indicator_of_mem h3, Pi.one_apply, mul_one]
  rw [sum_congr rfl h2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ =>
    mul_nonneg (ha _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- **A step in which almost nothing drops.**  Start with the indicator function of a set `S` of at most
`A` vertices.  If after `K` steps of averaging the value is at least `ρ` at more than `A / 2` vertices, then
one of the functions `g` on the way has little energy, although the sum of its squares is large. -/
theorem exists_flat_average [DecidableEq V] {a : V → V → ℝ} {D A ρ θ : ℝ} (ha : IsWeight a D)
    (hρ : 0 < ρ) (hθ : θ = ρ ^ 2 / 2) {U S : Finset V} (hSU : S ⊆ U)
    (hout : ∀ v w, v ∉ U → a v w = 0) {K : ℕ} (hK : 0 < K) (hS : (#S : ℝ) ≤ A)
    (hheavy : A / 2 < #{v | ρ ≤ (avg a D)^[K] (fun w => if w ∈ S then 1 else 0) v}) :
    ∃ g : V → ℝ, (∀ v, 0 ≤ g v) ∧ (∀ v, g v ≤ 1) ∧ (∀ v, v ∉ U → g v = 0) ∧ ∑ v, g v ≤ A ∧
      θ * A < ∑ v, g v ^ 2 ∧ energy a g * K ≤ 4 * D * A := by
  have hD := ha.pos
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  -- the averages
  obtain ⟨h, hzero, hsucc, hlast⟩ : ∃ h : ℕ → V → ℝ, (∀ v, h 0 v = if v ∈ S then 1 else 0) ∧
      (∀ k, h (k + 1) = avg a D (h k)) ∧
        h K = (avg a D)^[K] fun w => if w ∈ S then 1 else 0 :=
    ⟨fun k => (avg a D)^[k] fun w => if w ∈ S then 1 else 0, fun _ => rfl,
      fun k => Function.iterate_succ_apply' _ _ _, rfl⟩
  rw [← hlast] at hheavy
  have h0 : ∀ k v, 0 ≤ h k v := by
    intro k
    induction k with
    | zero => intro v; rw [hzero]; split_ifs <;> norm_num
    | succ k ih => rw [hsucc]; exact ha.avg_nonneg ih
  have h1 : ∀ k v, h k v ≤ 1 := by
    intro k
    induction k with
    | zero => intro v; rw [hzero]; split_ifs <;> norm_num
    | succ k ih => rw [hsucc]; exact ha.avg_le_one ih
  have hsum : ∀ k, ∑ v, h k v = #S := by
    intro k
    induction k with
    | zero =>
      rw [sum_congr rfl fun v _ => hzero v, sum_boole, filter_mem_eq_inter, univ_inter]
    | succ k ih => rw [hsucc, ha.sum_avg, ih]
  have hsupp : ∀ k v, v ∉ U → h k v = 0 := by
    intro k
    induction k with
    | zero => intro v hv; rw [hzero, if_neg fun hvS => hv (hSU hvS)]
    | succ k ih =>
      intro v hv
      have hlap : lap a (h k) v = 0 :=
        sum_eq_zero fun w _ => by rw [hout v w hv, zero_mul]
      rw [hsucc]
      unfold avg
      rw [hlap, ih v hv, mul_zero, sub_zero]
  have hstep : ∀ k, (2 * D)⁻¹ / 2 * energy a (h k) ≤
      ∑ v, h k v ^ 2 - ∑ v, h (k + 1) v ^ 2 := fun k => by
    have h2 := ha.sum_sq_avg_le (h k)
    rw [← hsucc] at h2
    linarith
  have hanti : Antitone fun k => ∑ v, h k v ^ 2 := antitone_nat_of_succ_le fun k => by
    have h2 := hstep k
    have h3 : 0 ≤ (2 * D)⁻¹ / 2 * energy a (h k) :=
      mul_nonneg (by have := ha.inv_pos; linarith) (ha.energy_nonneg _)
    linarith
  have hsq0 : ∑ v, h 0 v ^ 2 ≤ A := by
    refine le_trans ?_ ((hsum 0).le.trans hS)
    refine sum_le_sum fun v _ => ?_
    have h2 := mul_nonneg (h0 0 v) (sub_nonneg.mpr (h1 0 v))
    nlinarith
  -- after `K` steps the sum of the squares is still large
  have hlarge : θ * A < ∑ v, h K v ^ 2 := by
    have h2 : ρ ^ 2 * #{v | ρ ≤ h K v} ≤ ∑ v, h K v ^ 2 := by
      calc ρ ^ 2 * #{v | ρ ≤ h K v} = ∑ v ∈ univ.filter (fun v => ρ ≤ h K v), ρ ^ 2 := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ univ.filter (fun v => ρ ≤ h K v), h K v ^ 2 :=
            sum_le_sum fun v hv => pow_le_pow_left₀ hρ.le (mem_filter.mp hv).2 2
        _ ≤ ∑ v, h K v ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have h3 : ρ ^ 2 = 2 * θ := by rw [hθ]; ring
    rw [h3] at h2
    have h4 := mul_lt_mul_of_pos_left hheavy (show 0 < 2 * θ by linarith)
    have h5 : θ * A = 2 * θ * (A / 2) := by ring
    rw [h5]
    exact h4.trans_le h2
  -- so in one of the steps it hardly drops
  obtain ⟨k, hk, hdrop⟩ : ∃ k ∈ range K, (2 * D)⁻¹ / 2 * energy a (h k) ≤ A / K := by
    refine exists_le_of_sum_le (nonempty_range_iff.mpr hK.ne') ?_
    calc ∑ k ∈ range K, (2 * D)⁻¹ / 2 * energy a (h k)
        ≤ ∑ k ∈ range K, (∑ v, h k v ^ 2 - ∑ v, h (k + 1) v ^ 2) := sum_le_sum fun k _ => hstep k
      _ = ∑ v, h 0 v ^ 2 - ∑ v, h K v ^ 2 := sum_range_sub' (fun k => ∑ v, h k v ^ 2) K
      _ ≤ A := by
          have h2 : 0 ≤ ∑ v, h K v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
          linarith
      _ = ∑ _k ∈ range K, A / K := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc']
          exact (mul_div_cancel_left₀ _ hK0.ne').symm
  refine ⟨h k, h0 k, h1 k, hsupp k, (hsum k).le.trans hS,
    hlarge.trans_le (hanti (mem_range.mp hk).le), ?_⟩
  have h2 := (le_div_iff₀ hK0).mp hdrop
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * D by linarith)
  have h4 : 4 * D * ((2 * D)⁻¹ / 2 * energy a (h k) * K) =
      2 * ((2 * D)⁻¹ * D) * (energy a (h k) * K) := by ring
  rw [h4, ha.inv_mul] at h3
  linarith

/-- **Long averages shrink small sets.**  Let `0 < ρ ≤ 1 / 2` and `θ = ρ² / 2`.  Let the weights `a` live
on `U`, which has more than `η |V|` vertices, and suppose that whenever `U` is split into two parts with
at least `θ² η |V| / 16` vertices each, the weight between them is at least `δ θ² η |V| / 16`.  Let `S` be
a subset of `U` with at most `θ η |V| / 8` vertices.  If `K > 512 D² / (θ⁵ δ² η)`, then after `K` steps of
averaging the indicator function of `S` is at least `ρ` at no more than `θ η |V| / 16` vertices. -/
theorem card_heavy_le [DecidableEq V] {a : V → V → ℝ} {D η δ θ ρ : ℝ} (ha : IsWeight a D)
    (hη : 0 < η) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hθ : θ = ρ ^ 2 / 2) {U : Finset V}
    (hU : η * Fintype.card V < #U) (hout : ∀ v w, v ∉ U → a v w = 0)
    (hsplit : ∀ T ⊆ U, θ ^ 2 * η / 16 * Fintype.card V ≤ #T →
      θ ^ 2 * η / 16 * Fintype.card V ≤ #(U \ T) →
        δ * (θ ^ 2 * η / 16) * Fintype.card V ≤ ∑ v ∈ T, ∑ w ∈ U \ T, a v w)
    {K : ℕ} (hK : 512 * D ^ 2 / (θ ^ 5 * δ ^ 2 * η) < K) {S : Finset V} (hSU : S ⊆ U)
    (hS : (#S : ℝ) ≤ θ * η / 8 * Fintype.card V) :
    (#{v | ρ ≤ (avg a D)^[K] (fun w => if w ∈ S then 1 else 0) v} : ℝ) ≤
      θ * η / 16 * Fintype.card V := by
  by_contra hno
  rw [not_le] at hno
  have hD := ha.pos
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 / 8 := by rw [hθ]; nlinarith
  have hcardle : (#{v | ρ ≤ (avg a D)^[K] (fun w => if w ∈ S then 1 else 0) v} : ℝ) ≤
      Fintype.card V := by exact_mod_cast card_le_univ _
  have hdiff := fun g => ha.sq_sum_diff_le g
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card V := ⟨_, rfl⟩
  rw [← hn] at hU hS hno hcardle
  simp only [← hn] at hsplit hdiff
  have hn0 : 0 < n := by
    by_contra h0
    have h2 : n = 0 := le_antisymm (not_lt.mp h0) (by rw [hn]; exact Nat.cast_nonneg _)
    rw [h2] at hno hcardle
    linarith
  have hK' : 512 * D ^ 2 < K * (θ ^ 5 * δ ^ 2 * η) := (div_lt_iff₀ (by positivity)).mp hK
  have hK0 : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
  have hA : θ * η / 8 * n / 2 = θ * η / 16 * n := by ring
  obtain ⟨g, h0, h1, hsupp, hsum, hlarge, hflat⟩ := exists_flat_average ha hρ hθ hSU hout
    (by exact_mod_cast hK0) hS (by rw [hA]; exact hno)
  -- each level set of `g` between `θ / 4` and `θ / 2` splits `U`
  have hlevel : δ * (θ ^ 2 * η / 16) * n * (θ / 2 - θ / 4) ≤
      ∑ p : V × V, a p.1 p.2 * max (g p.1 - g p.2) 0 :=
    mul_le_sum_of_levels univ (a := fun p : V × V => a p.1 p.2) (lo := fun p => g p.2)
      (hi := fun p => g p.1) (fun p => ha.nonneg _ _) (by linarith) fun t ht =>
        le_sum_level ha.nonneg hη hn0 hθ0 hθ1 hU hsplit h0 h1 hsupp hsum hlarge ht
  -- so the differences are not small, against the choice of `g`
  have hc0 : 0 ≤ δ * (θ ^ 2 * η / 16) * n * (θ / 2) := by positivity
  have h2 : (δ * (θ ^ 2 * η / 16) * n * (θ / 2)) ^ 2 ≤ n * D * energy a g :=
    (pow_le_pow_left₀ hc0 (by linarith) 2).trans (hdiff g)
  have h3 := mul_le_mul_of_nonneg_right h2 hK0.le
  have h4 := mul_le_mul_of_nonneg_left hflat (show 0 ≤ n * D by positivity)
  have e1 : (δ * (θ ^ 2 * η / 16) * n * (θ / 2)) ^ 2 * K =
      K * (θ ^ 5 * δ ^ 2 * η) * (θ * η * n ^ 2 / 1024) := by ring
  have e2 : n * D * (4 * D * (θ * η / 8 * n)) = 512 * D ^ 2 * (θ * η * n ^ 2 / 1024) := by ring
  have e3 : n * D * energy a g * K = n * D * (energy a g * K) := by ring
  have h5 := mul_lt_mul_of_pos_right hK' (show 0 < θ * η * n ^ 2 / 1024 by positivity)
  rw [e1, e3] at h3
  rw [e2] at h4
  exact absurd (h5.trans_le (h3.trans h4)) (lt_irrefl _)

end GroupApproximation.NetworkMemory
