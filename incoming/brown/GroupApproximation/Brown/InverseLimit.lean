import Mathlib

/-!
# Inverse limits along uniform limits of homeomorphisms

M. Brown, *Some applications of an approximation theorem for inverse limits*, Proc. Amer. Math. Soc. 11
(1960), 478-483: let `X 0 ← X 1 ← X 2 ← …` be a sequence of compact metric spaces such that every map
`f n : X (n + 1) → X n` is a uniform limit of homeomorphisms. Then the inverse limit is homeomorphic to `X 0`
(`nonempty_homeomorph_inverseLimit`).

The proof. We choose homeomorphisms `H n : X n ≃ₜ X 0`, one after the other, such that `(H n)⁻¹ ∘ H (n + 1)` is
close to `f n`. How close it has to be at the step `n` depends on all steps before; this is recorded in a function
`ρ n` on `X n × X n` that vanishes on the diagonal (`IsTower`). For `x` in `X 0` let `approx f H m n x` be the
image of `(H m)⁻¹ x` in `X n` under the maps `f`, for `n ≤ m`. These points converge for `m → ∞`, uniformly in `x`,
to a point `k n x`, and `x ↦ (k n x)ₙ` is a homeomorphism from `X 0` onto the inverse limit.
-/

open Filter Topology Set

namespace Brown

/-- A homeomorphism of `X n` with `X 0`, and a function that vanishes on the diagonal. -/
structure Stage (X : ℕ → Type*) [∀ n, MetricSpace (X n)] (n : ℕ) where
  /-- The homeomorphism. -/
  H : X n ≃ₜ X 0
  /-- The function. -/
  ρ : X n → X n → ℝ
  cont : Continuous fun p : X n × X n => ρ p.1 p.2
  diag : ∀ a, ρ a a = 0
  nonneg : ∀ a b, 0 ≤ ρ a b

variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)]

/-- The conditions on the homeomorphisms `H n`. -/
structure IsTower (f : ∀ n, X (n + 1) → X n) (H : ∀ n, X n ≃ₜ X 0) (ρ : ∀ n, X n → X n → ℝ) : Prop where
  step : ∀ n z, ρ n (f n z) ((H n).symm (H (n + 1) z)) < 1
  half : ∀ n a b, 2 * ρ n (f n a) (f n b) ≤ ρ (n + 1) a b
  dist_le : ∀ n a b, 2 ^ n * dist a b ≤ ρ n a b
  image_le : ∀ n a b, 2 ^ n * dist (H n a) (H n b) ≤ ρ n a b

/-- A uniform limit of continuous functions is continuous. -/
theorem continuous_of_close {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β] {g : α → β}
    (h : ∀ ε > 0, ∃ F : α → β, Continuous F ∧ ∀ y, dist (g y) (F y) < ε) : Continuous g := by
  refine Metric.continuous_iff'.2 fun a ε hε => ?_
  obtain ⟨F, hF, hd⟩ := h (ε / 3) (by linarith)
  filter_upwards [Metric.continuous_iff'.1 hF a (ε / 3) (by linarith)] with y hy
  have h1 := dist_triangle4 (g y) (F y) (F a) (g a)
  have h2 := hd y
  have h3 := hd a
  rw [dist_comm] at h3
  linarith

theorem continuous_map {f : ∀ n, X (n + 1) → X n}
    (hf : ∀ n, ∀ ε > 0, ∃ h : X (n + 1) ≃ₜ X n, ∀ x, dist (f n x) (h x) < ε) (n : ℕ) :
    Continuous (f n) :=
  continuous_of_close fun ε hε => by
    obtain ⟨h, hh⟩ := hf n ε hε
    exact ⟨h, h.continuous, hh⟩

/-- One step of the choice. -/
theorem exists_stage [∀ n, CompactSpace (X n)] {f : ∀ n, X (n + 1) → X n}
    (hf : ∀ n, ∀ ε > 0, ∃ h : X (n + 1) ≃ₜ X n, ∀ x, dist (f n x) (h x) < ε) (n : ℕ) (s : Stage X n) :
    ∃ s' : Stage X (n + 1), (∀ z, s.ρ (f n z) (s.H.symm (s'.H z)) < 1) ∧
      (∀ a b, 2 * s.ρ (f n a) (f n b) ≤ s'.ρ a b) ∧
      (∀ a b, 2 ^ (n + 1) * dist a b ≤ s'.ρ a b) ∧
      ∀ a b, 2 ^ (n + 1) * dist (s'.H a) (s'.H b) ≤ s'.ρ a b := by
  have hU : {p : X n × X n | s.ρ p.1 p.2 < 1} ∈ uniformity (X n) := by
    rw [← nhdsSet_diagonal_eq_uniformity]
    refine (isOpen_lt s.cont continuous_const).mem_nhdsSet.2 ?_
    rintro ⟨a, b⟩ hab
    have e : a = b := hab
    show s.ρ a b < 1
    rw [e, s.diag]
    exact one_pos
  obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨h, hh⟩ := hf n ε hε
  have cf := continuous_map hf n
  have c1 : Continuous fun p : X (n + 1) × X (n + 1) => s.ρ (f n p.1) (f n p.2) :=
    s.cont.comp ((cf.comp continuous_fst).prodMk (cf.comp continuous_snd))
  have c2 : Continuous fun p : X (n + 1) × X (n + 1) => dist (s.H (h p.1)) (s.H (h p.2)) :=
    ((s.H.continuous.comp h.continuous).comp continuous_fst).dist
      ((s.H.continuous.comp h.continuous).comp continuous_snd)
  have q : (0 : ℝ) ≤ 2 ^ (n + 1) := by positivity
  refine ⟨⟨h.trans s.H, fun a b => 2 * s.ρ (f n a) (f n b) +
    2 ^ (n + 1) * (dist a b + dist (s.H (h a)) (s.H (h b))), ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.mul c1).add (continuous_const.mul (continuous_dist.add c2))
  · intro a
    show 2 * s.ρ (f n a) (f n a) + 2 ^ (n + 1) * (dist a a + dist (s.H (h a)) (s.H (h a))) = 0
    rw [s.diag, dist_self, dist_self]
    ring
  · exact fun a b => add_nonneg (mul_nonneg zero_le_two (s.nonneg _ _))
      (mul_nonneg q (add_nonneg dist_nonneg dist_nonneg))
  · intro z
    show s.ρ (f n z) (s.H.symm (s.H (h z))) < 1
    rw [Homeomorph.symm_apply_apply]
    exact hU (hh z)
  · intro a b
    show 2 * s.ρ (f n a) (f n b) ≤ 2 * s.ρ (f n a) (f n b) +
      2 ^ (n + 1) * (dist a b + dist (s.H (h a)) (s.H (h b)))
    exact le_add_of_nonneg_right (mul_nonneg q (add_nonneg dist_nonneg dist_nonneg))
  · intro a b
    show 2 ^ (n + 1) * dist a b ≤ 2 * s.ρ (f n a) (f n b) +
      2 ^ (n + 1) * (dist a b + dist (s.H (h a)) (s.H (h b)))
    have k1 := s.nonneg (f n a) (f n b)
    have k2 := mul_nonneg q (dist_nonneg (x := s.H (h a)) (y := s.H (h b)))
    rw [mul_add]
    linarith
  · intro a b
    show 2 ^ (n + 1) * dist (s.H (h a)) (s.H (h b)) ≤ 2 * s.ρ (f n a) (f n b) +
      2 ^ (n + 1) * (dist a b + dist (s.H (h a)) (s.H (h b)))
    have k1 := s.nonneg (f n a) (f n b)
    have k2 := mul_nonneg q (dist_nonneg (x := a) (y := b))
    rw [mul_add]
    linarith

theorem exists_tower [∀ n, CompactSpace (X n)] {f : ∀ n, X (n + 1) → X n}
    (hf : ∀ n, ∀ ε > 0, ∃ h : X (n + 1) ≃ₜ X n, ∀ x, dist (f n x) (h x) < ε) :
    ∃ (H : ∀ n, X n ≃ₜ X 0) (ρ : ∀ n, X n → X n → ℝ), IsTower f H ρ := by
  choose g hg using exists_stage hf
  let s0 : Stage X 0 :=
    ⟨Homeomorph.refl _, fun a b => dist a b, continuous_dist, dist_self, fun _ _ => dist_nonneg⟩
  let st : ∀ n, Stage X n := fun n => Nat.rec (motive := fun n => Stage X n) s0 g n
  refine ⟨fun n => (st n).H, fun n => (st n).ρ, fun n => (hg n (st n)).1, fun n => (hg n (st n)).2.1, ?_, ?_⟩
  · rintro (_ | n) a b
    · show (2 : ℝ) ^ 0 * dist a b ≤ dist a b
      rw [pow_zero, one_mul]
    · exact (hg n (st n)).2.2.1 a b
  · rintro (_ | n) a b
    · show (2 : ℝ) ^ 0 * dist a b ≤ dist a b
      rw [pow_zero, one_mul]
    · exact (hg n (st n)).2.2.2 a b

/-- For `n ≤ m`, the image of `(H m)⁻¹ x` in `X n` under the maps `f`; for `m ≤ n` the point `(H n)⁻¹ x`. -/
noncomputable def approx (f : ∀ n, X (n + 1) → X n) (H : ∀ n, X n ≃ₜ X 0) (m n : ℕ) (x : X 0) : X n :=
  if h : m ≤ n then (H n).symm x else f n (approx f H m (n + 1) x)
termination_by m - n
decreasing_by omega

section Tower

variable {f : ∀ n, X (n + 1) → X n} {H : ∀ n, X n ≃ₜ X 0} {ρ : ∀ n, X n → X n → ℝ}

theorem approx_of_le {m n : ℕ} (h : m ≤ n) (x : X 0) : approx f H m n x = (H n).symm x := by
  rw [approx, dif_pos h]

theorem approx_of_lt {m n : ℕ} (h : n < m) (x : X 0) :
    approx f H m n x = f n (approx f H m (n + 1) x) := by
  rw [approx, dif_neg (not_le.2 h)]

/-- Consecutive approximations are close to each other. -/
theorem IsTower.rho_lt (T : IsTower f H ρ) (j : ℕ) : ∀ (n : ℕ) (x : X 0),
    ρ n (approx f H (n + j + 1) n x) (approx f H (n + j) n x) * 2 ^ j < 1 := by
  induction j with
  | zero =>
    intro n x
    have e : approx f H (n + 0 + 1) n x = f n ((H (n + 1)).symm x) :=
      (approx_of_lt (show n < n + 0 + 1 by omega) x).trans
        (congrArg (f n) (approx_of_le (show n + 0 + 1 ≤ n + 1 by omega) x))
    have e' : approx f H (n + 0) n x = (H n).symm x := approx_of_le (show n + 0 ≤ n by omega) x
    have k := T.step n ((H (n + 1)).symm x)
    rw [Homeomorph.apply_symm_apply] at k
    rw [e, e', pow_zero, mul_one]
    exact k
  | succ j ih =>
    intro n x
    have a : n + (j + 1) + 1 = n + 1 + j + 1 := by omega
    have a' : n + (j + 1) = n + 1 + j := by omega
    have e : approx f H (n + (j + 1) + 1) n x = f n (approx f H (n + 1 + j + 1) (n + 1) x) := by
      rw [a]
      exact approx_of_lt (show n < n + 1 + j + 1 by omega) x
    have e' : approx f H (n + (j + 1)) n x = f n (approx f H (n + 1 + j) (n + 1) x) := by
      rw [a']
      exact approx_of_lt (show n < n + 1 + j by omega) x
    have k1 := T.half n (approx f H (n + 1 + j + 1) (n + 1) x) (approx f H (n + 1 + j) (n + 1) x)
    have k2 : (0 : ℝ) ≤ 2 ^ j := by positivity
    rw [e, e']
    calc ρ n (f n (approx f H (n + 1 + j + 1) (n + 1) x)) (f n (approx f H (n + 1 + j) (n + 1) x)) *
          2 ^ (j + 1)
        = 2 * ρ n (f n (approx f H (n + 1 + j + 1) (n + 1) x))
            (f n (approx f H (n + 1 + j) (n + 1) x)) * 2 ^ j := by ring
      _ ≤ ρ (n + 1) (approx f H (n + 1 + j + 1) (n + 1) x) (approx f H (n + 1 + j) (n + 1) x) * 2 ^ j :=
          mul_le_mul_of_nonneg_right k1 k2
      _ < 1 := ih (n + 1) x

theorem bound {n j : ℕ} {d r : ℝ} (h1 : 2 ^ n * d ≤ r) (h2 : r * 2 ^ j < 1) : d ≤ 2 / 2 ^ n / 2 / 2 ^ j := by
  have k := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ j)
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  calc d * 2 ^ j * 2 * 2 ^ n = 2 * (2 ^ n * d * 2 ^ j) := by ring
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (k.trans h2.le) zero_le_two
    _ = 2 := mul_one 2

/-- The approximations converge uniformly. -/
theorem IsTower.exists_limit [∀ n, CompactSpace (X n)] (T : IsTower f H ρ) :
    ∃ k : ∀ n, X 0 → X n, (∀ n x, Tendsto (fun j => approx f H (n + j) n x) atTop (𝓝 (k n x))) ∧
      ∀ n j x, dist (approx f H (n + j) n x) (k n x) ≤ 2 / 2 ^ n / 2 ^ j := by
  have a : ∀ n x j, dist (approx f H (n + j) n x) (approx f H (n + (j + 1)) n x) ≤
      2 / 2 ^ n / 2 / 2 ^ j := by
    intro n x j
    rw [dist_comm]
    exact bound (T.dist_le n _ _) (T.rho_lt j n x)
  have c : ∀ n x, ∃ b, Tendsto (fun j => approx f H (n + j) n x) atTop (𝓝 b) := fun n x =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (a n x))
  choose k hk using c
  exact ⟨k, hk, fun n j x => dist_le_of_le_geometric_two_of_tendsto (a n x) (hk n x) j⟩

end Tower

theorem tendsto_div_two_pow (c : ℝ) : Tendsto (fun n : ℕ => c / 2 ^ n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- **Theorem of M. Brown.** If every map of an inverse sequence of compact metric spaces is a uniform limit of
homeomorphisms, then the inverse limit is homeomorphic to the first space. -/
theorem nonempty_homeomorph_inverseLimit [∀ n, CompactSpace (X n)] (f : ∀ n, X (n + 1) → X n)
    (hf : ∀ n, ∀ ε > 0, ∃ h : X (n + 1) ≃ₜ X n, ∀ x, dist (f n x) (h x) < ε) :
    Nonempty ({x : ∀ n, X n | ∀ n, f n (x (n + 1)) = x n} ≃ₜ X 0) := by
  obtain ⟨H, ρ, T⟩ := exists_tower hf
  obtain ⟨k, hk, hd⟩ := T.exists_limit
  have cf := continuous_map hf
  have ca : ∀ m j n, m - n = j → Continuous (approx f H m n) := by
    intro m j
    induction j with
    | zero =>
      intro n hj
      have e : approx f H m n = (H n).symm := funext fun x => approx_of_le (show m ≤ n by omega) x
      rw [e]
      exact (H n).symm.continuous
    | succ j ih =>
      intro n hj
      have e : approx f H m n = f n ∘ approx f H m (n + 1) :=
        funext fun x => approx_of_lt (show n < m by omega) x
      rw [e]
      exact (cf n).comp (ih (n + 1) (by omega))
  have ck : ∀ n, Continuous (k n) := fun n => continuous_of_close fun ε hε => by
    have h1 : ∀ᶠ j : ℕ in atTop, 2 / 2 ^ n / 2 ^ j < ε :=
      (tendsto_div_two_pow (2 / 2 ^ n)).eventually (gt_mem_nhds hε)
    obtain ⟨j, hj⟩ := h1.exists
    refine ⟨approx f H (n + j) n, ca _ _ n rfl, fun x => ?_⟩
    rw [dist_comm]
    exact (hd n j x).trans_lt hj
  have ft : ∀ n x, f n (k (n + 1) x) = k n x := by
    intro n x
    have h1 : Tendsto (fun j => f n (approx f H (n + 1 + j) (n + 1) x)) atTop (𝓝 (f n (k (n + 1) x))) :=
      ((cf n).tendsto _).comp (hk (n + 1) x)
    have h2 : Tendsto (fun j => approx f H (n + (j + 1)) n x) atTop (𝓝 (k n x)) :=
      (hk n x).comp (tendsto_add_atTop_nat 1)
    refine tendsto_nhds_unique h1 (h2.congr fun j => ?_)
    rw [show n + (j + 1) = n + 1 + j by omega]
    exact approx_of_lt (show n < n + 1 + j by omega) x
  have near : ∀ n x, dist x (H n (k n x)) ≤ 2 / 2 ^ n := by
    intro n x
    have h1 : Tendsto (fun j => H n (approx f H (n + j) n x)) atTop (𝓝 (H n (k n x))) :=
      ((H n).continuous.tendsto _).comp (hk n x)
    have h2 : ∀ j, dist (H n (approx f H (n + j) n x)) (H n (approx f H (n + (j + 1)) n x)) ≤
        2 / 2 ^ n / 2 / 2 ^ j := by
      intro j
      rw [dist_comm]
      exact bound (T.image_le n _ _) (T.rho_lt j n x)
    have h3 : dist (H n (approx f H (n + 0) n x)) (H n (k n x)) ≤ 2 / 2 ^ n :=
      dist_le_of_le_geometric_two_of_tendsto₀ h2 h1
    have h4 : H n (approx f H (n + 0) n x) = x :=
      (congrArg (H n) (approx_of_le (show n + 0 ≤ n by omega) x)).trans ((H n).apply_symm_apply x)
    rwa [h4] at h3
  let g : X 0 → {x : ∀ n, X n | ∀ n, f n (x (n + 1)) = x n} := fun x => ⟨fun n => k n x, fun n => ft n x⟩
  have cg : Continuous g := (continuous_pi ck).subtype_mk _
  have gi : Function.Injective g := by
    intro x x' h
    have h1 : ∀ n, k n x = k n x' := fun n => congrFun (congrArg Subtype.val h) n
    have h2 : ∀ n : ℕ, dist x x' ≤ 4 / 2 ^ n := by
      intro n
      have a1 := near n x
      have a2 := near n x'
      rw [← h1 n, dist_comm] at a2
      have a3 := dist_triangle x (H n (k n x)) x'
      have a4 : (4 : ℝ) / 2 ^ n = 2 / 2 ^ n + 2 / 2 ^ n := by ring
      linarith
    exact dist_le_zero.1 (ge_of_tendsto' (tendsto_div_two_pow 4) h2)
  have gs : Function.Surjective g := by
    rintro ⟨y, hy⟩
    have a : ∀ j n, approx f H (n + j) n (H (n + j) (y (n + j))) = y n := by
      intro j
      induction j with
      | zero =>
        intro n
        exact (approx_of_le (show n + 0 ≤ n by omega) _).trans ((H n).symm_apply_apply (y n))
      | succ j ih =>
        intro n
        rw [show n + (j + 1) = n + 1 + j by omega]
        refine (approx_of_lt (show n < n + 1 + j by omega) _).trans ?_
        rw [ih (n + 1)]
        exact hy n
    obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq fun m => H m (y m)
    refine ⟨x, Subtype.ext (funext fun n => ?_)⟩
    show k n x = y n
    have b1 : Tendsto (fun i => k n (H (φ i) (y (φ i)))) atTop (𝓝 (k n x)) :=
      ((ck n).tendsto x).comp hx
    have b2 : Tendsto (fun i => k n (H (φ i) (y (φ i)))) atTop (𝓝 (y n)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have b3 : Tendsto (fun i => (2 : ℝ) / 2 ^ φ i) atTop (𝓝 0) :=
        (tendsto_div_two_pow 2).comp hφ.tendsto_atTop
      refine squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) ?_ b3
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop n] with i hi
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
      rw [hj, dist_comm]
      have b4 := hd n j (H (n + j) (y (n + j)))
      rw [a j n] at b4
      refine b4.trans_eq ?_
      rw [pow_add, div_div]
    exact tendsto_nhds_unique b1 b2
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨gi, gs⟩) cg).symm⟩

end Brown
