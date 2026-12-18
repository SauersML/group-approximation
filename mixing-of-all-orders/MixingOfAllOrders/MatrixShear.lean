module

public import MixingOfAllOrders.OneParameter

/-! # Piece 13, second half. Where a shear comes from

If conjugation by the places of a closed group of matrices isn't bounded on the Lie algebra, then a
small time turns into large ones there, and the limits are unipotent. So their powers go far away.
This half needs nothing about measures. -/

@[expose] public section

namespace MixingOfAllOrders

open Filter Matrix
open scoped Topology

section Nilpotent

variable {n : ℕ}

/-- 13.3 A limit of conjugates of matrices that tend to 0 is nilpotent. Proof. For every real `t`,
`det (t - Y) = lim det (t - X b) = t ^ n`. So the characteristic polynomial of `Y` is `X ^ n`;
Cayley and Hamilton. -/
theorem isNilpotent_of_tendsto_conj (g : ℕ → GL (Fin n) ℝ) (X : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hX : Tendsto X atTop (𝓝 0)) {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Tendsto (fun b => (g b : Matrix (Fin n) (Fin n) ℝ) * X b *
      (((g b)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) atTop (𝓝 Y)) : IsNilpotent Y := by
  have hc : ∀ t : ℝ, Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M.charpoly.eval t := by
    intro t
    have h1 : (fun M : Matrix (Fin n) (Fin n) ℝ => M.charpoly.eval t) =
        fun M => (Matrix.scalar (Fin n) t - M).det := funext fun M => Matrix.eval_charpoly M t
    rw [h1]
    exact (continuous_const.sub continuous_id).matrix_det
  have hconj : ∀ b, ((g b : Matrix (Fin n) (Fin n) ℝ) * X b *
      (((g b)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)).charpoly = (X b).charpoly := by
    intro b
    rw [mul_assoc, Matrix.charpoly_mul_comm, mul_assoc, Units.inv_mul, mul_one]
  have hchar : Y.charpoly = Polynomial.X ^ n := by
    refine Polynomial.funext fun t => ?_
    have h1 : Tendsto (fun b => ((g b : Matrix (Fin n) (Fin n) ℝ) * X b *
        (((g b)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)).charpoly.eval t) atTop
        (𝓝 (Y.charpoly.eval t)) := ((hc t).tendsto Y).comp hY
    have h2 : Tendsto (fun b => (X b).charpoly.eval t) atTop
        (𝓝 ((0 : Matrix (Fin n) (Fin n) ℝ).charpoly.eval t)) := ((hc t).tendsto 0).comp hX
    have h3 := tendsto_nhds_unique h1 (h2.congr fun b => by rw [hconj])
    rw [h3, Matrix.charpoly_zero, Fintype.card_fin]
  have h4 := Matrix.aeval_self_charpoly Y
  rw [hchar, map_pow, Polynomial.aeval_X] at h4
  exact ⟨n, h4⟩

/-- The entries of `exp (s Y)` are polynomials in `s` if `Y` is nilpotent. -/
theorem exp_smul_apply_eq_eval {Y : Matrix (Fin n) (Fin n) ℝ} {r : ℕ} (hr : Y ^ r = 0)
    (p q : Fin n) (s : ℝ) :
    (NormedSpace.exp (s • Y) : Matrix (Fin n) (Fin n) ℝ) p q = (∑ i ∈ Finset.range r,
      Polynomial.C ((i.factorial : ℝ)⁻¹ * (Y ^ i) p q) * Polynomial.X ^ i).eval s := by
  have h1 : (NormedSpace.exp (s • Y) : Matrix (Fin n) (Fin n) ℝ) =
      ∑ i ∈ Finset.range r, (i.factorial : ℝ)⁻¹ • (s • Y) ^ i := by
    refine (congrFun (NormedSpace.exp_eq_tsum ℝ) (s • Y)).trans (tsum_eq_sum fun i hi => ?_)
    have h2 : r ≤ i := not_lt.1 fun h => hi (Finset.mem_range.2 h)
    have h3 : (s • Y) ^ i = 0 := by rw [smul_pow, pow_eq_zero_of_le h2 hr, smul_zero]
    rw [h3, smul_zero]
  rw [h1, Matrix.sum_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, smul_eq_mul]
  ring

/-- 13.4 Proof. The entries of `exp (s Y)` are polynomials in `s`, and the coefficients of `s` are
the entries of `Y`. So one of them isn't constant; `Polynomial.tendsto_norm_atTop`. -/
theorem tendsto_exp_cocompact {Y : Matrix (Fin n) (Fin n) ℝ} (hY : IsNilpotent Y) (h0 : Y ≠ 0) :
    Tendsto (fun m : ℕ => NormedSpace.exp ((m : ℝ) • Y)) atTop
      (cocompact (Matrix (Fin n) (Fin n) ℝ)) := by
  obtain ⟨r, hr⟩ := hY
  obtain ⟨p, q, hpq⟩ : ∃ p q, Y p q ≠ 0 := by
    by_contra h
    refine h0 (Matrix.ext fun p q => ?_)
    by_contra h1
    exact h ⟨p, q, h1⟩
  have hr1 : 1 < r := by
    by_contra h
    have h1 : Y ^ 1 = 0 := pow_eq_zero_of_le (not_lt.1 h) hr
    rw [pow_one] at h1
    exact h0 h1
  obtain ⟨P, hP⟩ : ∃ P : Polynomial ℝ, P = ∑ i ∈ Finset.range r,
      Polynomial.C ((i.factorial : ℝ)⁻¹ * (Y ^ i) p q) * Polynomial.X ^ i := ⟨_, rfl⟩
  have hcoeff : P.coeff 1 = Y p q := by
    have h1 : ∀ i ∈ Finset.range r,
        (Polynomial.C ((i.factorial : ℝ)⁻¹ * (Y ^ i) p q) * Polynomial.X ^ i).coeff 1 =
          if 1 = i then (i.factorial : ℝ)⁻¹ * (Y ^ i) p q else 0 := fun i _ =>
      Polynomial.coeff_C_mul_X_pow _ i 1
    rw [hP, Polynomial.finsetSum_coeff, Finset.sum_congr rfl h1, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_range.2 hr1), Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      pow_one]
  have hdeg : 0 < P.degree := by
    have h1 : P.coeff 1 ≠ 0 := by
      rw [hcoeff]
      exact hpq
    exact Polynomial.natDegree_pos_iff_degree_pos.1
      (lt_of_lt_of_le Nat.zero_lt_one (Polynomial.le_natDegree_of_ne_zero h1))
  have h1 : Tendsto (fun m : ℕ => ‖P.eval (m : ℝ)‖) atTop atTop :=
    P.tendsto_norm_atTop hdeg (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun m : ℕ => P.eval (m : ℝ)) atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.1 h1
  have h3 : Tendsto (fun m : ℕ => (NormedSpace.exp ((m : ℝ) • Y) : Matrix (Fin n) (Fin n) ℝ) p q)
      atTop (cocompact ℝ) :=
    h2.congr fun m => by rw [exp_smul_apply_eq_eval hr, hP]
  have h4 : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M p q := continuous_id.matrix_elem p q
  have h5 : Tendsto (fun m : ℕ => (NormedSpace.exp ((m : ℝ) • Y) : Matrix (Fin n) (Fin n) ℝ)) atTop
      ((cocompact ℝ).comap fun M : Matrix (Fin n) (Fin n) ℝ => M p q) := tendsto_comap_iff.2 h3
  exact h5.mono_right (comap_cocompact_le h4)

end Nilpotent

section Units

/-- An unbounded sequence has a subsequence that goes to infinity at least as fast as `m`. -/
theorem exists_subseq_of_unbounded {N : ℕ → ℝ} (h0 : ∀ b, 0 ≤ N b) (h : ∀ C : ℝ, ∃ b, C < N b) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ m : ℕ, (m : ℝ) < N (ψ m) := by
  refine extraction_forall_of_frequently (P := fun m b => (m : ℝ) < N b) fun m =>
    frequently_atTop.2 fun a => ?_
  obtain ⟨b, hb⟩ := h (m + ∑ c ∈ Finset.range a, N c)
  have h1 : 0 ≤ ∑ c ∈ Finset.range a, N c := Finset.sum_nonneg fun c _ => h0 c
  have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : (m : ℝ) < N b := by linarith
  refine ⟨b, not_lt.1 fun hba => ?_, h3⟩
  have h4 : N b ≤ ∑ c ∈ Finset.range a, N c :=
    Finset.single_le_sum (f := N) (fun c _ => h0 c) (Finset.mem_range.2 hba)
  linarith

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem expUnit_conjLin (u : Aˣ) (X : A) : expUnit (conjLin u X) = u * expUnit X * u⁻¹ :=
  Units.ext (by rw [← conjLin_val, val_expUnit, val_expUnit, conjLin_exp])

theorem exp_natCast_smul (m : ℕ) (Y : A) :
    NormedSpace.exp ((m : ℝ) • Y) = ((expUnit Y ^ m : Aˣ) : A) := by
  rw [Nat.cast_smul_eq_nsmul ℝ, ← val_expUnit, expUnit_nsmul]

/-- 13.5 for units. The two facts on nilpotent elements are hypotheses here; 13.3 and 13.4 give them
for matrices. -/
theorem exists_shear_units [FiniteDimensional ℝ A]
    (hnil : ∀ (g : ℕ → Aˣ) (X : ℕ → A), Tendsto X atTop (𝓝 0) → ∀ Y : A,
      Tendsto (fun b => conjLin (g b) (X b)) atTop (𝓝 Y) → IsNilpotent Y)
    (hexp : ∀ Y : A, IsNilpotent Y → Y ≠ 0 →
      Tendsto (fun m : ℕ => NormedSpace.exp ((m : ℝ) • Y)) atTop (cocompact A))
    (H : Subgroup Aˣ) (hclosed : IsClosed (H : Set Aˣ)) {k : ℕ} (d : ℕ → Fin k → H) (i j : Fin k)
    {X : A} (hX : X ∈ oneParameter H)
    (hunb : ∀ C : ℝ, ∃ b, C < ‖conjLin ((d b i * (d b j)⁻¹ : H) : Aˣ) X‖) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → H) (v : Fin k → H), StrictMono φ ∧
      (∀ l, Tendsto (fun b => d (φ b) l * x b * (d (φ b) l)⁻¹) atTop (𝓝 (v l))) ∧
      (∀ l, v l ≠ 1 → Tendsto (fun m : ℕ => v l ^ m) atTop (cocompact H)) ∧
      (∃ l, v l = 1) ∧ ∃ l, v l ≠ 1 := by
  -- the conjugations, and their size on `X`
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Fin k → Aˣ, ∀ b l, E b l = ((d b l * (d b j)⁻¹ : H) : Aˣ) :=
    ⟨fun b l => ((d b l * (d b j)⁻¹ : H) : Aˣ), fun _ _ => rfl⟩
  have hEH : ∀ b l, E b l ∈ H := fun b l => by
    rw [hE]
    exact (d b l * (d b j)⁻¹).2
  have hEj : ∀ b, E b j = 1 := fun b =>
    (hE b j).trans (congrArg Subtype.val (mul_inv_cancel (d b j)))
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℝ, ∀ b, N b = ∑ l, ‖conjLin (E b l) X‖ :=
    ⟨fun b => ∑ l, ‖conjLin (E b l) X‖, fun _ => rfl⟩
  have hN0 : ∀ b, 0 ≤ N b := fun b => by
    rw [hN]
    exact Finset.sum_nonneg fun l _ => norm_nonneg _
  have hNunb : ∀ C : ℝ, ∃ b, C < N b := by
    intro C
    obtain ⟨b, hb⟩ := hunb C
    refine ⟨b, hb.trans_le ?_⟩
    rw [hN, ← hE]
    exact Finset.single_le_sum (f := fun l => ‖conjLin (E b l) X‖) (fun l _ => norm_nonneg _)
      (Finset.mem_univ i)
  obtain ⟨ψ, hψ, hψN⟩ := exists_subseq_of_unbounded hN0 hNunb
  have hpos : ∀ b, 0 < N (ψ b) := fun b => lt_of_le_of_lt (Nat.cast_nonneg b) (hψN b)
  have hNtop : Tendsto (fun b => N (ψ b)) atTop atTop :=
    tendsto_atTop_mono (fun b => (hψN b).le) tendsto_natCast_atTop_atTop
  have hNinv : Tendsto (fun b => (N (ψ b))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNtop
  -- the conjugates of `X / N`, with sum of norms 1
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Fin k → A, ∀ b l, V b l = (N (ψ b))⁻¹ • conjLin (E (ψ b) l) X :=
    ⟨fun b l => (N (ψ b))⁻¹ • conjLin (E (ψ b) l) X, fun _ _ => rfl⟩
  have hV' : ∀ b l, V b l = conjLin (E (ψ b) l) ((N (ψ b))⁻¹ • X) := fun b l => by
    rw [hV, map_smul]
  have hVsum : ∀ b, ∑ l, ‖V b l‖ = 1 := by
    intro b
    have h1 : ∀ l ∈ (Finset.univ : Finset (Fin k)),
        ‖V b l‖ = (N (ψ b))⁻¹ * ‖conjLin (E (ψ b) l) X‖ := fun l _ => by
      rw [hV, norm_smul, norm_inv, Real.norm_of_nonneg (hpos b).le]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← hN, inv_mul_cancel₀ (ne_of_gt (hpos b))]
  have hVball : ∀ b, V b ∈ Metric.closedBall (0 : Fin k → A) 1 := fun b =>
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun l =>
      (Finset.single_le_sum (f := fun l => ‖V b l‖) (fun l _ => norm_nonneg _)
        (Finset.mem_univ l)).trans_eq (hVsum b))
  obtain ⟨Y, _, χ, hχ, hY⟩ := (isCompact_closedBall (0 : Fin k → A) 1).tendsto_subseq hVball
  have hYl : ∀ l, Tendsto (fun b => V (χ b) l) atTop (𝓝 (Y l)) := fun l => tendsto_pi_nhds.1 hY l
  have hlim : Tendsto (fun b => (N (ψ (χ b)))⁻¹ • X) atTop (𝓝 0) := by
    have h1 : Tendsto (fun b => (N (ψ (χ b)))⁻¹ • X) atTop (𝓝 ((0 : ℝ) • X)) :=
      (hNinv.comp hχ.tendsto_atTop).smul_const X
    rw [zero_smul] at h1
    exact h1
  have hYsum : ∑ l, ‖Y l‖ = 1 := by
    have h1 : Tendsto (fun b => ∑ l, ‖V (χ b) l‖) atTop (𝓝 (∑ l, ‖Y l‖)) :=
      tendsto_finsetSum _ fun l _ => (hYl l).norm
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun b => (hVsum (χ b)).symm)
  have hYnil : ∀ l, IsNilpotent (Y l) := fun l =>
    hnil (fun b => E (ψ (χ b)) l) (fun b => (N (ψ (χ b)))⁻¹ • X) hlim (Y l)
      ((hYl l).congr fun b => hV' (χ b) l)
  have hYH : ∀ l, Y l ∈ oneParameter H := by
    intro l
    obtain ⟨𝔥, h𝔥⟩ := exists_submodule_eq_oneParameter_units H hclosed
    have h1 : IsClosed (oneParameter H : Set A) := by
      rw [← h𝔥]
      exact 𝔥.isClosed_of_finiteDimensional
    have h2 : ∀ b, V b l ∈ oneParameter H := by
      intro b
      have h3 := conjLin_mem_oneParameter (hEH (ψ b) l) hX
      rw [← h𝔥] at h3
      rw [hV, ← h𝔥]
      exact SetLike.mem_coe.2 (𝔥.smul_mem _ (SetLike.mem_coe.1 h3))
    exact h1.mem_of_tendsto (hYl l) (Eventually.of_forall fun b => h2 (χ b))
  have hYj : Y j = 0 := by
    refine tendsto_nhds_unique (hYl j) (hlim.congr fun b => ?_)
    rw [hV', hEj, conjLin_apply, inv_one, Units.val_one, one_mul, mul_one]
  -- the times and their limits
  obtain ⟨e, he⟩ : ∃ e : ℕ → H, ∀ b, (e b : Aˣ) = expUnit ((N (ψ (χ b)))⁻¹ • X) :=
    ⟨fun b => ⟨expUnit ((N (ψ (χ b)))⁻¹ • X), mem_oneParameter_iff.1 hX _⟩, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin k → H, ∀ l, (v l : Aˣ) = expUnit (Y l) :=
    ⟨fun l => ⟨expUnit (Y l), expUnit_mem (hYH l)⟩, fun _ => rfl⟩
  have hv0 : ∀ l, Y l = 0 → v l = 1 := by
    intro l h
    have h1 : (v l : Aˣ) = 1 := by
      rw [hv]
      exact Units.ext (by rw [val_expUnit, h, NormedSpace.exp_zero, Units.val_one])
    exact Subtype.ext h1
  have hv1 : ∀ l, Y l ≠ 0 → v l ≠ 1 := by
    intro l h h1
    have h2 : expUnit (Y l) = 1 := (hv l).symm.trans (congrArg Subtype.val h1)
    have h3 : ∀ m : ℕ, NormedSpace.exp ((m : ℝ) • Y l) = 1 := fun m => by
      rw [exp_natCast_smul, h2, one_pow, Units.val_one]
    have h4 : Tendsto (fun _ : ℕ => (1 : A)) atTop (cocompact A) :=
      (hexp (Y l) (hYnil l) h).congr h3
    obtain ⟨m, hm⟩ := (h4.eventually_mem
      (isCompact_singleton (x := (1 : A))).compl_mem_cocompact).exists
    exact (Set.mem_compl_iff _ _).1 hm (Set.mem_singleton 1)
  refine ⟨ψ ∘ χ, fun b => (d (ψ (χ b)) j)⁻¹ * e b * d (ψ (χ b)) j, v, hψ.comp hχ, fun l => ?_,
    fun l hl => ?_, ⟨j, hv0 j hYj⟩, ?_⟩
  · refine tendsto_subtype_rng.2 ?_
    rw [hv]
    have h1 : Tendsto (fun b => expUnit (V (χ b) l)) atTop (𝓝 (expUnit (Y l))) :=
      (continuous_expUnit.tendsto _).comp (hYl l)
    refine h1.congr fun b => ?_
    have h2 : ∀ u w z : H, u * w⁻¹ * z * (u * w⁻¹)⁻¹ = u * (w⁻¹ * z * w) * u⁻¹ := fun u w z => by
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
    rw [hV', expUnit_conjLin, hE, ← he]
    exact congrArg Subtype.val (h2 (d (ψ (χ b)) l) (d (ψ (χ b)) j) (e b))
  · have hY0 : Y l ≠ 0 := fun h => hl (hv0 l h)
    have h0 : ∀ m : ℕ, NormedSpace.exp ((m : ℝ) • Y l) = (((v l ^ m : H) : Aˣ) : A) := fun m => by
      rw [exp_natCast_smul, ← hv, Subgroup.coe_pow]
    have h1 : Tendsto (fun m : ℕ => (((v l ^ m : H) : Aˣ) : A)) atTop (cocompact A) :=
      (hexp (Y l) (hYnil l) hY0).congr h0
    have h2 : Continuous fun h : H => ((h : Aˣ) : A) :=
      Units.continuous_val.comp continuous_subtypeVal
    have h3 : Tendsto (fun m : ℕ => v l ^ m) atTop
        ((cocompact A).comap fun h : H => ((h : Aˣ) : A)) := tendsto_comap_iff.2 h1
    exact h3.mono_right (comap_cocompact_le h2)
  · by_contra hcon
    have h1 : ∀ l ∈ (Finset.univ : Finset (Fin k)), ‖Y l‖ = 0 := fun l _ => by
      by_contra h2
      exact hcon ⟨l, hv1 l fun h3 => h2 (by rw [h3, norm_zero])⟩
    rw [Finset.sum_eq_zero h1] at hYsum
    exact zero_ne_one hYsum

end Units

variable {n : ℕ}

/-- 13.5 Where conjugation isn't bounded, there is a shear. Proof. Let `C b i` be conjugation by
`d_i d_j⁻¹`, and `N b = ∑_i ‖C b i X‖`, without bound in `b`. For a subsequence `N b → ∞`, and
`C b i (X / N b) → Y i`, not all 0. By 13.3 `Y i` is nilpotent, and it lies in the closed subspace
`𝔥`. `Y j = lim X / N b = 0`. Put `x b = d_j⁻¹ exp (X / N b) d_j` and `v i = exp (Y i)`. Then
`d_i x d_i⁻¹ = exp (C b i (X / N b)) → v i`, `v j = 1`, and 13.4 gives the powers of the others. A
compact subset of `H` is compact in the space of matrices. -/
theorem exists_shear (H : Subgroup (GL (Fin n) ℝ)) (hclosed : IsClosed (H : Set (GL (Fin n) ℝ)))
    {k : ℕ} (d : ℕ → Fin k → H) (i j : Fin k) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ oneParameter H)
    (hunb : ∀ C : ℝ, ∃ b p q, C < |((((d b i * (d b j)⁻¹ : H) : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) * X * (((d b j * (d b i)⁻¹ : H) : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ)) p q|) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → H) (v : Fin k → H), StrictMono φ ∧
      (∀ l, Tendsto (fun b => d (φ b) l * x b * (d (φ b) l)⁻¹) atTop (𝓝 (v l))) ∧
      (∀ l, v l ≠ 1 → Tendsto (fun m : ℕ => v l ^ m) atTop (cocompact H)) ∧
      (∃ l, v l = 1) ∧ ∃ l, v l ≠ 1 := by
  have hinv : ∀ b, (((d b i * (d b j)⁻¹ : H) : GL (Fin n) ℝ))⁻¹ =
      ((d b j * (d b i)⁻¹ : H) : GL (Fin n) ℝ) := by
    intro b
    have h1 : (d b i * (d b j)⁻¹)⁻¹ = d b j * (d b i)⁻¹ := by rw [_root_.mul_inv_rev, inv_inv]
    exact congrArg Subtype.val h1
  have hconj : ∀ b, conjLin ((d b i * (d b j)⁻¹ : H) : GL (Fin n) ℝ) X =
      (((d b i * (d b j)⁻¹ : H) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
        (((d b j * (d b i)⁻¹ : H) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := fun b => by
    rw [conjLin_apply, hinv]
  open scoped Matrix.Norms.Operator in
  exact by
    obtain ⟨D, hD⟩ := exists_entries_le_norm n
    refine exists_shear_units
      (fun g Z hZ Y hY => isNilpotent_of_tendsto_conj g Z hZ
        (hY.congr fun b => conjLin_apply (g b) (Z b)))
      (fun Y hY h0 => tendsto_exp_cocompact hY h0) H hclosed d i j hX fun C => ?_
    obtain ⟨b, p, q, hb⟩ := hunb (|D| * C)
    refine ⟨b, ?_⟩
    rw [← hconj b] at hb
    exact lt_of_mul_lt_mul_left (hb.trans_le ((hD _ p q).trans
      (mul_le_mul_of_nonneg_right (le_abs_self D) (norm_nonneg _)))) (abs_nonneg D)

end MixingOfAllOrders
