import GroupApproximation.Stirring.Close.Statement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.WellFounded

/-!
# Endless loops: localization, averaged over the actual and the fresh marks

Lemma 7.2 of OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet*
(24 September 2026), with weight one. A walk that leaves a ball of radius `n` has made `n` steps at
marks in chronological order. There are at most `(2 D) ^ n` choices of the steps and of the family
each mark comes from, and each choice has probability at most `(1/2) ^ n u ^ n / n!`.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace GroupApproximation.Stirring.Close

/-! ## The ordered simplex -/

theorem measurableSet_chronSimplex (n : ℕ) (u : ℝ) : MeasurableSet (chronSimplex n u) := by
  have e : chronSimplex n u =
      (⋂ i : Fin n, ⋂ j : Fin n, {t : Fin n → ℝ | i < j → t i < t j}) ∩
        ⋂ j : Fin n, {t : Fin n → ℝ | t j ∈ Icc 0 u} := by
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨mem_iInter.2 fun i => mem_iInter.2 fun j hij => h1 hij, mem_iInter.2 fun j => h2 j⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i j hij => mem_iInter.1 (mem_iInter.1 h1 i) j hij, fun j => mem_iInter.1 h2 j⟩
  rw [e]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
    (MeasurableSet.iInter fun j => ?_)
  · by_cases h : i < j
    · have e' : {t : Fin n → ℝ | i < j → t i < t j} = {t | t i < t j} := by
        ext t
        simp [h]
      rw [e']
      exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    · have e' : {t : Fin n → ℝ | i < j → t i < t j} = univ := by
        ext t
        simp [h]
      rw [e']
      exact MeasurableSet.univ
  · exact measurable_pi_apply j measurableSet_Icc

private theorem measurePreserving_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun t : Fin n → ℝ => t ∘ σ) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm
  have e : (fun t : Fin n → ℝ => t ∘ σ) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm := by
    funext t j
    obtain ⟨k, rfl⟩ := σ.symm.surjective j
    have h1 : MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm t (σ.symm k) = t k := by
      rw [MeasurableEquiv.coe_piCongrLeft]
      exact Equiv.piCongrLeft_apply_apply (P := fun _ : Fin n => ℝ) (e := σ.symm) t k
    rw [h1]
    simp
  rw [e]
  exact h

/-- The `n!` rearrangements of the ordered simplex are disjoint parts of a cube. -/
theorem simplex_volume : SimplexVolume := by
  intro n u
  obtain ⟨F, hF⟩ : ∃ F : Equiv.Perm (Fin n) → Set (Fin n → ℝ),
      ∀ σ, F σ = (fun t : Fin n → ℝ => t ∘ σ) ⁻¹' chronSimplex n u := ⟨_, fun _ => rfl⟩
  have hmem : ∀ σ t, t ∈ F σ → StrictMono (t ∘ σ) ∧ ∀ j, (t ∘ σ) j ∈ Icc 0 u := by
    intro σ t ht
    rw [hF σ] at ht
    exact ht
  have hmeas : ∀ σ, MeasurableSet (F σ) := fun σ => by
    rw [hF σ]
    exact (measurePreserving_comp_perm σ).measurable (measurableSet_chronSimplex n u)
  have hvol : ∀ σ, volume (F σ) = volume (chronSimplex n u) := fun σ => by
    rw [hF σ]
    exact (measurePreserving_comp_perm σ).measure_preimage
      (measurableSet_chronSimplex n u).nullMeasurableSet
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro σ τ hne
    refine Set.disjoint_left.2 fun t h1 h2 => hne ?_
    have hσ := (hmem σ t h1).1
    have hτ := (hmem τ t h2).1
    have hr : range (t ∘ σ) = range (t ∘ τ) := by
      rw [EquivLike.range_comp, EquivLike.range_comp]
    have he : t ∘ σ = t ∘ τ := (hσ.range_inj hτ).1 hr
    have hinj : Function.Injective t := by
      intro a b hab
      have h3 : σ.symm a = σ.symm b := hσ.injective (by simpa using hab)
      exact σ.symm.injective h3
    exact Equiv.ext fun j => hinj (congrFun he j)
  have hsub : (⋃ σ, F σ) ⊆ Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => u) := by
    refine iUnion_subset fun σ t ht => ⟨fun j => ?_, fun j => ?_⟩
    · have h1 := ((hmem σ t ht).2 (σ.symm j)).1
      simpa using h1
    · have h1 := ((hmem σ t ht).2 (σ.symm j)).2
      simpa using h1
  calc (n.factorial : ENNReal) * volume (chronSimplex n u)
      = ∑ σ : Equiv.Perm (Fin n), volume (F σ) := by
        rw [Finset.sum_congr rfl fun σ _ => hvol σ, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = volume (⋃ σ, F σ) := by rw [measure_iUnion hdisj hmeas, tsum_fintype]
    _ ≤ volume (Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => u)) := measure_mono hsub
    _ = ENNReal.ofReal u ^ n := by
        rw [Real.volume_Icc_pi]
        simp

/-! ## The union bound over paths -/

private theorem measure_paths_le {V Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (nbr : V → Finset V) {D : ℕ} (hD : ∀ x, (nbr x).card ≤ D) (B : ENNReal) (n : ℕ) :
    ∀ (x : V) (H : (Fin (n + 1) → V) → Set Ω), (∀ y, μ (H y) ≤ B) →
      μ {ω | ∃ y : Fin (n + 1) → V, y 0 = x ∧
        (∀ j : Fin n, y j.succ ∈ nbr (y j.castSucc)) ∧ ω ∈ H y} ≤ (D : ENNReal) ^ n * B := by
  induction n with
  | zero =>
    intro x H hH
    refine (measure_mono ?_).trans ((hH fun _ => x).trans (by simp))
    rintro ω ⟨y, hy, -, hω⟩
    have e : y = fun _ => x := by
      funext j
      rw [← hy]
      exact congrArg y (Subsingleton.elim (α := Fin 1) j 0)
    rw [← e]
    exact hω
  | succ n ih =>
    intro x H hH
    have hsub : {ω | ∃ y : Fin (n + 1 + 1) → V, y 0 = x ∧
          (∀ j : Fin (n + 1), y j.succ ∈ nbr (y j.castSucc)) ∧ ω ∈ H y} ⊆
        ⋃ z ∈ nbr x, {ω | ∃ y : Fin (n + 1) → V, y 0 = z ∧
          (∀ j : Fin n, y j.succ ∈ nbr (y j.castSucc)) ∧
            ω ∈ H (Fin.cons (α := fun _ => V) x y)} := by
      rintro ω ⟨y, hy0, hy, hω⟩
      have hz : y (Fin.succ 0) ∈ nbr x := by
        have h := hy 0
        rw [show Fin.castSucc (0 : Fin (n + 1)) = 0 from rfl, hy0] at h
        exact h
      have e : Fin.cons (α := fun _ => V) x (fun j => y j.succ) = y := by
        subst hy0
        exact Fin.cons_self_tail y
      refine mem_iUnion₂.2 ⟨y (Fin.succ 0), hz, fun j => y j.succ, rfl, fun j => ?_, ?_⟩
      · exact hy j.succ
      · rw [e]
        exact hω
    calc _ ≤ μ (⋃ z ∈ nbr x, {ω | ∃ y : Fin (n + 1) → V, y 0 = z ∧
          (∀ j : Fin n, y j.succ ∈ nbr (y j.castSucc)) ∧
            ω ∈ H (Fin.cons (α := fun _ => V) x y)}) := measure_mono hsub
      _ ≤ ∑ z ∈ nbr x, μ {ω | ∃ y : Fin (n + 1) → V, y 0 = z ∧
          (∀ j : Fin n, y j.succ ∈ nbr (y j.castSucc)) ∧
            ω ∈ H (Fin.cons (α := fun _ => V) x y)} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ nbr x, (D : ENNReal) ^ n * B :=
          Finset.sum_le_sum fun z _ =>
            ih z (fun y => H (Fin.cons (α := fun _ => V) x y)) fun y => hH _
      _ = ((nbr x).card : ENNReal) * ((D : ENNReal) ^ n * B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D : ENNReal) * ((D : ENNReal) ^ n * B) := mul_le_mul' (Nat.cast_le.2 (hD x)) le_rfl
      _ = (D : ENNReal) ^ (n + 1) * B := by ring

/-- The probability that some path of `n` steps from `x` is taken at marks in chronological order. -/
theorem measure_hasPath_le {V ι Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (nbr : V → Finset V)
    {D : ℕ} (hD : ∀ x, (nbr x).card ≤ D) (lab : V → V → Bool → ι) (M : Ω → Set (ι × ℝ)) (u : ℝ)
    (n : ℕ) {B : ENNReal} (hB : ∀ e : Fin n → ι, μ {ω | HasList (M ω) u e} ≤ B) (x : V) :
    μ {ω | HasPath nbr lab (M ω) u n x} ≤ (D : ENNReal) ^ n * (2 ^ n * B) := by
  have hH : ∀ y : Fin (n + 1) → V, μ (⋃ b : Fin n → Bool,
      {ω | HasList (M ω) u (fun j => lab (y j.castSucc) (y j.succ) (b j))}) ≤ 2 ^ n * B := by
    intro y
    refine (measure_iUnion_fintype_le μ _).trans ?_
    refine (Finset.sum_le_sum fun b _ => hB _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    exact le_of_eq (by norm_num)
  refine (measure_mono ?_).trans (measure_paths_le μ nbr hD (2 ^ n * B) n x _ hH)
  rintro ω ⟨y, b, h0, hy, hl⟩
  exact ⟨y, h0, hy, mem_iUnion.2 ⟨b, hl⟩⟩

/-! ## The numbers -/

private theorem paths_numeric {n D : ℕ} {s u v : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hus : u ≤ 2 * s)
    (hn : (4 * Real.exp 1 * D + 1) * s ≤ n) (hv0 : 0 ≤ v) (hv : n.factorial * v ≤ u ^ n) :
    (D : ℝ) ^ n * v ≤ Real.exp (-(Real.log 2 * s)) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hDe : 0 ≤ (D : ℝ) * Real.exp 1 := by positivity
  have hnpos : 0 < (n : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]
      simp
    · exact pow_pos (Nat.cast_pos.2 h) n
  have hfac : (n : ℝ) ^ n ≤ Real.exp 1 ^ n * n.factorial := by
    have h := Real.pow_div_factorial_le_exp (Nat.cast_nonneg n : (0 : ℝ) ≤ n) n
    rw [div_le_iff₀ (Nat.cast_pos.2 n.factorial_pos), ← Real.exp_one_pow] at h
    exact h
  have hns : (4 * Real.exp 1 * D) * s + s ≤ n := by
    rw [add_mul, one_mul] at hn
    exact hn
  have hDs : 0 ≤ (4 * Real.exp 1 * D) * s := by positivity
  have hsn : s ≤ n := by linarith
  have hDeu : (D : ℝ) * Real.exp 1 * u ≤ n / 2 := by
    have h := mul_le_mul_of_nonneg_left hus hDe
    have h' : (D : ℝ) * Real.exp 1 * (2 * s) = (4 * Real.exp 1 * D) * s / 2 := by ring
    rw [h'] at h
    linarith
  have hhalf : (D : ℝ) ^ n * v ≤ (1 / 2) ^ n := by
    refine le_of_mul_le_mul_right ?_ hnpos
    calc (D : ℝ) ^ n * v * (n : ℝ) ^ n
        ≤ (D : ℝ) ^ n * v * (Real.exp 1 ^ n * n.factorial) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (D : ℝ) ^ n * Real.exp 1 ^ n * (n.factorial * v) := by ring
      _ ≤ (D : ℝ) ^ n * Real.exp 1 ^ n * u ^ n := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = ((D : ℝ) * Real.exp 1 * u) ^ n := by rw [mul_pow, mul_pow]
      _ ≤ ((n : ℝ) / 2) ^ n := pow_le_pow_left₀ (mul_nonneg hDe hu) hDeu n
      _ = (1 / 2) ^ n * (n : ℝ) ^ n := by
          rw [← mul_pow]
          congr 1
          ring
  have hexp : (1 / 2 : ℝ) ^ n = Real.exp (-(Real.log 2 * n)) := by
    rw [show -(Real.log 2 * (n : ℝ)) = n * -Real.log 2 by ring, Real.exp_nat_mul, Real.exp_neg,
      Real.exp_log two_pos, one_div]
  rw [hexp] at hhalf
  refine hhalf.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  exact mul_le_mul_of_nonneg_left hsn (Real.log_nonneg one_le_two)

private theorem path_bound {n D : ℕ} {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hus : u ≤ 2 * s)
    (hn : (4 * Real.exp 1 * D + 1) * s ≤ n) :
    (D : ENNReal) ^ n * (2 ^ n * (ENNReal.ofReal (1 / 2) ^ n * volume (chronSimplex n u))) ≤
      ENNReal.ofReal (Real.exp (-(Real.log 2 * s))) := by
  have hvol := simplex_volume n u
  have hfin : volume (chronSimplex n u) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (Nat.cast_ne_zero.2 n.factorial_ne_zero), top_le_iff] at hvol
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top hvol
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ, v = (volume (chronSimplex n u)).toReal := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    rw [hvdef]
    exact ENNReal.toReal_nonneg
  have hV : volume (chronSimplex n u) = ENNReal.ofReal v := by
    rw [hvdef, ENNReal.ofReal_toReal hfin]
  have hv : n.factorial * v ≤ u ^ n := by
    have h := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hvol
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal hu,
      ← hvdef] at h
  have h2 : (2 : ENNReal) ^ n * ENNReal.ofReal (1 / 2) ^ n = 1 := by
    have h3 : (2 : ENNReal) = ENNReal.ofReal 2 := by simp
    rw [← mul_pow, h3, ← ENNReal.ofReal_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.ofReal_one, one_pow]
  calc (D : ENNReal) ^ n * (2 ^ n * (ENNReal.ofReal (1 / 2) ^ n * volume (chronSimplex n u)))
      = (D : ENNReal) ^ n * volume (chronSimplex n u) := by
        rw [← mul_assoc ((2 : ENNReal) ^ n), h2, one_mul]
    _ = ENNReal.ofReal ((D : ℝ) ^ n * v) := by
        rw [hV, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg D),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Real.exp (-(Real.log 2 * s))) :=
        ENNReal.ofReal_le_ofReal (paths_numeric hs hu hus hn hv0 hv)

/-! ## Lemma 7.2 -/

/-- **Lemma 7.2** with weight one. -/
theorem localization : Localization := by
  intro V ι κ Ω₁ Ω₂ _ _ μ₁ μ₂ _ _ nbr D lab T start M left s u n hD hs hu hus hn hmeas hleft hlist
  have hpt : ∀ i ∈ T, (μ₁.prod μ₂) (left i) ≤ ENNReal.ofReal (Real.exp (-(Real.log 2 * s))) := by
    intro i hi
    have h1 : left i ⊆ {ω | HasPath nbr lab (M ω) u n (start i)} := fun ω hω => hleft i hi ω hω
    exact (measure_mono h1).trans
      ((measure_hasPath_le (μ₁.prod μ₂) nbr hD lab M u n hlist (start i)).trans
        (path_bound hs hu hus hn))
  have hm : ∀ i ∈ T, Measurable fun ω₁ => μ₂ {ω₂ | (ω₁, ω₂) ∈ left i} := fun i hi =>
    measurable_measure_prodMk_left (hmeas i hi)
  have hint : ∀ i ∈ T, Integrable (fun ω₁ => μ₂.real {ω₂ | (ω₁, ω₂) ∈ left i}) μ₁ := by
    intro i hi
    refine Integrable.of_bound (hm i hi).ennreal_toReal.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω₁ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hone : ∀ i ∈ T, ∫ ω₁, μ₂.real {ω₂ | (ω₁, ω₂) ∈ left i} ∂μ₁ ≤
      Real.exp (-(Real.log 2 * s)) := by
    intro i hi
    have h1 : ∫ ω₁, μ₂.real {ω₂ | (ω₁, ω₂) ∈ left i} ∂μ₁ = ((μ₁.prod μ₂) (left i)).toReal := by
      rw [Measure.prod_apply (hmeas i hi)]
      exact integral_toReal (hm i hi).aemeasurable
        (Filter.Eventually.of_forall fun ω₁ => measure_lt_top μ₂ _)
    rw [h1]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hpt i hi)
  refine ⟨integrable_finsetSum T hint, ?_⟩
  rw [integral_finsetSum T hint]
  calc ∑ i ∈ T, ∫ ω₁, μ₂.real {ω₂ | (ω₁, ω₂) ∈ left i} ∂μ₁
      ≤ ∑ _i ∈ T, Real.exp (-(Real.log 2 * s)) := Finset.sum_le_sum hone
    _ = T.card * Real.exp (-(Real.log 2 * s)) := by rw [Finset.sum_const, nsmul_eq_mul]

end GroupApproximation.Stirring.Close
