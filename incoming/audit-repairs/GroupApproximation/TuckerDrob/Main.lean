import GroupApproximation.TuckerDrob.Grid
import GroupApproximation.TuckerDrob.ShiftEntropy

/-!
# Tucker-Drob's Question 3.9: the action of `SL₂(ℤ)` on the torus

The action of `SL₂(ℤ)` on the torus `𝕋²` is not weakly contained in the Bernoulli shift
(`not_specialQuestion`).

If it were, then the joint distributions of the grid on the torus with its two translates would be
limits of joint distributions of labels on the Bernoulli shift (`exists_label`), and so they would
satisfy `3 H(P) ≤ H(P, P ∘ a⁻¹) + H(P, P ∘ b⁻¹)`. But `H(P) = log 16`, and each of the two pairs has
at most `48` values, and `3 log 16 = log 4096` is larger than `2 log 48 = log 2304`.

This answers the second sentence of the question. For the first sentence one also needs that this
action is tempered, see Remark 3.7 of the paper; that is proved in `TuckerDrob/Tempered.lean`.
-/

set_option autoImplicit false

namespace GroupApproximation.TuckerDrob

open MeasureTheory
open scoped MatrixGroups symmDiff

/-! ### Labels with finitely many values -/

section Labels

variable {Ω D D' : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype D] [Fintype D']

theorem sum_real_label {f : Ω → D} (hf : ∀ d, MeasurableSet (f ⁻¹' {d})) :
    ∑ d, μ.real {x | f x = d} = 1 := by
  have h := sum_measureReal_preimage_singleton (μ := μ) Finset.univ fun d _ => hf d
  rw [Finset.coe_univ, Set.preimage_univ, probReal_univ] at h
  exact h

omit [Fintype D] in
theorem sum_real_pair {f : Ω → D} {g : Ω → D'} (hf : ∀ d, MeasurableSet (f ⁻¹' {d}))
    (hg : ∀ d, MeasurableSet (g ⁻¹' {d})) (d : D) :
    ∑ d', μ.real {x | (f x, g x) = (d, d')} = μ.real {x | f x = d} := by
  classical
  have hm : ∀ p : D × D', MeasurableSet ((fun x => (f x, g x)) ⁻¹' {p}) := by
    intro p
    have h : (fun x => (f x, g x)) ⁻¹' {p} = f ⁻¹' {p.1} ∩ g ⁻¹' {p.2} := by
      ext x
      exact Prod.ext_iff
    rw [h]
    exact (hf p.1).inter (hg p.2)
  have h := sum_measureReal_preimage_singleton (μ := μ) (({d} : Finset D) ×ˢ Finset.univ)
    fun p _ => hm p
  rw [Finset.sum_product, Finset.sum_singleton] at h
  have h2 : (fun x => (f x, g x)) ⁻¹' ((({d} : Finset D) ×ˢ Finset.univ : Finset (D × D')) :
      Set (D × D')) = {x | f x = d} := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_coe.mp hx)).1
    · intro hx
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr hx, Finset.mem_univ _⟩)
  rw [h2] at h
  exact h

end Labels

/-! ### From sets to labels -/

theorem PMPAction.image_act {Γ X : Type*} [Group Γ] [MeasurableSpace X] {μ : Measure X}
    (a : PMPAction Γ μ) (g : Γ) (S : Set X) : a.act g '' S = a.act g⁻¹ ⁻¹' S := by
  refine congrFun (Set.image_eq_preimage_of_inverse (fun x => ?_) fun x => ?_) S
  · rw [← a.act_mul, inv_mul_cancel, a.act_one]
  · rw [← a.act_mul, mul_inv_cancel, a.act_one]

theorem bernoulliShift_act_inv {Γ : Type*} [Group Γ] (g : Γ) (z : Γ → unitInterval) :
    (bernoulliShift Γ).act g⁻¹ z = fun h => z (g * h) := by
  funext h
  change z ((g⁻¹)⁻¹ * h) = z (g * h)
  rw [inv_inv]

theorem measurePreserving_translate {Γ : Type} [Group Γ] (g : Γ) :
    MeasurePreserving (fun (z : Γ → unitInterval) h => z (g * h)) (cube Γ) (cube Γ) :=
  measurePreserving_comp (mul_right_injective g)

/-- Weak containment in the Bernoulli shift, with the sets on the shift replaced by windows. -/
theorem exists_sets {Γ : Type} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : PMPAction Γ μ) (ha : WeaklyContained a (bernoulliShift Γ)) {C : Type} [Fintype C]
    (P : X → C) (hP : ∀ c, MeasurableSet (P ⁻¹' {c})) (F : Finset Γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : C → Set (Γ → unitInterval), (∀ c, IsWindow fun z => z ∈ B c) ∧
      ∀ g ∈ F, ∀ c d, |μ.real {x | P x = c ∧ P (a.act g⁻¹ x) = d}
        - (cube Γ).real {z | z ∈ B c ∧ (fun h => z (g * h)) ∈ B d}| < δ := by
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨e⟩ : Nonempty (C ≃ Fin (Fintype.card C)) := ⟨Fintype.equivFin C⟩
  obtain ⟨A, hA, hclose⟩ := ha (Fintype.card C) (fun i => P ⁻¹' {e.symm i}) (fun i => hP _) F
    (δ / 3) hδ3
  choose B hB hlt using fun c => exists_window (hA (e c)) hδ3
  refine ⟨B, hB, fun g hg c d => ?_⟩
  have h1 : |μ.real (a.act g '' (P ⁻¹' {e.symm (e d)}) ∩ P ⁻¹' {e.symm (e c)})
      - (cube Γ).real ((bernoulliShift Γ).act g '' A (e d) ∩ A (e c))| < δ / 3 :=
    hclose g hg (e d) (e c)
  have h2 : a.act g '' (P ⁻¹' {e.symm (e d)}) ∩ P ⁻¹' {e.symm (e c)}
      = {x | P x = c ∧ P (a.act g⁻¹ x) = d} := by
    rw [a.image_act, e.symm_apply_apply, e.symm_apply_apply]
    ext x
    exact and_comm
  have h3 : (bernoulliShift Γ).act g '' A (e d) ∩ A (e c)
      = {z | z ∈ A (e c) ∧ (fun h => z (g * h)) ∈ A (e d)} := by
    rw [PMPAction.image_act]
    ext z
    have h4 := bernoulliShift_act_inv g z
    change (bernoulliShift Γ).act g⁻¹ z ∈ A (e d) ∧ z ∈ A (e c)
      ↔ z ∈ A (e c) ∧ (fun h => z (g * h)) ∈ A (e d)
    rw [h4]
    exact and_comm
  rw [h2, h3] at h1
  have hm := measurePreserving_translate g
  have h5 : |(cube Γ).real {z | z ∈ A (e c) ∧ (fun h => z (g * h)) ∈ A (e d)}
      - (cube Γ).real {z | z ∈ B c ∧ (fun h => z (g * h)) ∈ B d}| ≤ δ / 3 + δ / 3 := by
    have hsub : {z | z ∈ A (e c) ∧ (fun h => z (g * h)) ∈ A (e d)}
        ∆ {z | z ∈ B c ∧ (fun h => z (g * h)) ∈ B d}
        ⊆ (A (e c) ∆ B c) ∪ (fun (z : Γ → unitInterval) h => z (g * h)) ⁻¹' (A (e d) ∆ B d) := by
      intro z hz
      simp only [Set.mem_union, Set.mem_symmDiff, Set.mem_preimage, Set.mem_setOf_eq] at hz ⊢
      tauto
    have hsd : MeasurableSet (A (e d) ∆ B d) := (hA (e d)).symmDiff (hB d).measurableSet
    calc _ ≤ (cube Γ).real ({z | z ∈ A (e c) ∧ (fun h => z (g * h)) ∈ A (e d)}
            ∆ {z | z ∈ B c ∧ (fun h => z (g * h)) ∈ B d}) :=
          abs_measureReal_sub_le_measureReal_symmDiff
            ((hA (e c)).inter ((hA (e d)).preimage hm.measurable)).nullMeasurableSet
            ((hB c).measurableSet.inter ((hB d).measurableSet.preimage
              hm.measurable)).nullMeasurableSet
      _ ≤ (cube Γ).real ((A (e c) ∆ B c)
            ∪ (fun (z : Γ → unitInterval) h => z (g * h)) ⁻¹' (A (e d) ∆ B d)) :=
          measureReal_mono hsub
      _ ≤ (cube Γ).real (A (e c) ∆ B c) + (cube Γ).real
            ((fun (z : Γ → unitInterval) h => z (g * h)) ⁻¹' (A (e d) ∆ B d)) :=
          measureReal_union_le _ _
      _ ≤ δ / 3 + δ / 3 := by
          rw [hm.measureReal_preimage hsd.nullMeasurableSet]
          exact add_le_add (hlt c).le (hlt d).le
  have h6 := abs_sub_le (μ.real {x | P x = c ∧ P (a.act g⁻¹ x) = d})
    ((cube Γ).real {z | z ∈ A (e c) ∧ (fun h => z (g * h)) ∈ A (e d)})
    ((cube Γ).real {z | z ∈ B c ∧ (fun h => z (g * h)) ∈ B d})
  linarith

/-- A natural number `m ≠ 1` satisfies `1 ≤ (m - 1)²`. -/
theorem one_le_sq_of_ne_one {m : ℕ} (hm : m ≠ 1) : (1 : ℝ) ≤ m * m - 2 * m + 1 := by
  rcases Nat.lt_or_gt_of_ne hm with h | h
  · have h0 : m = 0 := by omega
    rw [h0, Nat.cast_zero]
    norm_num
  · have h1 : 2 ≤ m := h
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast h1
    nlinarith

/-- Windows `B c` that are almost a partition define a label. The error is measured by the second
moment of the number of sets that contain a point. -/
theorem exists_label_of_sets {Γ : Type} [Group Γ] {C : Type} [Fintype C] (hC : Nonempty C)
    (B : C → Set (Γ → unitInterval)) (hB : ∀ c, IsWindow fun z => z ∈ B c) :
    ∃ L : (Γ → unitInterval) → C, IsWindow L ∧ ∀ (g : Γ) (c d : C),
      |(cube Γ).real {z | z ∈ B c ∧ (fun h => z (g * h)) ∈ B d}
          - (cube Γ).real {z | L z = c ∧ L (fun h => z (g * h)) = d}|
        ≤ 2 * (∑ c, ∑ d, (cube Γ).real (B c ∩ B d) - 2 * ∑ c, (cube Γ).real (B c) + 1) := by
  classical
  have hBm : ∀ c, MeasurableSet (B c) := fun c => (hB c).measurableSet
  have hψ : ∃ ψ : (C → Prop) → C, ∀ u c, (∀ d, u d ↔ d = c) → ψ u = c := by
    refine ⟨fun u => if h : ∃ c, ∀ d, u d ↔ d = c then h.choose else hC.some,
      fun u c h => ?_⟩
    have he : ∃ c, ∀ d, u d ↔ d = c := ⟨c, h⟩
    have h1 : c = he.choose := (he.choose_spec c).mp ((h c).mpr rfl)
    exact (dif_pos he).trans h1.symm
  obtain ⟨ψ, hψ⟩ := hψ
  have hχ : IsWindow fun (z : Γ → unitInterval) (c : C) => z ∈ B c := isWindow_pi hB
  obtain ⟨N, hN⟩ : ∃ N : Set (Γ → unitInterval), N = {z | ¬∃ c, ∀ d, z ∈ B d ↔ d = c} :=
    ⟨_, rfl⟩
  have hNm : MeasurableSet N := by
    have h : IsWindow fun z => z ∈ N := by
      rw [hN]
      exact hχ.comp fun u => ¬∃ c, ∀ d, u d ↔ d = c
    exact h.measurableSet
  have hgood : ∀ z, z ∉ N → ∀ c, ψ (fun c => z ∈ B c) = c ↔ z ∈ B c := by
    intro z hz c
    rw [hN] at hz
    have hz' : ¬¬∃ c, ∀ d, z ∈ B d ↔ d = c := hz
    obtain ⟨c₀, hc₀⟩ := not_not.mp hz'
    rw [hψ _ c₀ hc₀, hc₀ c]
    exact eq_comm
  -- the measure of the set where the label is not determined
  have hNle : (cube Γ).real N
      ≤ ∑ c, ∑ d, (cube Γ).real (B c ∩ B d) - 2 * ∑ c, (cube Γ).real (B c) + 1 := by
    have hi : ∀ S : Set (Γ → unitInterval), MeasurableSet S →
        Integrable (S.indicator (1 : (Γ → unitInterval) → ℝ)) (cube Γ) :=
      fun S hS => (integrable_const (1 : ℝ)).indicator hS
    have hI1 : Integrable (fun z => ∑ c, ∑ d, (B c ∩ B d).indicator
        (1 : (Γ → unitInterval) → ℝ) z) (cube Γ) :=
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
        hi _ ((hBm c).inter (hBm d))
    have hI2 : Integrable (fun z => ∑ c, (B c).indicator (1 : (Γ → unitInterval) → ℝ) z)
        (cube Γ) := integrable_finsetSum _ fun c _ => hi _ (hBm c)
    have hI3 : Integrable (fun z => ∑ c, ∑ d, (B c ∩ B d).indicator
        (1 : (Γ → unitInterval) → ℝ) z
          - 2 * ∑ c, (B c).indicator (1 : (Γ → unitInterval) → ℝ) z) (cube Γ) :=
      hI1.sub (hI2.const_mul 2)
    have e1 : ∫ z, ∑ c, ∑ d, (B c ∩ B d).indicator (1 : (Γ → unitInterval) → ℝ) z ∂(cube Γ)
        = ∑ c, ∑ d, (cube Γ).real (B c ∩ B d) := by
      rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
        hi _ ((hBm c).inter (hBm d))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_finsetSum _ fun d _ => hi _ ((hBm c).inter (hBm d))]
      exact Finset.sum_congr rfl fun d _ => integral_indicator_one ((hBm c).inter (hBm d))
    have e2 : ∫ z, ∑ c, (B c).indicator (1 : (Γ → unitInterval) → ℝ) z ∂(cube Γ)
        = ∑ c, (cube Γ).real (B c) := by
      rw [integral_finsetSum _ fun c _ => hi _ (hBm c)]
      exact Finset.sum_congr rfl fun c _ => integral_indicator_one (hBm c)
    have hpt : ∀ z, N.indicator (1 : (Γ → unitInterval) → ℝ) z
        ≤ ∑ c, ∑ d, (B c ∩ B d).indicator (1 : (Γ → unitInterval) → ℝ) z
          - 2 * ∑ c, (B c).indicator (1 : (Γ → unitInterval) → ℝ) z + 1 := by
      intro z
      have k1 : ∑ c, (B c).indicator (1 : (Γ → unitInterval) → ℝ) z
          = ((Finset.univ.filter fun c => z ∈ B c).card : ℝ) := by
        rw [← Finset.sum_boole]
        exact Finset.sum_congr rfl fun c _ => Set.indicator_apply _ _ _
      have k2 : ∑ c, ∑ d, (B c ∩ B d).indicator (1 : (Γ → unitInterval) → ℝ) z
          = (∑ c, (B c).indicator (1 : (Γ → unitInterval) → ℝ) z)
            * ∑ d, (B d).indicator (1 : (Γ → unitInterval) → ℝ) z := by
        have k3 : ∀ c d, (B c ∩ B d).indicator (1 : (Γ → unitInterval) → ℝ) z
            = (B c).indicator (1 : (Γ → unitInterval) → ℝ) z
              * (B d).indicator (1 : (Γ → unitInterval) → ℝ) z := by
          intro c d
          rw [Set.inter_indicator_one, Pi.mul_apply]
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => k3 c d
      rw [k2, k1]
      by_cases hz : z ∈ N
      · rw [Set.indicator_of_mem hz]
        refine one_le_sq_of_ne_one fun hcard => ?_
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
        rw [hN] at hz
        refine hz ⟨c, fun d => ?_⟩
        have h1 : d ∈ Finset.univ.filter (fun c => z ∈ B c) ↔ d ∈ ({c} : Finset C) := by rw [hc]
        rw [Finset.mem_singleton] at h1
        rw [← h1]
        exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩,
          fun h => (Finset.mem_filter.mp h).2⟩
      · rw [Set.indicator_of_notMem hz]
        nlinarith [sq_nonneg (((Finset.univ.filter fun c => z ∈ B c).card : ℝ) - 1)]
    calc (cube Γ).real N = ∫ z, N.indicator (1 : (Γ → unitInterval) → ℝ) z ∂(cube Γ) :=
          (integral_indicator_one hNm).symm
      _ ≤ ∫ z, (∑ c, ∑ d, (B c ∩ B d).indicator (1 : (Γ → unitInterval) → ℝ) z
            - 2 * ∑ c, (B c).indicator (1 : (Γ → unitInterval) → ℝ) z + 1) ∂(cube Γ) :=
          integral_mono (hi N hNm) (hI3.add (integrable_const (1 : ℝ))) hpt
      _ = ∑ c, ∑ d, (cube Γ).real (B c ∩ B d) - 2 * ∑ c, (cube Γ).real (B c) + 1 := by
          rw [integral_add hI3 (integrable_const (1 : ℝ)), integral_sub hI1 (hI2.const_mul 2),
            integral_const_mul, e1, e2, integral_const, probReal_univ, one_smul]
  refine ⟨fun z => ψ fun c => z ∈ B c, hχ.comp ψ, fun g c d => ?_⟩
  have hm := measurePreserving_translate g
  have hL : ∀ c, MeasurableSet {z : Γ → unitInterval | (ψ fun c => z ∈ B c) = c} := by
    intro c
    have h : IsWindow fun z => z ∈ {z : Γ → unitInterval | (ψ fun c => z ∈ B c) = c} :=
      (hχ.comp ψ).comp fun c' => c' = c
    exact h.measurableSet
  have hsub : {z | z ∈ B c ∧ (fun h => z (g * h)) ∈ B d}
      ∆ {z | (ψ fun c => z ∈ B c) = c ∧ (ψ fun c => (fun h => z (g * h)) ∈ B c) = d}
      ⊆ N ∪ (fun (z : Γ → unitInterval) h => z (g * h)) ⁻¹' N := by
    intro z hz
    by_contra hn
    rw [Set.mem_union, not_or] at hn
    have h1 := hgood z hn.1 c
    have h2 := hgood (fun h => z (g * h)) hn.2 d
    rw [Set.mem_symmDiff, Set.mem_setOf_eq, Set.mem_setOf_eq, h1, h2] at hz
    exact hz.elim (fun h => h.2 h.1) fun h => h.2 h.1
  have hfin : |(cube Γ).real {z | z ∈ B c ∧ (fun h => z (g * h)) ∈ B d}
      - (cube Γ).real {z | (ψ fun c => z ∈ B c) = c ∧ (ψ fun c => (fun h => z (g * h)) ∈ B c) = d}|
      ≤ 2 * (cube Γ).real N := by
    calc |(cube Γ).real {z | z ∈ B c ∧ (fun h => z (g * h)) ∈ B d}
          - (cube Γ).real
            {z | (ψ fun c => z ∈ B c) = c ∧ (ψ fun c => (fun h => z (g * h)) ∈ B c) = d}|
        ≤ (cube Γ).real ({z | z ∈ B c ∧ (fun h => z (g * h)) ∈ B d}
          ∆ {z | (ψ fun c => z ∈ B c) = c ∧ (ψ fun c => (fun h => z (g * h)) ∈ B c) = d}) :=
          abs_measureReal_sub_le_measureReal_symmDiff
            ((hBm c).inter ((hBm d).preimage hm.measurable)).nullMeasurableSet
            ((hL c).inter ((hL d).preimage hm.measurable)).nullMeasurableSet
      _ ≤ (cube Γ).real (N ∪ (fun (z : Γ → unitInterval) h => z (g * h)) ⁻¹' N) :=
          measureReal_mono hsub
      _ ≤ (cube Γ).real N
            + (cube Γ).real ((fun (z : Γ → unitInterval) h => z (g * h)) ⁻¹' N) :=
          measureReal_union_le _ _
      _ = 2 * (cube Γ).real N := by
          rw [hm.measureReal_preimage hNm.nullMeasurableSet]
          ring
  exact hfin.trans (mul_le_mul_of_nonneg_left hNle zero_le_two)

/-- If an action is weakly contained in the Bernoulli shift, then the joint distributions of a label
and its translates are limits of joint distributions of labels on the Bernoulli shift. -/
theorem exists_label {Γ : Type} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (a : PMPAction Γ μ) (ha : WeaklyContained a (bernoulliShift Γ))
    {C : Type} [Fintype C] (P : X → C) (hP : ∀ c, MeasurableSet (P ⁻¹' {c}))
    (F : Finset Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : (Γ → unitInterval) → C, IsWindow L ∧ ∀ g ∈ F, ∀ p : C × C,
      |μ.real {x | (P x, P (a.act g⁻¹ x)) = p}
        - (cube Γ).real {z | (L z, L fun h => z (g * h)) = p}| < ε := by
  classical
  have hC : Nonempty C := (nonempty_of_isProbabilityMeasure μ).map P
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card C := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by
    rw [hn]
    exact Nat.cast_nonneg _
  have hK : 0 < 1 + 2 * (n * n + 2 * n) := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (1 + 2 * (n * n + 2 * n)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact div_pos hε hK
  have hδε : δ + 2 * ((n * n + 2 * n) * δ) = ε := by
    have h : (1 + 2 * (n * n + 2 * n)) * δ = ε := by
      rw [hδ, ← mul_div_assoc]
      exact mul_div_cancel_left₀ ε hK.ne'
    linarith
  obtain ⟨B, hB, hclose⟩ := exists_sets a ha P hP (insert 1 F) hδ0
  obtain ⟨L, hL, hLB⟩ := exists_label_of_sets hC B hB
  -- the sets `B c` are almost a partition
  have hdiag : ∀ c d, μ.real {x | P x = c ∧ P (a.act 1⁻¹ x) = d}
      = if c = d then μ.real {x | P x = c} else 0 := by
    intro c d
    have h1 : ∀ x, a.act 1⁻¹ x = x := fun x => by rw [inv_one, a.act_one]
    simp only [h1]
    split_ifs with hcd
    · congr 1
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, (show P x = c from h).trans hcd⟩⟩
    · have h2 : {x | P x = c ∧ P x = d} = ∅ := by
        ext x
        exact ⟨fun h => hcd (h.1.symm.trans h.2), fun h => False.elim h⟩
      rw [h2, measureReal_empty]
  have hBcd : ∀ c d, (cube Γ).real (B c ∩ B d)
      = (cube Γ).real {z | z ∈ B c ∧ (fun h => z ((1 : Γ) * h)) ∈ B d} := by
    intro c d
    have h : ∀ z : Γ → unitInterval, (fun h => z ((1 : Γ) * h)) = z := fun z =>
      funext fun h => congrArg z (one_mul h)
    congr 1
    ext z
    change z ∈ B c ∧ z ∈ B d ↔ z ∈ B c ∧ (fun h => z ((1 : Γ) * h)) ∈ B d
    rw [h]
  have h1 : ∀ c d, (cube Γ).real (B c ∩ B d)
      ≤ (if c = d then μ.real {x | P x = c} else 0) + δ := by
    intro c d
    have h := abs_lt.mp (hclose 1 (Finset.mem_insert_self 1 F) c d)
    rw [hdiag, ← hBcd] at h
    linarith [h.1]
  have h2 : ∀ c, μ.real {x | P x = c} - δ ≤ (cube Γ).real (B c) := by
    intro c
    have h := abs_lt.mp (hclose 1 (Finset.mem_insert_self 1 F) c c)
    rw [hdiag, if_pos rfl, ← hBcd, Set.inter_self] at h
    linarith [h.2]
  have hsum := sum_real_label (μ := μ) hP
  have hE : ∑ c, ∑ d, (cube Γ).real (B c ∩ B d) - 2 * ∑ c, (cube Γ).real (B c) + 1
      ≤ (n * n + 2 * n) * δ := by
    have h3 : ∑ c, ∑ d, (cube Γ).real (B c ∩ B d) ≤ 1 + n * (n * δ) := by
      refine (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => h1 c d).trans
        (le_of_eq ?_)
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
    have h4 : 1 - n * δ ≤ ∑ c, (cube Γ).real (B c) := by
      refine (le_of_eq ?_).trans (Finset.sum_le_sum fun c _ => h2 c)
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
    linarith
  refine ⟨L, hL, fun g hg p => ?_⟩
  have h5 := hclose g (Finset.mem_insert_of_mem hg) p.1 p.2
  have h6 := hLB g p.1 p.2
  have h7 : {x | (P x, P (a.act g⁻¹ x)) = p} = {x | P x = p.1 ∧ P (a.act g⁻¹ x) = p.2} := by
    ext x
    exact Prod.ext_iff
  have h8 : {z : Γ → unitInterval | (L z, L fun h => z (g * h)) = p}
      = {z | L z = p.1 ∧ L (fun h => z (g * h)) = p.2} := by
    ext z
    exact Prod.ext_iff
  rw [h7, h8]
  have h9 := abs_sub_le (μ.real {x | P x = p.1 ∧ P (a.act g⁻¹ x) = p.2})
    ((cube Γ).real {z | z ∈ B p.1 ∧ (fun h => z (g * h)) ∈ B p.2})
    ((cube Γ).real {z | L z = p.1 ∧ L (fun h => z (g * h)) = p.2})
  linarith

/-! ### The answer -/

theorem continuous_ent {D : Type*} [Fintype D] : Continuous (ent : (D → ℝ) → ℝ) := by
  have h : Continuous fun p : D → ℝ => ∑ c, Real.negMulLog (p c) :=
    continuous_finsetSum _ fun c _ => Real.continuous_negMulLog.comp (continuous_apply c)
  exact h

/-- If the action on the torus were weakly contained in the Bernoulli shift, then the grid would
satisfy the entropy inequality of the Bernoulli shift. -/
theorem grid_entropy (h : SpecialQuestion) :
    3 * ent (fun c => ∑ d, (volume : Measure (UnitAddTorus (Fin 2))).real
        {x | (grid x, grid (torusMap (U 1)⁻¹ x)) = (c, d)})
      ≤ ent (fun p => (volume : Measure (UnitAddTorus (Fin 2))).real
          {x | (grid x, grid (torusMap (U 1)⁻¹ x)) = p})
        + ent (fun p => (volume : Measure (UnitAddTorus (Fin 2))).real
          {x | (grid x, grid (torusMap (V 1)⁻¹ x)) = p}) := by
  classical
  have hcl : IsClosed {r : ((ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) → ℝ)
      × ((ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) → ℝ) |
      3 * ent (fun c => ∑ d, r.1 (c, d)) ≤ ent r.1 + ent r.2} := by
    have c1 : Continuous fun r : ((ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) → ℝ)
        × ((ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) → ℝ) => fun c => ∑ d, r.1 (c, d) :=
      continuous_pi fun c => continuous_finsetSum _ fun d _ =>
        (continuous_apply (c, d)).comp continuous_fst
    exact isClosed_le (continuous_const.mul (continuous_ent.comp c1))
      ((continuous_ent.comp continuous_fst).add (continuous_ent.comp continuous_snd))
  suffices hmem : ((fun p => (volume : Measure (UnitAddTorus (Fin 2))).real
      {x | (grid x, grid (torusMap (U 1)⁻¹ x)) = p}),
    (fun p => (volume : Measure (UnitAddTorus (Fin 2))).real
      {x | (grid x, grid (torusMap (V 1)⁻¹ x)) = p}))
      ∈ closure {r : ((ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) → ℝ)
        × ((ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) → ℝ) |
        3 * ent (fun c => ∑ d, r.1 (c, d)) ≤ ent r.1 + ent r.2} from hcl.closure_subset hmem
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨L, hL, hclose⟩ := exists_label torusAction h grid measurableSet_grid {U 1, V 1} hε
  refine ⟨((fun p => (cube SL(2, ℤ)).real {z | (L z, L fun h => z (U 1 * h)) = p}),
    (fun p => (cube SL(2, ℤ)).real {z | (L z, L fun h => z (V 1 * h)) = p})), ?_, ?_⟩
  · have hm : ∀ c, MeasurableSet (L ⁻¹' {c}) := by
      intro c
      have h : IsWindow fun z => z ∈ L ⁻¹' {c} := hL.comp fun c' => c' = c
      exact h.measurableSet
    have hm2 : ∀ d, MeasurableSet
        ((fun z : SL(2, ℤ) → unitInterval => L fun h => z (U 1 * h)) ⁻¹' {d}) := by
      intro d
      have h := (hm d).preimage (measurePreserving_translate (U 1)).measurable
      exact h
    have h1 : ∀ c, ∑ d, (cube SL(2, ℤ)).real {z | (L z, L fun h => z (U 1 * h)) = (c, d)}
        = (cube SL(2, ℤ)).real {z | L z = c} := fun c => sum_real_pair hm hm2 c
    have h2 := shift_entropy hL
    simp only [← h1] at h2
    exact h2
  · rw [Prod.dist_eq]
    refine max_lt ((dist_pi_lt_iff hε).mpr fun p => ?_) ((dist_pi_lt_iff hε).mpr fun p => ?_)
    · rw [Real.dist_eq]
      exact hclose (U 1) (Finset.mem_insert_self _ _) p
    · rw [Real.dist_eq]
      exact hclose (V 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) p

/-- The pair of the squares of `x` and of `g⁻¹ x` has entropy at most `log 48`, if it has at most
`48` values. -/
theorem ent_pair_le (g : SL(2, ℤ)) (S : Finset ((ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4)))
    (hS : ∀ x, (grid x, grid (torusMap g⁻¹ x)) ∈ S) (hcard : S.card = 48) :
    ent (fun p => (volume : Measure (UnitAddTorus (Fin 2))).real
      {x | (grid x, grid (torusMap g⁻¹ x)) = p}) ≤ Real.log 48 := by
  have hm : ∀ p, MeasurableSet ((fun x => (grid x, grid (torusMap g⁻¹ x))) ⁻¹' {p}) := by
    intro p
    have h : (fun x => (grid x, grid (torusMap g⁻¹ x))) ⁻¹' {p}
        = grid ⁻¹' {p.1} ∩ torusMap g⁻¹ ⁻¹' (grid ⁻¹' {p.2}) := by
      ext x
      exact Prod.ext_iff
    rw [h]
    exact (measurableSet_grid p.1).inter
      ((measurableSet_grid p.2).preimage (continuous_torusMap g⁻¹).measurable)
  have h1 := ent_le_log_card (fun p => (volume : Measure (UnitAddTorus (Fin 2))).real
    {x | (grid x, grid (torusMap g⁻¹ x)) = p}) (fun _ => measureReal_nonneg) (sum_real_label hm) S
    fun p hp => by
      have h2 : {x | (grid x, grid (torusMap g⁻¹ x)) = p} = ∅ := by
        ext x
        exact ⟨fun h => hp ((show (grid x, grid (torusMap g⁻¹ x)) = p from h) ▸ hS x),
          fun h => False.elim h⟩
      have h3 : (volume : Measure (UnitAddTorus (Fin 2))).real
          {x | (grid x, grid (torusMap g⁻¹ x)) = p} = 0 := by
        rw [h2, measureReal_empty]
      exact h3
  rw [hcard] at h1
  exact_mod_cast h1

/-- **The answer to the second sentence of Question 3.9 is no.** The action of `SL₂(ℤ)` on the torus
`𝕋²` by matrix multiplication is not weakly contained in the Bernoulli shift of `SL₂(ℤ)`. -/
theorem not_specialQuestion : ¬SpecialQuestion := by
  intro h
  have h1 := grid_entropy h
  have h2 := ent_pair_le (U 1) pairsU grid_U card_pairsU
  have h3 := ent_pair_le (V 1) pairsV grid_V card_pairsV
  have hm : ∀ d, MeasurableSet ((fun x => grid (torusMap (U 1)⁻¹ x)) ⁻¹' {d}) := by
    intro d
    have h := (measurableSet_grid d).preimage (continuous_torusMap (U 1)⁻¹).measurable
    exact h
  have h4 : ∀ c, ∑ d, (volume : Measure (UnitAddTorus (Fin 2))).real
      {x | (grid x, grid (torusMap (U 1)⁻¹ x)) = (c, d)} = 1 / 16 := fun c =>
    (sum_real_pair measurableSet_grid hm c).trans (real_grid c)
  have h5 : ent (fun _ : ZMod 4 × ZMod 4 => (1 / 16 : ℝ)) = Real.log 16 := by
    have h : ∑ _c : ZMod 4 × ZMod 4, Real.negMulLog (1 / 16 : ℝ) = Real.log 16 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
        Real.negMulLog, one_div, Real.log_inv]
      push_cast
      ring
    exact h
  simp only [h4] at h1
  rw [h5] at h1
  have h6 : Real.log ((48 : ℝ) ^ 2) < Real.log ((16 : ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h6
  push_cast at h6
  linarith

end GroupApproximation.TuckerDrob
