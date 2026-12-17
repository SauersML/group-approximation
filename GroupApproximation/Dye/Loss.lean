import GroupApproximation.Dye.Tails
import GroupApproximation.Dye.WordLength

/-!
# The loss lemma

An orbit equivalence `F` of an action `ρ` of `Γ` with an action `τ` of `Δ` has the tail `w` if for
every generator `a` of `Γ` the set `farSet` of the points `x` such that no element of `Δ` of length
at most `w n` moves `F x` to `F (ρ a x)` has measure at most `2⁻ⁿ`, for all large `n`.  This speaks
about distances in the orbits instead of cocycles, so it makes sense without freeness.

* `TailEquivalent.trans`, **the loss lemma**: orbit equivalences with the tails `u` and `v` compose
  to one with the tail `lossTail B u v`, which depends on `u`, `v` and the group in the middle only,
  not on the actions.
* `exists_tail_of_actions`: a `φ`-integrable orbit equivalence has a tail that depends on `φ` only.

Together with `lintegral_rateOf_lt_top` this is the loss lemma for rates.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace NoQuantitativeDye

variable {Γ Δ Λ X Y Z : Type} [Group Γ] [Group Δ] [Group Λ]

/-- The points `x` such that no element of `Δ` of length at most `m` moves `F x` to `F (ρ g x)`. -/
def farSet (ρ : Γ →* Equiv.Perm X) (B : Finset Δ) (τ : Δ →* Equiv.Perm Y) (F : X → Y) (g : Γ)
    (m : ℕ) : Set X :=
  {x | ∀ d : Δ, F (ρ g x) = τ d (F x) → m < len B d}

theorem notMem_farSet {ρ : Γ →* Equiv.Perm X} {B : Finset Δ} {τ : Δ →* Equiv.Perm Y} {F : X → Y}
    {g : Γ} {m : ℕ} {x : X} :
    x ∉ farSet ρ B τ F g m ↔ ∃ d : Δ, F (ρ g x) = τ d (F x) ∧ len B d ≤ m := by
  simp only [farSet, mem_setOf_eq, not_forall, not_lt, exists_prop]

theorem farSet_antitone (ρ : Γ →* Equiv.Perm X) (B : Finset Δ) (τ : Δ →* Equiv.Perm Y) (F : X → Y)
    (g : Γ) : Antitone (farSet ρ B τ F g) :=
  fun _ _ hm _ hx d hd ↦ hm.trans_lt (hx d hd)

variable {ρ : Γ →* Equiv.Perm X} {τ : Δ →* Equiv.Perm Y} {σ : Λ →* Equiv.Perm Z}
  {A : Finset Γ} {B : Finset Δ} {C : Finset Λ}

/-! ## Composition -/

/-- If every generator moves every point of a piece of the orbit of `y` by at most `m`, then a word
of length `n` moves `y` by at most `n * m`. -/
theorem exists_path (hC : Subgroup.closure (C : Set Λ) = ⊤) (τ : Δ →* Equiv.Perm Y)
    (σ : Λ →* Equiv.Perm Z) (F : Y → Z) (y : Y) (r m : ℕ)
    (h : ∀ d, len B d ≤ r → ∀ b ∈ B, ∃ e, F (τ b (τ d y)) = σ e (F (τ d y)) ∧ len C e ≤ m)
    (l : List Δ) (hl : ∀ x ∈ l, IsLetter B x) (hr : l.length ≤ r) :
    ∃ e, F (τ l.prod y) = σ e (F y) ∧ len C e ≤ l.length * m := by
  induction l with
  | nil => exact ⟨1, by simp, by simp [len_one]⟩
  | cons c l ih =>
    have hl' : ∀ x ∈ l, IsLetter B x := fun x hx ↦ hl x (List.mem_cons_of_mem c hx)
    have hr' : l.length ≤ r := (Nat.le_succ _).trans hr
    obtain ⟨e, he, hlen⟩ := ih hl' hr'
    have hcount : m + l.length * m = (c :: l).length * m := by
      rw [List.length_cons]
      ring
    rcases hl c List.mem_cons_self with hc | hc
    · obtain ⟨e', he', hlen'⟩ := h l.prod ((len_prod_le hl').trans hr') c hc
      refine ⟨e' * e, ?_, ?_⟩
      · rw [List.prod_cons, map_mul τ, Equiv.Perm.mul_apply, he', he, map_mul σ,
          Equiv.Perm.mul_apply]
      · rw [← hcount]
        exact (len_mul_le hC e' e).trans (add_le_add hlen' hlen)
    · obtain ⟨e', he', hlen'⟩ := h (c :: l).prod ((len_prod_le hl).trans hr) c⁻¹ hc
      have h1 : τ c⁻¹ (τ (c :: l).prod y) = τ l.prod y := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, List.prod_cons, inv_mul_cancel_left]
      rw [h1, he] at he'
      refine ⟨e'⁻¹ * e, ?_, ?_⟩
      · rw [map_mul σ, Equiv.Perm.mul_apply, he', ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel,
          map_one, Equiv.Perm.one_apply]
      · rw [← hcount]
        refine (len_mul_le hC e'⁻¹ e).trans (add_le_add ?_ hlen)
        rw [len_inv hC]
        exact hlen'

/-- The number of pairs of an element of length at most `r` and a generator. -/
noncomputable def pairs (B : Finset Δ) (r : ℕ) : ℕ := {d : Δ | len B d ≤ r}.ncard * B.card

/-- The tail of a composition, in one direction. -/
noncomputable def step (B : Finset Δ) (u v : ℕ → ℕ) (n : ℕ) : ℕ :=
  u (n + 1) * v (n + 1 + pairs B (u (n + 1)))

theorem farSet_comp_subset (hB : Subgroup.closure (B : Set Δ) = ⊤)
    (hC : Subgroup.closure (C : Set Λ) = ⊤) (F₁ : X → Y) (F₂ : Y → Z) (a : Γ) (r m : ℕ) :
    farSet ρ C σ (F₂ ∘ F₁) a (r * m) ⊆ farSet ρ B τ F₁ a r ∪
      ⋃ d ∈ (finite_ball hB r).toFinset, ⋃ b ∈ B,
        (fun x ↦ τ d (F₁ x)) ⁻¹' farSet τ C σ F₂ b m := by
  intro x hx
  by_contra hnot
  rw [mem_union, not_or] at hnot
  obtain ⟨h1, h2⟩ := hnot
  obtain ⟨d, hd, hdr⟩ := notMem_farSet.1 h1
  obtain ⟨l, hl, hprod, hlen⟩ := exists_word hB d
  have hlr : l.length ≤ r := hlen.trans_le hdr
  have h3 : ∀ d', len B d' ≤ r → ∀ b ∈ B,
      ∃ e, F₂ (τ b (τ d' (F₁ x))) = σ e (F₂ (τ d' (F₁ x))) ∧ len C e ≤ m := by
    intro d' hd' b hb
    refine notMem_farSet.1 fun h4 ↦ h2 ?_
    exact mem_iUnion₂.2 ⟨d', (finite_ball hB r).mem_toFinset.2 hd', mem_iUnion₂.2 ⟨b, hb, h4⟩⟩
  obtain ⟨e, he, hel⟩ := exists_path hC τ σ F₂ (F₁ x) r m h3 l hl hlr
  have h5 : F₂ (F₁ (ρ a x)) = σ e (F₂ (F₁ x)) := by rw [hd, ← hprod, he]
  have h6 : r * m < len C e := hx e h5
  have h7 : l.length * m ≤ r * m := Nat.mul_le_mul_right m hlr
  exact lt_irrefl _ (h6.trans_le (hel.trans h7))

/-! ## Tails -/

variable [MeasurableSpace X] {μ : Measure X}

/-- The map `F` from the orbits of `ρ` to the orbits of `τ` has the tail `w`. -/
def Tail (w : ℕ → ℕ) (A : Finset Γ) (μ : Measure X) (ρ : Γ →* Equiv.Perm X)
    (B : Finset Δ) (τ : Δ →* Equiv.Perm Y) (F : X → Y) : Prop :=
  ∀ a ∈ A, ∀ᶠ n in atTop, μ (farSet ρ B τ F a (w n)) ≤ 2⁻¹ ^ n

theorem Tail.mono {w w' : ℕ → ℕ} (hw : ∀ n, w n ≤ w' n) {F : X → Y} (h : Tail w A μ ρ B τ F) :
    Tail w' A μ ρ B τ F :=
  fun a ha ↦ (h a ha).mono fun n hn ↦
    (measure_mono (farSet_antitone ρ B τ F a (hw n))).trans hn

theorem nat_mul_half_pow_le (m N : ℕ) : (N : ℝ≥0∞) * 2⁻¹ ^ (m + N) ≤ 2⁻¹ ^ m := by
  have h1 : (N : ℝ≥0∞) ≤ 2 ^ N := by
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  calc (N : ℝ≥0∞) * 2⁻¹ ^ (m + N) = 2⁻¹ ^ m * (2⁻¹ ^ N * N) := by
        rw [pow_add, mul_comm, mul_assoc]
    _ ≤ 2⁻¹ ^ m * (2⁻¹ ^ N * 2 ^ N) := by gcongr
    _ = 2⁻¹ ^ m := by rw [half_pow_mul, mul_one]

variable [MeasurableSpace Y] {ν : Measure Y}

theorem measurableSet_farSet [MeasurableEq Y] [Countable Δ] {F : X → Y} (hF : Measurable F)
    (hρ : ∀ g, Measurable (ρ g)) (hτ : ∀ d, Measurable (τ d)) (B : Finset Δ) (g : Γ) (m : ℕ) :
    MeasurableSet (farSet ρ B τ F g m) := by
  have h : farSet ρ B τ F g m =
      ⋂ d : Δ, ⋂ _ : len B d ≤ m, {x | F (ρ g x) = τ d (F x)}ᶜ := by
    ext x
    simp only [mem_iInter, mem_compl_iff]
    constructor
    · intro hx d hd h
      exact absurd (hx d h) (not_lt.2 hd)
    · intro hx d hd
      by_contra hm
      exact hx d (not_lt.1 hm) hd
  rw [h]
  refine MeasurableSet.iInter fun d ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact (measurableSet_eq_fun (hF.comp (hρ g)) ((hτ d).comp hF)).compl

/-- **The loss lemma, in one direction.** -/
theorem Tail.comp (hB : Subgroup.closure (B : Set Δ) = ⊤) (hC : Subgroup.closure (C : Set Λ) = ⊤)
    {u v : ℕ → ℕ} {F₁ : X → Y} {F₂ : Y → Z} (hF₁ : MeasurePreserving F₁ μ ν)
    (hτ : ∀ d, MeasurePreserving (τ d) ν ν) (h₁ : Tail u A μ ρ B τ F₁) (h₂ : Tail v B ν τ C σ F₂) :
    Tail (step B u v) A μ ρ C σ (F₂ ∘ F₁) := by
  intro a ha
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((eventually_all_finset B).2 h₂)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (h₁ a ha), eventually_ge_atTop K]
    with n hn₀ hnK
  have hn : μ (farSet ρ B τ F₁ a (u (n + 1))) ≤ 2⁻¹ ^ (n + 1) := hn₀
  unfold step
  generalize u (n + 1) = r at hn ⊢
  have hkK : K ≤ n + 1 + pairs B r := by omega
  have hU : μ (⋃ d ∈ (finite_ball hB r).toFinset, ⋃ b ∈ B, (fun x ↦ τ d (F₁ x)) ⁻¹'
      farSet τ C σ F₂ b (v (n + 1 + pairs B r))) ≤ 2⁻¹ ^ (n + 1) := by
    calc _ ≤ ∑ d ∈ (finite_ball hB r).toFinset, ∑ b ∈ B, μ ((fun x ↦ τ d (F₁ x)) ⁻¹'
          farSet τ C σ F₂ b (v (n + 1 + pairs B r))) :=
          (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun d _ ↦ measure_biUnion_finset_le _ _)
      _ ≤ ∑ d ∈ (finite_ball hB r).toFinset, ∑ b ∈ B,
          (2⁻¹ : ℝ≥0∞) ^ (n + 1 + pairs B r) :=
          Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun b hb ↦
            (((hτ d).comp hF₁).measure_preimage_le _).trans (hK _ hkK b hb)
      _ = (pairs B r : ℝ≥0∞) * 2⁻¹ ^ (n + 1 + pairs B r) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
            ← Nat.cast_mul, ← ncard_eq_toFinset_card _ (finite_ball hB r)]
          rfl
      _ ≤ 2⁻¹ ^ (n + 1) := nat_mul_half_pow_le _ _
  calc _ ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) + 2⁻¹ ^ (n + 1) :=
        (measure_mono (farSet_comp_subset hB hC F₁ F₂ a r _)).trans
          ((measure_union_le _ _).trans (add_le_add hn hU))
    _ = 2⁻¹ ^ n := by rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-! ## Both directions -/

/-- The actions `ρ` and `τ` are orbit equivalent, and both directions have the tail `w`. -/
def TailEquivalent (w : ℕ → ℕ) (A : Finset Γ) (μ : Measure X) (ρ : Γ →* Equiv.Perm X)
    (B : Finset Δ) (ν : Measure Y) (τ : Δ →* Equiv.Perm Y) : Prop :=
  ∃ (F : X → Y) (G : Y → X), MeasurePreserving F μ ν ∧ MeasurePreserving G ν μ ∧
    (∀ᵐ x ∂μ, G (F x) = x) ∧ (∀ᵐ y ∂ν, F (G y) = y) ∧
    Tail w A μ ρ B τ F ∧ Tail w B ν τ A ρ G

theorem TailEquivalent.symm {w : ℕ → ℕ} (h : TailEquivalent w A μ ρ B ν τ) :
    TailEquivalent w B ν τ A μ ρ := by
  obtain ⟨F, G, hF, hG, hGF, hFG, h1, h2⟩ := h
  exact ⟨G, F, hG, hF, hFG, hGF, h2, h1⟩

/-- The tail of a composition of orbit equivalences with the tails `u` and `v`.  Here `B` is the set
of generators of the group in the middle. -/
noncomputable def lossTail (B : Finset Δ) (u v : ℕ → ℕ) (n : ℕ) : ℕ := step B u v n + step B v u n

variable [MeasurableSpace Z] {κ : Measure Z}

/-- **The loss lemma.**  The tail of the composition does not depend on the actions. -/
theorem TailEquivalent.trans (hA : Subgroup.closure (A : Set Γ) = ⊤)
    (hB : Subgroup.closure (B : Set Δ) = ⊤) (hC : Subgroup.closure (C : Set Λ) = ⊤)
    (hτ : ∀ d, MeasurePreserving (τ d) ν ν) {u v : ℕ → ℕ}
    (h₁ : TailEquivalent u A μ ρ B ν τ) (h₂ : TailEquivalent v B ν τ C κ σ) :
    TailEquivalent (lossTail B u v) A μ ρ C κ σ := by
  obtain ⟨F₁, G₁, hF₁, hG₁, hGF₁, hFG₁, h1, h1'⟩ := h₁
  obtain ⟨F₂, G₂, hF₂, hG₂, hGF₂, hFG₂, h2, h2'⟩ := h₂
  refine ⟨F₂ ∘ F₁, G₁ ∘ G₂, hF₂.comp hF₁, hG₁.comp hG₂, ?_, ?_, ?_, ?_⟩
  · have h0 : ∀ᵐ x ∂μ, G₂ (F₂ (F₁ x)) = F₁ x := by
      have h := hF₁.quasiMeasurePreserving.ae hGF₂
      exact h
    filter_upwards [h0, hGF₁] with x h3 h4
    rw [Function.comp_apply, Function.comp_apply, h3, h4]
  · have h0 : ∀ᵐ z ∂κ, F₁ (G₁ (G₂ z)) = G₂ z := by
      have h := hG₂.quasiMeasurePreserving.ae hFG₁
      exact h
    filter_upwards [h0, hFG₂] with x h3 h4
    rw [Function.comp_apply, Function.comp_apply, h3, h4]
  · exact (Tail.comp hB hC hF₁ hτ h1 h2).mono fun n ↦ Nat.le_add_right _ _
  · exact (Tail.comp hB hA hG₂ hτ h2' h1').mono fun n ↦ Nat.le_add_left _ _

/-! ## From rates to tails -/

/-- A `φ`-integrable orbit equivalence of measure-preserving actions has a tail that depends on `φ`
only. -/
theorem exists_tail_of_actions {φ : ℝ≥0 → ℝ≥0} (hφ : Tendsto φ atTop atTop) :
    ∃ u : ℕ → ℕ, ∀ {Γ Δ X Y : Type} [Group Γ] [Group Δ] [MeasurableSpace X] [MeasurableSpace Y]
      [MeasurableEq X] [MeasurableEq Y] {A : Finset Γ} {μ : Measure X} {ρ : Γ →* Equiv.Perm X}
      {B : Finset Δ} {ν : Measure Y} {τ : Δ →* Equiv.Perm Y},
      Subgroup.closure (A : Set Γ) = ⊤ → Subgroup.closure (B : Set Δ) = ⊤ →
      (∀ g, MeasurePreserving (ρ g) μ μ) → (∀ d, MeasurePreserving (τ d) ν ν) →
      ActionsIntegrablyOrbitEquivalent φ A μ ρ B ν τ → TailEquivalent u A μ ρ B ν τ := by
  obtain ⟨u, hu⟩ := exists_tail_of_rate hφ
  refine ⟨u, ?_⟩
  intro Γ Δ X Y _ _ _ _ _ _ A μ ρ B ν τ hA hB hρ hτ h
  obtain ⟨F, G, α, β, C, hF, hG, hGF, hFG, hα, hβ, hC, hαi, hβi⟩ := h
  have : Countable Γ := countable_of_closure hA
  have : Countable Δ := countable_of_closure hB
  have hm1 : ∀ a m, MeasurableSet (farSet ρ B τ F a m) :=
    measurableSet_farSet hF.measurable (fun g ↦ (hρ g).measurable) (fun d ↦ (hτ d).measurable) B
  have hm2 : ∀ b m, MeasurableSet (farSet τ A ρ G b m) :=
    measurableSet_farSet hG.measurable (fun d ↦ (hτ d).measurable) (fun g ↦ (hρ g).measurable) A
  refine ⟨F, G, hF, hG, hGF, hFG, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · refine hu μ (fun x ↦ len B (β a x)) C (fun n ↦ farSet ρ B τ F a (u n)) hC
      (fun n ↦ hm1 a (u n)) (fun n ↦ ?_) (hβi a ha)
    filter_upwards [hβ a ha] with x hx hxs
    exact hxs (β a x) hx
  · have h1 : ∀ᵐ x ∂μ, ∀ g, G (F (ρ g x)) = ρ g x := by
      refine ae_all_iff.2 fun g ↦ ?_
      have h0 := (hρ g).quasiMeasurePreserving.ae hGF
      exact h0
    have h2 := hu μ (fun x ↦ len A (α b x)) C (fun n ↦ F ⁻¹' farSet τ A ρ G b (u n)) hC
      (fun n ↦ hF.measurable (hm2 b (u n))) (fun n ↦ by
        filter_upwards [hα b hb, h1, hGF] with x hx hg h0 hxs
        exact hxs (α b x) (by rw [hx, hg, h0])) (hαi b hb)
    filter_upwards [h2] with n hn
    rwa [hF.measure_preimage (hm2 b (u n)).nullMeasurableSet] at hn

/-! ## Two actions on one space with the same orbits -/

/-- Two actions with the same orbits have some tail. -/
theorem exists_tail_of_orbits [MeasurableEq X] [IsFiniteMeasure μ] {τ' : Δ →* Equiv.Perm X}
    (hB : Subgroup.closure (B : Set Δ) = ⊤) (hρ : ∀ g, Measurable (ρ g))
    (hτ : ∀ d, Measurable (τ' d)) (h : ∀ a ∈ A, ∀ᵐ x ∂μ, ∃ d, ρ a x = τ' d x) :
    ∃ w : ℕ → ℕ, Tail w A μ ρ B τ' id := by
  have : Countable Δ := countable_of_closure hB
  have hm : ∀ a m, MeasurableSet (farSet ρ B τ' id a m) :=
    measurableSet_farSet measurable_id hρ hτ B
  have h1 : ∀ n : ℕ, ∀ a ∈ A, ∀ᶠ m in atTop, μ (farSet ρ B τ' id a m) ≤ 2⁻¹ ^ n := by
    intro n a ha
    have h2 := tendsto_measure_iInter_atTop (μ := μ) (s := farSet ρ B τ' id a)
      (fun m ↦ (hm a m).nullMeasurableSet) (farSet_antitone ρ B τ' id a) ⟨0, measure_ne_top μ _⟩
    have h3 : μ (⋂ m, farSet ρ B τ' id a m) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 (h a ha))
      rintro ⟨d, hd⟩
      exact lt_irrefl _ (mem_iInter.1 hx (len B d) d hd)
    rw [h3] at h2
    have h4 : (0 : ℝ≥0∞) < 2⁻¹ ^ n :=
      ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n
    exact (h2.eventually_lt_const h4).mono fun m hm ↦ hm.le
  choose w hw using fun n ↦ ((eventually_all_finset A).2 (h1 n)).exists
  exact ⟨w, fun a ha ↦ Eventually.of_forall fun n ↦ hw n a ha⟩

end NoQuantitativeDye
