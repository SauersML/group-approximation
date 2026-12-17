import GroupApproximation.Dye.Haar
import GroupApproximation.Dye.Model

/-!
# What an integrable orbit equivalence with the odometer gives

A `Link` is an orbit equivalence of the odometer and a transformation `T` with types, with
measurable cocycles `α` and `β`, together with bounds for the measures of the sets where `|α|` or
`|β|` is large.  An integrable orbit equivalence gives a link (`exists_link`); the
cocycles are measurable by themselves, since the orbits are free.

`Link.Nice x` says that everything that holds almost everywhere holds along the whole orbit of `x`.
-/

open Filter Finset MeasureTheory
open scoped ENNReal NNReal

namespace NoQuantitativeDye

/-! ## Two general facts -/

/-- What holds almost everywhere holds along almost every orbit of the odometer. -/
theorem ae_add_int {p : ℤ_[2] → Prop} (h : ∀ᵐ x ∂haar, p x) : ∀ᵐ x ∂haar, ∀ n : ℤ, p (x + n) :=
  ae_all_iff.2 fun n ↦ (measurePreserving_add (n : ℤ_[2])).quasiMeasurePreserving.ae h

/-- An integer that is determined by two measurable functions depends on `x` in a measurable way. -/
theorem exists_measurable_int {f g : ℤ_[2] → ℤ_[2]} (hf : Measurable f) (hg : Measurable g)
    {γ : ℤ_[2] → ℤ} (h : ∀ᵐ x ∂haar, f x = g x + γ x) :
    ∃ γ' : ℤ_[2] → ℤ, Measurable γ' ∧ ∀ᵐ x ∂haar, γ x = γ' x := by
  classical
  have hD : ∀ n : ℤ, MeasurableSet {x | f x = g x + n} := fun n ↦
    measurableSet_eq_fun hf (hg.add_const _)
  have hN : MeasurableSet {x | ∀ n : ℤ, f x ≠ g x + n} := by
    have h1 : {x | ∀ n : ℤ, f x ≠ g x + n} = ⋂ n : ℤ, {x | f x = g x + n}ᶜ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff, ne_eq]
    rw [h1]
    exact MeasurableSet.iInter fun n ↦ (hD n).compl
  let γ' : ℤ_[2] → ℤ := fun x ↦ if h : ∃ n : ℤ, f x = g x + n then h.choose else 0
  have key : ∀ (x : ℤ_[2]) (n : ℤ), f x = g x + n → γ' x = n := by
    intro x n hn
    have hex : ∃ n : ℤ, f x = g x + n := ⟨n, hn⟩
    have h1 : γ' x = hex.choose := dif_pos hex
    have h2 : (hex.choose : ℤ_[2]) = n := add_left_cancel (hex.choose_spec.symm.trans hn)
    rw [h1]
    exact Int.cast_injective h2
  have key0 : ∀ x : ℤ_[2], (∀ n : ℤ, f x ≠ g x + n) → γ' x = 0 := by
    intro x hx
    exact dif_neg fun ⟨n, hn⟩ ↦ hx n hn
  refine ⟨γ', measurable_to_countable' fun n ↦ ?_, h.mono fun x hx ↦ (key x _ hx).symm⟩
  have h1 : γ' ⁻¹' {n} = {x | f x = g x + n} ∪ {x | n = 0 ∧ ∀ m : ℤ, f x ≠ g x + m} := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases hex : ∃ m : ℤ, f x = g x + m
      · obtain ⟨m, hm⟩ := hex
        have h2 : m = n := (key x m hm).symm.trans hx
        rw [h2] at hm
        exact Or.inl hm
      · have h2 : ∀ m : ℤ, f x ≠ g x + m := fun m hm ↦ hex ⟨m, hm⟩
        exact Or.inr ⟨hx.symm.trans (key0 x h2), h2⟩
    · rintro (hx | ⟨hn, hx⟩)
      · exact key x n hx
      · rw [key0 x hx, hn]
  rw [h1]
  refine (hD n).union ?_
  by_cases hn : n = 0
  · simpa only [hn, true_and] using hN
  · simp only [hn, false_and, Set.setOf_false, MeasurableSet.empty]

/-- Markov's inequality, with the constant inside `φ`. -/
theorem tail_bound {φ : ℝ≥0 → ℝ≥0} {γ : ℤ_[2] → ℤ} (hγ : Measurable γ) {C : ℝ≥0} (hC : 0 < C)
    (hI : ∫⁻ x, φ ((γ x).natAbs / C) ∂haar < ∞) {t s N : ℕ} (ht : C ≤ (t : ℝ≥0) + 1)
    (h : ∀ a : ℝ≥0, (s : ℝ≥0) ≤ a → (N : ℝ≥0) ≤ φ (a / ((t : ℝ≥0) + 1))) :
    N * haar.real {x | s ≤ (γ x).natAbs} ≤ (∫⁻ x, φ ((γ x).natAbs / C) ∂haar).toReal := by
  have hm : Measurable fun x ↦ (φ ((γ x).natAbs / C) : ℝ≥0∞) :=
    (Measurable.of_discrete (f := fun m : ℤ ↦ (φ (m.natAbs / C) : ℝ≥0∞))).comp hγ
  have h1 := mul_meas_ge_le_lintegral (μ := haar) hm (N : ℝ≥0∞)
  have h2 : haar {x | s ≤ (γ x).natAbs} ≤ haar {x | (N : ℝ≥0∞) ≤ φ ((γ x).natAbs / C)} := by
    refine measure_mono fun x (hx : s ≤ (γ x).natAbs) ↦ ?_
    have ht0 : (t : ℝ≥0) + 1 ≠ 0 := by positivity
    have hC0 : C ≠ 0 := hC.ne'
    have h3 : (1 : ℝ≥0) ≤ ((t : ℝ≥0) + 1) / C := (one_le_div hC).2 ht
    have h4 := h ((γ x).natAbs * (((t : ℝ≥0) + 1) / C))
      ((Nat.cast_le.2 hx).trans (le_mul_of_one_le_right (by positivity) h3))
    have h5 : ((γ x).natAbs : ℝ≥0) * (((t : ℝ≥0) + 1) / C) / ((t : ℝ≥0) + 1) =
        (γ x).natAbs / C := by field_simp
    rw [h5] at h4
    change (N : ℝ≥0∞) ≤ φ ((γ x).natAbs / C)
    exact_mod_cast h4
  have h3 : (N : ℝ≥0∞) * haar {x | s ≤ (γ x).natAbs} ≤ ∫⁻ x, φ ((γ x).natAbs / C) ∂haar :=
    (mul_le_mul_right h2 _).trans h1
  have h4 := ENNReal.toReal_mono hI.ne h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h4
  exact h4

/-! ## Links -/

variable {R : ℕ → ℕ}

/-- An orbit equivalence of the odometer and `T` with measurable cocycles and bounds for them. -/
structure Link (φ : ℝ≥0 → ℝ≥0) (M : TypeModel R) where
  /-- the isomorphism -/
  F : ℤ_[2] → M.Y
  /-- its inverse -/
  G : M.Y → ℤ_[2]
  /-- the cocycle of `T` -/
  α : ℤ_[2] → ℤ
  /-- the cocycle of the odometer -/
  β : ℤ_[2] → ℤ
  /-- a bound for both integrals -/
  A : ℝ
  /-- a bound for the constant inside `φ` -/
  C : ℕ
  F_mp : MeasurePreserving F haar M.ν
  G_mp : MeasurePreserving G M.ν haar
  G_F : ∀ᵐ x ∂haar, G (F x) = x
  F_G : ∀ᵐ y ∂M.ν, F (G y) = y
  T_F : ∀ᵐ x ∂haar, M.T (F x) = F (x + α x)
  F_succ : ∀ᵐ x ∂haar, F (x + 1) = (M.T.toEquiv ^ β x) (F x)
  measurable_α : Measurable α
  measurable_β : Measurable β
  A_nonneg : 0 ≤ A
  α_tail : ∀ t s N : ℕ, C ≤ t + 1 →
    (∀ a : ℝ≥0, (s : ℝ≥0) ≤ a → (N : ℝ≥0) ≤ φ (a / ((t : ℝ≥0) + 1))) →
    N * haar.real {x | s ≤ (α x).natAbs} ≤ A
  β_tail : ∀ t s N : ℕ, C ≤ t + 1 →
    (∀ a : ℝ≥0, (s : ℝ≥0) ≤ a → (N : ℝ≥0) ≤ φ (a / ((t : ℝ≥0) + 1))) →
    N * haar.real {x | s ≤ (β x).natAbs} ≤ A

theorem exists_link {φ : ℝ≥0 → ℝ≥0} {M : TypeModel R}
    (h : IntegrablyOrbitEquivalent φ haar odometer M.ν M.T) : Nonempty (Link φ M) := by
  obtain ⟨F, G, α, β, C, hF, hG, hGF, hFG, hα, hβ, hC, hIα, hIβ⟩ := h
  simp only [odometer_zpow] at hα
  have hα' : ∀ᵐ x ∂haar, G (M.T (F x)) = x + α x := by
    filter_upwards [hα, ae_add_int hGF] with x h1 h2
    rw [h1, h2 (α x)]
  have hβ' : ∀ᵐ x ∂haar, M.π (F (x + 1)) = M.π (F x) + β x := by
    filter_upwards [hβ] with x h1
    rw [← map_zpow M.T M.π_T, ← h1, odometer_apply]
  obtain ⟨α₁, hα₁, hαα⟩ := exists_measurable_int
    (f := fun x ↦ G (M.T (F x))) (g := fun x ↦ x) (γ := α)
    (hG.measurable.comp (M.T.measurable.comp hF.measurable)) measurable_id hα'
  obtain ⟨β₁, hβ₁, hββ⟩ := exists_measurable_int
    (f := fun x ↦ M.π (F (x + 1))) (g := fun x ↦ M.π (F x)) (γ := β)
    (M.measurable_π.comp (hF.measurable.comp (measurePreserving_add 1).measurable))
    (M.measurable_π.comp hF.measurable) hβ'
  have hIα₁ : ∫⁻ x, φ ((α x).natAbs / C) ∂haar = ∫⁻ x, φ ((α₁ x).natAbs / C) ∂haar :=
    lintegral_congr_ae (hαα.mono fun x hx ↦ by simp only [hx])
  have hIβ₁ : ∫⁻ x, φ ((β x).natAbs / C) ∂haar = ∫⁻ x, φ ((β₁ x).natAbs / C) ∂haar :=
    lintegral_congr_ae (hββ.mono fun x hx ↦ by simp only [hx])
  rw [hIα₁] at hIα
  rw [hIβ₁] at hIβ
  have hCt : ∀ t : ℕ, ⌈C⌉₊ ≤ t + 1 → C ≤ (t : ℝ≥0) + 1 := fun t ht ↦
    (Nat.le_ceil C).trans (by exact_mod_cast ht)
  exact ⟨{
    F := F
    G := G
    α := α₁
    β := β₁
    A := max (∫⁻ x, φ ((α₁ x).natAbs / C) ∂haar).toReal (∫⁻ x, φ ((β₁ x).natAbs / C) ∂haar).toReal
    C := ⌈C⌉₊
    F_mp := hF
    G_mp := hG
    G_F := hGF
    F_G := hFG
    T_F := by
      filter_upwards [hα, hαα] with x h1 h2
      rw [h1, h2]
    F_succ := by
      filter_upwards [hβ, hββ] with x h1 h2
      rw [← h2, ← h1, odometer_apply]
    measurable_α := hα₁
    measurable_β := hβ₁
    A_nonneg := le_max_of_le_left ENNReal.toReal_nonneg
    α_tail := fun t s N ht h ↦ (tail_bound hα₁ hC hIα (hCt t ht) h).trans (le_max_left _ _)
    β_tail := fun t s N ht h ↦ (tail_bound hβ₁ hC hIβ (hCt t ht) h).trans (le_max_right _ _) }⟩

namespace Link

variable {φ : ℝ≥0 → ℝ≥0} {M : TypeModel R} (E : Link φ M)

/-- The type of level `i` at the image of `x`. -/
noncomputable def L (i : ℕ) (x : ℤ_[2]) : ℕ :=
  M.typ i (E.F x)

theorem measurable_L (i : ℕ) : Measurable (E.L i) :=
  (M.measurable_typ i).comp E.F_mp.measurable

theorem L_lt (i : ℕ) (x : ℤ_[2]) : E.L i x < 2 ^ i :=
  M.typ_lt i _

/-- The point that `T ^ a` makes of `x`. -/
noncomputable def move (a : ℤ) (x : ℤ_[2]) : ℤ_[2] :=
  E.G ((M.T.toEquiv ^ a) (E.F x))

theorem measurePreserving_move (a : ℤ) : MeasurePreserving (E.move a) haar haar :=
  E.G_mp.comp ((measurePreserving_zpow M.T M.mp a).comp E.F_mp)

/-- Everything holds along the orbit of `x`. -/
structure Nice (x : ℤ_[2]) : Prop where
  G_F : ∀ n : ℤ, E.G (E.F (x + n)) = x + n
  T_F : ∀ n : ℤ, M.T (E.F (x + n)) = E.F (x + n + E.α (x + n))
  F_succ : ∀ n : ℤ, E.F (x + n + 1) = (M.T.toEquiv ^ E.β (x + n)) (E.F (x + n))
  F_G : ∀ a : ℤ, E.F (E.move a x) = (M.T.toEquiv ^ a) (E.F x)
  good : M.Good (E.F x)

theorem ae_nice : ∀ᵐ x ∂haar, E.Nice x := by
  have h4 : ∀ a : ℤ, ∀ᵐ x ∂haar, E.F (E.move a x) = (M.T.toEquiv ^ a) (E.F x) := by
    intro a
    have h5 := (measurePreserving_zpow M.T M.mp a).quasiMeasurePreserving.ae E.F_G
    have h6 := E.F_mp.quasiMeasurePreserving.ae h5
    filter_upwards [h6] with x hx
    exact hx
  have h7 := E.F_mp.quasiMeasurePreserving.ae M.ae_good
  filter_upwards [ae_add_int E.G_F, ae_add_int E.T_F, ae_add_int E.F_succ, ae_all_iff.2 h4,
    h7] with x h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

theorem ae_nice_move : ∀ᵐ x ∂haar, ∀ a : ℤ, E.Nice (E.move a x) :=
  ae_all_iff.2 fun a ↦ (E.measurePreserving_move a).quasiMeasurePreserving.ae E.ae_nice

variable {E}

/-- A piece of the orbit of the odometer is a short piece of the orbit of `T`, if `β` is small on
it. -/
theorem Nice.path {z : ℤ_[2]} (hz : E.Nice z) {W D : ℕ}
    (hβ : ∀ q < W, (E.β (z + (q : ℕ))).natAbs ≤ D) (q m : ℕ) (hm : q + m ≤ W) :
    ∃ b : ℤ, b.natAbs ≤ m * D ∧
      E.F (z + ((q + m : ℕ) : ℤ_[2])) = (M.T.toEquiv ^ b) (E.F (z + (q : ℕ))) := by
  induction m with
  | zero => exact ⟨0, by simp, by rw [zpow_zero_apply, add_zero]⟩
  | succ m ih =>
    obtain ⟨b, hb, hF⟩ := ih (by omega)
    have h1 := hz.F_succ ((q + m : ℕ) : ℤ)
    rw [Int.cast_natCast, hF, ← zpow_add_apply] at h1
    refine ⟨E.β (z + ((q + m : ℕ) : ℤ_[2])) + b, ?_, ?_⟩
    · have h2 := hβ (q + m) (by omega)
      have h3 := Int.natAbs_add_le (E.β (z + ((q + m : ℕ) : ℤ_[2]))) b
      rw [add_mul, one_mul]
      omega
    · rw [← h1]
      congr 1
      push_cast
      ring

theorem Nice.exists_zpow {z : ℤ_[2]} (hz : E.Nice z) {W D : ℕ}
    (hβ : ∀ q < W, (E.β (z + (q : ℕ))).natAbs ≤ D) {q q' : ℕ} (hq : q < W) (hq' : q' < W) :
    ∃ b : ℤ, b.natAbs ≤ W * D ∧ E.F (z + (q' : ℕ)) = (M.T.toEquiv ^ b) (E.F (z + (q : ℕ))) := by
  rcases le_total q q' with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨b, hb, hF⟩ := hz.path hβ q m hq'.le
    exact ⟨b, hb.trans (Nat.mul_le_mul_right D (by omega)), hF⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨b, hb, hF⟩ := hz.path hβ q' m hq.le
    refine ⟨-b, ?_, ?_⟩
    · rw [Int.natAbs_neg]
      exact hb.trans (Nat.mul_le_mul_right D (by omega))
    · rw [hF, ← zpow_add_apply, neg_add_cancel, zpow_zero_apply]

/-- The points of the orbit of a nice point are nice. -/
theorem Nice.add_natCast {z : ℤ_[2]} (hz : E.Nice z) (q : ℕ) : E.Nice (z + q) := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ, E.F (z + (q : ℕ)) = (M.T.toEquiv ^ b) (E.F z) := by
    induction q with
    | zero => exact ⟨0, by rw [zpow_zero_apply, Nat.cast_zero, add_zero]⟩
    | succ q ih =>
      obtain ⟨b, hb⟩ := ih
      have h1 := hz.F_succ (q : ℤ)
      rw [Int.cast_natCast, hb, ← zpow_add_apply] at h1
      refine ⟨_, Eq.trans ?_ h1⟩
      congr 1
      push_cast
      ring
  have hcast : ∀ n : ℤ, z + (q : ℤ_[2]) + n = z + ((q + n : ℤ) : ℤ_[2]) := fun n ↦ by
    push_cast
    ring
  have hmove : ∀ a : ℤ, E.move a (z + q) = E.move (a + b) z := fun a ↦ by
    unfold move
    rw [hb, ← zpow_add_apply]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun a ↦ ?_, ?_⟩
  · rw [hcast]
    exact hz.G_F _
  · rw [hcast]
    exact hz.T_F _
  · rw [hcast]
    exact hz.F_succ _
  · rw [hmove, hz.F_G, hb, ← zpow_add_apply]
  · rw [hb]
    exact hz.good.zpow b

theorem Nice.G_F_self {z : ℤ_[2]} (hz : E.Nice z) : E.G (E.F z) = z := by
  simpa only [Int.cast_zero, add_zero] using hz.G_F 0

/-- One step of `T` moves `x` by `α x`. -/
theorem Nice.move_succ {x : ℤ_[2]} {a : ℤ} (hx : E.Nice x) (h : E.Nice (E.move a x)) :
    E.move (a + 1) x = E.move a x + E.α (E.move a x) := by
  have h1 := h.T_F 0
  rw [Int.cast_zero, add_zero, hx.F_G] at h1
  have h2 : (M.T.toEquiv ^ (a + 1)) (E.F x) = E.F (E.move a x + E.α (E.move a x)) := by
    rw [add_comm a 1, zpow_add_apply, zpow_one_apply, h1]
  change E.G ((M.T.toEquiv ^ (a + 1)) (E.F x)) = _
  rw [h2, h.G_F]

theorem Nice.move_zero {x : ℤ_[2]} (hx : E.Nice x) : E.move 0 x = x := by
  change E.G ((M.T.toEquiv ^ (0 : ℤ)) (E.F x)) = x
  rw [zpow_zero_apply, hx.G_F_self]

end Link

end NoQuantitativeDye
