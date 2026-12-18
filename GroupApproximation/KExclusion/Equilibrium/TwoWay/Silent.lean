import GroupApproximation.Growth.Line.Record
import GroupApproximation.KExclusion.Line.Exists

/-!
# Silent bonds, with two clocks at each bond

Each bond `i` of the line has two clocks, `(i, true)` with the rate `p` for jumps from `i` to
`i + 1`, and `(i, false)` with the rate `q` for jumps back.  A bond is silent up to the time `N` if
neither of its clocks rings until then.  No particle crosses a silent bond, so what happens on one
side of it has no influence on the other side.

* `ae_silent`: almost surely there are silent bonds to the left and to the right of every place, for
  every time `N`.
* `record_skip`: a ring of a clock that is not heard leaves the list of the rings as it is.

The first is the argument of `KExclusion/Line/Exists` for one clock at each bond, and `noRing` is
taken from there.  The rates may be any real numbers; a negative rate counts as zero.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

open Growth.Line (Reading Rung Before Simple IsLast IsRecord field rates poissonClock)

/-! ### Two clocks at each bond -/

/-- The readings of all clocks: `ω ((i, b), n)` are the rings of the clock `(i, b)` between the
times `n` and `n + 1`. -/
abbrev Readings : Type :=
  (ℤ × Bool) × ℕ → Reading

/-- The clocks for jumps to the right ring at the rate `p`, those for jumps to the left at the
rate `q`. -/
def rate (p q : ℝ) (j : ℤ × Bool) : ℝ :=
  if j.2 then p else q

/-- All clocks are independent. -/
noncomputable def law (p q : ℝ) : Measure Readings :=
  field (rates (rate p q))

instance isProbabilityMeasure_law (p q : ℝ) : IsProbabilityMeasure (law p q) := by
  unfold law
  infer_instance

/-! ### Silent bonds -/

/-- Neither clock of the bond `i` rings up to the time `N`. -/
def Silent (ω : Readings) (N : ℕ) (i : ℤ) : Prop :=
  ∀ (b : Bool) (n : ℕ), n < N → ω ((i, b), n) ∈ noRing

theorem Silent.not_rung {ω : Readings} {N : ℕ} {i : ℤ} (h : Silent ω N i) (b : Bool) {n : ℕ}
    (hn : n < N) (v : ℝ) : ¬ Rung ω ((i, b), n) v := by
  rintro ⟨k, -⟩
  have h₀ : (ω ((i, b), n)).1 = 0 := h b n hn
  exact (Fin.cast h₀ k).elim0

/-- The probability that a bond is silent up to the time `N`. -/
noncomputable def quiet (p q : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∏ b : Bool, ∏ n ∈ Finset.range N, poissonClock (rates (rate p q) ((0, b), n)) noRing

theorem quiet_ne_zero (p q : ℝ) (N : ℕ) : quiet p q N ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ ↦
    Finset.prod_ne_zero_iff.2 fun _ _ ↦ poissonClock_noRing_ne_zero _

/-- Different bonds are silent independently of each other. -/
theorem law_silent (p q : ℝ) (N : ℕ) (A : Finset ℤ) :
    law p q {ω | ∀ i ∈ A, Silent ω N i} = quiet p q N ^ A.card := by
  have h : {ω : Readings | ∀ i ∈ A, Silent ω N i} =
      Set.pi (↑((A ×ˢ (Finset.univ : Finset Bool)) ×ˢ Finset.range N) : Set ((ℤ × Bool) × ℕ))
        fun _ ↦ noRing := by
    ext ω
    constructor
    · intro hω e he
      have h₁ := Finset.mem_product.1 (Finset.mem_coe.1 he)
      exact hω e.1.1 (Finset.mem_product.1 h₁.1).1 e.1.2 e.2 (Finset.mem_range.1 h₁.2)
    · intro hω i hi b n hn
      exact hω ((i, b), n) (Finset.mem_coe.2 (Finset.mem_product.2
        ⟨Finset.mem_product.2 ⟨hi, Finset.mem_univ b⟩, Finset.mem_range.2 hn⟩))
  rw [h, law, field, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_noRing, Finset.prod_product,
    Finset.prod_product]
  exact Finset.prod_eq_pow_card fun _ _ ↦ rfl

theorem measurableSet_silent (N : ℕ) (i : ℤ) : MeasurableSet {ω : Readings | Silent ω N i} := by
  have h : {ω : Readings | Silent ω N i} =
      ⋂ b : Bool, ⋂ n ∈ Finset.range N, (fun ω : Readings ↦ ω ((i, b), n)) ⁻¹' noRing := by
    ext ω
    simp only [Silent, mem_setOf_eq, mem_iInter, Finset.mem_range, mem_preimage]
  rw [h]
  exact MeasurableSet.iInter fun b ↦ Finset.measurableSet_biInter _ fun n _ ↦
    measurable_pi_apply ((i, b), n) measurableSet_noRing

/-- In a sequence of different bonds there is almost surely one that is silent up to `N`. -/
theorem ae_exists_silent (p q : ℝ) (N : ℕ) {g : ℕ → ℤ} (hg : Function.Injective g) :
    ∀ᵐ ω ∂law p q, ∃ k, Silent ω N (g k) := by
  classical
  have h₁ : ∀ k, MeasurableSet {ω : Readings | Silent ω N (g k)} := fun k ↦
    measurableSet_silent N (g k)
  have h₂ : ∀ k, law p q {ω : Readings | Silent ω N (g k)} = quiet p q N := by
    intro k
    have h := law_silent p q N {g k}
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at h
    exact h
  have h₃ : ProbabilityTheory.iIndepSet (fun k ↦ {ω : Readings | Silent ω N (g k)}) (law p q) := by
    refine (ProbabilityTheory.iIndepSet_iff_meas_biInter h₁).2 fun s ↦ ?_
    have e : (⋂ k ∈ s, {ω : Readings | Silent ω N (g k)}) =
        {ω | ∀ i ∈ s.image g, Silent ω N i} := by
      ext ω
      simp only [mem_iInter, mem_setOf_eq, Finset.forall_mem_image]
    rw [e, law_silent, Finset.card_image_of_injective s hg]
    exact (Finset.prod_eq_pow_card fun k _ ↦ h₂ k).symm
  have h₄ : ∑' k, law p q {ω : Readings | Silent ω N (g k)} = ∞ :=
    (tsum_congr h₂).trans (ENNReal.tsum_const_eq_top_of_ne_zero (quiet_ne_zero p q N))
  have h₅ := ProbabilityTheory.measure_limsup_eq_one h₁ h₃ h₄
  have h₆ : law p q (⋃ k, {ω : Readings | Silent ω N (g k)}) = 1 := by
    refine le_antisymm prob_le_one (h₅.symm.le.trans (measure_mono fun ω hω ↦ ?_))
    obtain ⟨k, hk⟩ := (mem_limsup_iff_frequently_mem.1 hω).exists
    exact mem_iUnion.2 ⟨k, hk⟩
  filter_upwards [(mem_ae_iff_prob_eq_one (MeasurableSet.iUnion h₁)).2 h₆] with ω hω
  exact mem_iUnion.1 hω

/-- **Almost surely there are silent bonds on both sides of every place, for every time.** -/
theorem ae_silent (p q : ℝ) : ∀ᵐ ω ∂law p q, ∀ (N : ℕ) (m : ℤ),
    (∃ i, i < m ∧ Silent ω N i) ∧ ∃ i, m < i ∧ Silent ω N i := by
  refine ae_all_iff.2 fun N ↦ ae_all_iff.2 fun m ↦ ?_
  have hl : ∀ᵐ ω ∂law p q, ∃ k : ℕ, Silent ω N (m - 1 - k) := by
    refine ae_exists_silent p q N (g := fun k : ℕ ↦ m - 1 - k) fun a b h ↦ ?_
    have h' : m - 1 - (a : ℤ) = m - 1 - (b : ℤ) := h
    omega
  have hr : ∀ᵐ ω ∂law p q, ∃ k : ℕ, Silent ω N (m + 1 + k) := by
    refine ae_exists_silent p q N (g := fun k : ℕ ↦ m + 1 + k) fun a b h ↦ ?_
    have h' : m + 1 + (a : ℤ) = m + 1 + (b : ℤ) := h
    omega
  filter_upwards [hl, hr] with ω h₁ h₂
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨⟨m - 1 - a, by omega, ha⟩, ⟨m + 1 + b, by omega, hb⟩⟩

/-! ### Rings that are not heard -/

/-- If the last ring before the moment `c` belongs to a clock outside `A`, then the list of the
rings in `A` is the same just before that ring. -/
theorem record_skip {J : Type*} {A : Finset J} {N : ℕ}
    {L : ℝ × Bool → (J × ℕ → Reading) → List A} (hL : IsRecord A N L) {Λ : Finset (J × ℕ)}
    (hΛ : A ×ˢ Finset.range N ⊆ Λ) {ω : J × ℕ → Reading} (hω : Simple ω) {c : ℝ × Bool}
    {e : J × ℕ} {v : ℝ} (h : IsLast Λ c ω e v) (he : e.1 ∉ A) : L c ω = L (v, false) ω := by
  have hv : v ≤ c.1 := h.before.elim le_of_lt fun h₁ ↦ h₁.2.le
  have up : ∀ w, Before (v, false) w → Before c w := fun w hw ↦
    Or.inl ((Growth.Line.before_false.1 hw).trans_le hv)
  have early : ∀ e' ∈ A ×ˢ Finset.range N, ∀ w, Rung ω e' w → Before c w → w < v := by
    intro e' he' w hw hc
    refine lt_of_le_of_ne (h.le e' (hΛ he') w hw hc) fun hwv ↦ he ?_
    have h₁ : e' = e := hω.one e' e w hw (by rw [hwv]; exact h.rung)
    rw [← h₁]
    exact (Finset.mem_product.1 he').1
  rcases Growth.Line.none_or_last (A ×ˢ Finset.range N) c ω with h₀ | ⟨e', w, h'⟩
  · exact (hL.none c ω hω h₀).trans
      (hL.none (v, false) ω hω fun e' he' w hw hb ↦ h₀ e' he' w hw (up w hb)).symm
  · have h'' : IsLast (A ×ˢ Finset.range N) (v, false) ω e' w :=
      ⟨h'.mem, h'.rung, Growth.Line.before_false.2 (early e' h'.mem w h'.rung h'.before),
        fun e₁ he₁ u hu hb ↦ h'.le e₁ he₁ u hu (up u hb)⟩
    exact (hL.last c ω hω e' w h').trans (hL.last (v, false) ω hω e' w h'').symm

end GroupApproximation.KExclusion.Equilibrium.TwoWay
