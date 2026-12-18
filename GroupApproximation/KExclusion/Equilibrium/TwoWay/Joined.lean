import GroupApproximation.KExclusion.Equilibrium.Far
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Silent

/-!
# Two readings joined, with two clocks at each bond

What happens at far places depends on different clocks.  To say this with probabilities, two
independent readings of all clocks are joined at a bond: the clocks up to it are read from the one,
the clocks behind it from the other.

* `measurePreserving_joined`: the joined reading has the law of the clocks.
* `measurePreserving_moveClocks`: the law of the clocks does not change if all bonds are moved by
  one place.
* `exists_loud_le`: among sufficiently many bonds there is a silent one, with high probability.
* `real_loud_add`: this probability is the same for bonds further to the right.

These are the arguments of `KExclusion/Equilibrium/Far` for one clock at each bond.  The rates may
be any real numbers; a negative rate counts as zero.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

open Growth.Line (Reading field rates poissonClock)

/-! ### Two readings joined -/

/-- The clocks of `r.2` at the bonds up to `c`, and those of `r.1` at the bonds behind `c`. -/
def joined (c : ℤ) (r : Readings × Readings) : Readings :=
  fun e ↦ if e.1.1 ≤ c then r.2 e else r.1 e

theorem joined_of_le {c : ℤ} {e : (ℤ × Bool) × ℕ} (h : e.1.1 ≤ c) (r : Readings × Readings) :
    joined c r e = r.2 e :=
  if_pos h

theorem joined_of_not_le {c : ℤ} {e : (ℤ × Bool) × ℕ} (h : ¬ e.1.1 ≤ c)
    (r : Readings × Readings) : joined c r e = r.1 e :=
  if_neg h

theorem measurable_joined (c : ℤ) : Measurable (joined c) := by
  refine measurable_pi_lambda _ fun e ↦ ?_
  by_cases h : e.1.1 ≤ c
  · simp only [joined_of_le h]
    exact (measurable_pi_apply e).comp measurable_snd
  · simp only [joined_of_not_le h]
    exact (measurable_pi_apply e).comp measurable_fst

/-- **Two independent readings joined at a bond have the law of the clocks.** -/
theorem measurePreserving_joined (p q : ℝ) (c : ℤ) :
    MeasurePreserving (joined c) ((law p q).prod (law p q)) (law p q) := by
  refine ⟨measurable_joined c, ?_⟩
  unfold law Growth.Line.field
  refine Measure.eq_infinitePi _ fun s u hu ↦ ?_
  rw [Measure.map_apply (measurable_joined c)
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ hu i)]
  have h1 : joined c ⁻¹' Set.pi s u =
      Set.pi (s.filter fun e ↦ ¬ e.1.1 ≤ c : Finset ((ℤ × Bool) × ℕ)) u ×ˢ
        Set.pi (s.filter fun e ↦ e.1.1 ≤ c : Finset ((ℤ × Bool) × ℕ)) u := by
    ext r
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
      · have h2 := h e he.1
        rwa [joined_of_not_le he.2] at h2
      · have h2 := h e he.1
        rwa [joined_of_le he.2] at h2
    · rintro ⟨h2, h3⟩ e he
      by_cases h4 : e.1.1 ≤ c
      · rw [joined_of_le h4]
        exact h3 e ⟨he, h4⟩
      · rw [joined_of_not_le h4]
        exact h2 e ⟨he, h4⟩
  rw [h1, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ ↦ hu i,
    Measure.infinitePi_pi _ fun i _ ↦ hu i, mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not s (fun e ↦ e.1.1 ≤ c) _

/-! ### All bonds moved by one place -/

/-- The clocks seen from one place further to the right. -/
def moveClocks (ω : Readings) : Readings :=
  fun e ↦ ω ((e.1.1 + 1, e.1.2), e.2)

theorem measurePreserving_moveClocks (p q : ℝ) :
    MeasurePreserving moveClocks (law p q) (law p q) := by
  refine ⟨measurable_pi_lambda _ fun e ↦ measurable_pi_apply ((e.1.1 + 1, e.1.2), e.2), ?_⟩
  have inj : Function.Injective fun e : (ℤ × Bool) × ℕ ↦ ((e.1.1 + 1, e.1.2), e.2) := by
    rintro ⟨⟨i, b⟩, n⟩ ⟨⟨i', b'⟩, n'⟩ h
    simp only [Prod.mk.injEq, add_left_inj] at h ⊢
    exact h
  exact Measure.map_infinitePi_infinitePi_of_inj (Ω := fun _ : (ℤ × Bool) × ℕ ↦ Reading)
    (P := fun e : (ℤ × Bool) × ℕ ↦ poissonClock (rates (rate p q) e)) inj

theorem iterate_moveClocks_apply (m : ℕ) (ω : Readings) :
    ∀ e, moveClocks^[m] ω e = ω ((e.1.1 + m, e.1.2), e.2) := by
  induction m with
  | zero => exact fun e ↦ by rw [Function.iterate_zero_apply, Nat.cast_zero, add_zero]
  | succ m ih =>
    intro e
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_comm (m : ℤ) 1, ← add_assoc]
    exact ih ((e.1.1 + 1, e.1.2), e.2)

/-! ### Silent bonds -/

/-- The readings in which each of the bonds `g 0, …, g (n - 1)` rings up to the time `N`. -/
def loud (N n : ℕ) (g : ℕ → ℤ) : Set Readings :=
  {ω | ∀ k, k < n → ¬ Silent ω N (g k)}

theorem measurableSet_loud (N n : ℕ) (g : ℕ → ℤ) : MeasurableSet (loud N n g) := by
  have e : loud N n g = ⋂ k, ⋂ _ : k < n, {ω | Silent ω N (g k)}ᶜ := by
    ext ω
    simp only [loud, mem_setOf_eq, mem_iInter, mem_compl_iff]
  rw [e]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_silent N (g k)).compl

/-- Among sufficiently many bonds there is one that does not ring, with high probability. -/
theorem exists_loud_le (p q : ℝ) (N : ℕ) {g : ℕ → ℤ} (hg : Function.Injective g) {ε : ℝ}
    (hε : 0 < ε) : ∃ n, (law p q).real (loud N n g) ≤ ε := by
  have h1 : Antitone fun n ↦ loud N n g := fun n n' h ω hω k hk ↦ hω k (hk.trans_le h)
  have h2 : law p q (⋂ n, loud N n g) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ((ae_exists_silent p q N hg).mono fun ω h h' ↦ ?_)
    obtain ⟨k, hk⟩ := h
    exact mem_iInter.1 h' (k + 1) k (Nat.lt_succ_self k) hk
  have h3 : Tendsto (fun n ↦ law p q (loud N n g)) atTop (𝓝 0) := by
    rw [← h2]
    exact tendsto_measure_iInter_atTop (fun n ↦ (measurableSet_loud N n g).nullMeasurableSet) h1
      ⟨0, measure_ne_top _ _⟩
  have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
  rw [ENNReal.toReal_zero] at h4
  obtain ⟨n, hn⟩ := (h4.eventually_lt_const hε).exists
  exact ⟨n, hn.le⟩

/-- The probability is the same for bonds that are `m` further to the right. -/
theorem real_loud_add (p q : ℝ) (N n m : ℕ) (g : ℕ → ℤ) :
    (law p q).real (loud N n fun k ↦ g k + m) = (law p q).real (loud N n g) := by
  have e : (loud N n fun k ↦ g k + m) = moveClocks^[m] ⁻¹' loud N n g := by
    ext ω
    change (∀ k, k < n → ¬ ∀ (b : Bool) (i : ℕ), i < N → ω ((g k + m, b), i) ∈ noRing) ↔
      ∀ k, k < n → ¬ ∀ (b : Bool) (i : ℕ), i < N → moveClocks^[m] ω ((g k, b), i) ∈ noRing
    simp only [iterate_moveClocks_apply]
  rw [e, measureReal_def, measureReal_def,
    ((measurePreserving_moveClocks p q).iterate m).measure_preimage
      (measurableSet_loud N n g).nullMeasurableSet]

end GroupApproximation.KExclusion.Equilibrium.TwoWay
