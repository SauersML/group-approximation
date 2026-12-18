import GroupApproximation.KExclusion.Equilibrium.Line

/-!
# Far places are nearly independent

What happens at finitely many places up to the time `t`, and what happens at the places that are `m`
further to the right, are nearly independent if `m` is large (`far`).  How large `m` has to be
depends on `t` and on the number of places, but not on the starts.

*Proof.*  Between the two sets of places there are, with high probability, two bonds that do not
ring up to the time `t`, and nothing passes them (T. E. Harris 1972).  Take the clocks on the left
of a bond in the middle from one reading and those on the right from a second, independent one
(`joined`).  This has the law of the clocks, and with high probability the first set of places sees
the one reading only, and the second set the other only.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium

open Growth.Neighbours (only_univ course_congr)

variable {K : ℕ}

/-! ### Two readings joined -/

/-- The clocks of `p.2` at the bonds up to `c`, and those of `p.1` at the bonds behind `c`. -/
def joined (c : ℤ) (p : Clocks × Clocks) : Clocks :=
  fun e ↦ if e.1 ≤ c then p.2 e else p.1 e

theorem joined_of_le {c : ℤ} {e : ℤ × ℕ} (h : e.1 ≤ c) (p : Clocks × Clocks) :
    joined c p e = p.2 e :=
  if_pos h

theorem joined_of_not_le {c : ℤ} {e : ℤ × ℕ} (h : ¬ e.1 ≤ c) (p : Clocks × Clocks) :
    joined c p e = p.1 e :=
  if_neg h

theorem measurable_joined (c : ℤ) : Measurable (joined c) := by
  refine measurable_pi_lambda _ fun e ↦ ?_
  by_cases h : e.1 ≤ c
  · simp only [joined_of_le h]
    exact (measurable_pi_apply e).comp measurable_snd
  · simp only [joined_of_not_le h]
    exact (measurable_pi_apply e).comp measurable_fst

/-- **Two independent readings joined at a bond have the law of the clocks.** -/
theorem measurePreserving_joined (c : ℤ) : MeasurePreserving (joined c) (law.prod law) law := by
  refine ⟨measurable_joined c, ?_⟩
  unfold law Growth.Line.field
  refine Measure.eq_infinitePi _ fun s u hu ↦ ?_
  rw [Measure.map_apply (measurable_joined c)
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ hu i)]
  have h1 : joined c ⁻¹' Set.pi s u =
      Set.pi (s.filter fun e ↦ ¬ e.1 ≤ c : Finset (ℤ × ℕ)) u ×ˢ
        Set.pi (s.filter fun e ↦ e.1 ≤ c : Finset (ℤ × ℕ)) u := by
    ext p
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
      · have h2 := h e he.1
        rwa [joined_of_not_le he.2] at h2
      · have h2 := h e he.1
        rwa [joined_of_le he.2] at h2
    · rintro ⟨h2, h3⟩ e he
      by_cases h4 : e.1 ≤ c
      · rw [joined_of_le h4]
        exact h3 e ⟨he, h4⟩
      · rw [joined_of_not_le h4]
        exact h2 e ⟨he, h4⟩
  rw [h1, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ ↦ hu i,
    Measure.infinitePi_pi _ fun i _ ↦ hu i, mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not s (fun e ↦ e.1 ≤ c) _

/-! ### Silent bonds -/

/-- The readings in which each of the bonds `g 0, …, g (n - 1)` rings up to the time `N`. -/
def loud (N n : ℕ) (g : ℕ → ℤ) : Set Clocks :=
  {ω | ∀ k, k < n → ¬ Silent ω N (g k)}

theorem measurableSet_loud (N n : ℕ) (g : ℕ → ℤ) : MeasurableSet (loud N n g) := by
  have e : loud N n g = ⋂ k, ⋂ _ : k < n, {ω | Silent ω N (g k)}ᶜ := by
    ext ω
    simp only [loud, mem_setOf_eq, mem_iInter, mem_compl_iff]
  rw [e]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_silent N (g k)).compl

/-- Among sufficiently many bonds there is one that does not ring, with high probability. -/
theorem exists_loud_le (N : ℕ) {g : ℕ → ℤ} (hg : Function.Injective g) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, law.real (loud N n g) ≤ ε := by
  have h1 : Antitone fun n ↦ loud N n g := fun n n' h ω hω k hk ↦ hω k (hk.trans_le h)
  have h2 : law (⋂ n, loud N n g) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ((ae_exists_silent N hg).mono fun ω h h' ↦ ?_)
    obtain ⟨k, hk⟩ := h
    exact mem_iInter.1 h' (k + 1) k (Nat.lt_succ_self k) hk
  have h3 : Tendsto (fun n ↦ law (loud N n g)) atTop (𝓝 0) := by
    rw [← h2]
    exact tendsto_measure_iInter_atTop (fun n ↦ (measurableSet_loud N n g).nullMeasurableSet) h1
      ⟨0, measure_ne_top _ _⟩
  have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
  rw [ENNReal.toReal_zero] at h4
  obtain ⟨n, hn⟩ := (h4.eventually_lt_const hε).exists
  exact ⟨n, hn.le⟩

theorem iterate_shift_apply (m : ℕ) (x : ℤ → ℕ) : ∀ j, shift^[m] x j = x (j + m) := by
  induction m with
  | zero => exact fun j ↦ by rw [Function.iterate_zero_apply, Nat.cast_zero, add_zero]
  | succ m ih =>
    intro j
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_comm (m : ℤ) 1, ← add_assoc]
    exact ih (j + 1)

theorem iterate_moveClocks_apply (m : ℕ) (ω : Clocks) :
    ∀ e, moveClocks^[m] ω e = ω (e.1 + m, e.2) := by
  induction m with
  | zero => exact fun e ↦ by rw [Function.iterate_zero_apply, Nat.cast_zero, add_zero]
  | succ m ih =>
    intro e
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_comm (m : ℤ) 1, ← add_assoc]
    exact ih (e.1 + 1, e.2)

/-- The probability is the same for bonds that are `m` further to the right. -/
theorem real_loud_add (N n m : ℕ) (g : ℕ → ℤ) :
    law.real (loud N n fun k ↦ g k + m) = law.real (loud N n g) := by
  have e : (loud N n fun k ↦ g k + m) = moveClocks^[m] ⁻¹' loud N n g := by
    ext ω
    change (∀ k, k < n → ¬ ∀ i, i < N → ω (g k + m, i) ∈ noRing) ↔
      ∀ k, k < n → ¬ ∀ i, i < N → moveClocks^[m] ω (g k, i) ∈ noRing
    simp only [iterate_moveClocks_apply]
  rw [e, measureReal_def, measureReal_def, (measurePreserving_moveClocks.iterate m).measure_preimage
    (measurableSet_loud N n g).nullMeasurableSet]

theorem not_ringsAt_of_silent {ω : Clocks} (hω : Nice ω) {N : ℕ} {i : ℤ} (h : Silent ω N i)
    {r : ℝ≥0} (hr : r ≤ N) : ¬ RingsAt ω i r := by
  intro h'
  have hp : Proper ω := fun e k ↦ by
    have h1 := hω.mem e k
    rwa [Nat.cast_add, Nat.cast_one] at h1
  obtain ⟨n, hn, k, -⟩ := hp.exists_lt h' hr
  have h0 : (ω (i, n)).1 = 0 := h n hn
  exact Nat.not_lt_zero _ (k.2.trans_eq h0)

/-- **Nothing passes a silent bond:** if the bonds `a < j` and `b ≥ j` do not ring up to the time
`t`, then the number of particles at `j` at this time depends on the clocks between them only. -/
theorem rowAfter_congr {ω ω' : Clocks} (hω : ω ∈ good) (hω' : ω' ∈ good) {t : ℝ≥0} {a b j : ℤ}
    (ha : ∀ r, r ≤ t → ¬ RingsAt ω a r) (hb : ∀ r, r ≤ t → ¬ RingsAt ω b r) (h1 : a < j)
    (h2 : j ≤ b) (h : ∀ i, a ≤ i → i ≤ b → ∀ n, ω (i, n) = ω' (i, n)) (x : ℤ → ℕ) :
    rowAfter K t (x, ω) j = rowAfter K t (x, ω') j := by
  have hR : ∀ i, a ≤ i → i ≤ b → ∀ r, RingsAt ω i r ↔ RingsAt ω' i r := fun i hi hi' r ↦
    exists_congr fun n ↦ by rw [h i hi hi' n]
  have hc : ∀ i, a ≤ i → i ≤ b → crossings K x univ t i ω = crossings K x univ t i ω' := by
    intro i hi hi'
    unfold crossings
    rw [only_univ, only_univ]
    exact course_congr (nice_of_good hω).sparse (nice_of_good hω').sparse ha hb
      (fun j h3 h4 r _ ↦ hR j h3 h4 r) le_rfl hi hi'
  rw [rowAfter_of_good hω, rowAfter_of_good hω']
  simp only [rowIn, load, hc j h1.le h2, hc (j - 1) (by omega) (by omega)]

/-! ### Far places -/

/-- Two events that agree outside of `D` have nearly the same probability. -/
theorem abs_real_sub_le_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {U V D : Set α} (h : ∀ᵐ p ∂μ, p ∉ D → (p ∈ U ↔ p ∈ V)) : |μ.real U - μ.real V| ≤ μ.real D := by
  have h1 : μ U ≤ μ (V ∪ D) := measure_mono_ae (h.mono fun p hp hU ↦ by
    by_cases hD : p ∈ D
    · exact Or.inr hD
    · exact Or.inl ((hp hD).1 hU))
  have h2 : μ V ≤ μ (U ∪ D) := measure_mono_ae (h.mono fun p hp hV ↦ by
    by_cases hD : p ∈ D
    · exact Or.inr hD
    · exact Or.inl ((hp hD).2 hV))
  have h3 : μ.real U ≤ μ.real V + μ.real D :=
    (ENNReal.toReal_mono (measure_ne_top _ _) h1).trans (measureReal_union_le V D)
  have h4 : μ.real V ≤ μ.real U + μ.real D :=
    (ENNReal.toReal_mono (measure_ne_top _ _) h2).trans (measureReal_union_le U D)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **Far places are nearly independent,** uniformly in the starts. -/
theorem far (K : ℕ) (t : ℝ≥0) (F : Finset ℤ) (ε : ℝ) (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
    ∀ x ∈ atMost K, ∀ y ∈ atMost K, ∀ A B : Set (F → ℕ),
      |law.real {ω | F.restrict (shift^[m] (rowAfter K t (x, ω))) ∈ A ∧
          F.restrict (rowAfter K t (y, ω)) ∈ B} -
        law.real {ω | F.restrict (shift^[m] (rowAfter K t (x, ω))) ∈ A} *
          law.real {ω | F.restrict (rowAfter K t (y, ω)) ∈ B}| ≤ ε := by
  obtain ⟨N, ht⟩ : ∃ N : ℕ, t ≤ N := ⟨⌈t⌉₊, Nat.le_ceil t⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ j ∈ F, j.natAbs ≤ M :=
    ⟨F.sup Int.natAbs, fun j hj ↦ Finset.le_sup (f := Int.natAbs) hj⟩
  obtain ⟨n₁, h1⟩ := exists_loud_le N (g := fun k : ℕ ↦ (M : ℤ) + k)
    (fun k k' h ↦ by
      have h' : (M : ℤ) + k = M + k' := h
      omega) (half_pos hε)
  obtain ⟨n₂, h2⟩ := exists_loud_le N (g := fun k : ℕ ↦ -(M : ℤ) - 1 - k)
    (fun k k' h ↦ by
      have h' : -(M : ℤ) - 1 - k = -M - 1 - k' := h
      omega) (half_pos hε)
  refine ⟨2 * M + n₁ + n₂ + 2, fun m hm x _ y _ A B ↦ ?_⟩
  let X : Set Clocks := {ω | F.restrict (shift^[m] (rowAfter K t (x, ω))) ∈ A}
  let Y : Set Clocks := {ω | F.restrict (rowAfter K t (y, ω)) ∈ B}
  have hr : Measurable (F.restrict : (ℤ → ℕ) → F → ℕ) := Finset.measurable_restrict F
  have hX : MeasurableSet X :=
    (hr.comp ((measurable_shift.iterate m).comp
      ((measurable_rowAfter K t).comp measurable_prodMk_left))) A.to_countable.measurableSet
  have hY : MeasurableSet Y :=
    (hr.comp ((measurable_rowAfter K t).comp measurable_prodMk_left)) B.to_countable.measurableSet
  have hJ := measurePreserving_joined ((M : ℤ) + n₁)
  have e1 : law.real (X ∩ Y) =
      (law.prod law).real (joined ((M : ℤ) + n₁) ⁻¹' (X ∩ Y)) := by
    rw [measureReal_def, measureReal_def, hJ.measure_preimage (hX.inter hY).nullMeasurableSet]
  have e2 : law.real X * law.real Y = (law.prod law).real (X ×ˢ Y) :=
    (measureReal_prod_prod X Y).symm
  change |law.real (X ∩ Y) - law.real X * law.real Y| ≤ ε
  rw [e1, e2]
  -- the readings without the silent bonds that are needed
  let D₁ : Set Clocks := loud N n₁ fun k : ℕ ↦ (M : ℤ) + k
  let D₂ : Set Clocks := loud N n₂ fun k : ℕ ↦ -(M : ℤ) - 1 - k + m
  have hD : (law.prod law).real (D₂ ×ˢ univ ∪ univ ×ˢ D₁) ≤ ε := by
    have h3 : (law.prod law).real (D₂ ×ˢ (univ : Set Clocks)) ≤ ε / 2 := by
      rw [measureReal_prod_prod, probReal_univ, mul_one]
      exact (real_loud_add N n₂ m _).trans_le h2
    have h4 : (law.prod law).real ((univ : Set Clocks) ×ˢ D₁) ≤ ε / 2 := by
      rw [measureReal_prod_prod, probReal_univ, one_mul]
      exact h1
    exact (measureReal_union_le _ _).trans ((add_le_add h3 h4).trans_eq (add_halves ε))
  refine (abs_real_sub_le_of_ae ?_).trans hD
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_good,
    Measure.quasiMeasurePreserving_snd.ae ae_good, hJ.quasiMeasurePreserving.ae ae_good]
    with p g1 g2 g3 hp
  -- the places on the right see the first reading only
  have u1 : F.restrict (shift^[m] (rowAfter K t (x, joined ((M : ℤ) + n₁) p))) =
      F.restrict (shift^[m] (rowAfter K t (x, p.1))) := by
    funext j
    have hj := hM j j.2
    have s1 : p.1 ∉ D₂ := fun h ↦ hp (Or.inl ⟨h, mem_univ _⟩)
    obtain ⟨k, hk, hs⟩ : ∃ k, k < n₂ ∧ Silent p.1 N (-(M : ℤ) - 1 - k + m) := by
      by_contra h
      exact s1 fun k hk hs ↦ h ⟨k, hk, hs⟩
    obtain ⟨b, hb, hb'⟩ := (nice_of_good g1).sparse.right ((j : ℤ) + m) t
    change shift^[m] (rowAfter K t (x, joined ((M : ℤ) + n₁) p)) j =
      shift^[m] (rowAfter K t (x, p.1)) j
    rw [iterate_shift_apply, iterate_shift_apply]
    refine (rowAfter_congr g1 g3
      (fun r hr' ↦ not_ringsAt_of_silent (nice_of_good g1) hs (hr'.trans ht)) hb' (by omega) hb
      (fun i hi _ n ↦ (joined_of_not_le ?_ p).symm) x).symm
    change ¬ i ≤ (M : ℤ) + n₁
    omega
  -- the places on the left see the second reading only
  have u2 : F.restrict (rowAfter K t (y, joined ((M : ℤ) + n₁) p)) =
      F.restrict (rowAfter K t (y, p.2)) := by
    funext j
    have hj := hM j j.2
    have s1 : p.2 ∉ D₁ := fun h ↦ hp (Or.inr ⟨mem_univ _, h⟩)
    obtain ⟨k, hk, hs⟩ : ∃ k : ℕ, k < n₁ ∧ Silent p.2 N ((M : ℤ) + k) := by
      by_contra h
      exact s1 fun k hk hs ↦ h ⟨k, hk, hs⟩
    obtain ⟨a, ha, ha'⟩ := (nice_of_good g2).sparse.left ((j : ℤ) - 1) t
    refine (rowAfter_congr g2 g3 ha'
      (fun r hr' ↦ not_ringsAt_of_silent (nice_of_good g2) hs (hr'.trans ht)) (by omega) (by omega)
      (fun i _ hi n ↦ (joined_of_le ?_ p).symm) y).symm
    change i ≤ (M : ℤ) + n₁
    omega
  change (F.restrict (shift^[m] (rowAfter K t (x, joined ((M : ℤ) + n₁) p))) ∈ A ∧
      F.restrict (rowAfter K t (y, joined ((M : ℤ) + n₁) p)) ∈ B) ↔
    (F.restrict (shift^[m] (rowAfter K t (x, p.1))) ∈ A ∧ F.restrict (rowAfter K t (y, p.2)) ∈ B)
  rw [u1, u2]

end GroupApproximation.KExclusion.Equilibrium
