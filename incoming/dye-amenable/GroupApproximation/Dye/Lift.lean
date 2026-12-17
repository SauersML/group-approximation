import GroupApproximation.Dye.Loss
import GroupApproximation.Dye.Tower

/-!
# The lifting lemma

Let `R` be a transformation of `X` without periodic points, `σ` a free ergodic action of `G` on `X`
with the same orbits as `R`, and `T` an ergodic extension of `R` with the factor map `π : Y → X`.
Then `σ g x = R ^ n x` for exactly one `n = expo σ R g x`, and `lift g y = T ^ expo σ R g (π y) y`
is a free ergodic action of `G` on `Y` with the same orbits as `T`.

`tailEquivalent_lift`: if the identity is an orbit equivalence of `σ` and `R` with the tail `w`,
then `lift` and `T` are orbit equivalent with the same tail `w`; in the proof this is again the
identity.  So this tail does not depend on `T`.

All this holds up to a null set.  Outside the set `good` the lifted action does not move anything.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace NoQuantitativeDye

variable {G X Y : Type} [Group G]

section Powers

variable [MeasurableSpace Y]

/-- The action of `ℤ` by the powers of `T`. -/
def powers (T : Y ≃ᵐ Y) : Multiplicative ℤ →* Equiv.Perm Y := zpowersHom (Equiv.Perm Y) T.toEquiv

theorem powers_apply (T : Y ≃ᵐ Y) (n : Multiplicative ℤ) (y : Y) :
    powers T n y = (T.toEquiv ^ n.toAdd) y := rfl

theorem zpow_succ_apply (T : Y ≃ᵐ Y) (m : ℤ) (y : Y) :
    (T.toEquiv ^ (m + 1)) y = T ((T.toEquiv ^ m) y) := by
  rw [add_comm, zpow_add_apply, zpow_one_apply]

theorem zpow_neg_apply (T : Y ≃ᵐ Y) (m : ℤ) (y : Y) :
    (T.toEquiv ^ (-m)) ((T.toEquiv ^ m) y) = y := by
  rw [← zpow_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]

theorem zpow_apply_neg (T : Y ≃ᵐ Y) (m : ℤ) (y : Y) :
    (T.toEquiv ^ m) ((T.toEquiv ^ (-m)) y) = y := by
  rw [← zpow_add_apply, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]

theorem measurePreserving_powers {ν : Measure Y} {T : Y ≃ᵐ Y} (hT : MeasurePreserving T ν ν)
    (n : Multiplicative ℤ) : MeasurePreserving (⇑(powers T n)) ν ν :=
  measurePreserving_zpow T hT n.toAdd

/-- A permutation that moves every point by a power of `T`, with a measurable exponent, preserves
the measure if `T` does. -/
theorem measurePreserving_of_powers {ν : Measure Y} {T : Y ≃ᵐ Y} (hT : MeasurePreserving T ν ν)
    (f : Equiv.Perm Y) {c : Y → ℤ} (hc : Measurable c) (hf : ∀ y, f y = (T.toEquiv ^ c y) y) :
    MeasurePreserving (⇑f) ν ν := by
  have hm : Measurable (⇑f) := by
    have h1 : Measurable fun p : Y × ℤ ↦ (T.toEquiv ^ p.2) p.1 :=
      measurable_from_prod_countable_left fun n ↦ measurable_zpow T n
    have h2 : ⇑f = (fun p : Y × ℤ ↦ (T.toEquiv ^ p.2) p.1) ∘ fun y ↦ (y, c y) := funext hf
    rw [h2]
    exact h1.comp (measurable_id.prodMk hc)
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs]
  let D : ℤ → Set Y := fun n ↦ c ⁻¹' {n} ∩ ⇑(T.toEquiv ^ n) ⁻¹' s
  let E : ℤ → Set Y := fun n ↦ s ∩ ⇑(T.toEquiv ^ (-n)) ⁻¹' (c ⁻¹' {n})
  have hcm : ∀ n : ℤ, MeasurableSet (c ⁻¹' {n}) := fun n ↦ hc (measurableSet_singleton n)
  have hD : ∀ n, MeasurableSet (D n) := fun n ↦ (hcm n).inter (measurable_zpow T n hs)
  have hE : ∀ n, MeasurableSet (E n) := fun n ↦ hs.inter (measurable_zpow T (-n) (hcm n))
  have hDU : f ⁻¹' s = ⋃ n, D n := by
    ext y
    rw [mem_iUnion]
    constructor
    · intro h
      have h1 : f y ∈ s := h
      rw [hf] at h1
      exact ⟨c y, rfl, h1⟩
    · rintro ⟨n, hn, h⟩
      have h1 : c y = n := hn
      change f y ∈ s
      rw [hf, h1]
      exact h
  have hEU : ⋃ n, E n = s := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn, _⟩
      exact hn
    · intro hz
      obtain ⟨y, rfl⟩ := f.surjective z
      refine ⟨c y, hz, ?_⟩
      change c ((T.toEquiv ^ (-c y)) (f y)) = c y
      rw [hf, zpow_neg_apply]
  have hDd : Pairwise (Function.onFun Disjoint D) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun y hy hy' ↦ hmn ?_
    have h1 : c y = m := hy.1
    have h2 : c y = n := hy'.1
    exact h1.symm.trans h2
  have hback : ∀ (n : ℤ) (z : Y), c ((T.toEquiv ^ (-n)) z) = n → f ((T.toEquiv ^ (-n)) z) = z := by
    intro n z h
    rw [hf, h, zpow_apply_neg]
  have hEd : Pairwise (Function.onFun Disjoint E) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun z hz hz' ↦ hmn ?_
    have h1 : c ((T.toEquiv ^ (-m)) z) = m := hz.2
    have h2 : c ((T.toEquiv ^ (-n)) z) = n := hz'.2
    have h3 : (T.toEquiv ^ (-m)) z = (T.toEquiv ^ (-n)) z :=
      f.injective ((hback m z h1).trans (hback n z h2).symm)
    exact h1.symm.trans ((congrArg c h3).trans h2)
  have hDE : ∀ n, ν (D n) = ν (E n) := by
    intro n
    rw [← (measurePreserving_zpow T hT n).measure_preimage (hE n).nullMeasurableSet]
    congr 1
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      have h3 : c y = n := h1
      change c ((T.toEquiv ^ (-n)) ((T.toEquiv ^ n) y)) = n
      rw [zpow_neg_apply, h3]
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      have h3 : c ((T.toEquiv ^ (-n)) ((T.toEquiv ^ n) y)) = n := h2
      rw [zpow_neg_apply] at h3
      exact h3
  calc ν (f ⁻¹' s) = ν (⋃ n, D n) := by rw [hDU]
    _ = ∑' n, ν (D n) := measure_iUnion hDd hD
    _ = ∑' n, ν (E n) := tsum_congr hDE
    _ = ν (⋃ n, E n) := (measure_iUnion hEd hE).symm
    _ = ν s := by rw [hEU]

end Powers

variable [MeasurableSpace X] {σ : G →* Equiv.Perm X} {R : X ≃ᵐ X}

/-! ## The exponent on `X` -/

/-- The points whose orbits under `σ` and `R` are the same. -/
def sameOrbit (σ : G →* Equiv.Perm X) (R : X ≃ᵐ X) : Set X :=
  {x | (∀ g, ∃ n : ℤ, σ g x = (R.toEquiv ^ n) x) ∧ ∀ n : ℤ, ∃ g, (R.toEquiv ^ n) x = σ g x}

theorem zpow_mem_sameOrbit {x : X} (hx : x ∈ sameOrbit σ R) (k : ℤ) :
    (R.toEquiv ^ k) x ∈ sameOrbit σ R := by
  obtain ⟨h, hh⟩ := hx.2 k
  constructor
  · intro g
    obtain ⟨n, hn⟩ := hx.1 (g * h)
    refine ⟨n - k, ?_⟩
    calc σ g ((R.toEquiv ^ k) x) = σ (g * h) x := by rw [hh, map_mul, Equiv.Perm.mul_apply]
      _ = (R.toEquiv ^ n) x := hn
      _ = (R.toEquiv ^ (n - k)) ((R.toEquiv ^ k) x) := by rw [← zpow_add_apply, sub_add_cancel]
  · intro n
    obtain ⟨g, hg⟩ := hx.2 (n + k)
    refine ⟨g * h⁻¹, ?_⟩
    calc (R.toEquiv ^ n) ((R.toEquiv ^ k) x) = (R.toEquiv ^ (n + k)) x := by rw [zpow_add_apply]
      _ = σ g x := hg
      _ = σ (g * h⁻¹) ((R.toEquiv ^ k) x) := by
          rw [hh, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right]

open Classical in
/-- The exponent `n` with `σ g x = R ^ n x`, and `0` if there is none. -/
noncomputable def expo (σ : G →* Equiv.Perm X) (R : X ≃ᵐ X) (g : G) (x : X) : ℤ :=
  if h : ∃ n : ℤ, σ g x = (R.toEquiv ^ n) x then h.choose else 0

theorem expo_spec {x : X} (hx : x ∈ sameOrbit σ R) (g : G) :
    σ g x = (R.toEquiv ^ expo σ R g x) x := by
  unfold expo
  rw [dif_pos (hx.1 g)]
  exact (hx.1 g).choose_spec

theorem expo_eq (hfree : ∀ (x : X) (n : ℤ), (R.toEquiv ^ n) x = x → n = 0) {x : X}
    (hx : x ∈ sameOrbit σ R) {g : G} {n : ℤ} (h : σ g x = (R.toEquiv ^ n) x) :
    expo σ R g x = n := by
  have h1 : (R.toEquiv ^ expo σ R g x) x = (R.toEquiv ^ n) x := (expo_spec hx g).symm.trans h
  have h2 : (R.toEquiv ^ (-n + expo σ R g x)) x = x := by
    rw [zpow_add_apply, h1, zpow_neg_apply]
  have h3 := hfree x _ h2
  omega

/-! ## The lifted action -/

variable [MeasurableSpace Y] {T : Y ≃ᵐ Y} {π : Y → X}

/-- The points of `Y` over `sameOrbit` at which `π` is a factor map. -/
def good (σ : G →* Equiv.Perm X) (R : X ≃ᵐ X) (T : Y ≃ᵐ Y) (π : Y → X) : Set Y :=
  {y | (∀ n : ℤ, π ((T.toEquiv ^ n) y) = (R.toEquiv ^ n) (π y)) ∧ π y ∈ sameOrbit σ R}

theorem zpow_mem_good {y : Y} (hy : y ∈ good σ R T π) (k : ℤ) :
    (T.toEquiv ^ k) y ∈ good σ R T π := by
  constructor
  · intro n
    rw [← zpow_add_apply, hy.1, hy.1, zpow_add_apply]
  · rw [hy.1]
    exact zpow_mem_sameOrbit hy.2 k

open Classical in
/-- The lifted action as a function. -/
noncomputable def liftFun (σ : G →* Equiv.Perm X) (R : X ≃ᵐ X) (T : Y ≃ᵐ Y) (π : Y → X) (g : G)
    (y : Y) : Y :=
  if y ∈ good σ R T π then (T.toEquiv ^ expo σ R g (π y)) y else y

theorem liftFun_of_mem {y : Y} (hy : y ∈ good σ R T π) (g : G) :
    liftFun σ R T π g y = (T.toEquiv ^ expo σ R g (π y)) y := by
  unfold liftFun
  rw [if_pos hy]

theorem liftFun_of_notMem {y : Y} (hy : y ∉ good σ R T π) (g : G) : liftFun σ R T π g y = y := by
  unfold liftFun
  rw [if_neg hy]

theorem liftFun_one (hfree : ∀ (x : X) (n : ℤ), (R.toEquiv ^ n) x = x → n = 0) (y : Y) :
    liftFun σ R T π 1 y = y := by
  by_cases hy : y ∈ good σ R T π
  · have h0 : σ 1 (π y) = (R.toEquiv ^ (0 : ℤ)) (π y) := by
      rw [map_one, Equiv.Perm.one_apply, zpow_zero, Equiv.Perm.one_apply]
    have h : expo σ R 1 (π y) = 0 := expo_eq hfree hy.2 h0
    rw [liftFun_of_mem hy, h, zpow_zero, Equiv.Perm.one_apply]
  · exact liftFun_of_notMem hy 1

theorem liftFun_mul (hfree : ∀ (x : X) (n : ℤ), (R.toEquiv ^ n) x = x → n = 0) (g h : G) (y : Y) :
    liftFun σ R T π (g * h) y = liftFun σ R T π g (liftFun σ R T π h y) := by
  by_cases hy : y ∈ good σ R T π
  · have h1 := expo_spec hy.2 h
    rw [liftFun_of_mem hy h]
    generalize expo σ R h (π y) = k at h1 ⊢
    have hy' : (T.toEquiv ^ k) y ∈ good σ R T π := zpow_mem_good hy k
    have h2 := expo_spec hy'.2 g
    rw [liftFun_of_mem hy' g]
    generalize expo σ R g (π ((T.toEquiv ^ k) y)) = j at h2 ⊢
    have h3 : expo σ R (g * h) (π y) = j + k := by
      refine expo_eq hfree hy.2 ?_
      calc σ (g * h) (π y) = σ g ((R.toEquiv ^ k) (π y)) := by
            rw [map_mul, Equiv.Perm.mul_apply, h1]
        _ = (R.toEquiv ^ j) (π ((T.toEquiv ^ k) y)) := by rw [← hy.1 k, h2]
        _ = (R.toEquiv ^ (j + k)) (π y) := by rw [hy.1 k, zpow_add_apply]
    rw [liftFun_of_mem hy (g * h), h3, zpow_add_apply]
  · rw [liftFun_of_notMem hy h, liftFun_of_notMem hy g, liftFun_of_notMem hy (g * h)]

/-- **The lifted action** of `G` on `Y`. -/
noncomputable def lift (σ : G →* Equiv.Perm X) (R : X ≃ᵐ X) (T : Y ≃ᵐ Y) (π : Y → X)
    (hfree : ∀ (x : X) (n : ℤ), (R.toEquiv ^ n) x = x → n = 0) : G →* Equiv.Perm Y :=
  letI : MulAction G Y :=
    { smul := liftFun σ R T π
      one_smul := liftFun_one hfree
      mul_smul := liftFun_mul hfree }
  MulAction.toPermHom G Y

variable (hfree : ∀ (x : X) (n : ℤ), (R.toEquiv ^ n) x = x → n = 0)

theorem lift_apply (g : G) (y : Y) : lift σ R T π hfree g y = liftFun σ R T π g y := rfl

/-- The property of the lifted action that is used from here on. -/
theorem lift_eq {y : Y} (hy : y ∈ good σ R T π) {g : G} {n : ℤ}
    (h : σ g (π y) = (R.toEquiv ^ n) (π y)) : lift σ R T π hfree g y = (T.toEquiv ^ n) y := by
  rw [lift_apply, liftFun_of_mem hy, expo_eq hfree hy.2 h]

/-! ## Measure -/

variable {μ : Measure X} {ν : Measure Y}

theorem ae_mem_good (horb : ∀ᵐ x ∂μ, x ∈ sameOrbit σ R) (hT : MeasurePreserving T ν ν)
    (hπ : MeasurePreserving π ν μ) (hπT : ∀ᵐ y ∂ν, π (T y) = R (π y)) :
    ∀ᵐ y ∂ν, y ∈ good σ R T π := by
  have h0 : ∀ᵐ y ∂ν, ∀ k : ℤ, π (T ((T.toEquiv ^ k) y)) = R (π ((T.toEquiv ^ k) y)) := by
    refine ae_all_iff.2 fun k ↦ ?_
    have h := (measurePreserving_zpow T hT k).quasiMeasurePreserving.ae hπT
    exact h
  have h0' : ∀ᵐ y ∂ν, π y ∈ sameOrbit σ R := by
    have h := hπ.quasiMeasurePreserving.ae horb
    exact h
  filter_upwards [h0, h0'] with y h1 h2
  refine ⟨fun n ↦ ?_, h2⟩
  induction n with
  | zero => rw [zpow_zero, zpow_zero, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
  | succ k ih => rw [zpow_succ_apply, zpow_succ_apply, h1, ih]
  | pred k ih =>
    apply R.injective
    rw [← h1, ← zpow_succ_apply, ← zpow_succ_apply, sub_add_cancel]
    exact ih

theorem measurableSet_good [Countable G] [MeasurableEq X] (hσ : ∀ g, Measurable (σ g))
    (hπ : Measurable π) : MeasurableSet (good σ R T π) := by
  have h1 : MeasurableSet (sameOrbit σ R) := by
    refine measurableSet_setOf.2 (Measurable.and ?_ ?_)
    · exact Measurable.forall fun g ↦ Measurable.exists fun n ↦
        measurableSet_setOf.1 (measurableSet_eq_fun (hσ g) (measurable_zpow R n))
    · exact Measurable.forall fun n ↦ Measurable.exists fun g ↦
        measurableSet_setOf.1 (measurableSet_eq_fun (measurable_zpow R n) (hσ g))
  refine measurableSet_setOf.2 (Measurable.and ?_ (measurableSet_setOf.1 (hπ h1)))
  exact Measurable.forall fun n ↦ measurableSet_setOf.1
    (measurableSet_eq_fun (hπ.comp (measurable_zpow T n)) ((measurable_zpow R n).comp hπ))

theorem measurePreserving_lift [Countable G] [MeasurableEq X] (hσ : ∀ g, Measurable (σ g))
    (hT : MeasurePreserving T ν ν) (hπ : Measurable π) (g : G) :
    MeasurePreserving (⇑(lift σ R T π hfree g)) ν ν := by
  classical
  have hgood : MeasurableSet (good σ R T π) := measurableSet_good hσ hπ
  let c : Y → ℤ := fun y ↦ if y ∈ good σ R T π then expo σ R g (π y) else 0
  have hc1 : ∀ y ∈ good σ R T π, c y = expo σ R g (π y) := fun y hy ↦ if_pos hy
  have hc2 : ∀ y ∉ good σ R T π, c y = 0 := fun y hy ↦ if_neg hy
  have hc : Measurable c := by
    refine measurable_to_countable' fun n ↦ ?_
    have h1 : c ⁻¹' {n} = (good σ R T π ∩ {y | σ g (π y) = (R.toEquiv ^ n) (π y)}) ∪
        ((good σ R T π)ᶜ ∩ {_y | (0 : ℤ) = n}) := by
      ext y
      by_cases hy : y ∈ good σ R T π
      · constructor
        · intro h
          have h2 : expo σ R g (π y) = n := (hc1 y hy).symm.trans h
          refine Or.inl ⟨hy, ?_⟩
          rw [mem_setOf_eq, ← h2]
          exact expo_spec hy.2 g
        · rintro (h | h)
          · exact (hc1 y hy).trans (expo_eq hfree hy.2 h.2)
          · exact absurd hy h.1
      · constructor
        · intro h
          exact Or.inr ⟨hy, (hc2 y hy).symm.trans h⟩
        · rintro (h | h)
          · exact absurd h.1 hy
          · exact (hc2 y hy).trans h.2
    rw [h1]
    refine (hgood.inter ?_).union (hgood.compl.inter (MeasurableSet.const _))
    exact measurableSet_eq_fun ((hσ g).comp hπ) ((measurable_zpow R n).comp hπ)
  refine measurePreserving_of_powers hT _ hc fun y ↦ ?_
  by_cases hy : y ∈ good σ R T π
  · rw [hc1 y hy, lift_apply, liftFun_of_mem hy]
  · rw [hc2 y hy, lift_apply, liftFun_of_notMem hy, zpow_zero, Equiv.Perm.one_apply]

/-- **The lifting lemma, first half.**  The lifted action is free and ergodic. -/
theorem isFreeErgodic_lift [Countable G] [MeasurableEq X] (hσ : IsFreeErgodic μ σ)
    (horb : ∀ᵐ x ∂μ, x ∈ sameOrbit σ R) (hT : Ergodic T ν) (hπ : MeasurePreserving π ν μ)
    (hπT : ∀ᵐ y ∂ν, π (T y) = R (π y)) : IsFreeErgodic ν (lift σ R T π hfree) := by
  have hgood := ae_mem_good horb hT.toMeasurePreserving hπ hπT
  refine ⟨measurePreserving_lift hfree (fun g ↦ (hσ.measurePreserving g).measurable)
    hT.toMeasurePreserving hπ.measurable, fun g hg ↦ ?_, fun s hs hinv ↦ ?_⟩
  · have h0 : ∀ᵐ y ∂ν, σ g (π y) ≠ π y := by
      have h := hπ.quasiMeasurePreserving.ae (hσ.free g hg)
      exact h
    filter_upwards [hgood, h0] with y hy h1 h2
    apply h1
    have h3 := expo_spec hy.2 g
    have h4 := lift_eq hfree hy h3
    rw [h3, ← hy.1, ← h4, h2]
  · have h1 : T ⁻¹' s =ᵐ[ν] s := by
      filter_upwards [hgood] with y hy
      obtain ⟨g, hg⟩ := hy.2.2 1
      have h2 := lift_eq hfree hy hg.symm
      rw [zpow_one] at h2
      have h3 : y ∈ lift σ R T π hfree g ⁻¹' s ↔ y ∈ s := by rw [hinv g]
      have h4 : lift σ R T π hfree g y ∈ s ↔ y ∈ s := h3
      rw [h2] at h4
      exact propext h4
    rcases hT.quasiErgodic.ae_empty_or_univ₀ hs.nullMeasurableSet h1 with h | h
    · exact Or.inl (ae_eq_empty.1 h)
    · exact Or.inr (ae_eq_univ.1 h)

/-- **The lifting lemma, second half.**  The lifted action and `T` are orbit equivalent, with the
tail of `σ` and `R`.  In the proof the orbit equivalence is the identity. -/
theorem tailEquivalent_lift (horb : ∀ᵐ x ∂μ, x ∈ sameOrbit σ R) (hT : MeasurePreserving T ν ν)
    (hπ : MeasurePreserving π ν μ) (hπT : ∀ᵐ y ∂ν, π (T y) = R (π y)) {w : ℕ → ℕ} {A : Finset G}
    (h₁ : Tail w A μ σ one (powers R) id) (h₂ : Tail w one μ (powers R) A σ id) :
    TailEquivalent w A ν (lift σ R T π hfree) one ν (powers T) := by
  have hgood := ae_mem_good horb hT hπ hπT
  refine ⟨id, id, MeasurePreserving.id ν, MeasurePreserving.id ν, ae_of_all _ fun _ ↦ rfl,
    ae_of_all _ fun _ ↦ rfl, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [h₁ a ha] with n hn
    refine (measure_mono_ae ?_).trans ((hπ.measure_preimage_le _).trans hn)
    filter_upwards [hgood] with y hy hfar
    intro d hd
    have h : σ a (π y) = (R.toEquiv ^ d.toAdd) (π y) := hd
    exact hfar d (lift_eq hfree hy h)
  · filter_upwards [h₂ b hb] with n hn
    refine (measure_mono_ae ?_).trans ((hπ.measure_preimage_le _).trans hn)
    filter_upwards [hgood] with y hy hfar
    intro g hg
    have h : σ g (π y) = (R.toEquiv ^ b.toAdd) (π y) := Eq.symm hg
    exact hfar g (lift_eq hfree hy h).symm

end NoQuantitativeDye
