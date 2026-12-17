import GroupApproximation.Dye.Ergodic
import GroupApproximation.Dye.Haar

/-!
# Existence of the transformation with types

The space consists of the pairs `(x, k)` of a `2`-adic integer `x` and a table `k` of types: `k a i`
is the type of level `i` at the time `a`.  The transformation adds `1` to `x` and shifts the table.

For each `J` give the type `0` to all points at the levels `i ≥ J`, and compute the types of the
levels before `J` by going down.  This maps the `2`-adic integers into the space and commutes with
the odometer, so the image of the Haar measure is an invariant probability measure.  The space is
compact, so these measures have a limit point for `J → ∞`.  The two rules for the types, at one
level each, are conditions on finitely many digits and types; they hold for all large `J`, and
therefore almost everywhere for the limit measure.
-/

open Filter MeasureTheory
open scoped Topology

namespace NoQuantitativeDye

/-- A `2`-adic integer together with a table of types, for all times and all levels. -/
abbrev Track : Type :=
  ℤ_[2] × (ℤ → ∀ i : ℕ, Fin (2 ^ i))

namespace Track

theorem continuous_typ (a : ℤ) (i : ℕ) : Continuous fun y : Track ↦ (y.2 a i : ℕ) :=
  (continuous_of_discreteTopology (f := fun b : Fin (2 ^ i) ↦ (b : ℕ))).comp
    ((continuous_apply i).comp ((continuous_apply a).comp continuous_snd))

/-! ## The shift -/

/-- One step of time, as a homeomorphism. -/
noncomputable def shiftHomeo : Track ≃ₜ Track where
  toFun y := (y.1 + 1, fun a ↦ y.2 (a + 1))
  invFun y := (y.1 - 1, fun a ↦ y.2 (a - 1))
  left_inv y := Prod.ext (add_sub_cancel_right _ _)
    (funext fun a ↦ congrArg y.2 (sub_add_cancel a 1))
  right_inv y := Prod.ext (sub_add_cancel _ _)
    (funext fun a ↦ congrArg y.2 (add_sub_cancel_right a 1))
  continuous_toFun := (continuous_fst.add continuous_const).prodMk
    (continuous_pi fun a ↦ (continuous_apply (a + 1)).comp continuous_snd)
  continuous_invFun := (continuous_fst.sub continuous_const).prodMk
    (continuous_pi fun a ↦ (continuous_apply (a - 1)).comp continuous_snd)

/-- One step of time. -/
noncomputable def shift : Track ≃ᵐ Track :=
  shiftHomeo.toMeasurableEquiv

theorem shift_fst (y : Track) : (shift y).1 = y.1 + 1 := rfl

theorem shift_snd (y : Track) (a : ℤ) : (shift y).2 a = y.2 (a + 1) := rfl

theorem shift_zpow_snd (a : ℤ) (y : Track) (b : ℤ) :
    ((shift.toEquiv ^ a) y).2 b = y.2 (b + a) := by
  induction a using Int.induction_on generalizing b with
  | zero => rw [zpow_zero_apply, add_zero]
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add_apply, zpow_one_apply, shift_snd, ih, add_assoc]
  | pred n ih =>
    have h : shift ((shift.toEquiv ^ (-(n : ℤ) - 1)) y) = (shift.toEquiv ^ (-(n : ℤ))) y := by
      rw [← zpow_one_apply shift ((shift.toEquiv ^ (-(n : ℤ) - 1)) y), ← zpow_add_apply shift,
        add_sub_cancel]
    have h1 := ih (b - 1)
    rw [← h, shift_snd, sub_add_cancel] at h1
    rw [h1]
    exact congrArg y.2 (by ring)

/-! ## The approximations -/

/-- The point `x` with the types computed from the type `0` at the level `J`. -/
noncomputable def track (R : ℕ → ℕ) (J : ℕ) (x : ℤ_[2]) : Track :=
  (x, fun a i ↦ ⟨down R (x + a) 0 (J - i) i, down_lt (Nat.two_pow_pos _)⟩)

theorem track_snd (R : ℕ → ℕ) (J : ℕ) (x : ℤ_[2]) (a : ℤ) (i : ℕ) :
    ((track R J x).2 a i : ℕ) = down R (x + a) 0 (J - i) i := rfl

theorem track_add_one (R : ℕ → ℕ) (J : ℕ) (x : ℤ_[2]) :
    track R J (x + 1) = shift (track R J x) := by
  refine Prod.ext rfl (funext fun a ↦ funext fun i ↦ Fin.ext ?_)
  have h : x + 1 + (a : ℤ_[2]) = x + ((a + 1 : ℤ) : ℤ_[2]) := by
    push_cast
    ring
  rw [shift_snd, track_snd, track_snd, h]

theorem continuous_track (R : ℕ → ℕ) (J : ℕ) : Continuous (track R J) := by
  have h : Continuous fun x ↦ (track R J x).2 := by
    refine continuous_pi fun a ↦ continuous_pi fun i ↦ continuous_discrete_rng.2 fun b ↦ ?_
    have h1 : Continuous fun x : ℤ_[2] ↦ down R (x + a) 0 (J - i) i :=
      (continuous_down R 0 (J - i) i).comp (continuous_id.add continuous_const)
    have h2 : (fun x ↦ (track R J x).2 a i) ⁻¹' {b} =
        (fun x : ℤ_[2] ↦ down R (x + a) 0 (J - i) i) ⁻¹' {(b : ℕ)} :=
      Set.ext fun x ↦ Fin.ext_iff
    exact (congrArg IsOpen h2).mpr ((isOpen_discrete _).preimage h1)
  exact continuous_id.prodMk h

/-- The image of the Haar measure. -/
noncomputable def approx (R : ℕ → ℕ) (J : ℕ) : ProbabilityMeasure Track :=
  ⟨haar.map (track R J),
    Measure.isProbabilityMeasure_map (continuous_track R J).measurable.aemeasurable⟩

theorem map_shift_approx (R : ℕ → ℕ) (J : ℕ) :
    (haar.map (track R J)).map shift = haar.map (track R J) := by
  have hm := (continuous_track R J).measurable
  have h : ⇑shift ∘ track R J = track R J ∘ fun x ↦ x + 1 :=
    funext fun x ↦ (track_add_one R J x).symm
  rw [Measure.map_map shift.measurable hm, h,
    ← Measure.map_map hm (measurePreserving_add 1).measurable, (measurePreserving_add 1).map_eq]

/-! ## The limit measure -/

theorem exists_limit (R : ℕ → ℕ) : ∃ ν : ProbabilityMeasure Track,
    Tendsto (approx R) (hyperfilter ℕ : Filter ℕ) (𝓝 ν) :=
  ⟨_, ((hyperfilter ℕ).map (approx R)).le_nhds_lim⟩

section Limit

variable {R : ℕ → ℕ} {ν : ProbabilityMeasure Track}
  (hν : Tendsto (approx R) (hyperfilter ℕ : Filter ℕ) (𝓝 ν))

include hν

/-- The limit measure is invariant. -/
theorem measurePreserving_shift : MeasurePreserving shift (ν : Measure Track) ν := by
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (approx R) ν hν
    shiftHomeo.continuous
  have h2 := tendsto_nhds_unique
    (h1.congr fun J ↦ Subtype.ext (map_shift_approx R J) : Tendsto (approx R) _ _) hν
  exact ⟨shift.measurable, congrArg ProbabilityMeasure.toMeasure h2⟩

/-- A condition on finitely many digits and types that holds for all large `J` holds almost
everywhere for the limit measure. -/
theorem ae_mem_of_isClopen {P : Set Track} (hP : IsClopen P)
    (h : ∀ᶠ J in atTop, ∀ x, track R J x ∈ P) : ∀ᵐ y ∂(ν : Measure Track), y ∈ P := by
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν (E := Pᶜ)
    (by rw [hP.compl.frontier_eq, measure_empty])
  have h2 : ∀ᶠ J in (hyperfilter ℕ : Filter ℕ), 0 = (approx R J : Measure Track) Pᶜ := by
    filter_upwards [h.filter_mono Nat.hyperfilter_le_atTop] with J hJ
    have h3 : (approx R J : Measure Track) Pᶜ = haar (track R J ⁻¹' Pᶜ) :=
      Measure.map_apply (continuous_track R J).measurable hP.compl.isOpen.measurableSet
    have h4 : track R J ⁻¹' Pᶜ = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ hx (hJ x)
    rw [h3, h4, measure_empty]
  exact mem_ae_iff.2 (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2))

/-- The first rule: a type is a window, whose place depends on the type of the next level. -/
theorem ae_typ_eq_win (i : ℕ) : ∀ᵐ y ∂(ν : Measure Track),
    (y.2 0 i : ℕ) = win (R (2 ^ (i + 1) + (y.2 0 (i + 1) : ℕ))) i y.1 := by
  have h1 : Continuous fun p : ℕ × ℤ_[2] ↦ win (R (2 ^ (i + 1) + p.1)) i p.2 :=
    continuous_prod_of_discrete_left.2 fun m ↦ continuous_win (R (2 ^ (i + 1) + m)) i
  have h2 : Continuous fun y : Track ↦
      ((y.2 0 i : ℕ), win (R (2 ^ (i + 1) + (y.2 0 (i + 1) : ℕ))) i y.1) :=
    (continuous_typ 0 i).prodMk (h1.comp ((continuous_typ 0 (i + 1)).prodMk continuous_fst))
  refine ae_mem_of_isClopen hν ((isClopen_discrete {q : ℕ × ℕ | q.1 = q.2}).preimage h2) ?_
  filter_upwards [eventually_ge_atTop (i + 1)] with J hJ x
  obtain ⟨s, rfl⟩ : ∃ s, J = i + 1 + s := ⟨J - (i + 1), by omega⟩
  have e1 : i + 1 + s - i = s + 1 := by omega
  have e2 : i + 1 + s - (i + 1) = s := by omega
  have h3 : ((track R (i + 1 + s) x).2 0 i : ℕ) =
      win (R (2 ^ (i + 1) + ((track R (i + 1 + s) x).2 0 (i + 1) : ℕ))) i x := by
    rw [track_snd, track_snd, e1, e2, Int.cast_zero, add_zero, down_succ]
  exact h3

/-- The second rule: a type changes only when there is a carry. -/
theorem ae_typ_shift (hR : ∀ t, R t + t < R (t + 1)) (i : ℕ) : ∀ᵐ y ∂(ν : Measure Track),
    pos (R (2 ^ (i + 1))) y.1 + 1 < 2 ^ R (2 ^ (i + 1)) →
      ((shift y).2 0 i : ℕ) = (y.2 0 i : ℕ) := by
  have h1 : Continuous fun y : Track ↦
      (pos (R (2 ^ (i + 1))) y.1, (y.2 (0 + 1) i : ℕ), (y.2 0 i : ℕ)) :=
    ((continuous_pos _).comp continuous_fst).prodMk
      ((continuous_typ (0 + 1) i).prodMk (continuous_typ 0 i))
  refine ae_mem_of_isClopen hν ((isClopen_discrete {q : ℕ × ℕ × ℕ |
    q.1 + 1 < 2 ^ R (2 ^ (i + 1)) → q.2.1 = q.2.2}).preimage h1) (Eventually.of_forall fun J x ↦ ?_)
  have h2 : pos (R (2 ^ (i + 1))) x + 1 < 2 ^ R (2 ^ (i + 1)) →
      ((track R J x).2 (0 + 1) i : ℕ) = ((track R J x).2 0 i : ℕ) := fun h ↦ by
    have h3 := down_add hR (k := 0) (s := J - i) h
    rw [Nat.cast_one] at h3
    rw [track_snd, track_snd, zero_add, Int.cast_one, Int.cast_zero, add_zero, h3]
  exact h2

/-- The limit measure gives a transformation with types. -/
noncomputable def model (hR : ∀ t, R t + t < R (t + 1)) : TypeModel R where
  Y := Track
  ν := ν
  T := shift
  π := Prod.fst
  typ i y := y.2 0 i
  mp := measurePreserving_shift hν
  measurable_π := measurable_fst
  measurable_typ i := (continuous_typ 0 i).measurable
  π_T := shift_fst
  typ_lt i y := (y.2 0 i).isLt
  typ_eq_win := ae_all_iff.2 fun i ↦ ae_typ_eq_win hν i
  typ_T := ae_all_iff.2 fun i ↦ ae_typ_shift hν hR i

theorem model_typ_zpow (hR : ∀ t, R t + t < R (t + 1)) (i : ℕ) (a : ℤ) (y : Track) :
    (model hν hR).typ i (((model hν hR).T.toEquiv ^ a) y) = (y.2 a i : ℕ) := by
  have h : ((shift.toEquiv ^ a) y).2 0 = y.2 a := by rw [shift_zpow_snd, zero_add]
  exact congrArg (fun k : ∀ i : ℕ, Fin (2 ^ i) ↦ (k i : ℕ)) h

end Limit

/-- The `σ`-algebra is generated by the `2`-adic integer and the types. -/
theorem measurableSpace_le (m : MeasurableSpace Track)
    (h1 : @Measurable Track ℤ_[2] m _ Prod.fst)
    (h2 : ∀ (i : ℕ) (a : ℤ), @Measurable Track ℕ m _ fun y ↦ (y.2 a i : ℕ)) :
    @Prod.instMeasurableSpace ℤ_[2] (ℤ → ∀ i : ℕ, Fin (2 ^ i)) _ _ ≤ m := by
  have h3 : @Measurable Track (ℤ → ∀ i : ℕ, Fin (2 ^ i)) m _ Prod.snd := by
    refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun i ↦
      measurable_to_countable' fun b ↦ ?_
    have h4 : (fun y : Track ↦ y.2 a i) ⁻¹' {b} =
        (fun y : Track ↦ (y.2 a i : ℕ)) ⁻¹' {(b : ℕ)} := Set.ext fun y ↦ Fin.ext_iff
    have h5 := h2 i a (measurableSet_singleton (b : ℕ))
    rw [← h4] at h5
    exact h5
  exact fun s hs ↦ (h1.prodMk h3) hs

end Track

/-- **The transformation exists.**  For run lengths `2 ^ R t` with `R t + t < R (t + 1)` there is an
ergodic transformation with types. -/
theorem exists_typeModel {R : ℕ → ℕ} (hR : ∀ t, R t + t < R (t + 1)) :
    ∃ M : TypeModel R, Ergodic M.T M.ν := by
  obtain ⟨ν, hν⟩ := Track.exists_limit R
  refine ⟨Track.model hν hR, (Track.model hν hR).ergodic hR fun m h1 h2 ↦ ?_⟩
  refine Track.measurableSpace_le m h1 fun i a ↦ ?_
  have h3 : (fun y : Track ↦ (y.2 a i : ℕ)) = fun y : Track ↦
      (Track.model hν hR).typ i (((Track.model hν hR).T.toEquiv ^ a) y) :=
    funext fun y ↦ (Track.model_typ_zpow hν hR i a y).symm
  rw [h3]
  exact h2 i a

end NoQuantitativeDye
