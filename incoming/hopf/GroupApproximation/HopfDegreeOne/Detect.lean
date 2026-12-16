import GroupApproximation.HopfDegreeOne.Complex

/-!
# A loop in the complex of a presentation that is not contractible

Let `φ` map the letters of a presentation to a group `Q` so that every relator goes to `1`, and let
`w` be a word that does not go to `1`.  Then the loop of `w` in the complex `PC rel` is not
homotopic to the constant loop: `PC.wordPath_not_homotopic_refl`.  For a single letter this is
`PC.loop_not_homotopic_refl`.

The proof needs a space with fundamental group `Q`.  Let `StepFun Q` be the set of all functions
from `[0, 1)` to `Q`; the distance of two functions is the Lebesgue outer measure of the set where
they differ.  No measurability is needed.

* `StepFun Q` is contractible: replace a function by `1` on `[0, s)`, for `s` from `0` to `1`.
* `Q` acts by multiplication of the values.  For `q ≠ 1` the functions `q • f` and `f` differ
  everywhere, so their distance is `1`, and a ball of radius `1 / 2` does not meet its translates.

So the quotient `Detect.Cls Q` is covered by the contractible space `StepFun Q`, with group `Q`.  A
path in it is lifted by `Detect.Lifts`: the loop of `q` lifts to a path from the constant function
`a` to the constant function `a * q`.  Hence the loop of a word lifts to a path from `1` to the
value of the word, and it is contractible exactly if this value is `1`.

Functions of this kind go back to Hartman and Mycielski.
-/

namespace GroupApproximation.HopfDegreeOne

open Topology MeasureTheory
open scoped unitInterval ENNReal NNReal

noncomputable section

namespace Detect

/-! ## Functions on `[0, 1)` and their distance -/

/-- All functions from `[0, 1)` to `Q`. -/
def StepFun (Q : Type*) : Type _ := Set.Ico (0 : ℝ) 1 → Q

section Metric

variable {Q : Type*}

/-- The set where two functions differ. -/
def differ (f g : StepFun Q) : Set ℝ :=
  {x | ∃ h : x ∈ Set.Ico (0 : ℝ) 1, f ⟨x, h⟩ ≠ g ⟨x, h⟩}

theorem differ_self (f : StepFun Q) : differ f f = ∅ :=
  Set.subset_empty_iff.mp fun _ ⟨_, hn⟩ ↦ (hn rfl).elim

theorem differ_comm (f g : StepFun Q) : differ f g = differ g f :=
  Set.ext fun _ ↦ ⟨fun ⟨h, hn⟩ ↦ ⟨h, hn.symm⟩, fun ⟨h, hn⟩ ↦ ⟨h, hn.symm⟩⟩

theorem differ_triangle (f g h : StepFun Q) : differ f h ⊆ differ f g ∪ differ g h := by
  rintro x ⟨hx, hn⟩
  by_cases h1 : f ⟨x, hx⟩ = g ⟨x, hx⟩
  · exact Or.inr ⟨hx, fun h2 ↦ hn (h1.trans h2)⟩
  · exact Or.inl ⟨hx, h1⟩

/-- The distance is the outer measure of the set where the functions differ. -/
instance : PseudoEMetricSpace (StepFun Q) where
  edist f g := volume (differ f g)
  edist_self f := by
    change volume (differ f f) = 0
    rw [differ_self, measure_empty]
  edist_comm f g := by
    change volume (differ f g) = volume (differ g f)
    rw [differ_comm f g]
  edist_triangle f g h := by
    change volume (differ f h) ≤ volume (differ f g) + volume (differ g h)
    exact (measure_mono (differ_triangle f g h)).trans (measure_union_le _ _)

theorem edist_def (f g : StepFun Q) : edist f g = volume (differ f g) := rfl

/-- The function `f` on `[0, t)` and `g` on `[t, 1)`. -/
def cut (t : ℝ) (f g : StepFun Q) : StepFun Q := fun x ↦ if (x : ℝ) < t then f x else g x

theorem cut_of_lt {t : ℝ} (f g : StepFun Q) {x : Set.Ico (0 : ℝ) 1} (h : (x : ℝ) < t) :
    cut t f g x = f x := if_pos h

theorem cut_of_le {t : ℝ} (f g : StepFun Q) {x : Set.Ico (0 : ℝ) 1} (h : t ≤ (x : ℝ)) :
    cut t f g x = g x := if_neg (not_lt.mpr h)

theorem cut_zero (f g : StepFun Q) : cut 0 f g = g := funext fun x ↦ cut_of_le f g x.2.1

theorem cut_one (f g : StepFun Q) : cut 1 f g = f := funext fun x ↦ cut_of_lt f g x.2.2

theorem differ_cut (s t : ℝ) (f f' g g' : StepFun Q) :
    differ (cut s f g) (cut t f' g') ⊆
      (differ f f' ∪ differ g g') ∪ Set.Ico (min s t) (max s t) := by
  rintro x ⟨hx, hn⟩
  let z : Set.Ico (0 : ℝ) 1 := ⟨x, hx⟩
  rcases lt_or_ge x s with hs | hs <;> rcases lt_or_ge x t with ht | ht
  · refine Or.inl (Or.inl ⟨hx, fun h ↦ hn ?_⟩)
    exact (cut_of_lt f g (x := z) hs).trans (h.trans (cut_of_lt f' g' (x := z) ht).symm)
  · exact Or.inr ⟨(min_le_right s t).trans ht, hs.trans_le (le_max_left s t)⟩
  · exact Or.inr ⟨(min_le_left s t).trans hs, ht.trans_le (le_max_right s t)⟩
  · refine Or.inl (Or.inr ⟨hx, fun h ↦ hn ?_⟩)
    exact (cut_of_le f g (x := z) hs).trans (h.trans (cut_of_le f' g' (x := z) ht).symm)

theorem volume_Ico_min_max (s t : ℝ) : volume (Set.Ico (min s t) (max s t)) = edist s t := by
  rcases le_total s t with h | h
  · rw [min_eq_left h, max_eq_right h, Real.volume_Ico, edist_dist, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [min_eq_right h, max_eq_left h, Real.volume_Ico, edist_dist, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr h)]

theorem edist_cut_le (s t : ℝ) (f f' g g' : StepFun Q) :
    edist (cut s f g) (cut t f' g') ≤ edist f f' + edist g g' + edist s t := by
  rw [← volume_Ico_min_max s t]
  exact (measure_mono (differ_cut s t f f' g g')).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))

/-- Cutting is continuous in the place of the cut and in the second function. -/
theorem continuous_cut (f : StepFun Q) :
    Continuous fun p : I × StepFun Q ↦ cut (p.1 : ℝ) f p.2 := by
  refine LipschitzWith.continuous (K := 2) fun p q ↦ ?_
  have h1 : edist p.2 q.2 ≤ edist p q := le_max_right _ _
  have h2 : edist (p.1 : ℝ) (q.1 : ℝ) ≤ edist p q := le_max_left (edist p.1 q.1) _
  calc edist (cut (p.1 : ℝ) f p.2) (cut (q.1 : ℝ) f q.2)
      ≤ edist f f + edist p.2 q.2 + edist (p.1 : ℝ) (q.1 : ℝ) := edist_cut_le _ _ _ _ _ _
    _ = edist p.2 q.2 + edist (p.1 : ℝ) (q.1 : ℝ) := by rw [edist_self f, zero_add]
    _ ≤ edist p q + edist p q := add_le_add h1 h2
    _ = ((2 : ℝ≥0) : ℝ≥0∞) * edist p q := by rw [ENNReal.coe_ofNat, two_mul]

/-- The constant function. -/
def cst (a : Q) : StepFun Q := fun _ ↦ a

theorem cst_injective : Function.Injective (cst : Q → StepFun Q) := fun _ _ h ↦ by
  have h1 := congrArg (fun f : StepFun Q ↦ f ⟨0, le_rfl, one_pos⟩) h
  exact h1

/-- The path from the constant function `a` to the constant function `b`. -/
def step (a b : Q) : Path (cst a) (cst b) where
  toFun t := cut (t : ℝ) (cst b) (cst a)
  continuous_toFun := (continuous_cut (cst b)).comp (continuous_id.prodMk continuous_const)
  source' := cut_zero _ _
  target' := cut_one _ _

end Metric

/-! ## The action of the group -/

section Action

variable {Q : Type*} [Group Q]

/-- The group multiplies the values from the left. -/
instance : MulAction Q (StepFun Q) where
  smul q f := fun x ↦ q * f x
  one_smul f := funext fun x ↦ one_mul (f x)
  mul_smul p q f := funext fun x ↦ mul_assoc p q (f x)

theorem smul_apply (q : Q) (f : StepFun Q) (x : Set.Ico (0 : ℝ) 1) : (q • f) x = q * f x := rfl

theorem differ_smul (q : Q) (f g : StepFun Q) : differ (q • f) (q • g) = differ f g :=
  Set.ext fun x ↦
    ⟨fun ⟨h, hn⟩ ↦ ⟨h, fun e ↦ hn (congrArg (fun a ↦ q * a) e)⟩,
      fun ⟨h, hn⟩ ↦ ⟨h, fun e ↦
        hn (mul_left_cancel (show q * f ⟨x, h⟩ = q * g ⟨x, h⟩ from e))⟩⟩

theorem edist_smul_smul (q : Q) (f g : StepFun Q) : edist (q • f) (q • g) = edist f g := by
  rw [edist_def, edist_def, differ_smul]

instance : ContinuousConstSMul Q (StepFun Q) :=
  ⟨fun q ↦ LipschitzWith.continuous (f := fun f : StepFun Q ↦ q • f)
    (LipschitzWith.of_edist_le fun f g ↦ (edist_smul_smul q f g).le)⟩

/-- A function and its translate by `q ≠ 1` differ everywhere. -/
theorem edist_smul_self {q : Q} (hq : q ≠ 1) (f : StepFun Q) : edist (q • f) f = 1 := by
  have h1 : differ (q • f) f = Set.Ico 0 1 := Set.ext fun x ↦
    ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun e ↦ hq (mul_right_cancel
      (show q * f ⟨x, h⟩ = 1 * f ⟨x, h⟩ from e.trans (one_mul (f ⟨x, h⟩)).symm))⟩⟩
  rw [edist_def, h1, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

theorem cst_eq_smul (a : Q) : cst a = a • (cst 1 : StepFun Q) :=
  funext fun _ ↦ (mul_one a).symm

theorem cut_cst_mul (a q : Q) (t : ℝ) :
    cut t (cst (a * q)) (cst a) = a • cut t (cst q) (cst 1) := by
  funext x
  rw [smul_apply]
  rcases lt_or_ge (x : ℝ) t with h | h
  · rw [cut_of_lt _ _ h, cut_of_lt _ _ h]
    rfl
  · rw [cut_of_le _ _ h, cut_of_le _ _ h]
    exact (mul_one a).symm

/-- Replace a function by `1` on `[0, s)`. -/
instance : ContractibleSpace (StepFun Q) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨cst 1, ⟨
    { toFun := fun p ↦ cut (p.1 : ℝ) (cst 1) p.2
      continuous_toFun := continuous_cut (cst 1)
      map_zero_left := fun f ↦ cut_zero (cst 1) f
      map_one_left := fun f ↦ cut_one (cst 1) f }⟩⟩

end Action

/-! ## The quotient and its covering -/

section Covering

variable (Q : Type*) [Group Q]

/-- The quotient of the space of functions by the group: a space with fundamental group `Q`. -/
abbrev Cls : Type _ := Quotient (MulAction.orbitRel Q (StepFun Q))

variable {Q}

/-- The projection to the quotient. -/
def proj (f : StepFun Q) : Cls Q := Quotient.mk (MulAction.orbitRel Q (StepFun Q)) f

theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap (proj : StepFun Q → Cls Q) Q where
  toIsQuotientMap := isQuotientMap_quot_mk
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := Quotient.eq.trans MulAction.orbitRel_apply
  disjoint e := by
    have ho : IsOpen {f : StepFun Q | edist f e < 1 / 2} :=
      isOpen_lt (continuous_id.edist continuous_const) continuous_const
    refine ⟨_, ho.mem_nhds ?_, ?_⟩
    · change edist e e < 1 / 2
      rw [edist_self]
      exact ENNReal.half_pos one_ne_zero
    · rintro q ⟨_, ⟨f, hf, rfl⟩, hqf⟩
      by_contra hq
      have hf' : edist e f < 1 / 2 := by
        rw [edist_comm]
        exact hf
      have h1 : edist (q • f) f < 1 := calc
        edist (q • f) f ≤ edist (q • f) e + edist e f := edist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := ENNReal.add_lt_add hqf hf'
        _ = 1 := ENNReal.add_halves 1
      exact h1.ne (edist_smul_self hq f)

theorem isCoveringMap_proj : IsCoveringMap (proj : StepFun Q → Cls Q) :=
  isQuotientCoveringMap_proj.isCoveringMap

theorem proj_smul (q : Q) (f : StepFun Q) : proj (q • f) = proj f :=
  isQuotientCoveringMap_proj.map_smul q

variable (Q) in
/-- The base point. -/
def base : Cls Q := proj (cst 1)

theorem proj_cst (a : Q) : proj (cst a) = base Q :=
  (congrArg proj (cst_eq_smul a)).trans (proj_smul a (cst 1))

/-- The loop of an element of the group. -/
def loopOf (q : Q) : Path (base Q) (base Q) where
  toFun t := proj (cut (t : ℝ) (cst q) (cst 1))
  continuous_toFun := isCoveringMap_proj.continuous.comp (step 1 q).continuous
  source' := congrArg proj (cut_zero _ _)
  target' := (congrArg proj (cut_one _ _)).trans (proj_cst q)

/-- The loop `γ` has a lift from the constant function `a` to the constant function `b`. -/
def Lifts (a b : Q) (γ : Path (base Q) (base Q)) : Prop :=
  ∃ Γ : Path (cst a) (cst b), ∀ t, proj (Γ t) = γ t

theorem Lifts.refl (a : Q) : Lifts a a (Path.refl (base Q)) :=
  ⟨Path.refl _, fun _ ↦ proj_cst a⟩

theorem Lifts.symm {a b : Q} {γ : Path (base Q) (base Q)} (h : Lifts a b γ) :
    Lifts b a γ.symm := by
  obtain ⟨Γ, hΓ⟩ := h
  exact ⟨Γ.symm, fun t ↦ hΓ (σ t)⟩

theorem Lifts.trans {a b c : Q} {γ γ' : Path (base Q) (base Q)} (h : Lifts a b γ)
    (h' : Lifts b c γ') : Lifts a c (γ.trans γ') := by
  obtain ⟨Γ, hΓ⟩ := h
  obtain ⟨Γ', hΓ'⟩ := h'
  refine ⟨Γ.trans Γ', fun t ↦ ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hΓ _
  · exact hΓ' _

theorem lifts_loopOf (a q : Q) : Lifts a (a * q) (loopOf q) := by
  refine ⟨step a (a * q), fun t ↦ ?_⟩
  change proj (cut (t : ℝ) (cst (a * q)) (cst a)) = proj (cut (t : ℝ) (cst q) (cst 1))
  rw [cut_cst_mul, proj_smul]

/-- A loop with a closed lift is contractible, because the covering space is. -/
theorem Lifts.homotopic_refl {a : Q} {γ : Path (base Q) (base Q)} (h : Lifts a a γ) :
    γ.Homotopic (Path.refl (base Q)) := by
  obtain ⟨Γ, hΓ⟩ := h
  have e1 : ContinuousMap.comp ⟨proj, isCoveringMap_proj.continuous⟩ Γ.toContinuousMap =
      γ.toContinuousMap := ContinuousMap.ext hΓ
  have e2 : ContinuousMap.comp ⟨proj, isCoveringMap_proj.continuous⟩
      (Path.refl (cst a)).toContinuousMap = (Path.refl (base Q)).toContinuousMap :=
    ContinuousMap.ext fun _ ↦ proj_cst a
  have h1 : Γ.toContinuousMap.HomotopicRel (Path.refl (cst a)).toContinuousMap {0, 1} :=
    SimplyConnectedSpace.paths_homotopic Γ (Path.refl _)
  have h2 := (isCoveringMap_proj.homotopicRel_iff_comp ⟨0, Or.inl rfl, Γ.source⟩).mp h1
  rw [e1, e2] at h2
  exact h2

/-- A contractible loop has only closed lifts. -/
theorem Lifts.eq_of_homotopic {a b : Q} {γ : Path (base Q) (base Q)} (h : Lifts a b γ)
    (hγ : γ.Homotopic (Path.refl (base Q))) : a = b := by
  obtain ⟨Γ, hΓ⟩ := h
  have e1 : ContinuousMap.comp ⟨proj, isCoveringMap_proj.continuous⟩ Γ.toContinuousMap =
      γ.toContinuousMap := ContinuousMap.ext hΓ
  have e2 : ContinuousMap.comp ⟨proj, isCoveringMap_proj.continuous⟩
      (Path.refl (cst a)).toContinuousMap = (Path.refl (base Q)).toContinuousMap :=
    ContinuousMap.ext fun _ ↦ proj_cst a
  have h1 : (ContinuousMap.comp ⟨proj, isCoveringMap_proj.continuous⟩
      Γ.toContinuousMap).HomotopicRel (ContinuousMap.comp
        ⟨proj, isCoveringMap_proj.continuous⟩ (Path.refl (cst a)).toContinuousMap) {0, 1} := by
    rw [e1, e2]
    exact hγ
  have h2 := (isCoveringMap_proj.homotopicRel_iff_comp ⟨0, Or.inl rfl, Γ.source⟩).mpr h1
  have h3 : Γ 1 = cst a := h2.fst_eq_snd (x := 1) (Or.inr rfl)
  rw [Γ.target] at h3
  exact (cst_injective h3).symm

end Covering

/-! ## Words -/

section Words

variable {S Q : Type*} [Group Q] (φ : S → Q)

/-- The value of a letter with its sign. -/
def letterVal (a : S × Bool) : Q := cond a.2 (φ a.1) (φ a.1)⁻¹

/-- The loops of the letters. -/
def gens (s : S) : Path (base Q) (base Q) := loopOf (φ s)

theorem lifts_letterPath (a : Q) (l : S × Bool) :
    Lifts a (a * letterVal φ l) (letterPath (gens φ) l) := by
  obtain ⟨s, _ | _⟩ := l
  · have h := (lifts_loopOf (a * (φ s)⁻¹) (φ s)).symm
    rw [inv_mul_cancel_right] at h
    exact h
  · exact lifts_loopOf a (φ s)

/-- The loop of a word lifts to a path from `a` to `a` times the value of the word. -/
theorem lifts_wordPath (w : List (S × Bool)) (a : Q) :
    Lifts a (a * (w.map (letterVal φ)).prod) (wordPath (gens φ) w) := by
  induction w generalizing a with
  | nil =>
    rw [List.map_nil, List.prod_nil, mul_one]
    exact Lifts.refl a
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    exact (lifts_letterPath φ a l).trans (ih _)

theorem lift_mk_eq (w : List (S × Bool)) :
    FreeGroup.lift φ (FreeGroup.mk w) = (w.map (letterVal φ)).prod := FreeGroup.lift_mk

theorem lifts_wordPath_one (w : List (S × Bool)) :
    Lifts 1 (FreeGroup.lift φ (FreeGroup.mk w)) (wordPath (gens φ) w) := by
  have h := lifts_wordPath φ w 1
  rw [← lift_mk_eq φ w, one_mul] at h
  exact h

end Words

end Detect

/-! ## The theorem -/

namespace PC

open Detect

variable {S R Q : Type*} [Group Q] {rel : R → List (S × Bool)}

/-- **Detection.**  If `φ` takes every relator to `1` and the word `w` not to `1`, then the loop of
`w` in the complex of the presentation is not contractible. -/
theorem wordPath_not_homotopic_refl (φ : S → Q)
    (hrel : ∀ r, FreeGroup.lift φ (FreeGroup.mk (rel r)) = 1) {w : List (S × Bool)}
    (hw : FreeGroup.lift φ (FreeGroup.mk w) ≠ 1) :
    ¬ (wordPath (loop rel) w).Homotopic (Path.refl (pt rel)) := by
  intro h
  have hd : ∀ r, (wordPath (gens φ) (rel r)).Homotopic (Path.refl (base Q)) := fun r ↦ by
    have h1 := lifts_wordPath_one φ (rel r)
    rw [hrel] at h1
    exact h1.homotopic_refl
  let F : C(PC rel, Cls Q) := out (gens φ) fun r ↦ pathOfHomotopy (hd r).some
  have e : ((wordPath (loop rel) w).map F.continuous : Path (base Q) (base Q)) =
      wordPath (gens φ) w :=
    Path.ext (funext fun t ↦ out_wordPath (gens φ) (fun r ↦ pathOfHomotopy (hd r).some) w t)
  have h2 : (wordPath (gens φ) w).Homotopic (Path.refl (base Q)) :=
    (congrArg (fun p : Path (base Q) (base Q) ↦ p.Homotopic (Path.refl (base Q))) e).mp (h.map F)
  exact hw ((lifts_wordPath_one φ w).eq_of_homotopic h2).symm

/-- The case of one letter. -/
theorem loop_not_homotopic_refl (φ : S → Q)
    (hrel : ∀ r, FreeGroup.lift φ (FreeGroup.mk (rel r)) = 1) {s : S} (hs : φ s ≠ 1) :
    ¬ (loop rel s).Homotopic (Path.refl (pt rel)) := by
  intro h
  have hw : FreeGroup.lift φ (FreeGroup.mk [(s, true)]) ≠ 1 := by
    rw [lift_mk_eq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact hs
  have h1 : (wordPath (loop rel) [(s, true)]).Homotopic (loop rel s) :=
    ⟨Path.Homotopy.transRefl (loop rel s)⟩
  exact wordPath_not_homotopic_refl φ hrel hw (h1.trans h)

end PC

end

end GroupApproximation.HopfDegreeOne
