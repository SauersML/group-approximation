import GroupApproximation.Aspherical.VoltageTransport
import GroupApproximation.Aspherical.Extension

/-!
# The complex of cliques of a finite graph is a neighbourhood retract

`isEuclideanRetract_realization`: the realization of the complex of cliques of a finite graph with
at least one vertex is a retract of an open set of `ℝ^V`, by a formula.  For `y` in `ℝ^V` let the
*defect* of `y` be the sum of the positive parts of `min (y v) (y w)` over all pairs `v ≠ w` that
are not joined.  It is zero on the complex.  Subtract the defect from all coordinates, and take
positive parts.  If the coordinates of `v` and `w` are still positive, then `min (y v) (y w)` is
greater than the defect, so `v` and `w` are joined.  So the support is a clique.  Now divide by the
sum.
-/

namespace GroupApproximation.Aspherical

open Set Topology

noncomputable section

/-- Neighbourhood retracts are invariant under homeomorphisms. -/
theorem IsEuclideanRetract.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsEuclideanRetract X) (e : X ≃ₜ Y) : IsEuclideanRetract Y := by
  obtain ⟨ι, hι, i, U, R, hU, hR, h⟩ := hX
  refine ⟨ι, hι, ⟨fun y ↦ i (e.symm y), i.continuous.comp e.symm.continuous⟩, U, fun z ↦ e (R z), hU,
    e.continuous.comp_continuousOn hR, fun y ↦ ⟨(h (e.symm y)).1, ?_⟩⟩
  change e (R (i (e.symm y))) = y
  rw [(h (e.symm y)).2, e.apply_symm_apply]

variable {V : Type} (G : SimpleGraph V)

/-! ## The defect -/

open scoped Classical in
/-- The contribution of one pair of vertices to the defect. -/
def defectTerm (y : V → ℝ) (a : V × V) : ℝ :=
  if a.1 ≠ a.2 ∧ ¬ G.Adj a.1 a.2 then max 0 (min (y a.1) (y a.2)) else 0

theorem defectTerm_of (y : V → ℝ) {a : V × V} (h : a.1 ≠ a.2 ∧ ¬ G.Adj a.1 a.2) :
    defectTerm G y a = max 0 (min (y a.1) (y a.2)) := if_pos h

theorem defectTerm_of_not (y : V → ℝ) {a : V × V} (h : ¬ (a.1 ≠ a.2 ∧ ¬ G.Adj a.1 a.2)) :
    defectTerm G y a = 0 := if_neg h

theorem defectTerm_nonneg (y : V → ℝ) (a : V × V) : 0 ≤ defectTerm G y a := by
  by_cases h : a.1 ≠ a.2 ∧ ¬ G.Adj a.1 a.2
  · rw [defectTerm_of G y h]
    exact le_max_left _ _
  · exact (defectTerm_of_not G y h).ge

theorem continuous_defectTerm (a : V × V) : Continuous fun y : V → ℝ ↦ defectTerm G y a := by
  by_cases h : a.1 ≠ a.2 ∧ ¬ G.Adj a.1 a.2
  · have h1 : Continuous fun y : V → ℝ ↦ max 0 (min (y a.1) (y a.2)) :=
      continuous_const.max ((continuous_apply a.1).min (continuous_apply a.2))
    exact h1.congr fun y ↦ (defectTerm_of G y h).symm
  · have h1 : Continuous fun _ : V → ℝ ↦ (0 : ℝ) := continuous_const
    exact h1.congr fun y ↦ (defectTerm_of_not G y h).symm

variable [Fintype V]

/-- The defect: how far the support is from a clique. -/
def defect (y : V → ℝ) : ℝ := ∑ a : V × V, defectTerm G y a

theorem continuous_defect : Continuous (defect G) :=
  continuous_finsetSum _ fun a _ ↦ continuous_defectTerm G a

theorem min_le_defect (y : V → ℝ) {v w : V} (h : v ≠ w) (h' : ¬ G.Adj v w) :
    min (y v) (y w) ≤ defect G y := by
  have h1 : defectTerm G y (v, w) = max 0 (min (y v) (y w)) := defectTerm_of G y ⟨h, h'⟩
  have h2 : defectTerm G y (v, w) ≤ defect G y :=
    Finset.single_le_sum (f := defectTerm G y) (fun a _ ↦ defectTerm_nonneg G y a)
      (Finset.mem_univ (v, w))
  rw [h1] at h2
  exact (le_max_right _ _).trans h2

theorem defect_eq_zero {y : V → ℝ} (hy : y ∈ CliqueCone G) : defect G y = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases h : a.1 ≠ a.2 ∧ ¬ G.Adj a.1 a.2
  · rw [defectTerm_of G y h]
    rcases hy.2 _ _ h.1 h.2 with e | e
    · rw [e]
      exact max_eq_left (min_le_left _ _)
    · rw [e]
      exact max_eq_left (min_le_right _ _)
  · exact defectTerm_of_not G y h

/-! ## The retraction -/

/-- Subtract the defect and take the positive part. -/
def cutDown (y : V → ℝ) (v : V) : ℝ := max 0 (y v - defect G y)

/-- The sum of the coordinates that are left. -/
def cutSum (y : V → ℝ) : ℝ := ∑ v, cutDown G y v

theorem continuous_cutDown (v : V) : Continuous fun y ↦ cutDown G y v :=
  continuous_const.max ((continuous_apply v).sub (continuous_defect G))

theorem continuous_cutSum : Continuous (cutSum G) :=
  continuous_finsetSum _ fun v _ ↦ continuous_cutDown G v

theorem cutDown_div_mem {y : V → ℝ} (h : 0 < cutSum G y) :
    (fun v ↦ cutDown G y v / cutSum G y) ∈ Realization G := by
  refine ⟨⟨fun v ↦ div_nonneg (le_max_left _ _) h.le, fun v w hne hadj ↦ ?_⟩, Set.toFinite _, ?_⟩
  · have key : ∀ u, y u ≤ defect G y → cutDown G y u / cutSum G y = 0 := fun u hu ↦ by
      have h1 : cutDown G y u = 0 := max_eq_left (sub_nonpos.2 hu)
      rw [h1, zero_div]
    exact (min_le_iff.1 (min_le_defect G y hne hadj)).imp (key v) (key w)
  · rw [finsum_eq_sum_of_fintype, ← Finset.sum_div]
    exact div_self h.ne'

theorem single_mem_realization [DecidableEq V] (v : V) :
    (Pi.single v (1 : ℝ) : V → ℝ) ∈ Realization G := by
  have h1 : (Pi.single v (1 : ℝ) : V → ℝ) v = 1 := by rw [Pi.single_eq_same]
  have h0 : ∀ w, w ≠ v → (Pi.single v (1 : ℝ) : V → ℝ) w = 0 := fun w h ↦ by
    rw [Pi.single_apply, if_neg h]
  refine ⟨⟨fun w ↦ ?_, fun a b hab _ ↦ ?_⟩, Set.toFinite _, ?_⟩
  · by_cases h : w = v
    · rw [h, h1]
      exact zero_le_one
    · exact (h0 w h).ge
  · by_cases h : a = v
    · exact Or.inr (h0 b fun e ↦ hab (h.trans e.symm))
    · exact Or.inl (h0 a h)
  · rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_eq_single v (fun w _ h ↦ h0 w h)
      fun h ↦ absurd (Finset.mem_univ v) h).trans h1

theorem nonempty_realization [Nonempty V] : Nonempty (Realization G) := by
  classical
  exact ⟨⟨_, single_mem_realization G (Classical.arbitrary V)⟩⟩

open scoped Classical in
/-- The retraction, with a constant value where the sum is zero. -/
def cliqueRetraction [Nonempty V] (y : V → ℝ) : Realization G :=
  if h : 0 < cutSum G y then ⟨_, cutDown_div_mem G h⟩ else (nonempty_realization G).some

theorem cliqueRetraction_of [Nonempty V] {y : V → ℝ} (h : 0 < cutSum G y) :
    cliqueRetraction G y = ⟨_, cutDown_div_mem G h⟩ := dif_pos h

/-- **The complex of cliques of a finite graph with at least one vertex is a neighbourhood retract.** -/
theorem isEuclideanRetract_realization [Nonempty V] : IsEuclideanRetract (Realization G) := by
  refine ⟨V, inferInstance, ⟨Subtype.val, continuous_subtype_val⟩, {y | 0 < cutSum G y},
    cliqueRetraction G, isOpen_lt continuous_const (continuous_cutSum G), ?_, fun x ↦ ?_⟩
  · have h0 : Continuous fun y : {y : V → ℝ | 0 < cutSum G y} ↦
        fun v ↦ cutDown G y.1 v / cutSum G y.1 :=
      continuous_pi fun v ↦ ((continuous_cutDown G v).comp continuous_subtype_val).div
        ((continuous_cutSum G).comp continuous_subtype_val) fun y ↦
          (show 0 < cutSum G y.1 from y.2).ne'
    have h1 : Continuous fun y : {y : V → ℝ | 0 < cutSum G y} ↦
        (⟨_, cutDown_div_mem G y.2⟩ : Realization G) := h0.subtype_mk _
    exact continuousOn_iff_continuous_restrict.2 (h1.congr fun y ↦ (cliqueRetraction_of G y.2).symm)
  · have h1 : ∀ v, cutDown G x.1 v = x.1 v := fun v ↦ by
      unfold cutDown
      rw [defect_eq_zero G x.2.1, sub_zero]
      exact max_eq_right (x.2.1.1 v)
    have h2 : cutSum G x.1 = 1 :=
      (Finset.sum_congr rfl fun v _ ↦ h1 v).trans
        ((finsum_eq_sum_of_fintype _).symm.trans x.2.2.2)
    have h3 : 0 < cutSum G x.1 := by
      rw [h2]
      exact one_pos
    refine ⟨h3, (cliqueRetraction_of G h3).trans (Subtype.ext (funext fun v ↦ ?_))⟩
    change cutDown G x.1 v / cutSum G x.1 = x.1 v
    rw [h1, h2, div_one]

/-! ## Compactness -/

theorem isCompact_realization : IsCompact (Realization G) := by
  have h1 : Realization G = Icc (0 : V → ℝ) 1 ∩
      ((⋂ (v) (w) (_ : v ≠ w) (_ : ¬ G.Adj v w), {x : V → ℝ | x v = 0 ∨ x w = 0}) ∩
        {x | ∑ v, x v = 1}) := by
    ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h3⟩
      have h4 : ∑ v, x v = 1 := (finsum_eq_sum_of_fintype _).symm.trans h3
      refine ⟨⟨h1, fun v ↦ ?_⟩, ?_, h4⟩
      · exact (Finset.single_le_sum (f := x) (fun w _ ↦ h1 w) (Finset.mem_univ v)).trans_eq h4
      · simp only [mem_iInter]
        exact h2
    · rintro ⟨⟨h1, -⟩, h2, h3⟩
      simp only [mem_iInter] at h2
      exact ⟨⟨h1, h2⟩, Set.toFinite _, (finsum_eq_sum_of_fintype _).trans h3⟩
  rw [h1]
  refine isCompact_Icc.inter_right (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ (isClosed_eq (continuous_apply v) continuous_const).union
        (isClosed_eq (continuous_apply w) continuous_const)
  · exact isClosed_eq (continuous_finsetSum _ fun v _ ↦ continuous_apply v) continuous_const

end

end GroupApproximation.Aspherical
