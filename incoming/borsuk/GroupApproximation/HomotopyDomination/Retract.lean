import GroupApproximation.HomotopyDomination.Statement
import GroupApproximation.HopfDegreeOne.Basic

/-!
# Finite complexes are compact ANRs

`L.space` is the set of all `x : V → ℝ` with values in `[0, 1]` and largest value `1` that are
positive on a face only.  For any `x : V → ℝ` let `x⁺` be the positive part, `height x` the largest
value of `x⁺`, and `defect L x` the smallest number `d` such that `x⁺ ≤ d` outside some face.  Then
`(x⁺ - d)⁺ / (height x - d)` lies in `L.space` if `d < height x`, and it is `x` if `x` was in
`L.space`.  So `L.space` is a retract of the open set `{defect L x < height x}`
(`FinRetract.retr`), and Tietze's extension theorem for maps to `V → ℝ` gives the rest
(`isCompactANR_space`).
-/

namespace GroupApproximation.HomotopyDomination

open Topology HopfDegreeOne
open scoped NNReal

namespace FinRetract

variable {V : Type} [Fintype V] (L : FinComplex V)

/-! ## The height and the defect -/

/-- The largest value of the positive part. -/
noncomputable def height (x : V → ℝ) : ℝ≥0 := Finset.univ.sup fun v ↦ (x v).toNNReal

open Classical in
/-- The largest value of the positive part outside `s`. -/
noncomputable def outer (s : Finset V) (x : V → ℝ) : ℝ≥0 :=
  (Finset.univ.filter fun v ↦ v ∉ s).sup fun v ↦ (x v).toNNReal

open Classical in
/-- All faces, and the empty set. -/
noncomputable def faces : Finset (Finset V) := Finset.univ.filter fun s ↦ s ∈ L.faces ∨ s = ∅

theorem mem_faces {s : Finset V} : s ∈ faces L ↔ s ∈ L.faces ∨ s = ∅ := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ s))

theorem faces_nonempty : (faces L).Nonempty := ⟨∅, (mem_faces L).mpr (Or.inr rfl)⟩

/-- The smallest number that bounds the positive part outside some face. -/
noncomputable def defect (x : V → ℝ) : ℝ≥0 :=
  (faces L).inf' (faces_nonempty L) fun s ↦ outer s x

theorem le_height (x : V → ℝ) (v : V) : (x v).toNNReal ≤ height x :=
  Finset.le_sup (f := fun v ↦ (x v).toNNReal) (Finset.mem_univ v)

theorem le_outer {s : Finset V} (x : V → ℝ) {v : V} (hv : v ∉ s) :
    (x v).toNNReal ≤ outer s x := by
  classical
  exact Finset.le_sup (f := fun v ↦ (x v).toNNReal)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)

theorem continuous_coord (v : V) : Continuous fun x : V → ℝ ↦ (x v).toNNReal :=
  continuous_real_toNNReal.comp (continuous_apply v)

theorem continuous_height : Continuous (height : (V → ℝ) → ℝ≥0) :=
  Continuous.finset_sup_apply (f := fun (v : V) (x : V → ℝ) ↦ (x v).toNNReal)
    fun v _ ↦ continuous_coord v

theorem continuous_outer (s : Finset V) : Continuous (outer s) :=
  Continuous.finset_sup_apply (f := fun (v : V) (x : V → ℝ) ↦ (x v).toNNReal)
    fun v _ ↦ continuous_coord v

theorem continuous_defect : Continuous (defect L) :=
  Continuous.finset_inf'_apply (f := fun (s : Finset V) (x : V → ℝ) ↦ outer s x)
    (faces_nonempty L) fun s _ ↦ continuous_outer s

/-! ## The retraction -/

/-- The value at `v` of the image of `x`. -/
noncomputable def value (x : V → ℝ) (v : V) : ℝ≥0 :=
  ((x v).toNNReal - defect L x) / (height x - defect L x)

theorem value_mem {x : V → ℝ} (hx : defect L x < height x) :
    (fun v ↦ (value L x v : ℝ)) ∈ L.space := by
  have hpos : 0 < height x - defect L x := tsub_pos_of_lt hx
  have hle : ∀ v, value L x v ≤ 1 := fun v ↦
    div_le_one_of_le₀ (tsub_le_tsub_right (le_height x v) _) hpos.le
  obtain ⟨v₀, hv₀⟩ : ∃ v, height x = (x v).toNNReal := by
    have hx' : defect L x < Finset.univ.sup fun v ↦ (x v).toNNReal := hx
    obtain ⟨w, hw, -⟩ := Finset.lt_sup_iff.mp hx'
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨w, hw⟩ fun v ↦ (x v).toNNReal
    exact ⟨v, hv⟩
  have h1 : value L x v₀ = 1 := by
    unfold value
    rw [← hv₀]
    exact div_self hpos.ne'
  obtain ⟨s, hs, hsd⟩ := Finset.exists_mem_eq_inf' (faces_nonempty L) fun s ↦ outer s x
  have hsd' : defect L x = outer s x := hsd
  have h2 : ∀ v, 0 < value L x v → v ∈ s := by
    intro v hv
    by_contra hvs
    have h3 : (x v).toNNReal ≤ defect L x := (le_outer x hvs).trans_eq hsd'.symm
    have h4 : value L x v = 0 := by
      unfold value
      rw [tsub_eq_zero_of_le h3, zero_div]
    exact hv.ne' h4
  have h5 : s ∈ L.faces := by
    rcases (mem_faces L).mp hs with h | h
    · exact h
    · have h6 : v₀ ∈ s := h2 v₀ (by rw [h1]; exact one_pos)
      rw [h] at h6
      exact absurd h6 (Finset.notMem_empty v₀)
  change (∀ v, 0 ≤ (value L x v : ℝ) ∧ (value L x v : ℝ) ≤ 1) ∧ (∃ v, (value L x v : ℝ) = 1) ∧
    ∃ s ∈ L.faces, ∀ v, 0 < (value L x v : ℝ) → v ∈ s
  exact ⟨fun v ↦ ⟨(value L x v).coe_nonneg, NNReal.coe_le_one.mpr (hle v)⟩,
    ⟨v₀, NNReal.coe_eq_one.mpr h1⟩, s, h5, fun v hv ↦ h2 v (NNReal.coe_pos.mp hv)⟩

theorem value_eq {x : V → ℝ} (h0 : ∀ v, 0 ≤ x v) (hd : defect L x = 0) (hh : height x = 1)
    (v : V) : (value L x v : ℝ) = x v := by
  unfold value
  rw [hd, hh, tsub_zero, tsub_zero, div_one, Real.coe_toNNReal _ (h0 v)]

theorem defect_eq_zero {x : V → ℝ} (hx : x ∈ L.space) : defect L x = 0 := by
  classical
  obtain ⟨-, -, s, hs, hsx⟩ := hx
  refine nonpos_iff_eq_zero.mp ?_
  have h1 : defect L x ≤ outer s x :=
    Finset.inf'_le (fun s ↦ outer s x) ((mem_faces L).mpr (Or.inl hs))
  refine h1.trans (Finset.sup_le fun v hv ↦ ?_)
  have h2 : ¬ 0 < x v := fun h ↦ (Finset.mem_filter.mp hv).2 (hsx v h)
  exact (Real.toNNReal_of_nonpos (not_lt.mp h2)).le

theorem height_eq_one {x : V → ℝ} (hx : x ∈ L.space) : height x = 1 := by
  obtain ⟨h0, ⟨v, hv⟩, -⟩ := hx
  refine le_antisymm (Finset.sup_le fun w _ ↦ Real.toNNReal_le_one.mpr (h0 w).2) ?_
  have h1 := le_height x v
  rwa [hv, Real.toNNReal_one] at h1

/-- The retraction of an open set of `V → ℝ` onto the complex. -/
noncomputable def retr : C({x : V → ℝ // defect L x < height x}, L.space) where
  toFun x := ⟨fun v ↦ (value L x.1 v : ℝ), value_mem L x.2⟩
  continuous_toFun := by
    have h : ∀ v, Continuous fun x : {x : V → ℝ // defect L x < height x} ↦ value L x.1 v := by
      intro v
      change Continuous fun x : {x : V → ℝ // defect L x < height x} ↦
        ((x.1 v).toNNReal - defect L x.1) / (height x.1 - defect L x.1)
      have h1 := (continuous_defect L).comp
        (continuous_subtype_val (p := fun x : V → ℝ ↦ defect L x < height x))
      exact (((continuous_coord v).comp continuous_subtype_val).sub h1).div
        ((continuous_height.comp continuous_subtype_val).sub h1)
        fun x ↦ (tsub_pos_of_lt x.2).ne'
    exact (continuous_pi fun v ↦ NNReal.continuous_coe.comp (h v)).subtype_mk _

/-! ## Compactness -/

theorem isCompact_space : IsCompact L.space := by
  have h : L.space = Set.Icc 0 1 ∩ ({x | defect L x = 0} ∩ {x | height x = 1}) := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨fun v ↦ (hx.1 v).1, fun v ↦ (hx.1 v).2⟩, defect_eq_zero L hx, height_eq_one L hx⟩
    · rintro ⟨⟨h0, -⟩, hd, hh⟩
      have hd' : defect L x = 0 := hd
      have hh' : height x = 1 := hh
      have h1 : defect L x < height x := by
        rw [hd', hh']
        exact one_pos
      have h2 : (fun v ↦ (value L x v : ℝ)) = x := funext (value_eq L h0 hd' hh')
      have h3 := value_mem L h1
      rwa [h2] at h3
  rw [h]
  exact isCompact_Icc.inter_right ((isClosed_eq (continuous_defect L) continuous_const).inter
    (isClosed_eq continuous_height continuous_const))

end FinRetract

open FinRetract in
/-- **A finite complex is a compact ANR.** -/
theorem isCompactANR_space {V : Type} [Fintype V] (L : FinComplex V) :
    IsCompactANR L.space where
  compact := isCompact_iff_compactSpace.mp (isCompact_space L)
  metrizable := inferInstance
  retract := by
    intro Z _ _ i hi
    letI := TopologicalSpace.metrizableSpaceMetric Z
    let f : C(L.space, V → ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨g, hg⟩ := f.exists_extension' hi
    have hgi : ∀ x : L.space, g (i x) = x.1 := fun x ↦ congrFun hg x
    refine ⟨{z | defect L (g z) < height (g z)},
      (retr L).comp ⟨fun z ↦ ⟨g z.1, z.2⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩,
      isOpen_lt ((continuous_defect L).comp g.continuous) (continuous_height.comp g.continuous),
      ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      change defect L (g (i x)) < height (g (i x))
      rw [hgi, defect_eq_zero L x.2, height_eq_one L x.2]
      exact one_pos
    · intro x h
      refine Subtype.ext (funext fun v ↦ ?_)
      change (value L (g (i x)) v : ℝ) = x.1 v
      rw [hgi]
      exact value_eq L (fun v ↦ (x.2.1 v).1) (defect_eq_zero L x.2) (height_eq_one L x.2) v

end GroupApproximation.HomotopyDomination
