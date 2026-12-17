/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.SimplexDeform

/-!
# From cubes to simplices

Mathlib defines homotopy groups with maps of cubes.  The map `toSimp n` from the cube to the
simplex, `x_i = t_0 ⋯ t_{i-1} (1 - t_i)`, is injective away from the boundary and collapses the
boundary into the boundary.  So the maps of cubes that are constant on the boundary are the same as
the maps of simplices that are constant on the boundary (`loopOf`, `exists_loopOf`).

* `spheresContract`: if the homotopy group in degree `k` is trivial, spheres of dimension `k`
  contract, in the form that `SimplexDeform` needs.
* `loop_add`: if a simplex of dimension `m + 2` has all its codimension two faces at the base point,
  and all faces but the last three too, then the last three faces add up in the homotopy group.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false

namespace AsphericalHopfQuestion.ZeroHomology

open Topology

variable {X : Type*} [TopologicalSpace X] {n m : ℕ} {x₀ : X}

/-- The cube of dimension `n`. -/
abbrev Cub (n : ℕ) : Type := Fin n → unitInterval

theorem coe0 : ((0 : unitInterval) : ℝ) = 0 := rfl

theorem coe1 : ((1 : unitInterval) : ℝ) = 1 := rfl

/-- The coordinate `i` of a point of the cube, and `0` if there is none. -/
noncomputable def val (t : Cub n) (i : ℕ) : ℝ := if h : i < n then (t ⟨i, h⟩ : ℝ) else 0

theorem val_of_lt (t : Cub n) {i : ℕ} (h : i < n) : val t i = t ⟨i, h⟩ := dif_pos h

theorem val_of_ge (t : Cub n) {i : ℕ} (h : n ≤ i) : val t i = 0 := dif_neg (Nat.not_lt.2 h)

theorem val_coe (t : Cub n) (i : Fin n) : val t i = t i := val_of_lt t i.2

theorem val_nonneg (t : Cub n) (i : ℕ) : 0 ≤ val t i := by
  unfold val
  split_ifs
  exacts [(t _).2.1, le_rfl]

theorem val_le_one (t : Cub n) (i : ℕ) : val t i ≤ 1 := by
  unfold val
  split_ifs
  exacts [(t _).2.2, zero_le_one]

theorem continuous_val (i : ℕ) : Continuous fun t : Cub n ↦ val t i := by
  by_cases h : i < n
  · simp only [val, dif_pos h]
    exact continuous_subtypeVal.comp (continuous_apply _)
  · simp only [val, dif_neg h]
    exact continuous_const

/-- The product of the coordinates before `i`. -/
noncomputable def before (t : Cub n) (i : ℕ) : ℝ := ∏ j ∈ Finset.range i, val t j

theorem before_zero (t : Cub n) : before t 0 = 1 := Finset.prod_range_zero _

theorem before_succ (t : Cub n) (i : ℕ) : before t (i + 1) = before t i * val t i :=
  Finset.prod_range_succ _ _

theorem before_nonneg (t : Cub n) (i : ℕ) : 0 ≤ before t i :=
  Finset.prod_nonneg fun _ _ ↦ val_nonneg t _

theorem before_top (t : Cub n) : before t (n + 1) = 0 := by
  rw [before_succ, val_of_ge t le_rfl, mul_zero]

theorem before_eq_zero {t : Cub n} {i j : ℕ} (hij : i < j) (h : val t i = 0) : before t j = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 hij) h

theorem continuous_before (i : ℕ) : Continuous fun t : Cub n ↦ before t i :=
  continuous_finsetProd _ fun j _ ↦ continuous_val j

/-- The map from the cube to the simplex. -/
noncomputable def toSimp (n : ℕ) : C(Cub n, Simp n) where
  toFun t := ⟨fun i ↦ before t i * (1 - val t i),
    fun i ↦ mul_nonneg (before_nonneg t i) (sub_nonneg.2 (val_le_one t i)), by
    have h : ∀ i : ℕ, before t i * (1 - val t i) = before t i - before t (i + 1) := fun i ↦ by
      rw [before_succ]
      ring
    change ∑ i : Fin (n + 1), before t i * (1 - val t i) = 1
    rw [← Finset.sum_range fun i ↦ before t i * (1 - val t i)]
    simp only [h]
    rw [Finset.sum_range_sub', before_top, before_zero, sub_zero]⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun _ ↦ (continuous_before _).mul (continuous_const.sub (continuous_val _))) _

theorem toSimp_apply (t : Cub n) (i : Fin (n + 1)) :
    toSimp n t i = before t i * (1 - val t i) := rfl

theorem toSimp_one {t : Cub n} {j : ℕ} (hj : j < n + 1) (h : val t j = 1) :
    toSimp n t ⟨j, hj⟩ = 0 := by
  change before t j * (1 - val t j) = 0
  rw [h, sub_self, mul_zero]

theorem toSimp_after {t : Cub n} {i : ℕ} {j : Fin (n + 1)} (hij : i < (j : ℕ)) (h : val t i = 0) :
    toSimp n t j = 0 := by
  rw [toSimp_apply, before_eq_zero hij h, zero_mul]

theorem exists_zero_of_boundary {t : Cub n} (ht : t ∈ Cube.boundary (Fin n)) :
    ∃ j, toSimp n t j = 0 := by
  obtain ⟨i, hi | hi⟩ := ht
  · have h : val t i = 0 := by rw [val_coe, hi, coe0]
    exact ⟨Fin.last n, toSimp_after i.2 h⟩
  · have h : val t i = 1 := by rw [val_coe, hi, coe1]
    exact ⟨⟨i, Nat.lt_succ_of_lt i.2⟩, toSimp_one _ h⟩

theorem mem_boundary_of_zero {t : Cub n} {j : Fin (n + 1)} (h : toSimp n t j = 0) :
    t ∈ Cube.boundary (Fin n) := by
  have hj := j.2
  rw [toSimp_apply] at h
  rcases mul_eq_zero.1 h with h | h
  · obtain ⟨i, hi, h0⟩ := Finset.prod_eq_zero_iff.1 h
    have hin : i < n := by
      have := Finset.mem_range.1 hi
      omega
    exact ⟨⟨i, hin⟩, Or.inl (Subtype.ext ((val_of_lt t hin).symm.trans h0))⟩
  · have h1 : val t j = 1 := by linarith
    have hjn : (j : ℕ) < n := by
      by_contra hc
      rw [val_of_ge t (Nat.not_lt.1 hc)] at h1
      exact zero_ne_one h1
    exact ⟨⟨j, hjn⟩, Or.inr (Subtype.ext ((val_of_lt t hjn).symm.trans h1))⟩

theorem eq_of_toSimp_eq {t t' : Cub n} (h : toSimp n t = toSimp n t')
    (h0 : t ∉ Cube.boundary (Fin n)) : t = t' := by
  have hb : ∀ i, i ≤ n + 1 → before t i = before t' i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [before_zero, before_zero]
    | succ i ih =>
      intro hi
      have h2 : before t i * (1 - val t i) = before t' i * (1 - val t' i) :=
        DFunLike.congr_fun h (⟨i, by omega⟩ : Fin (n + 1))
      have h3 := ih (by omega)
      rw [before_succ, before_succ]
      linarith
  funext i
  have hi := i.2
  have h1 : before t i ≠ 0 := fun hz ↦ h0 (mem_boundary_of_zero (j := i.castSucc) (by
    change before t i * (1 - val t i) = 0
    rw [hz, zero_mul]))
  have h2 := hb (i + 1) (by omega)
  rw [before_succ, before_succ, ← hb i (by omega)] at h2
  have h3 := mul_left_cancel₀ h1 h2
  rw [val_coe, val_coe] at h3
  exact Subtype.ext h3

theorem toSimp_surjective : Function.Surjective (toSimp n) := by
  intro x
  let c : ℕ → ℝ := fun j ↦ if h : j < n + 1 then x ⟨j, h⟩ else 0
  let T : ℕ → ℝ := fun i ↦ 1 - ∑ j ∈ Finset.range i, c j
  have hc : ∀ j, 0 ≤ c j := fun j ↦ by
    simp only [c]
    split_ifs
    exacts [stdSimplex.zero_le x _, le_rfl]
  have hT : ∀ i, T (i + 1) = T i - c i := fun i ↦ by
    simp only [T, Finset.sum_range_succ]
    ring
  have hT0 : T 0 = 1 := by simp [T]
  have hTn : T (n + 1) = 0 := by
    have h : ∑ j ∈ Finset.range (n + 1), c j = 1 := by
      rw [Finset.sum_range, ← stdSimplex.sum_eq_one x]
      exact Finset.sum_congr rfl fun i _ ↦ dif_pos i.2
    simp only [T, h, sub_self]
  have hTnn : ∀ d i, i + d = n + 1 → 0 ≤ T i := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have h : i = n + 1 := by omega
      rw [h]
      exact hTn.ge
    | succ d ih =>
      intro i hi
      have h1 := ih (i + 1) (by omega)
      have h2 := hT i
      have h3 := hc i
      linarith
  have hdiv : ∀ i, i ≤ n → T (i + 1) / T i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
    ⟨div_nonneg (hTnn (n - i) _ (by omega)) (hTnn (n + 1 - i) _ (by omega)),
      div_le_one_of_le₀ (by linarith [hT i, hc i]) (hTnn (n + 1 - i) _ (by omega))⟩
  let t : Cub n := fun i ↦ ⟨T (i + 1) / T i, hdiv i i.2.le⟩
  have hv : ∀ i, i < n → val t i = T (i + 1) / T i := fun i hi ↦ val_of_lt t hi
  have hmul : ∀ i, i ≤ n → T i * (T (i + 1) / T i) = T (i + 1) := by
    intro i hi
    by_cases h0 : T i = 0
    · have h1 := hT i
      have h2 := hc i
      have h3 := hTnn (n - i) (i + 1) (by omega)
      rw [h0, zero_mul]
      linarith
    · field_simp
  have hb : ∀ i, i ≤ n → before t i = T i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [before_zero, hT0]
    | succ i ih =>
      intro hi
      rw [before_succ, ih (by omega), hv i (by omega), hmul i (by omega)]
  refine ⟨t, ext_coord fun i ↦ ?_⟩
  have hi := i.2
  have hci : c i = x i := dif_pos i.2
  have h1 := hT i
  rw [toSimp_apply, hb i (by omega), ← hci]
  rcases Nat.lt_or_ge i n with hin | hin
  · rw [hv i hin, mul_sub, mul_one, hmul i hin.le]
    linarith
  · have h2 : (i : ℕ) = n := by omega
    have h3 : T ((i : ℕ) + 1) = 0 := by rw [h2, hTn]
    rw [val_of_ge t hin, sub_zero, mul_one]
    linarith

theorem isQuotientMap_toSimp : IsQuotientMap (toSimp n) :=
  .of_surjective_continuous toSimp_surjective (toSimp n).continuous

/-! ## Loops of simplices -/

/-- The generalized loop of a simplex that is constant on the boundary. -/
noncomputable def loopOf (σ : C(Simp n, X)) (h : Good n x₀ σ) : GenLoop (Fin n) X x₀ :=
  ⟨σ.comp (toSimp n), fun t ht ↦ by
    obtain ⟨j, hj⟩ := exists_zero_of_boundary ht
    exact h _ (used_le hj)⟩

/-- Every generalized loop comes from a simplex. -/
theorem exists_loopOf (f : GenLoop (Fin n) X x₀) :
    ∃ (σ : C(Simp n, X)) (h : Good n x₀ σ), loopOf σ h = f := by
  have hf : Function.FactorsThrough f.1 (toSimp n) := fun t t' h ↦ by
    by_cases ht : t ∈ Cube.boundary (Fin n)
    · obtain ⟨j, hj⟩ := exists_zero_of_boundary ht
      have ht' : t' ∈ Cube.boundary (Fin n) := mem_boundary_of_zero (j := j) (by rw [← h, hj])
      exact (f.2 t ht).trans (f.2 t' ht').symm
    · rw [eq_of_toSimp_eq h ht]
  have hσ : ∀ t, isQuotientMap_toSimp.lift f.1 hf (toSimp n t) = f.1 t := fun t ↦
    DFunLike.congr_fun (isQuotientMap_toSimp.lift_comp f.1 hf) t
  refine ⟨isQuotientMap_toSimp.lift f.1 hf, fun z hz ↦ ?_, GenLoop.ext _ _ hσ⟩
  obtain ⟨t, rfl⟩ := toSimp_surjective z
  obtain ⟨j, hj⟩ := exists_zero hz
  exact (hσ t).trans (f.2 t (mem_boundary_of_zero hj))

/-- A null-homotopic loop gives a simplex that contracts. -/
theorem spheresContract (x₀ : X) (k : ℕ) [Subsingleton (HomotopyGroup.Pi k X x₀)] :
    SpheresContract x₀ k := by
  intro u hu
  have hg : Good k x₀ u := fun z hz ↦ by
    obtain ⟨j, hj⟩ := exists_zero hz
    exact hu z j hj
  have h1 : (⟦loopOf u hg⟧ : HomotopyGroup.Pi k X x₀) = ⟦GenLoop.const⟧ :=
    Subsingleton.elim (α := HomotopyGroup.Pi k X x₀) _ _
  have h2 : GenLoop.Homotopic (loopOf u hg) GenLoop.const := Quotient.exact h1
  obtain ⟨F⟩ := h2
  have hFb : ∀ s t, t ∈ Cube.boundary (Fin k) → F (s, t) = x₀ := fun s t ht ↦
    (F.eq_fst s ht).trans ((loopOf u hg).2 t ht)
  let F' : C(unitInterval × Cub k, X) := ⟨fun p ↦ F p, map_continuous F⟩
  let P : C(unitInterval × Cub k, unitInterval × Simp k) :=
    (ContinuousMap.id unitInterval).prodMap (toSimp k)
  have hP : IsQuotientMap P := .of_surjective_continuous (fun ⟨s, z⟩ ↦ by
    obtain ⟨t, rfl⟩ := toSimp_surjective z
    exact ⟨(s, t), rfl⟩) P.continuous
  have hF : Function.FactorsThrough F' P := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    have h3 : s = s' := congrArg Prod.fst h
    have h4 : toSimp k t = toSimp k t' := congrArg Prod.snd h
    subst h3
    by_cases ht : t ∈ Cube.boundary (Fin k)
    · obtain ⟨j, hj⟩ := exists_zero_of_boundary ht
      have ht' : t' ∈ Cube.boundary (Fin k) := mem_boundary_of_zero (j := j) (by rw [← h4, hj])
      exact (hFb s t ht).trans (hFb s t' ht').symm
    · rw [eq_of_toSimp_eq h4 ht]
  have hN : ∀ s t, hP.lift F' hF (s, toSimp k t) = F (s, t) := fun s t ↦
    DFunLike.congr_fun (hP.lift_comp F' hF) (s, t)
  refine ⟨(hP.lift F' hF).comp ⟨fun p ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2, p.1),
    ((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp continuous_snd).prodMk
      continuous_fst⟩,
    fun z s hs ↦ ?_, fun z s hs ↦ ?_, fun z j s hj ↦ ?_⟩
  all_goals
    obtain ⟨t, rfl⟩ := toSimp_surjective z
    change hP.lift F' hF (Set.projIcc (0 : ℝ) 1 zero_le_one s, toSimp k t) = _
    rw [hN]
  · rw [Set.projIcc_of_le_left zero_le_one hs]
    exact F.apply_zero t
  · rw [Set.projIcc_of_right_le zero_le_one hs]
    exact F.apply_one t
  · exact hFb _ t (mem_boundary_of_zero hj)

/-! ## Faces of the cube and of the simplex -/

/-- The face of the cube where the coordinate `i` is `1` goes to the face opposite to `i`. -/
theorem toSimp_face_one {s : Cub (n + 1)} {s' : Cub n} {i : ℕ} (hi : i < n + 2)
    (h1 : val s i = 1) (hlt : ∀ j, j < i → val s' j = val s j)
    (hge : ∀ j, i ≤ j → val s' j = val s (j + 1)) :
    toSimp (n + 1) s = δ ⟨i, hi⟩ (toSimp n s') := by
  have hb1 : ∀ j, j ≤ i → before s' j = before s j := fun j hj ↦
    Finset.prod_congr rfl fun a ha ↦ hlt a ((Finset.mem_range.1 ha).trans_le hj)
  have hb2 : ∀ j, i ≤ j → before s' j = before s (j + 1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rw [before_succ, h1, mul_one, hb1 i le_rfl]
    | succ j hj ih => rw [before_succ, ih, hge j hj, before_succ s (j + 1)]
  refine ext_coord fun q ↦ ?_
  rcases Fin.eq_self_or_eq_succAbove ⟨i, hi⟩ q with hq | ⟨a, hq⟩
  · rw [hq, δ_self, toSimp_one hi h1]
  · rw [hq, δ_succAbove, toSimp_apply, toSimp_apply]
    rcases Nat.lt_or_ge a i with ha | ha
    · have e : (((⟨i, hi⟩ : Fin (n + 2)).succAbove a : Fin (n + 2)) : ℕ) = a :=
        congrArg Fin.val (Fin.succAbove_of_castSucc_lt ⟨i, hi⟩ a (Fin.lt_def.2 ha))
      rw [e, hb1 a ha.le, hlt a ha]
    · have e : (((⟨i, hi⟩ : Fin (n + 2)).succAbove a : Fin (n + 2)) : ℕ) = a + 1 :=
        congrArg Fin.val (Fin.succAbove_of_le_castSucc ⟨i, hi⟩ a (Fin.le_def.2 ha))
      rw [e, hb2 a ha, hge a ha]

/-- The face of the cube where the last coordinate is `0` goes to the last face. -/
theorem toSimp_face_last {s : Cub (n + 1)} {s' : Cub n} (h0 : val s n = 0)
    (h : ∀ j, j < n → val s' j = val s j) :
    toSimp (n + 1) s = δ (Fin.last (n + 1)) (toSimp n s') := by
  have h' : ∀ j, j ≤ n → val s' j = val s j := fun j hj ↦ by
    rcases Nat.lt_or_eq_of_le hj with hj | hj
    · exact h j hj
    · rw [hj, h0, val_of_ge s' le_rfl]
  have hb : ∀ j, j ≤ n → before s' j = before s j := fun j hj ↦
    Finset.prod_congr rfl fun a ha ↦ h' a ((Finset.mem_range.1 ha).le.trans hj)
  refine ext_coord fun q ↦ ?_
  rcases Fin.eq_self_or_eq_succAbove (Fin.last (n + 1)) q with hq | ⟨a, hq⟩
  · rw [hq, δ_self, toSimp_after (Nat.lt_succ_self n) h0]
  · have ha := a.2
    have e : (((Fin.last (n + 1)).succAbove a : Fin (n + 2)) : ℕ) = a :=
      congrArg Fin.val (Fin.succAbove_last_apply a)
    rw [hq, δ_succAbove, toSimp_apply, toSimp_apply, e, hb a (by omega), h' a (by omega)]

/-! ## Three faces add up -/

/-- The point of the cube with the first `m` coordinates of `t`, then `v` and `w`. -/
def big (t : Cub (m + 1)) (v w : unitInterval) : Cub (m + 2) := fun j ↦
  if h : (j : ℕ) < m then t ⟨j, by omega⟩ else if (j : ℕ) = m then v else w

theorem val_big_lt (t : Cub (m + 1)) (v w : unitInterval) {j : ℕ} (h : j < m) :
    val (big t v w) j = val t j := by
  rw [val_of_lt _ (by omega : j < m + 2), val_of_lt _ (by omega : j < m + 1)]
  exact congrArg Subtype.val (dif_pos h)

theorem val_big_mid (t : Cub (m + 1)) (v w : unitInterval) : val (big t v w) m = v := by
  have h : big t v w ⟨m, by omega⟩ = v := by
    unfold big
    rw [dif_neg (lt_irrefl m), if_pos rfl]
  rw [val_of_lt _ (by omega : m < m + 2), h]

theorem val_big_top (t : Cub (m + 1)) (v w : unitInterval) : val (big t v w) (m + 1) = w := by
  have h : big t v w ⟨m + 1, by omega⟩ = w := by
    unfold big
    rw [dif_neg (by omega : ¬ m + 1 < m), if_neg (by omega : ¬ m + 1 = m)]
  rw [val_of_lt _ (by omega : m + 1 < m + 2), h]

theorem val_update_lt (t : Cub (m + 1)) (v : unitInterval) {j : ℕ} (h : j < m) :
    val (Function.update t (Fin.last m) v) j = val t j := by
  have h1 : (⟨j, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := fun h2 ↦ h.ne (congrArg Fin.val h2)
  rw [val_of_lt _ (by omega : j < m + 1), val_of_lt _ (by omega : j < m + 1),
    Function.update_of_ne h1]

theorem val_update_last (t : Cub (m + 1)) (v : unitInterval) :
    val (Function.update t (Fin.last m) v) m = v := by
  rw [val_of_lt _ (Nat.lt_succ_self m)]
  exact congrArg Subtype.val (Function.update_self (Fin.last m) v t)

/-- The projection of the line onto the unit interval. -/
noncomputable def clip (x : ℝ) : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one x

theorem continuous_clip : Continuous clip :=
  continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))

theorem clip_coe (u : unitInterval) : clip u = u := Set.projIcc_val _ u

theorem clip_of_le {x : ℝ} (h : x ≤ 0) : clip x = 0 := Set.projIcc_of_le_left _ h

theorem clip_of_ge {x : ℝ} (h : 1 ≤ x) : clip x = 1 := Set.projIcc_of_right_le _ h

/-- The coordinate `v` of the homotopy between two sides of the square and the other two. -/
noncomputable def vv (s u : ℝ) : unitInterval := clip ((1 - s) * clip (2 * u) + s * u)

/-- The coordinate `w` of the same homotopy. -/
noncomputable def ww (s u : ℝ) : unitInterval := clip ((1 - s) * clip (2 * u - 1) + s)

theorem vv_zero (u : ℝ) : vv 0 u = clip (2 * u) := by
  rw [vv, sub_zero, one_mul, zero_mul, add_zero, clip_coe]

theorem ww_zero (u : ℝ) : ww 0 u = clip (2 * u - 1) := by
  rw [ww, sub_zero, one_mul, add_zero, clip_coe]

theorem vv_one (u : unitInterval) : vv 1 u = u := by
  rw [vv, sub_self, zero_mul, zero_add, one_mul, clip_coe]

theorem ww_one (u : ℝ) : ww 1 u = 1 := by
  rw [ww, sub_self, zero_mul, zero_add]
  exact clip_of_ge le_rfl

theorem vv_left (s : ℝ) : vv s 0 = 0 := by
  have h : ((clip (2 * 0) : unitInterval) : ℝ) = 0 := by
    rw [clip_of_le (by norm_num : (2 : ℝ) * 0 ≤ 0), coe0]
  rw [vv, h, mul_zero, mul_zero, add_zero]
  exact clip_of_le le_rfl

theorem vv_right (s : ℝ) : vv s 1 = 1 := by
  have h : ((clip (2 * 1) : unitInterval) : ℝ) = 1 := by
    rw [clip_of_ge (by norm_num : (1 : ℝ) ≤ 2 * 1), coe1]
  rw [vv, h]
  exact clip_of_ge (by linarith)

theorem ww_right (s : ℝ) : ww s 1 = 1 := by
  have h : ((clip (2 * 1 - 1) : unitInterval) : ℝ) = 1 := by
    rw [clip_of_ge (by norm_num : (1 : ℝ) ≤ 2 * 1 - 1), coe1]
  rw [ww, h]
  exact clip_of_ge (by linarith)

/-- The map of the homotopy. -/
noncomputable def sweep (W : C(Simp (m + 2), X)) : C(unitInterval × Cub (m + 1), X) where
  toFun p := W (toSimp (m + 2) (big p.2 (vv p.1 (p.2 (Fin.last m))) (ww p.1 (p.2 (Fin.last m)))))
  continuous_toFun := by
    have hu : Continuous fun p : unitInterval × Cub (m + 1) ↦ ((p.2 (Fin.last m) : ℝ)) :=
      continuous_subtypeVal.comp ((continuous_apply _).comp continuous_snd)
    have hs : Continuous fun p : unitInterval × Cub (m + 1) ↦ ((p.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    have hv : Continuous fun p : unitInterval × Cub (m + 1) ↦ vv p.1 (p.2 (Fin.last m)) :=
      continuous_clip.comp (((continuous_const.sub hs).mul (continuous_subtypeVal.comp
        (continuous_clip.comp (continuous_const.mul hu)))).add (hs.mul hu))
    have hw : Continuous fun p : unitInterval × Cub (m + 1) ↦ ww p.1 (p.2 (Fin.last m)) :=
      continuous_clip.comp (((continuous_const.sub hs).mul (continuous_subtypeVal.comp
        (continuous_clip.comp ((continuous_const.mul hu).sub continuous_const)))).add hs)
    refine W.continuous.comp ((toSimp (m + 2)).continuous.comp (continuous_pi fun j ↦ ?_))
    by_cases h1 : (j : ℕ) < m
    · simp only [big, dif_pos h1]
      exact (continuous_apply _).comp continuous_snd
    · by_cases h2 : (j : ℕ) = m
      · simp only [big, dif_neg h1, if_pos h2]
        exact hv
      · simp only [big, dif_neg h1, if_neg h2]
        exact hw

theorem sweep_apply (W : C(Simp (m + 2), X)) (s : unitInterval) (t : Cub (m + 1)) :
    sweep W (s, t) =
      W (toSimp (m + 2) (big t (vv s (t (Fin.last m))) (ww s (t (Fin.last m))))) := rfl

/-- On the boundary of the cube the homotopy stays at the base point. -/
theorem sweep_boundary {W : C(Simp (m + 2), X)} (hW : Good (m + 1) x₀ W)
    (hv : ∀ p : Fin (m + 3), (p : ℕ) < m → ∀ u, face p W u = x₀) (s : unitInterval)
    {t : Cub (m + 1)} (ht : t ∈ Cube.boundary (Fin (m + 1))) : sweep W (s, t) = x₀ := by
  have dead : ∀ (b : Cub (m + 2)) (j : ℕ), j ≤ m → val b j = 0 → W (toSimp (m + 2) b) = x₀ := by
    intro b j hj h
    refine hW _ (used_le_of_two (i := (⟨m + 1, by omega⟩ : Fin (m + 3)))
      (j := (⟨m + 2, by omega⟩ : Fin (m + 3))) (fun h1 ↦ ?_)
      (toSimp_after (i := j) (Nat.lt_succ_of_le hj) h)
      (toSimp_after (i := j) (Nat.lt_succ_of_le (hj.trans (Nat.le_succ m))) h))
    have h2 : m + 1 = m + 2 := congrArg Fin.val h1
    omega
  rw [sweep_apply]
  obtain ⟨i, hi⟩ := ht
  have hi2 := i.2
  rcases Nat.lt_or_ge i m with him | him
  · rcases hi with hi | hi
    · refine dead _ i him.le ?_
      rw [val_big_lt _ _ _ him, val_coe, hi, coe0]
    · have h1 : val (big t (vv s (t (Fin.last m))) (ww s (t (Fin.last m)))) i = 1 := by
        rw [val_big_lt _ _ _ him, val_coe, hi, coe1]
      have h2 := toSimp_one (by omega : (i : ℕ) < m + 2 + 1) h1
      rw [← δ_del h2]
      exact hv ⟨i, by omega⟩ him _
  · have hil : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
    rw [hil] at hi
    rcases hi with hi | hi
    · refine dead _ m le_rfl ?_
      rw [val_big_mid, hi]
      exact congrArg Subtype.val (vv_left s)
    · have h1 : val (big t (vv s (t (Fin.last m))) (ww s (t (Fin.last m)))) m = 1 := by
        rw [val_big_mid, hi]
        exact congrArg Subtype.val (vv_right s)
      have h2 : val (big t (vv s (t (Fin.last m))) (ww s (t (Fin.last m)))) (m + 1) = 1 := by
        rw [val_big_top, hi]
        exact congrArg Subtype.val (ww_right s)
      refine hW _ (used_le_of_two (fun h3 ↦ ?_) (toSimp_one (by omega) h1)
        (toSimp_one (by omega) h2))
      have h4 : m = m + 1 := congrArg Fin.val h3
      omega

/-- **Three faces add up.**  Let `W` be a simplex of dimension `m + 2` whose codimension two faces
are at the base point, and all faces but the last three too.  The loop of the face `m + 1` is the
composition of the loops of the faces `m + 2` and `m`. -/
theorem loop_add {W : C(Simp (m + 2), X)} (hW : Good (m + 1) x₀ W)
    (hv : ∀ p : Fin (m + 3), (p : ℕ) < m → ∀ u, face p W u = x₀) :
    GenLoop.Homotopic (GenLoop.transAt (Fin.last m)
      (loopOf (face (Fin.last (m + 2)) W) (hW.face _))
      (loopOf (face ⟨m, by omega⟩ W) (hW.face _)))
      (loopOf (face ⟨m + 1, by omega⟩ W) (hW.face _)) := by
  refine ⟨{
    toFun := sweep W
    continuous_toFun := (sweep W).continuous
    map_zero_left := fun t ↦ ?_
    map_one_left := fun t ↦ ?_
    prop' := fun s t ht ↦ ?_ }⟩
  · change W (toSimp (m + 2) (big t (vv 0 (t (Fin.last m))) (ww 0 (t (Fin.last m))))) =
      if (t (Fin.last m) : ℝ) ≤ 1 / 2 then
        W (δ (Fin.last (m + 2))
          (toSimp (m + 1) (Function.update t (Fin.last m) (clip (2 * t (Fin.last m))))))
      else W (δ ⟨m, by omega⟩
          (toSimp (m + 1) (Function.update t (Fin.last m) (clip (2 * t (Fin.last m) - 1)))))
    rw [vv_zero, ww_zero]
    split_ifs with h
    · rw [clip_of_le (by linarith : 2 * (t (Fin.last m) : ℝ) - 1 ≤ 0)]
      refine congrArg W (toSimp_face_last ?_ fun j hj ↦ ?_)
      · rw [val_big_top, coe0]
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
        · rw [val_update_lt _ _ hj, val_big_lt _ _ _ hj]
        · rw [hj, val_update_last, val_big_mid]
    · rw [clip_of_ge (by linarith : 1 ≤ 2 * (t (Fin.last m) : ℝ))]
      refine congrArg W (toSimp_face_one _ ?_ (fun j hj ↦ ?_) fun j hj ↦ ?_)
      · rw [val_big_mid, coe1]
      · rw [val_update_lt _ _ hj, val_big_lt _ _ _ hj]
      · rcases Nat.lt_or_eq_of_le hj with hj | hj
        · rw [val_of_ge _ (hj : m + 1 ≤ j), val_of_ge _ (by omega : m + 2 ≤ j + 1)]
        · rw [← hj, val_update_last, val_big_top]
  · change W (toSimp (m + 2) (big t (vv 1 (t (Fin.last m))) (ww 1 (t (Fin.last m))))) =
      W (δ ⟨m + 1, by omega⟩ (toSimp (m + 1) t))
    rw [vv_one, ww_one]
    refine congrArg W (toSimp_face_one _ ?_ (fun j hj ↦ ?_) fun j hj ↦ ?_)
    · rw [val_big_top, coe1]
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
      · rw [val_big_lt _ _ _ hj]
      · rw [hj, val_big_mid]
        exact val_coe t (Fin.last _)
    · rw [val_of_ge _ (hj : m + 1 ≤ j), val_of_ge _ (by omega : m + 2 ≤ j + 1)]
  · exact (sweep_boundary hW hv s ht).trans
      ((GenLoop.transAt (Fin.last m) (loopOf (face (Fin.last (m + 2)) W) (hW.face _))
        (loopOf (face ⟨m, by omega⟩ W) (hW.face _))).2 t ht).symm

end AsphericalHopfQuestion.ZeroHomology
