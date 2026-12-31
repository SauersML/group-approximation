/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Whitney.Bounds

/-!
# The partition of unity of a cocompact action and the global homotopy
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open ContinuousAlternatingMap MeasureTheory Finset
open scoped ContDiff Topology

namespace RankOneMERigidity.Lib.Whitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : Type*} [Group Γ] [MulAction Γ E]

/-- A smooth, properly discontinuous action with a compactly supported bump whose translates
cover. -/
structure Cover (Γ E : Type*) [Group Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MulAction Γ E] where
  smooth : ∀ g : Γ, ContDiff ℝ ∞ fun y : E => g • y
  proper : ∀ A B : Set E, IsCompact A → IsCompact B → {g : Γ | ∃ y ∈ A, g⁻¹ • y ∈ B}.Finite
  χ : E → ℝ
  χ_smooth : ContDiff ℝ ∞ χ
  χ_nonneg : ∀ y, 0 ≤ χ y
  χ_compact : HasCompactSupport χ
  covers : ∀ y : E, ∃ g : Γ, χ (g⁻¹ • y) ≠ 0

namespace Cover

variable (c : Cover Γ E)

/-- The diffeomorphism of a group element. -/
def diffeo (g : Γ) : Diffeo E where
  toFun y := g • y
  inv y := g⁻¹ • y
  smooth := c.smooth g
  smooth_inv := c.smooth g⁻¹
  left_inv y := inv_smul_smul g y
  right_inv y := smul_inv_smul g y

theorem diffeo_mul (g x : Γ) : c.diffeo (g * x) = (c.diffeo g).trans (c.diffeo x) := by
  have e1 : (c.diffeo (g * x)).toFun = ((c.diffeo g).trans (c.diffeo x)).toFun :=
    funext fun y => mul_smul g x y
  have e2 : (c.diffeo (g * x)).inv = ((c.diffeo g).trans (c.diffeo x)).inv := by
    funext y
    change (g * x)⁻¹ • y = x⁻¹ • g⁻¹ • y
    rw [mul_inv_rev, mul_smul]
  revert e1 e2
  generalize c.diffeo (g * x) = f
  generalize (c.diffeo g).trans (c.diffeo x) = h
  intro e1 e2
  cases f
  cases h
  cases e1
  cases e2
  rfl

/-- The sum of the translates of the bump. -/
noncomputable def total (y : E) : ℝ := ∑ᶠ g : Γ, c.χ (g⁻¹ • y)

/-- The partition of unity. -/
noncomputable def φ (g : Γ) (y : E) : ℝ := c.χ (g⁻¹ • y) / c.total y

/-- The translates meeting a compact set. -/
theorem finite_meet {A : Set E} (hA : IsCompact A) :
    {g : Γ | ∃ y ∈ A, g⁻¹ • y ∈ tsupport c.χ}.Finite := c.proper A _ hA c.χ_compact

/-- The finset of translates meeting a compact set. -/
noncomputable def near (A : Set E) (hA : IsCompact A) : Finset Γ := (c.finite_meet hA).toFinset

theorem mem_near {A : Set E} (hA : IsCompact A) {g : Γ} :
    g ∈ c.near A hA ↔ ∃ y ∈ A, g⁻¹ • y ∈ tsupport c.χ := by
  unfold near
  rw [Set.Finite.mem_toFinset]
  rfl

theorem χ_eq_zero {A : Set E} (hA : IsCompact A) {g : Γ} (hg : g ∉ c.near A hA) {y : E}
    (hy : y ∈ A) : c.χ (g⁻¹ • y) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hg ((c.mem_near hA).2 ⟨y, hy, h⟩)

theorem total_eq_sum {A : Set E} (hA : IsCompact A) {T : Finset Γ} (hT : c.near A hA ⊆ T)
    {y : E} (hy : y ∈ A) : c.total y = ∑ g ∈ T, c.χ (g⁻¹ • y) := by
  refine finsum_eq_sum_of_support_subset _ fun g hg => ?_
  by_contra h
  exact hg (c.χ_eq_zero hA (fun h' => h (hT h')) hy)

theorem total_pos (y : E) : 0 < c.total y := by
  obtain ⟨g, hg⟩ := c.covers y
  rw [c.total_eq_sum (isCompact_singleton (x := y)) (subset_refl _) rfl]
  refine sum_pos' (fun _ _ => c.χ_nonneg _) ⟨g, ?_, lt_of_le_of_ne (c.χ_nonneg _) hg.symm⟩
  by_contra h
  exact hg (c.χ_eq_zero (isCompact_singleton (x := y)) h rfl)

theorem contDiff_total : ContDiff ℝ ∞ c.total := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  have hA : IsCompact (Metric.closedBall y 1) := isCompact_closedBall y 1
  have h : ContDiffAt ℝ ∞ (fun w => ∑ g ∈ c.near _ hA, c.χ (g⁻¹ • w)) y :=
    (ContDiff.sum fun g _ => c.χ_smooth.comp (c.smooth g⁻¹)).contDiffAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Metric.closedBall_mem_nhds y one_pos] with w hw
  exact c.total_eq_sum hA (subset_refl _) hw

theorem contDiff_φ (g : Γ) : ContDiff ℝ ∞ (c.φ g) :=
  (c.χ_smooth.comp (c.smooth g⁻¹)).div c.contDiff_total fun y => (c.total_pos y).ne'

theorem total_smul (h : Γ) (y : E) : c.total (h • y) = c.total y := by
  unfold total
  refine finsum_eq_of_bijective (fun g => h⁻¹ * g) (Group.mulLeft_bijective h⁻¹) fun g => ?_
  rw [mul_inv_rev, inv_inv, mul_smul]

theorem φ_mul (h g : Γ) (y : E) : c.φ (h * g) (h • y) = c.φ g y := by
  unfold φ
  rw [total_smul, mul_inv_rev, mul_smul, inv_smul_smul]

theorem φ_nonneg (g : Γ) (y : E) : 0 ≤ c.φ g y := div_nonneg (c.χ_nonneg _) (c.total_pos y).le

theorem sum_φ {A : Set E} (hA : IsCompact A) {T : Finset Γ} (hT : c.near A hA ⊆ T)
    {y : E} (hy : y ∈ A) : ∑ g ∈ T, c.φ g y = 1 := by
  unfold φ
  rw [← sum_div, ← c.total_eq_sum hA hT hy, div_self (c.total_pos y).ne']

theorem φ_le_one (g : Γ) (y : E) : c.φ g y ≤ 1 := by
  classical
  rw [← c.sum_φ (isCompact_singleton (x := y)) (subset_insert g _) rfl]
  exact single_le_sum (f := fun g => c.φ g y) (fun _ _ => c.φ_nonneg _ _) (mem_insert_self _ _)

theorem φ_eventually_zero {A : Set E} (hA : IsCompact A) {g : Γ} (hg : g ∉ c.near A hA) {y : E}
    (hy : A ∈ 𝓝 y) : ∀ᶠ w in 𝓝 y, c.φ g w = 0 := by
  filter_upwards [hy] with w hw
  unfold φ
  rw [c.χ_eq_zero hA hg hw, zero_div]

/-! ### The global forms -/

/-- A term of the Whitney sum with the vertices `x`. -/
noncomputable def term (c : Cover Γ E) {m : ℕ} (x : Fin (m + 1) → Γ) (b : Graded E) : Graded E :=
  Whitney.M c.φ (x 0) (EW c.φ (List.ofFn (Fin.tail x)) b)

theorem smooth_term {m : ℕ} (x : Fin (m + 1) → Γ) {b : Graded E} (hb : Smooth b) :
    Smooth (c.term x b) := (hb.EW c.contDiff_φ _).M c.contDiff_φ _

theorem term_eventually_zero {m : ℕ} {x : Fin (m + 1) → Γ} {b : Graded E} (hb : Smooth b)
    {A : Set E} (hA : IsCompact A) {i : Fin (m + 1)} (hx : x i ∉ c.near A hA) {y : E}
    (hy : A ∈ 𝓝 y) (n : ℕ) : ∀ᶠ w in 𝓝 y, c.term x b n w = 0 := by
  have h := c.φ_eventually_zero hA hx hy
  cases i using Fin.cases with
  | zero =>
    filter_upwards [h] with w hw
    change c.φ (x 0) w • _ = 0
    rw [hw, zero_smul]
  | succ i =>
    have hm : x i.succ ∈ List.ofFn (Fin.tail x) := by
      rw [List.mem_ofFn]
      exact ⟨i, rfl⟩
    filter_upwards [EW_eq_zero_of_mem _ b y hm h c.contDiff_φ hb n] with w hw
    change c.φ (x 0) w • EW c.φ (List.ofFn (Fin.tail x)) b n w = 0
    rw [hw, smul_zero]

/-- The global Whitney sum. -/
noncomputable def glob (c : Cover Γ E) (m : ℕ) (β : (Fin (m + 1) → Γ) → Graded E) : Graded E :=
  fun n y => ∑ᶠ x : Fin (m + 1) → Γ, c.term x (β x) n y

/-- Near a compact set the global sum is the finite sum over the near translates. -/
theorem glob_eventually {m : ℕ} {β : (Fin (m + 1) → Γ) → Graded E} (hβ : ∀ x, Smooth (β x))
    {A : Set E} (hA : IsCompact A) {T : Finset Γ} (hT : c.near A hA ⊆ T) (n : ℕ) {y : E}
    (hy : A ∈ 𝓝 y) : ∀ᶠ w in 𝓝 y, c.glob m β n w =
      WW (fun i : T => c.φ i.1) m (fun x => β (fun j => (x j).1)) n w := by
  classical
  filter_upwards [hy.nhds_set_of_mem] with w hw
  have hw' : w ∈ A := mem_of_mem_nhds hw
  set S : Finset (Fin (m + 1) → Γ) :=
    (univ : Finset (Fin (m + 1) → T)).image fun x j => (x j).1 with hS
  have h1 : c.glob m β n w = ∑ x ∈ S, c.term x (β x) n w := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    have hxT : ∀ i, x i ∈ T := by
      intro i
      by_contra h
      exact hx (c.term_eventually_zero (hβ x) hA (fun h' => h (hT h')) hw n).self_of_nhds
    exact mem_image.2 ⟨fun i => ⟨x i, hxT i⟩, mem_univ _, rfl⟩
  rw [h1, hS, sum_image]
  · unfold WW
    rw [Finset.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun x _ => ?_
    change c.φ (x 0).1 w • EW c.φ (List.ofFn (Fin.tail fun j => (x j).1)) _ n w =
      c.φ (x 0).1 w • EW (fun i : T => c.φ i.1) (List.ofFn (Fin.tail x)) _ n w
    have e : ∀ (l : List T) (b : Graded E),
        EW (fun i : T => c.φ i.1) l b = EW c.φ (l.map Subtype.val) b := by
      intro l b
      induction l with
      | nil => rfl
      | cons i l ih =>
        change W1 (fun i : T => c.φ i.1) i (EW (fun i : T => c.φ i.1) l b) =
          W1 c.φ i.1 (EW c.φ (l.map Subtype.val) b)
        rw [ih]
        funext n
        cases n <;> rfl
    rw [e, List.map_ofFn]
    rfl
  · intro a _ b _ h
    funext j
    exact Subtype.ext (congrFun h j)

theorem contDiff_glob {m : ℕ} {β : (Fin (m + 1) → Γ) → Graded E} (hβ : ∀ x, Smooth (β x)) :
    Smooth (c.glob m β) := by
  intro n
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  have hA : IsCompact (Metric.closedBall y 1) := isCompact_closedBall y 1
  have h := c.glob_eventually hβ hA (subset_refl _) n (Metric.closedBall_mem_nhds y one_pos)
  exact (((Smooth.WW (fun i : c.near _ hA => c.contDiff_φ i.1) m fun x => hβ _) n).contDiffAt
    ).congr_of_eventuallyEq h

/-- The iterated cones of `a`. -/
noncomputable def cones (c : Cover Γ E) (a : Graded E) (m : ℕ) (x : Fin m → Γ) : Graded E :=
  P c.diffeo (List.ofFn x) a

theorem smooth_cones {a : Graded E} (ha : Smooth a) (m : ℕ) (x : Fin m → Γ) :
    Smooth (c.cones a m x) := ha.P _ _

/-- The integrals of `a` over the cones. -/
noncomputable def integrals (c : Cover Γ E) (a : Graded E) (k : ℕ) (x : Fin (k + 1) → Γ) : ℂ :=
  c.cones a k (Fin.tail x) 0 (x 0 • (0 : E)) 0

/-- A cochain as a graded form of degree zero. -/
noncomputable def const0 (z : ℂ) : Graded E := fun n => fun _ => match n with
  | 0 => constOfIsEmpty ℝ E (Fin 0) z
  | _ + 1 => 0

theorem smooth_const0 (z : ℂ) : Smooth (const0 (E := E) z) := fun _ => contDiff_const

/-- The Whitney form of a cochain. -/
noncomputable def whit (c : Cover Γ E) (m : ℕ) (f : (Fin (m + 1) → Γ) → ℂ) : Graded E :=
  c.glob m fun x => const0 (f x)

/-- The global homotopy. -/
noncomputable def homo (c : Cover Γ E) (k : ℕ) (a : Graded E) : Graded E :=
  fun n y => ∑ m ∈ range k, sgn m • c.glob m (c.cones a (m + 1)) n y

theorem contDiff_homo (k : ℕ) {a : Graded E} (ha : Smooth a) : Smooth (c.homo k a) := fun n =>
  ContDiff.sum fun m _ => (c.contDiff_glob (c.smooth_cones ha _) n).const_smul _

/-- **The global homotopy formula.** -/
theorem global_homotopy {a : Graded E} (ha : Smooth a) (hcl : D a = 0) (k : ℕ) (z : E) :
    D (c.homo (k + 1) a) (k + 1) z = a (k + 1) z +
      sgn k • c.whit (k + 1) (c.integrals a (k + 1)) (k + 1) z := by
  set A := Metric.closedBall z 1 with hAdef
  have hA : IsCompact A := isCompact_closedBall z 1
  have hz : A ∈ 𝓝 z := Metric.closedBall_mem_nhds z one_pos
  set T := c.near A hA with hT
  have hsum : ∀ w ∈ Metric.ball z 1, ∑ i : T, c.φ i.1 w = 1 := by
    intro w hw
    have h := c.sum_φ hA (subset_refl T) (Metric.ball_subset_closedBall hw)
    rw [← h]
    exact sum_coe_sort T fun g => c.φ g w
  have key := whitney_homotopy (g := fun i : T => c.diffeo i.1) (φ := fun i : T => c.φ i.1)
    (fun i => c.contDiff_φ i.1) Metric.isOpen_ball hsum ha hcl k z (Metric.mem_ball_self one_pos)
  have hP : ∀ (l : List T), P (fun i : T => c.diffeo i.1) l a = P c.diffeo (l.map Subtype.val) a := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      change K (c.diffeo i.1) (P (fun i : T => c.diffeo i.1) l a) = K (c.diffeo i.1) _
      rw [ih]
  have hh : (c.homo (k + 1) a) k =ᶠ[𝓝 z]
      (hW (fun i : T => c.diffeo i.1) (fun i : T => c.φ i.1) (k + 1) a) k := by
    have h : ∀ᶠ w in 𝓝 z, ∀ m ∈ range (k + 1), c.glob m (c.cones a (m + 1)) k w =
        WW (fun i : T => c.φ i.1) m (fun x => c.cones a (m + 1) (fun j => (x j).1)) k w :=
      (eventually_all_finset _).2 fun m _ =>
        c.glob_eventually (c.smooth_cones ha _) hA (subset_refl _) k hz
    filter_upwards [h] with w hw
    unfold homo hW
    rw [Finset.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun m hm => ?_
    rw [hw m hm]
    have e : (fun x : Fin (m + 1) → T => c.cones a (m + 1) (fun j => (x j).1)) =
        fun x => P (fun i : T => c.diffeo i.1) (List.ofFn x) a := by
      funext x
      rw [hP, List.map_ofFn]
      rfl
    rw [e]
    rfl
  have hw : c.whit (k + 1) (c.integrals a (k + 1)) (k + 1) z =
      whitney (fun i : T => c.φ i.1) (k + 1)
        (integral (fun i : T => c.diffeo i.1) (k := k + 1) a) (k + 1) z := by
    refine (c.glob_eventually (β := fun x => const0 (c.integrals a (k + 1) x))
      (fun x => smooth_const0 _) hA (subset_refl _) (k + 1) hz).self_of_nhds.trans ?_
    have e : (fun x : Fin (k + 2) → T => const0 (E := E) (c.integrals a (k + 1) fun j => (x j).1)) =
        fun x n _ => match n with
          | 0 => constOfIsEmpty ℝ E (Fin 0) (integral (fun i : T => c.diffeo i.1) (k := k + 1) a x)
          | _ + 1 => 0 := by
      funext x n w
      cases n with
      | zero =>
        have e2 : c.integrals a (k + 1) (fun j => (x j).1) =
            integral (fun i : T => c.diffeo i.1) (k := k + 1) a x := by
          unfold integrals integral cones
          rw [hP, List.map_ofFn]
          rfl
        change constOfIsEmpty ℝ E (Fin 0) _ = _
        rw [e2]
      | succ n => rfl
    rw [e]
    rfl
  change extDeriv (c.homo (k + 1) a k) z = _
  rw [hh.extDeriv_eq, hw]
  exact key

end Cover

end RankOneMERigidity.Lib.Whitney
