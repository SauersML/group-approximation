/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Integrable.LimitNorm

/-!
# Convex combinations and equivariant kernels: pointwise estimates

Let `k` be a kernel on a group with values in `[0, 1]` such that `1 - k` is a pseudometric, and let
`c` be a convex combination of points. The number `1 - form k c c` is the mean distance between two
points chosen with the law `c`. If it is small, then most of `c` is close to one point.

* `abs_height_sub_le`: this number changes little from `x` to `s x` where the square of the seminorm
  of `s c - c` is small.
* `height_le`: it is small where the square of the seminorm of `c - δ₁` is small.
* `one_sub_le_of_height`, `one_sub_le_of_height_one`: where it is small, the centre of `c` moves
  little, and it is not far from the point `1`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

variable {G : Type*}

/-! ## Convex combinations -/

theorem total_eq_sum {c : G →₀ ℝ} {F : Finset G} (hF : c.support ⊆ F) :
    total c = ∑ g ∈ F, c g := by
  have h1 := Finsupp.sum_of_support_subset c hF (fun _ s => s • (1 : ℝ)) fun _ _ => zero_smul ℝ _
  rw [total, Finsupp.linearCombination_apply, h1]
  exact Finset.sum_congr rfl fun g _ => by rw [smul_eq_mul, mul_one]

theorem translated_apply [Group G] (s : G) (c : G →₀ ℝ) (g : G) :
    translate s c g = c (s⁻¹ * g) := by
  have h1 := Finsupp.mapDomain_apply_of_injective (mul_right_injective s) c (s⁻¹ * g)
  rw [mul_inv_cancel_left] at h1
  rw [translate, Finsupp.lmapDomain_apply]
  exact h1

theorem isConvexComb_pointMass (g : G) : IsConvexComb (Finsupp.single g (1 : ℝ)) := by
  classical
  refine ⟨fun h => ?_, total_pointMass g 1⟩
  rw [Finsupp.single_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

namespace IsConvexComb

variable {c : G →₀ ℝ}

theorem translated [Group G] (hc : IsConvexComb c) (s : G) :
    IsConvexComb (translate s c) :=
  ⟨fun g => by rw [translated_apply]; exact hc.nonneg _, by rw [total_translated, hc.total_eq]⟩

theorem massOn_eq (hc : IsConvexComb c) {F : Finset G} (hF : c.support ⊆ F) :
    massOn F c = 1 := by
  rw [← hc.total_eq, total_eq_sum hF, massOn]
  exact Finset.sum_congr rfl fun g _ => abs_of_nonneg (hc.nonneg g)

theorem linear_eq (L : (G →₀ ℝ) →ₗ[ℝ] ℝ) (a : G →₀ ℝ) :
    L a = ∑ g ∈ a.support, a g * L (Finsupp.single g 1) := by
  have h1 : L = Finsupp.linearCombination ℝ fun g => L (Finsupp.single g 1) := by
    refine Finsupp.lhom_ext fun g t => ?_
    rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [h1, Finsupp.linearCombination_apply]
  exact Finset.sum_congr rfl fun g _ => smul_eq_mul _ _

/-- A linear function is at most `M` at a convex combination if it is at most `M` at the points. -/
theorem linear_le (hc : IsConvexComb c) (L : (G →₀ ℝ) →ₗ[ℝ] ℝ) {M : ℝ}
    (h : ∀ g, L (Finsupp.single g 1) ≤ M) : L c ≤ M := by
  rw [linear_eq L c]
  calc ∑ g ∈ c.support, c g * L (Finsupp.single g 1) ≤ ∑ g ∈ c.support, c g * M :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (hc.nonneg g)
    _ = M := by rw [← Finset.sum_mul, ← total_eq_sum subset_rfl, hc.total_eq, one_mul]

/-- A linear function is at least as large at some point of the support as at the convex
combination. -/
theorem exists_le_linear (hc : IsConvexComb c) (L : (G →₀ ℝ) →ₗ[ℝ] ℝ) :
    ∃ g ∈ c.support, L c ≤ L (Finsupp.single g 1) := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hne : c.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    have h1 := hc.total_eq
    rw [map_zero] at h1
    exact zero_ne_one h1
  have h2 : ∑ g ∈ c.support, c g * L (Finsupp.single g 1) < ∑ g ∈ c.support, c g * L c := by
    refine Finset.sum_lt_sum_of_nonempty hne fun g hg => ?_
    have h3 : 0 < c g := lt_of_le_of_ne (hc.nonneg g) (Finsupp.mem_support_iff.1 hg).symm
    exact mul_lt_mul_of_pos_left (hcon g hg) h3
  rw [← linear_eq L c, ← Finset.sum_mul, ← total_eq_sum subset_rfl, hc.total_eq, one_mul] at h2
  exact lt_irrefl _ h2

end IsConvexComb

/-! ## Kernels of pseudometrics -/

/-- `1 - k` is a pseudometric with values in `[0, 1]`. -/
structure IsClose (k : G → G → ℝ) : Prop where
  nonneg : ∀ g h, 0 ≤ k g h
  le_one : ∀ g h, k g h ≤ 1
  symm : ∀ g h, k g h = k h g
  self : ∀ g, k g g = 1
  triangle : ∀ g h l, k g h + k h l ≤ 1 + k g l

namespace IsClose

variable {k : G → G → ℝ}

theorem abs_le_one (hk : IsClose k) (g h : G) : |k g h| ≤ 1 := by
  rw [abs_of_nonneg (hk.nonneg g h)]
  exact hk.le_one g h

/-- The triangle inequality for convex combinations. -/
theorem form_triangle (hk : IsClose k) {a b c : G →₀ ℝ} (ha : IsConvexComb a)
    (hb : IsConvexComb b) (hc : IsConvexComb c) :
    form k a b + form k b c ≤ 1 + form k a c := by
  have h1 : ∀ g l, form k (Finsupp.single g 1) b + form k b (Finsupp.single l 1) ≤ 1 + k g l := by
    intro g l
    refine hb.linear_le (form k (Finsupp.single g 1) + (form k).flip (Finsupp.single l 1))
      fun h => ?_
    rw [LinearMap.add_apply, LinearMap.flip_apply, form_single_single, form_single_single]
    simp only [one_mul]
    exact hk.triangle g h l
  have h2 : ∀ l, form k a b - form k a (Finsupp.single l 1) ≤
      1 - form k b (Finsupp.single l 1) := by
    intro l
    refine ha.linear_le ((form k).flip b - (form k).flip (Finsupp.single l 1)) fun g => ?_
    rw [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.flip_apply, form_single_single]
    simp only [one_mul]
    linarith [h1 g l]
  have h3 : form k b c - form k a c ≤ 1 - form k a b := by
    refine hc.linear_le (form k b - form k a) fun l => ?_
    rw [LinearMap.sub_apply]
    linarith [h2 l]
  linarith

theorem form_single_self (hk : IsClose k) (g : G) :
    form k (Finsupp.single g 1) (Finsupp.single g 1) = 1 := by
  rw [form_single_single, hk.self, one_mul, one_mul]

variable {c c' : G →₀ ℝ} {F : Finset G} {e σ : ℝ}

/-- The change of `form k c c` between two convex combinations. -/
theorem abs_form_sub_form_le_of_small (hk : IsClose k) (hn : NearPSD F k e)
    (hc : IsConvexComb c) (hc' : IsConvexComb c') (hF : c.support ⊆ F) (hF' : c'.support ⊆ F)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hQ : |form k (c' - c) (c' - c)| ≤ σ ^ 2) (he0 : 0 ≤ e)
    (he : e ≤ σ ^ 2) : |form k c' c' - form k c c| ≤ 11 * σ := by
  have hu : massOn F (c' - c) ≤ 2 := by
    refine (massOn_sub_le F c' c).trans ?_
    rw [hc.massOn_eq hF, hc'.massOn_eq hF']
    norm_num
  have hv : massOn F (c' + c) ≤ 2 := by
    refine (massOn_add_le F c' c).trans ?_
    rw [hc.massOn_eq hF, hc'.massOn_eq hF']
    norm_num
  have hu0 := massOn_nonneg F (c' - c)
  have hv0 := massOn_nonneg F (c' + c)
  have hsu := support_sub_subset hF' hF
  have hsv := support_add_subset hF' hF
  have h1 : form k (c' - c) (c' + c) = form k c' c' - form k c c := by
    rw [map_sub, LinearMap.sub_apply, map_add, map_add, form_comm hk.symm c c']
    ring
  have h2 := hn.abs_form_le hsu hsv hσ0
  have h3 : |form k (c' + c) (c' + c)| ≤ 4 := by
    refine (abs_form_le_of_abs_le hsv hsv fun g _ h _ => hk.abs_le_one g h).trans ?_
    nlinarith
  have h4 : massOn F (c' - c) ^ 2 * e ≤ 4 * σ ^ 2 := by
    have : massOn F (c' - c) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have h5 : massOn F (c' + c) ^ 2 * e ≤ 4 * σ ^ 2 := by
    have : massOn F (c' + c) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have h6 : massOn F (c' - c) * massOn F (c' + c) * e ≤ 4 * σ ^ 2 := by
    have : massOn F (c' - c) * massOn F (c' + c) ≤ 4 := by nlinarith
    nlinarith
  have h7 : (|form k (c' - c) (c' - c)| + massOn F (c' - c) ^ 2 * e) / σ ≤ 5 * σ := by
    rw [div_le_iff₀ hσ0]
    nlinarith
  have h8 : σ * (|form k (c' + c) (c' + c)| + massOn F (c' + c) ^ 2 * e) ≤ 8 * σ := by
    have : |form k (c' + c) (c' + c)| + massOn F (c' + c) ^ 2 * e ≤ 8 := by nlinarith
    nlinarith
  have h9 : σ ^ 2 ≤ σ := by nlinarith
  rw [h1, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h2
  linarith

/-- If `c` is close to the point `1`, then `form k c c` is close to `1`. -/
theorem one_sub_form_le_of_small [Group G] (hk : IsClose k) (hn : NearPSD F k e)
    (hc : IsConvexComb c) (hF : c.support ⊆ F) (h1F : (1 : G) ∈ F) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hQ : |form k (c - Finsupp.single 1 1) (c - Finsupp.single 1 1)| ≤ σ ^ 2) (he0 : 0 ≤ e)
    (he : e ≤ σ ^ 2) : 1 - form k c c ≤ 15 * σ := by
  classical
  set d : G →₀ ℝ := Finsupp.single 1 1 with hd
  have hd1 : IsConvexComb d := isConvexComb_pointMass 1
  have hdF : d.support ⊆ F :=
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 h1F)
  have hu : massOn F (c - d) ≤ 2 := by
    refine (massOn_sub_le F c d).trans ?_
    rw [hc.massOn_eq hF, hd1.massOn_eq hdF]
    norm_num
  have hu0 := massOn_nonneg F (c - d)
  have hsu := support_sub_subset hF hdF
  have h1 := hn.abs_form_le hsu hdF hσ0
  have hdd : form k d d = 1 := hk.form_single_self 1
  rw [hd1.massOn_eq hdF, hdd, abs_one, one_pow, one_mul, mul_one] at h1
  have h2 : form k c c = form k (c - d) (c - d) + 2 * form k (c - d) d + 1 := by
    have h3 := form_add_add hk.symm (c - d) d
    rw [sub_add_cancel, hdd] at h3
    exact h3
  have h4 : massOn F (c - d) ^ 2 * e ≤ 4 * σ ^ 2 := by
    have : massOn F (c - d) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have h6 : massOn F (c - d) * e ≤ 2 * σ ^ 2 := by nlinarith
  have h7 : (|form k (c - d) (c - d)| + massOn F (c - d) ^ 2 * e) / σ ≤ 5 * σ := by
    rw [div_le_iff₀ hσ0]
    nlinarith
  have h9 : σ ^ 2 ≤ σ := by nlinarith
  have h8 : σ * (1 + e) ≤ 2 * σ := by nlinarith
  have h10 := (abs_le.1 h1).1
  have h11 := (abs_le.1 hQ).1
  rw [h2]
  linarith

/-- Two centres `g` of `c` and `g'` of `c'` are close if `c` and `c'` are. -/
theorem one_sub_le_of_centres (hk : IsClose k) (hc : IsConvexComb c) (hc' : IsConvexComb c')
    {g g' : G} {τ : ℝ} (h1 : 1 - form k c c ≤ τ) (h2 : 1 - form k c' c' ≤ τ)
    (hg : form k c c ≤ form k (Finsupp.single g 1) c)
    (hg' : form k c' c' ≤ form k (Finsupp.single g' 1) c')
    (hQ : |form k (c' - c) (c' - c)| ≤ 2 * τ) : 1 - k g g' ≤ 4 * τ := by
  have h3 := form_sub_sub hk.symm c' c
  have h4 := (abs_le.1 hQ).2
  have h5 := hk.form_triangle (isConvexComb_pointMass g) hc hc'
  have h6 := hk.form_triangle (isConvexComb_pointMass g) hc' (isConvexComb_pointMass g')
  rw [form_single_single, one_mul, one_mul, form_comm hk.symm c' (Finsupp.single g' 1)] at h6
  rw [form_comm hk.symm c c'] at h5
  linarith

/-- A centre `g` of `c` is close to the point `1` if `c` is. -/
theorem one_sub_le_of_centre_one [Group G] (hk : IsClose k) (hc : IsConvexComb c) {g : G} {τ : ℝ}
    (h1 : 1 - form k c c ≤ τ) (hg : form k c c ≤ form k (Finsupp.single g 1) c) :
    1 - k 1 g ≤
      2 * τ + |form k (c - Finsupp.single 1 1) (c - Finsupp.single 1 1)| / 2 := by
  have h3 := form_sub_sub hk.symm c (Finsupp.single 1 1)
  rw [hk.form_single_self 1] at h3
  have h4 := le_abs_self (form k (c - Finsupp.single 1 1) (c - Finsupp.single 1 1))
  have h5 := hk.form_triangle (isConvexComb_pointMass 1) hc (isConvexComb_pointMass g)
  rw [form_single_single, one_mul, one_mul, form_comm hk.symm c (Finsupp.single g 1),
    form_comm hk.symm (Finsupp.single 1 1) c] at h5
  have h6 : form k c c ≤ 1 := by
    have h7 := hk.form_triangle hc hc hc
    linarith
  linarith

end IsClose

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
