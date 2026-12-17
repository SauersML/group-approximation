/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Covering.Fold
public import LochNessFiniteQuotients.Covering.Lifting
public import LochNessFiniteQuotients.Surface.Curve

/-!
# One sheet of the surface `w² = sin (π z)`, over a part of the upper half-plane

The map `base : Dom → Surface`, `d ↦ (foldZ d, rootW d)`, covers one sheet of the surface.

* `base_turn`: the half turns exchange the two sheets, that is, they change `w` into `-w` (`swap`).
* `exists_base`: every point of the surface lies on this sheet or on the other one.
* `isProperMap_base`: the map is proper.
* The group `F` of the products of an even number of half turns acts properly discontinuously.
-/

@[expose] public section

set_option autoImplicit false

open Topology unitInterval
open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace LochNessFiniteQuotients.HalfPlane

/-! ### The exchange of the sheets -/

/-- The exchange of the two sheets, `(z, w) ↦ (z, -w)`. -/
def swap (x : Surface) : Surface := ⟨(x.1.1, -x.1.2), (neg_sq _).trans x.2⟩

theorem swap_swap (x : Surface) : swap (swap x) = x :=
  Subtype.ext (Prod.ext rfl (neg_neg _))

theorem continuous_swap : Continuous swap :=
  ((continuous_fst.comp continuous_subtypeVal).prodMk
    (continuous_snd.comp continuous_subtypeVal).neg).subtype_mk _

/-! ### One sheet -/

/-- The map from `Dom` onto one sheet. -/
def base (d : Dom) : Surface := ⟨(foldZ d.1, rootW d.1), rootW_sq d.2⟩

theorem continuous_base : Continuous base :=
  ((continuous_foldZ.comp continuous_subtypeVal).prodMk continuous_rootW).subtype_mk _

theorem base_turn {n : ℤ} {d d' : Dom} (h : nsq n d.1 = 1 / 4) (h' : d'.1 = turn n • d.1) :
    base d' = swap (base d) := by
  apply Subtype.ext
  change (foldZ d'.1, rootW d'.1) = (foldZ d.1, -rootW d.1)
  rw [h', foldZ_turn h, rootW_turn h]

/-- Every point of the surface lies on this sheet or on the other one. -/
theorem exists_base (x : Surface) : ∃ d, base d = x ∨ base d = swap x := by
  obtain ⟨d, hd, hZ⟩ := exists_foldZ_eq x.1.1
  have h1 : rootW d ^ 2 = x.1.2 ^ 2 := by rw [rootW_sq hd, hZ, x.2]
  refine ⟨⟨d, hd⟩, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h2 | h2
  · exact Or.inl (Subtype.ext (Prod.ext hZ h2))
  · exact Or.inr (Subtype.ext (Prod.ext hZ h2))

/-- The map onto one sheet is proper. -/
theorem isProperMap_base : IsProperMap base := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_base, fun K hK => ?_⟩
  have h1 : IsCompact ((fun x : Surface => x.1.1) '' K) :=
    hK.image (continuous_fst.comp continuous_subtypeVal)
  have h2 := isClosed_dom.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_foldZ h1)
  exact h2.of_isClosed_subset (hK.isClosed.preimage continuous_base)
    fun d hd => ⟨d.2, base d, hd, rfl⟩

/-! ### The half circles near a point -/

/-- Near a point over `[n, n + 1)` only the `n`-th half circle is close. -/
theorem eventually_lt_nsq {n : ℤ} {d : ℍ} (h1 : (n : ℝ) ≤ d.re) (h2 : d.re < n + 1) :
    ∀ᶠ z in 𝓝 d, ∀ k : ℤ, k ≠ n → 1 / 4 < nsq k z := by
  have hy : 0 < d.im ^ 2 := pow_pos d.im_pos 2
  have e1 : ∀ᶠ z : ℍ in 𝓝 d, (n : ℝ) - 1 < z.re :=
    (UpperHalfPlane.continuous_re.tendsto d).eventually_const_lt (by linarith)
  have e2 : ∀ᶠ z : ℍ in 𝓝 d, z.re < n + 1 :=
    (UpperHalfPlane.continuous_re.tendsto d).eventually_lt_const h2
  have e3 : ∀ᶠ z : ℍ in 𝓝 d, 1 / 4 < nsq (n - 1) z := by
    refine ((continuous_nsq (n - 1)).tendsto d).eventually_const_lt ?_
    have h3 : 1 / 2 ≤ d.re - (((n - 1 : ℤ) : ℝ) + 1 / 2) := by
      push_cast
      linarith
    unfold nsq
    nlinarith
  filter_upwards [e1, e2, e3] with z a1 a2 a3 k hk
  have hz : 0 < z.im ^ 2 := pow_pos z.im_pos 2
  rcases lt_or_gt_of_ne hk with h3 | h3
  · rcases (by omega : k = n - 1 ∨ k + 2 ≤ n) with h4 | h4
    · rw [h4]
      exact a3
    · have h5 : (k : ℝ) + 2 ≤ n := by exact_mod_cast h4
      have h6 : 1 / 2 < z.re - (k + 1 / 2) := by linarith
      unfold nsq
      nlinarith
  · have h5 : (n : ℝ) + 1 ≤ k := by exact_mod_cast h3
    have h6 : z.re - (k + 1 / 2) < -(1 / 2) := by linarith
    unfold nsq
    nlinarith

/-! ### The action of `F` -/

instance properlyDiscontinuousSMul_F : ProperlyDiscontinuousSMul F ℍ where
  finite_disjoint_inter_image := by
    intro K L hK hL
    have h1 := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := SL(2, ℤ)) hK hL
    exact h1.preimage (f := ((↑) : F → SL(2, ℤ))) Subtype.val_injective.injOn

end LochNessFiniteQuotients.HalfPlane

end
