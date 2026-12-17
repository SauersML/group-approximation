/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LochNessFiniteQuotients.Solution

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known, at least one
where it holds and one where it fails. So a definition that is always true or always false by
accident would be noticed. Nothing here is part of the compared statements.
-/

set_option autoImplicit false

namespace LochNessFiniteQuotients

open Set Topology

/-! ### The surface -/

/-- `(1 / 2, 1)` is a point of the surface, because `sin (π / 2) = 1`. -/
example : ((1 / 2 : ℂ), (1 : ℂ)) ∈ {q : ℂ × ℂ | q.2 ^ 2 = Complex.sin (Real.pi * q.1)} := by
  change (1 : ℂ) ^ 2 = Complex.sin (Real.pi * (1 / 2))
  rw [mul_one_div, Complex.sin_pi_div_two, one_pow]

/-- `(1 / 2, 0)` is not. -/
example : ((1 / 2 : ℂ), (0 : ℂ)) ∉ {q : ℂ × ℂ | q.2 ^ 2 = Complex.sin (Real.pi * q.1)} := by
  intro h
  have h1 : (0 : ℂ) ^ 2 = Complex.sin (Real.pi * (1 / 2)) := h
  rw [mul_one_div, Complex.sin_pi_div_two, zero_pow two_ne_zero] at h1
  exact zero_ne_one h1

/-! ### The Loch Ness monster surface -/

/-- `Surface` has all the properties. -/
example : HasHolomorphicAtlas Surface ∧ OneEnd Surface ∧ InfiniteGenus Surface :=
  ⟨isLochNessMonster_surface.orientable, isLochNessMonster_surface.oneEnd,
    isLochNessMonster_surface.infiniteGenus⟩

/-- A single point is not a surface: a chart would make a point of the plane open. -/
example : ¬ HasHolomorphicAtlas Unit := by
  rintro ⟨A, hA, -⟩
  obtain ⟨e, -, he⟩ := hA ()
  have h1 : e.target = {e ()} := by
    refine Subset.antisymm (fun v hv => ?_) (singleton_subset_iff.2 (e.map_source he))
    have h2 : e (e.symm v) = e () := congrArg e (Subsingleton.elim _ _)
    exact mem_singleton_iff.2 ((e.right_inv hv).symm.trans h2)
  have h3 : IsOpen ({e ()} : Set ℂ) := by
    rw [← h1]
    exact e.open_target
  exact not_isOpen_singleton (e ()) h3

/-- The real line has two ends. -/
example : ¬ OneEnd ℝ := not_oneEnd_real

/-- A compact space has no end. -/
example : ¬ OneEnd unitInterval := by
  intro h
  obtain ⟨K, -, h1, h2⟩ := h univ isCompact_univ
  obtain ⟨x, hx⟩ := h2.nonempty
  exact (mem_compl_iff K x).1 hx (h1 (mem_univ x))

/-- The real line contains no simple closed curve, so its genus is not infinite. For a continuous
function on the circle the values at some two opposite points agree. -/
example : ¬ InfiniteGenus ℝ := by
  intro h
  obtain ⟨c, hc, -⟩ := h 1
  obtain ⟨hcont, hinj⟩ := hc 0
  let e : ℝ → Metric.sphere (0 : ℂ) 1 := fun t => ⟨Complex.exp (t * Complex.I), by
    rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]⟩
  have hI : Continuous fun _ : ℝ => Complex.I := continuous_const
  have ht : Continuous fun t : ℝ => (t : ℂ) * Complex.I := Complex.continuous_ofReal.mul hI
  have he' : Continuous fun t : ℝ => Complex.exp (t * Complex.I) := Complex.continuous_exp.comp ht
  have he : Continuous e := he'.subtype_mk _
  let g : ℝ → ℝ := fun t => c 0 (e t) - c 0 (e (t + Real.pi))
  have hg1 : Continuous fun t : ℝ => c 0 (e t) := hcont.comp he
  have hp : Continuous fun _ : ℝ => Real.pi := continuous_const
  have hs : Continuous fun t : ℝ => t + Real.pi := continuous_id.add hp
  have hg2 : Continuous fun t : ℝ => c 0 (e (t + Real.pi)) := hcont.comp (he.comp hs)
  have hg3 : Continuous fun t : ℝ => c 0 (e t) - c 0 (e (t + Real.pi)) := hg1.sub hg2
  have hg : Continuous g := hg3
  have h1 : e (0 + Real.pi + Real.pi) = e 0 := by
    apply Subtype.ext
    change Complex.exp (((0 + Real.pi + Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I)
    have h2 : ((0 + Real.pi + Real.pi : ℝ) : ℂ) * Complex.I =
        ((0 : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    exact (congrArg Complex.exp h2).trans (Complex.exp_periodic _)
  have h3 : g (0 + Real.pi) = -g 0 := by
    change c 0 (e (0 + Real.pi)) - c 0 (e (0 + Real.pi + Real.pi)) =
      -(c 0 (e 0) - c 0 (e (0 + Real.pi)))
    rw [h1]
    ring
  obtain ⟨t, h0⟩ : (0 : ℝ) ∈ range g := by
    rcases le_total (g 0) 0 with h4 | h4
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨0, h4⟩ ⟨0 + Real.pi, by rw [h3]; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨0 + Real.pi, by rw [h3]; linarith⟩ ⟨0, h4⟩
  have h0' : c 0 (e t) - c 0 (e (t + Real.pi)) = 0 := h0
  have h5 : Complex.exp ((t : ℂ) * Complex.I) = Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I) :=
    congrArg Subtype.val (hinj (sub_eq_zero.1 h0'))
  have h6 : ((t + Real.pi : ℝ) : ℂ) * Complex.I = t * Complex.I + Real.pi * Complex.I := by
    push_cast
    ring
  rw [h6, Complex.exp_add, Complex.exp_pi_mul_I] at h5
  exact Complex.exp_ne_zero ((t : ℂ) * Complex.I) (by linear_combination h5 / 2)

/-- The real line is not the Loch Ness monster surface. -/
example : ¬ IsLochNessMonster ℝ := fun h => not_oneEnd_real h.oneEnd

/-! ### Winding numbers and orientation -/

/-- A constant curve goes `0` times round `0`. -/
example : Winds (fun _ => 1) 0 :=
  ⟨fun _ => 0, continuous_const, fun _ => Complex.exp_zero, by simp⟩

/-- It does not go once round `0`. -/
example : ¬ Winds (fun _ => 1) 1 := by
  intro h
  have h0 : Winds (fun _ => 1) 0 :=
    ⟨fun _ => 0, continuous_const, fun _ => Complex.exp_zero, by simp⟩
  exact one_ne_zero (h.unique h0)

/-- A curve that meets `0` has no winding number. -/
example (k : ℤ) : ¬ Winds (fun _ => 0) k := fun h => h.ne_zero 0 rfl

/-- The identity preserves the orientation, the reflection `(z, w) ↦ (conj z, conj w)` does not. -/
example : (1 : Surface ≃ₜ Surface) ∈ orientationPreserving ∧ conjugation ∉ orientationPreserving :=
  ⟨orientationPreserving.one_mem, conjugation_notMem⟩

/-! ### Isotopy and compact support -/

/-- A translation of the line is isotopic to the identity. -/
example : Homeomorph.addRight (1 : ℝ) ∈ isotopicToId ℝ := by
  refine ⟨fun t => Homeomorph.addRight (t : ℝ), ?_, ?_, ?_⟩
  · have h1 : Continuous fun q : unitInterval × ℝ => (q.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have h2 : Continuous fun q : unitInterval × ℝ => q.2 + (q.1 : ℝ) := continuous_snd.add h1
    exact h2
  · ext x
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    change x + ((0 : unitInterval) : ℝ) = x
    rw [h0, add_zero]
  · have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    exact congrArg Homeomorph.addRight h1

/-- The exchange of two isolated points is not. -/
example : (Homeomorph.mk (Equiv.swap false true) continuous_of_discreteTopology
    continuous_of_discreteTopology) ∉ isotopicToId Bool := by
  rintro ⟨F, hF, F0, F1⟩
  have h0 : Continuous fun t : unitInterval => (t, false) := continuous_id.prodMk continuous_const
  have h1 : Continuous fun t => F t false := hF.comp h0
  have h2 : F 0 false = F 1 false := h1.isConst_of_preconnectedSpace 0 1
  rw [F0, F1] at h2
  have h3 : Equiv.swap false true false = true := Equiv.swap_apply_left false true
  exact Bool.false_ne_true (h2.trans h3)

/-- The identity has compact support, a translation of the line does not. -/
example : (1 : ℝ ≃ₜ ℝ) ∈ compactSupport ℝ ∧ Homeomorph.addRight (1 : ℝ) ∉ compactSupport ℝ := by
  refine ⟨(compactSupport ℝ).one_mem, ?_⟩
  rintro ⟨K, hK, h⟩
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem K).1 hK.ne_univ
  have h1 : x + 1 = x := h x hx
  linarith

/-! ### The mapping class group -/

/-- The mapping class group is not trivial. -/
example : Nontrivial MappingClassGroup := by
  obtain ⟨ρ, h⟩ := mappingClassGroup_exists_hom_perm (Fin 2)
  have h1 : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ≠ 1 := fun h2 => by
    have h3 : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) 0 = 0 := by rw [h2, Equiv.Perm.one_apply]
    rw [Equiv.swap_apply_left] at h3
    exact absurd h3 (by decide)
  haveI : Nontrivial (Equiv.Perm (Fin 2)) := ⟨⟨_, _, h1⟩⟩
  exact h.nontrivial

end LochNessFiniteQuotients
