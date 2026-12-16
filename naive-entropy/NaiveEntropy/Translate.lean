/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/NaiveEntropy/Translate.lean` in the repository
SauersML/group-approximation (commit 59ef215f2).
-/
module

public import Mathlib.GroupTheory.CosetCover
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Moving a finite set away from itself

`exists_translate_disjoint`: in an infinite group some right translate `E t` is disjoint from `F`.

`exists_translate_apart`: if every `g ∈ G₀` has infinitely many conjugates, then for some `s` the sets `E s` and
`E s g` are disjoint, for all `g ∈ G₀`.  Otherwise `s g s⁻¹ ∈ E⁻¹ E` for every `s` and some `g ∈ G₀`, so finitely
many left cosets of centralizers cover the group, and by a theorem of B. H. Neumann one of these centralizers
has finite index.
-/

@[expose] public section

set_option autoImplicit false

namespace NaiveEntropy

open scoped Pointwise

variable {Γ : Type*} [Group Γ]

/-- An element whose centralizer has finite index has only finitely many conjugates. -/
theorem finite_conjugatesOf {g : Γ} (h : (Subgroup.centralizer {g} : Subgroup Γ).FiniteIndex) :
    (conjugatesOf g).Finite := by
  have := h
  have h1 : Finite (Γ ⧸ (Subgroup.centralizer {g} : Subgroup Γ)) := inferInstance
  refine (Set.finite_range fun q : Γ ⧸ (Subgroup.centralizer {g} : Subgroup Γ) => q.out * g * q.out⁻¹).subset ?_
  intro b hb
  obtain ⟨c, hc⟩ := isConj_iff.1 (show IsConj g b from hb)
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.centralizer {g} : Subgroup Γ) c
  have h2 : (z : Γ) * g = g * z := (Subgroup.mem_centralizer_singleton_iff.1 z.2).eq
  refine ⟨(c : Γ ⧸ (Subgroup.centralizer {g} : Subgroup Γ)), ?_⟩
  show (c : Γ ⧸ (Subgroup.centralizer {g} : Subgroup Γ)).out * g
    * (c : Γ ⧸ (Subgroup.centralizer {g} : Subgroup Γ)).out⁻¹ = b
  rw [hz, ← hc, mul_inv_rev, mul_assoc c (z : Γ) g, h2]
  simp only [mul_assoc, mul_inv_cancel_left]

variable [DecidableEq Γ]

theorem exists_translate_disjoint [Infinite Γ] (E F : Finset Γ) : ∃ t : Γ, Disjoint F (E.image fun e => e * t) := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((E ×ˢ F).image fun p => p.1⁻¹ * p.2)
  refine ⟨t, Finset.disjoint_left.2 fun x hx hx' => ht ?_⟩
  obtain ⟨e, he, hex⟩ : ∃ e ∈ E, e * t = x := Finset.mem_image.1 hx'
  refine Finset.mem_image.2 ⟨(e, x), Finset.mk_mem_product he hx, ?_⟩
  show e⁻¹ * x = t
  rw [← hex, inv_mul_cancel_left]

theorem exists_translate_apart (E G₀ : Finset Γ) (hG : ∀ g ∈ G₀, ¬(conjugatesOf g).Finite) :
    ∃ s : Γ, ∀ g ∈ G₀, Disjoint (E.image fun e => e * s) ((E.image fun e => e * s).image fun e => e * g) := by
  classical
  by_contra hcon
  have h1 : ∀ s : Γ, ∃ g ∈ G₀, ∃ a ∈ E, ∃ b ∈ E, s * g * s⁻¹ = b⁻¹ * a := by
    intro s
    by_contra h
    refine hcon ⟨s, fun g hg => Finset.disjoint_left.2 fun x hx hx' => h ?_⟩
    obtain ⟨a, ha, hax⟩ : ∃ a ∈ E, a * s = x := Finset.mem_image.1 hx
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ E.image fun e => e * s, y * g = x := Finset.mem_image.1 hx'
    obtain ⟨b, hb, hby⟩ : ∃ b ∈ E, b * s = y := Finset.mem_image.1 hy
    refine ⟨g, hg, a, ha, b, hb, ?_⟩
    have h2 : a * s = b * s * g := by rw [hax, hby, hyx]
    have h3 : a = b * s * g * s⁻¹ := by rw [← h2, mul_inv_cancel_right]
    rw [h3]
    simp only [mul_assoc, inv_mul_cancel_left]
  obtain ⟨r, hr⟩ : ∃ r : Γ × Γ × Γ → Γ, ∀ (i : Γ × Γ × Γ) (s : Γ), s * i.1 * s⁻¹ = i.2.2⁻¹ * i.2.1 →
      r i * i.1 * (r i)⁻¹ = i.2.2⁻¹ * i.2.1 := by
    refine ⟨fun i => if h : ∃ s : Γ, s * i.1 * s⁻¹ = i.2.2⁻¹ * i.2.1 then h.choose else 1, fun i s hs => ?_⟩
    have h : ∃ s : Γ, s * i.1 * s⁻¹ = i.2.2⁻¹ * i.2.1 := ⟨s, hs⟩
    show (if h : ∃ s : Γ, s * i.1 * s⁻¹ = i.2.2⁻¹ * i.2.1 then h.choose else 1) * i.1
      * (if h : ∃ s : Γ, s * i.1 * s⁻¹ = i.2.2⁻¹ * i.2.1 then h.choose else 1)⁻¹ = i.2.2⁻¹ * i.2.1
    rw [dite_eq_left h]
    exact h.choose_spec
  have hcov : ⋃ i ∈ G₀ ×ˢ E ×ˢ E, r i • ((Subgroup.centralizer {i.1} : Subgroup Γ) : Set Γ) = Set.univ := by
    refine Set.eq_univ_of_forall fun s => ?_
    obtain ⟨g, hg, a, ha, b, hb, h⟩ := h1 s
    refine Set.mem_iUnion₂.2 ⟨(g, a, b), Finset.mk_mem_product hg (Finset.mk_mem_product ha hb), ?_⟩
    have h2 : r (g, a, b) * g * (r (g, a, b))⁻¹ = b⁻¹ * a := hr (g, a, b) s h
    refine Set.mem_smul_set_iff_inv_smul_mem.2 (SetLike.mem_coe.2
      (Subgroup.mem_centralizer_singleton_iff.2 (?_ : _ = _)))
    show (r (g, a, b))⁻¹ * s * g = g * ((r (g, a, b))⁻¹ * s)
    obtain ⟨R, hR⟩ : ∃ R, R = r (g, a, b) := ⟨_, rfl⟩
    rw [← hR] at h2 ⊢
    have h3 : s * g = R * g * R⁻¹ * s := by rw [h2, ← h, inv_mul_cancel_right]
    rw [mul_assoc, h3]
    simp only [mul_assoc, inv_mul_cancel_left]
  obtain ⟨i, hi, hfin⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcov
  exact hG i.1 (Finset.mem_product.1 hi).1 (finite_conjugatesOf hfin)

end NaiveEntropy
