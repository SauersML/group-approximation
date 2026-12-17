/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GkpCommuting.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Tactic

/-!
# Residually finite groups and their free actions are sofic

`HasFiniteImages G` says that every element of `G` other than `1` has an image other than `1` in
some finite group. Such a group is sofic, and so is every free action of it.
-/

@[expose] public section

set_option autoImplicit false

namespace GkpCommuting

/-- The group is residually finite: finite quotients separate its elements from `1`. -/
def HasFiniteImages (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (K : Type) (_ : Group K) (_ : Finite K) (f : G →* K), f g ≠ 1

variable {G : Type} [Group G]

/-- In a residually finite group, some finite image separates the elements of a finite set. -/
theorem HasFiniteImages.exists_injOn (hG : HasFiniteImages G) (F : Finset G) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (f : G →* K),
      ∀ x ∈ F, ∀ y ∈ F, f x = f y → x = y := by
  classical
  have h1 : ∀ g : G, ∃ (K : Type) (_ : Group K) (_ : Finite K) (f : G →* K), g ≠ 1 → f g ≠ 1 := by
    intro g
    by_cases hg : g = 1
    · exact ⟨PUnit, inferInstance, inferInstance, 1, fun h => absurd hg h⟩
    · obtain ⟨K, i1, i2, f, hf⟩ := hG g hg
      exact ⟨K, i1, i2, f, fun _ => hf⟩
  choose K i1 i2 f hf using h1
  refine ⟨∀ q : F × F, K ((q.1 : G)⁻¹ * q.2), inferInstance, inferInstance,
    MonoidHom.pi fun q => f ((q.1 : G)⁻¹ * q.2), fun x hx y hy hxy => ?_⟩
  by_contra hne
  have h2 : x⁻¹ * y ≠ 1 := fun h => hne (inv_mul_eq_one.mp h)
  have h3 : f (x⁻¹ * y) x = f (x⁻¹ * y) y := congrFun hxy (⟨x, hx⟩, ⟨y, hy⟩)
  refine hf _ h2 ?_
  rw [map_mul, map_inv, h3, inv_mul_cancel]

/-- The finite set underlying a finite group. -/
noncomputable def carrierOf (K : Type) [Finite K] : FiniteCarrier :=
  ⟨K, Fintype.ofFinite K, Classical.decEq K⟩

/-- Left multiplication by the image in a finite group. -/
noncomputable def leftModel {K : Type} [Group K] [Finite K] (f : G →* K) :
    G → Equiv.Perm (carrierOf K) := fun g => (Equiv.mulLeft (f g) : Equiv.Perm K)

theorem leftModel_apply {K : Type} [Group K] [Finite K] (f : G →* K) (g : G) (a : K) :
    leftModel f g a = f g * a := rfl

theorem leftModel_isUnital {K : Type} [Group K] [Finite K] (f : G →* K) :
    IsUnital (A := carrierOf K) (leftModel f) := by
  refine Equiv.ext fun a => ?_
  change K at a
  show f 1 * a = a
  rw [map_one, one_mul]

theorem leftModel_isMultiplicative {K : Type} [Group K] [Finite K] (f : G →* K) (F : Finset G)
    {ε : ℝ} (hε : 0 < ε) : IsMultiplicative (A := carrierOf K) (leftModel f) F ε := by
  intro g _ h _
  have h1 : leftModel f (g * h) = leftModel f g * leftModel f h := by
    refine Equiv.ext fun a => ?_
    change K at a
    show f (g * h) * a = f g * (f h * a)
    rw [map_mul, mul_assoc]
  have h2 : (Finset.univ.filter fun a : carrierOf K => (leftModel f g * leftModel f h) a ≠
      (leftModel f g * leftModel f h) a) = ∅ :=
    Finset.filter_false_of_mem fun a _ h3 => h3 rfl
  rw [h1, hammingDist, h2, Finset.card_empty, Nat.cast_zero, zero_div]
  exact hε

theorem carrierOf_card_pos (K : Type) [Group K] [Finite K] :
    (0 : ℝ) < Fintype.card (carrierOf K) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(1 : K)⟩)

/-- Residually finite groups are sofic. -/
theorem HasFiniteImages.isSoficGroup (hG : HasFiniteImages G) : IsSoficGroup G := by
  classical
  intro F ε hε
  obtain ⟨K, _, _, f, hf⟩ := hG.exists_injOn (insert 1 F)
  refine ⟨carrierOf K, leftModel f, leftModel_isUnital f, leftModel_isMultiplicative f F hε,
    fun g hg hg1 => ?_⟩
  have h1 : f g ≠ 1 := fun h => hg1 (hf g (Finset.mem_insert_of_mem hg) 1
    (Finset.mem_insert_self _ _) (h.trans (map_one f).symm))
  have h2 : (Finset.univ.filter fun a : carrierOf K =>
      (1 : Equiv.Perm (carrierOf K)) a ≠ leftModel f g a) = Finset.univ := by
    refine Finset.filter_true_of_mem fun a _ h3 => h1 ?_
    change K at a
    have h4 : a = f g * a := h3
    exact mul_eq_right.mp h4.symm
  rw [hammingDist, h2, Finset.card_univ, div_self (carrierOf_card_pos K).ne']
  linarith

/-- Free actions of residually finite groups are sofic. -/
theorem HasFiniteImages.isSoficAction (hG : HasFiniteImages G) {X : Type} (α : G →* Equiv.Perm X)
    (hfree : ∀ g x, α g x = x → g = 1) : IsSoficAction α := by
  classical
  -- a representative of every orbit, and coordinates in the orbit
  obtain ⟨o, c, ho, hc⟩ : ∃ (o : X → X) (c : X → G), (∀ g x, o (α g x) = o x) ∧
      ∀ x, α (c x) (o x) = x := by
    have hinv : ∀ g x, α g⁻¹ (α g x) = x := fun g x => by
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    have hr : Equivalence fun x y : X => ∃ g, α g x = y := by
      refine ⟨fun x => ⟨1, ?_⟩, ?_, ?_⟩
      · rw [map_one]
        rfl
      · rintro x _ ⟨g, rfl⟩
        exact ⟨g⁻¹, hinv g x⟩
      · rintro x _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
        refine ⟨g' * g, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply]
    obtain ⟨r, hrr⟩ : ∃ r : Setoid X, ∀ x y, r.r x y ↔ ∃ g, α g x = y :=
      ⟨⟨_, hr⟩, fun _ _ => Iff.rfl⟩
    have h1 : ∀ x, ∃ g, α g (Quotient.mk r x).out = x := fun x =>
      (hrr _ _).mp (Quotient.exact (s := r) (Quotient.out_eq (Quotient.mk r x)))
    choose c hc using h1
    refine ⟨fun x => (Quotient.mk r x).out, c, fun g x => ?_, hc⟩
    exact congrArg Quotient.out (Quotient.sound (s := r) ((hrr (α g x) x).mpr ⟨g⁻¹, hinv g x⟩))
  have hcg : ∀ g x, c (α g x) = g * c x := by
    intro g x
    have h1 : α (c (α g x)) (o x) = α (g * c x) (o x) := by
      rw [map_mul, Equiv.Perm.mul_apply, hc x]
      have h2 := hc (α g x)
      rw [ho] at h2
      exact h2
    have h3 : α ((g * c x)⁻¹ * c (α g x)) (o x) = o x := by
      rw [map_mul, Equiv.Perm.mul_apply, h1, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel,
        map_one]
      rfl
    exact (inv_mul_eq_one.mp (hfree _ _ h3)).symm
  intro F E ε hε
  obtain ⟨K, _, _, f, hf⟩ := hG.exists_injOn (E.image c)
  refine ⟨carrierOf K, leftModel f, leftModel_isUnital f, leftModel_isMultiplicative f F hε,
    K × (E.image o : Finset X), inferInstance, Finset.univ,
    fun (s : K) (x : E) => (s⁻¹ * f (c x), ⟨o x, Finset.mem_image_of_mem o x.2⟩), ?_, ?_, ?_⟩
  · have h1 := mul_pos hε (carrierOf_card_pos K)
    rw [Finset.card_univ]
    linarith
  · intro s _ x y hxy
    change K at s
    have h1 : f (c x) = f (c y) := mul_left_cancel (congrArg Prod.fst hxy)
    have h2 : o x = o y := congrArg (fun q : K × (E.image o : Finset X) => (q.2 : X)) hxy
    have h3 := hf _ (Finset.mem_image_of_mem c x.2) _ (Finset.mem_image_of_mem c y.2) h1
    refine Subtype.ext ?_
    rw [← hc x, h3, h2, hc y]
  · intro s _ g _ x hx _ hgx
    change K at s
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (f g * s)⁻¹ * f (c x) = s⁻¹ * f (c (α g⁻¹ x))
      rw [hcg, map_mul, map_inv, mul_inv_rev, mul_assoc]
    · exact (ho g⁻¹ x).symm

end GkpCommuting
