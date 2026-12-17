/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.HNNTree

/-!
# Second homology of subgroups of an HNN extension over an infinite cyclic group

Let `Γ = ⟨G, t | t p t⁻¹ = φ p⟩`, where `p` has infinite order, and let `θ : G → ℤ` have `θ p = 1` and
`θ (φ p) = m`.  Let `Q` be a subgroup of `Γ`.  The edge stabilizers in `Q` are infinite cyclic or
trivial, so `H₂(Q)` vanishes as soon as `H₁(Q, ℤ[E]) → H₁(Q, ℤ[V])` is injective.

`mono_edgeMap` proves this when `m = 0` and, for every `g`, either `Q` contains `g (ker θ) g⁻¹` or `Q`
contains no `g pⁿ g⁻¹` with `n ≠ 0`.  `mono_edgeMap_top` proves it when `Q = Γ` and `m ≠ 1`.

The method: `ℤ[Γ/⟨p⟩]` and `ℤ[Γ/G]` both have a resolution of length one, by `ℤ[Γ]` and by
`ℤ[Γ/ker θ]`, with right multiplication by `p` minus one as the differential (`IsCyclicCover`).  The
connecting maps move the question from `H₁` to `H₀`, and there it is a question about finite sets.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical.Match

open CategoryTheory CategoryTheory.Limits Finsupp PermHomology groupHomology MulAction

noncomputable section

/-! ## 1. Zeroth homology of a permutation module: count the points in each orbit -/

section Count

variable {X Y : Type}

open Classical in
/-- The sum of the coefficients at the points of `U`. -/
def cnt (U : Set X) : (X →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun x ↦ if x ∈ U then (1 : ℤ) else 0

theorem cnt_single_mem {U : Set X} {x : X} (h : x ∈ U) (n : ℤ) : cnt U (single x n) = n := by
  rw [cnt, Finsupp.linearCombination_single, if_pos h]
  simp

theorem cnt_single_not_mem {U : Set X} {x : X} (h : x ∉ U) (n : ℤ) : cnt U (single x n) = 0 := by
  rw [cnt, Finsupp.linearCombination_single, if_neg h, smul_zero]

theorem cnt_mapDomain (f : X → Y) (U : Set Y) (a : X →₀ ℤ) :
    cnt U (Finsupp.lmapDomain ℤ ℤ f a) = cnt (f ⁻¹' U) a := by
  have e : cnt U ∘ₗ Finsupp.lmapDomain ℤ ℤ f = cnt (f ⁻¹' U) := Finsupp.lhom_ext fun x n ↦ by
    rw [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    by_cases h : f x ∈ U
    · rw [cnt_single_mem h, cnt_single_mem (U := f ⁻¹' U) h]
    · rw [cnt_single_not_mem h, cnt_single_not_mem (U := f ⁻¹' U) h]
  exact LinearMap.congr_fun e a

theorem cnt_singleton (y : X) (a : X →₀ ℤ) : cnt {y} a = a y := by
  rw [cnt, Finsupp.linearCombination_apply, Finsupp.sum]
  refine (Finset.sum_eq_single y (fun b _ hb ↦ ?_) fun hy ↦ ?_).trans ?_
  · rw [if_neg fun h ↦ hb (Set.mem_singleton_iff.1 h), smul_zero]
  · rw [Finsupp.notMem_support_iff.1 hy, zero_smul]
  · rw [if_pos (Set.mem_singleton y), smul_eq_mul, mul_one]

/-- If the count is not zero, some point of `U` occurs. -/
theorem exists_mem_support {U : Set X} {a : X →₀ ℤ} (h : cnt U a ≠ 0) : ∃ x ∈ a.support, x ∈ U := by
  by_contra hn
  refine h ?_
  rw [cnt, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [if_neg fun hU ↦ hn ⟨x, hx, hU⟩, smul_zero]

variable {Q : Type} [Group Q] [MulAction Q X] [MulAction Q Y]

theorem smul_mem_orbit (g : Q) {x y : X} (h : y ∈ orbit Q x) : g • y ∈ orbit Q x := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨g * k, mul_smul g k x⟩

theorem H0π_apply {k : Type} [CommRing k] (M : Rep.{0} k Q) (a : M) :
    H0π M a = (H0Iso M).inv (Representation.Coinvariants.mk M.ρ a) :=
  (ConcreteCategory.congr_hom (coinvariantsMk_comp_H0Iso_inv M) a).symm

theorem H0π_smul {k : Type} [CommRing k] (M : Rep.{0} k Q) (g : Q) (a : M) :
    H0π M (M.ρ g a) = H0π M a := by
  rw [H0π_apply, H0π_apply, Representation.Coinvariants.mk_self_apply]

/-- **A class in `H₀(Q, ℤ[X])` is zero if and only if the count is zero on every orbit.** -/
theorem H0π_eq_zero_iff (a : X →₀ ℤ) :
    H0π (perm Q X) a = 0 ↔ ∀ x : X, cnt (orbit Q x) a = 0 := by
  constructor
  · intro h x
    have h1 : Representation.Coinvariants.mk (permRho Q X) a = 0 := by
      have := ConcreteCategory.congr_hom (H0π_comp_H0Iso_hom (perm Q X)) a
      have h2 : (H0Iso (perm Q X)).hom (H0π (perm Q X) a) = 0 := by rw [h, map_zero]
      exact this.symm.trans h2
    have h3 : ∀ g : Q, cnt (orbit Q x) ∘ₗ permRho Q X g = cnt (orbit Q x) := fun g ↦
      Finsupp.lhom_ext fun y n ↦ by
        rw [LinearMap.comp_apply, permRho_single]
        by_cases hy : y ∈ orbit Q x
        · rw [cnt_single_mem hy, cnt_single_mem (smul_mem_orbit g hy)]
        · have hy' : g • y ∉ orbit Q x := fun h ↦ hy (by
            have := smul_mem_orbit g⁻¹ h
            rwa [inv_smul_smul] at this)
          rw [cnt_single_not_mem hy, cnt_single_not_mem hy']
    have h4 := Representation.Coinvariants.lift_mk (permRho Q X) (cnt (orbit Q x)) h3 a
    rw [← h4, h1, map_zero]
  · intro h
    let s : X → X := fun x ↦ Quotient.out (Quotient.mk (orbitRel Q X) x)
    have hs : ∀ x, ∃ g : Q, g • x = s x := fun x ↦
      (orbitRel_apply (G := Q)).1 (Quotient.mk_out (s := orbitRel Q X) x)
    have hss : ∀ x y, s x = s y ↔ x ∈ orbit Q y := fun x y ↦ by
      constructor
      · intro hxy
        obtain ⟨g, hg⟩ := hs x
        obtain ⟨k, hk⟩ := hs y
        refine ⟨g⁻¹ * k, ?_⟩
        change (g⁻¹ * k) • y = x
        rw [mul_smul, hk, ← hxy, ← hg, inv_smul_smul]
      · intro hxy
        exact congrArg Quotient.out (Quotient.sound (s := orbitRel Q X)
          ((orbitRel_apply (G := Q)).2 hxy))
    let K : (X →₀ ℤ) →+ H0 (perm Q X) := (H0π (perm Q X)).hom.toAddMonoidHom
    have e : K.comp (Finsupp.lmapDomain ℤ ℤ s).toAddMonoidHom = K :=
      Finsupp.addHom_ext fun x n ↦ by
        obtain ⟨g, hg⟩ := hs x
        change K (Finsupp.lmapDomain ℤ ℤ s (single x n)) = K (single x n)
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ← hg, ← permRho_single g x n]
        exact H0π_smul (perm Q X) g (single x n : X →₀ ℤ)
    have h0 : Finsupp.lmapDomain ℤ ℤ s a = 0 := by
      refine Finsupp.ext fun y ↦ ?_
      refine (cnt_singleton y _).symm.trans ?_
      rw [cnt_mapDomain]
      change cnt (s ⁻¹' {y}) a = 0
      by_cases hy : ∃ z, s z = y
      · obtain ⟨z, rfl⟩ := hy
        have hU : s ⁻¹' {s z} = orbit Q z := Set.ext fun x ↦ hss x z
        rw [hU]
        exact h z
      · by_contra hne
        obtain ⟨x, -, hx⟩ := exists_mem_support hne
        exact hy ⟨x, hx⟩
    have h1 : K (Finsupp.lmapDomain ℤ ℤ s a) = K a := DFunLike.congr_fun e a
    rw [h0, map_zero] at h1
    exact h1.symm

end Count

/-! ## 2. Maps of short exact sequences of coefficients -/

section Snake

variable {k Q : Type} [CommRing k] [Group Q]

theorem H0π_surjective (M : Rep.{0} k Q) : Function.Surjective (H0π M) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem map_H0π {M N : Rep.{0} k Q} (f : M ⟶ N) (a : M) :
    (groupHomology.functor k Q 0).map f (H0π M a) = H0π N (f.hom a) :=
  ConcreteCategory.congr_hom (H0π_comp_map (MonoidHom.id Q) f) a

/-- Injectivity on `H₁` of the third term from a statement on `H₀` of the first. -/
theorem mono_third {S₁ S₂ : ShortComplex (Rep.{0} k Q)} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    (f : S₁ ⟶ S₂) (hz : IsZero (groupHomology S₁.X₂ 1))
    (h0 : ∀ a : S₁.X₁, H0π S₁.X₂ (S₁.f.hom a) = 0 → H0π S₂.X₁ (f.τ₁.hom a) = 0 →
      H0π S₁.X₁ a = 0) :
    Mono ((groupHomology.functor k Q 1).map f.τ₃) := by
  rw [ModuleCat.mono_iff_injective]
  refine (injective_iff_map_eq_zero ((groupHomology.functor k Q 1).map f.τ₃).hom).2 fun z hz0 ↦ ?_
  have hδ := (ModuleCat.mono_iff_injective _).1 (mono_δ_of_isZero h₁ 0 hz)
  refine hδ (Eq.trans ?_ (map_zero (δ h₁ 1 0 rfl).hom).symm)
  obtain ⟨a, ha⟩ := H0π_surjective S₁.X₁ (δ h₁ 1 0 rfl z)
  refine ha.symm.trans (h0 a ?_ ?_)
  · have := ConcreteCategory.congr_hom ((map_chainsFunctor_shortExact h₁).δ_comp 1 0 rfl) z
    rw [← map_H0π, ha]
    exact this
  · have := ConcreteCategory.congr_hom (HomologicalComplex.HomologySequence.δ_naturality
      ((chainsFunctor k Q).mapShortComplex.map f) (map_chainsFunctor_shortExact h₁)
      (map_chainsFunctor_shortExact h₂) 1 0 rfl) z
    rw [← map_H0π, ha]
    refine this.trans ?_
    change δ h₂ 1 0 rfl ((groupHomology.functor k Q 1).map f.τ₃ z) = 0
    have hz1 : (groupHomology.functor k Q 1).map f.τ₃ z = 0 := hz0
    exact (congrArg (fun w ↦ (δ h₂ 1 0 rfl).hom w) hz1).trans (map_zero (δ h₂ 1 0 rfl).hom)

end Snake

/-! ## 3. Infinite cyclic coverings of sets -/

section Cover

variable {X' X : Type}

/-- `ℤ` acts freely on `X'` by `T`, with quotient `X`. -/
structure IsCyclicCover (T : ℤ → X' → X') (q : X' → X) : Prop where
  zero : ∀ x, T 0 x = x
  add : ∀ m n x, T (m + n) x = T m (T n x)
  inv : ∀ n x, q (T n x) = q x
  surj : Function.Surjective q
  fiber : ∀ x y, q x = q y → ∃ n, T n x = y
  free : ∀ x n, T n x = x → n = 0

variable {T : ℤ → X' → X'} {q : X' → X}

/-- `ℤ[X'] → ℤ[X']`, `x ↦ T x - x`. -/
def shiftLin (T : ℤ → X' → X') : (X' →₀ ℤ) →ₗ[ℤ] (X' →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x ↦ (single (T 1 x) 1 - single x 1 : X' →₀ ℤ)

theorem shiftLin_eq (a : X' →₀ ℤ) : shiftLin T a = Finsupp.lmapDomain ℤ ℤ (T 1) a - a := by
  have e : shiftLin T = Finsupp.lmapDomain ℤ ℤ (T 1) - LinearMap.id := Finsupp.lhom_ext fun x n ↦ by
    simp [shiftLin, smul_sub]
  exact LinearMap.congr_fun e a

theorem IsCyclicCover.injective_T (h : IsCyclicCover T q) (n : ℤ) : Function.Injective (T n) :=
  fun x y hxy ↦ by
    rw [← h.zero x, ← h.zero y, ← neg_add_cancel n, h.add, h.add, hxy]

theorem IsCyclicCover.injective_orbit (h : IsCyclicCover T q) (x : X') :
    Function.Injective fun n ↦ T n x := fun m n hmn ↦ by
  have h1 : T (-n + m) x = x := by
    rw [h.add]
    rw [show T m x = T n x from hmn, ← h.add, neg_add_cancel, h.zero]
  have := h.free x _ h1
  omega

theorem IsCyclicCover.injective (h : IsCyclicCover T q) : Function.Injective (shiftLin T) := by
  refine (injective_iff_map_eq_zero (shiftLin T)).2 fun a ha ↦ ?_
  rw [shiftLin_eq, sub_eq_zero] at ha
  have h1 : ∀ x, a (T 1 x) = a x := fun x ↦ by
    conv_lhs => rw [← ha]
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply_of_injective (h.injective_T 1)]
  have h2 : ∀ (n : ℤ) x, a (T n x) = a x := fun n x ↦ by
    induction n using Int.induction_on with
    | zero => rw [h.zero]
    | succ i hi => rw [add_comm, h.add, h1, hi]
    | pred i hi =>
      have h3 := h1 (T (-(i : ℤ) - 1) x)
      rw [← h.add, show (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) by ring, hi] at h3
      exact h3.symm
  refine Finsupp.ext fun x ↦ ?_
  by_contra hx
  refine Set.infinite_of_injective_forall_mem (h.injective_orbit x)
    (s := (a.support : Set X')) (fun n ↦ ?_) a.support.finite_toSet
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  change a (T n x) ≠ 0
  rw [h2]
  exact hx

theorem IsCyclicCover.exists_shift (h : IsCyclicCover T q) (n : ℤ) (x : X') :
    ∃ d, shiftLin T d = single (T n x) 1 - single x 1 := by
  have h1 : ∀ y, shiftLin T (single y 1) = single (T 1 y) 1 - single y 1 := fun y ↦ by
    rw [shiftLin, Finsupp.linearCombination_single, one_smul]
  induction n using Int.induction_on with
  | zero => exact ⟨0, by rw [map_zero, h.zero, sub_self]⟩
  | succ i hi =>
    obtain ⟨d, hd⟩ := hi
    refine ⟨d + single (T i x) 1, ?_⟩
    rw [map_add, hd, h1, ← h.add, add_comm (1 : ℤ)]
    abel
  | pred i hi =>
    obtain ⟨d, hd⟩ := hi
    refine ⟨d - single (T (-(i : ℤ) - 1) x) 1, ?_⟩
    rw [map_sub, hd, h1, ← h.add, show (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) by ring]
    abel

theorem IsCyclicCover.exact (h : IsCyclicCover T q) (b : X' →₀ ℤ)
    (hb : Finsupp.lmapDomain ℤ ℤ q b = 0) : ∃ d, shiftLin T d = b := by
  obtain ⟨s, hs⟩ := h.surj.hasRightInverse
  have h1 : ∀ x, ∃ d, shiftLin T d = single x 1 - single (s (q x)) 1 := fun x ↦ by
    obtain ⟨n, hn⟩ := h.fiber (s (q x)) x (hs (q x))
    obtain ⟨d, hd⟩ := h.exists_shift n (s (q x))
    exact ⟨d, by rw [hd, hn]⟩
  choose D hD using h1
  have e : shiftLin T ∘ₗ Finsupp.linearCombination ℤ D =
      LinearMap.id - Finsupp.lmapDomain ℤ ℤ s ∘ₗ Finsupp.lmapDomain ℤ ℤ q :=
    Finsupp.lhom_ext fun x n ↦ by
      rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul, hD]
      simp [smul_sub]
  refine ⟨Finsupp.linearCombination ℤ D b, ?_⟩
  have := LinearMap.congr_fun e b
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, hb, map_zero, sub_zero] at this
  exact this

variable {Q : Type} [Group Q] [MulAction Q X'] [MulAction Q X]

theorem shift_equivariant (hT : ∀ (g : Q) n x, T n (g • x) = g • T n x) (g : Q) (x : X') :
    (single (T 1 (g • x)) 1 - single (g • x) 1 : X' →₀ ℤ) =
      (perm Q X').ρ g (single (T 1 x) 1 - single x 1 : X' →₀ ℤ) := by
  change _ = permRho Q X' g (single (T 1 x) 1 - single x 1)
  rw [map_sub, permRho_single, permRho_single, hT]

theorem proj_equivariant (hq : ∀ (g : Q) x, q (g • x) = g • q x) (g : Q) (x : X') :
    (single (q (g • x)) 1 : X →₀ ℤ) = (perm Q X).ρ g (single (q x) 1 : X →₀ ℤ) := by
  change _ = permRho Q X g (single (q x) 1)
  rw [permRho_single, hq]

/-- `ℤ[X'] → ℤ[X']`, `x ↦ T x - x`, as a map of representations. -/
def coverF (hT : ∀ (g : Q) n x, T n (g • x) = g • T n x) : perm Q X' ⟶ perm Q X' :=
  permLin (M := perm Q X') (fun x ↦ (single (T 1 x) 1 - single x 1 : X' →₀ ℤ)) (shift_equivariant hT)

/-- `ℤ[X'] → ℤ[X]`. -/
def coverG (hq : ∀ (g : Q) x, q (g • x) = g • q x) : perm Q X' ⟶ perm Q X :=
  permLin (M := perm Q X) (fun x ↦ (single (q x) 1 : X →₀ ℤ)) (proj_equivariant hq)

theorem coverF_single (hT : ∀ (g : Q) n x, T n (g • x) = g • T n x) (x : X') :
    (coverF hT).hom (single x 1 : X' →₀ ℤ) = (single (T 1 x) 1 - single x 1 : X' →₀ ℤ) :=
  permLin_single (M := perm Q X') _ (shift_equivariant hT) x

theorem coverG_single (hq : ∀ (g : Q) x, q (g • x) = g • q x) (x : X') :
    (coverG hq).hom (single x 1 : X' →₀ ℤ) = (single (q x) 1 : X →₀ ℤ) :=
  permLin_single (M := perm Q X) _ (proj_equivariant hq) x

/-- `0 → ℤ[X'] → ℤ[X'] → ℤ[X] → 0`. -/
def coverComplex (h : IsCyclicCover T q) (hT : ∀ (g : Q) n x, T n (g • x) = g • T n x)
    (hq : ∀ (g : Q) x, q (g • x) = g • q x) : ShortComplex (Rep.{0} ℤ Q) :=
  ShortComplex.mk (coverF hT) (coverG hq) (perm_hom_ext fun x ↦ by
    have h1 : (coverG hq).hom ((single (T 1 x) 1 : X' →₀ ℤ) - (single x 1 : X' →₀ ℤ)) =
        (coverG hq).hom (single (T 1 x) 1 : X' →₀ ℤ) - (coverG hq).hom (single x 1 : X' →₀ ℤ) :=
      map_sub _ _ _
    change (coverG hq).hom ((coverF hT).hom (single x 1 : X' →₀ ℤ)) = 0
    rw [coverF_single, h1, coverG_single, coverG_single, h.inv, sub_self])

theorem coverComplex_f_single (h : IsCyclicCover T q)
    (hT : ∀ (g : Q) n x, T n (g • x) = g • T n x) (hq : ∀ (g : Q) x, q (g • x) = g • q x) (x : X') :
    (coverComplex h hT hq).f.hom (single x 1 : X' →₀ ℤ) =
      (single (T 1 x) 1 - single x 1 : X' →₀ ℤ) :=
  coverF_single hT x

theorem coverComplex_g_single (h : IsCyclicCover T q)
    (hT : ∀ (g : Q) n x, T n (g • x) = g • T n x) (hq : ∀ (g : Q) x, q (g • x) = g • q x) (x : X') :
    (coverComplex h hT hq).g.hom (single x 1 : X' →₀ ℤ) = (single (q x) 1 : X →₀ ℤ) :=
  coverG_single hq x

theorem coverComplex_shortExact (h : IsCyclicCover T q)
    (hT : ∀ (g : Q) n x, T n (g • x) = g • T n x) (hq : ∀ (g : Q) x, q (g • x) = g • q x) :
    (coverComplex h hT hq).ShortExact := by
  have e : Finsupp.linearCombination ℤ (fun x ↦ (single (q x) 1 : X →₀ ℤ)) =
      Finsupp.lmapDomain ℤ ℤ q := Finsupp.lhom_ext fun x n ↦ by simp
  refine shortExact_of_elements (k := ℤ) (S := coverComplex h hT hq)
    (fun _ _ hab ↦ h.injective hab) (fun b hb ↦ ?_) fun b ↦ ?_
  · obtain ⟨a, ha⟩ := h.exact b ((LinearMap.congr_fun e b).symm.trans hb)
    exact ⟨a, ha⟩
  · obtain ⟨s, hs⟩ := h.surj.hasRightInverse
    have e2 : Finsupp.lmapDomain ℤ ℤ q ∘ₗ Finsupp.lmapDomain ℤ ℤ s = LinearMap.id :=
      Finsupp.lhom_ext fun x n ↦ by
        rw [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, Finsupp.mapDomain_single, hs x, LinearMap.id_apply]
    exact ⟨Finsupp.lmapDomain ℤ ℤ s b,
      (LinearMap.congr_fun e _).trans (LinearMap.congr_fun e2 b)⟩

end Cover

end

end AsphericalHopfQuestion.Aspherical.Match
