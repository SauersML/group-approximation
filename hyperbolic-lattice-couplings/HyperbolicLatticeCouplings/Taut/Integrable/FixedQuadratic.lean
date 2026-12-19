/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Kazhdan.DelormeFixedPoint
public import HyperbolicLatticeCouplings.Taut.Integrable.Statement
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Group.SeparationQuotient
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Seminorm
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Almost fixed convex combinations for quadratic seminorms

Let `G` have property (T), and let `N` be a translation invariant seminorm on the finitely supported
functions on `G` with sum `0` that satisfies the parallelogram law. Then there are convex
combinations `c` of point masses that are moved by at most `ε` by all of `G` at once.

This is Delorme's theorem for the affine action of `G` on the convex combinations. The orbit of
the point mass at `1` is bounded, because the functions `exp (-t N(δ_g - δ_1) ^ 2)` are positive
definite. After that no limit point is needed: a convex combination whose largest distance to the
orbit is almost as small as possible is almost fixed, by the parallelogram law.
-/

set_option autoImplicit false

@[expose] public section

namespace HyperbolicLatticeCouplings.Lib.Taut.Integrable

universe u

variable {G : Type u} [Group G]

/-! ## Translations and convex combinations -/

theorem translate_single (s g : G) (t : ℝ) :
    translate s (Finsupp.single g t) = Finsupp.single (s * g) t := by
  rw [translate, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

omit [Group G] in
theorem total_single (g : G) (t : ℝ) : total (Finsupp.single g t) = t := by
  rw [total, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem translate_mul (s g : G) (a : G →₀ ℝ) :
    translate (s * g) a = translate s (translate g a) := by
  have h : translate (s * g) = translate s ∘ₗ translate g := by
    refine Finsupp.lhom_ext fun x t => ?_
    rw [LinearMap.comp_apply, translate_single, translate_single, translate_single, mul_assoc]
  rw [h, LinearMap.comp_apply]

theorem translate_one (a : G →₀ ℝ) : translate 1 a = a := by
  have h : translate (1 : G) = LinearMap.id := by
    refine Finsupp.lhom_ext fun x t => ?_
    rw [translate_single, one_mul, LinearMap.id_apply]
  rw [h, LinearMap.id_apply]

theorem total_translate (s : G) (a : G →₀ ℝ) : total (translate s a) = total a := by
  have h : total ∘ₗ translate s = (total : (G →₀ ℝ) →ₗ[ℝ] ℝ) := by
    refine Finsupp.lhom_ext fun x t => ?_
    rw [LinearMap.comp_apply, translate_single, total_single, total_single]
  rw [← LinearMap.comp_apply, h]

theorem translate_apply (s g : G) (a : G →₀ ℝ) : translate s a g = a (s⁻¹ * g) := by
  have h := Finsupp.mapDomain_apply (mul_right_injective s) a (s⁻¹ * g)
  rw [mul_inv_cancel_left] at h
  rw [translate, Finsupp.lmapDomain_apply]
  exact h

theorem total_translate_sub (s : G) (a : G →₀ ℝ) : total (translate s a - a) = 0 := by
  rw [map_sub, total_translate, sub_self]

omit [Group G] in
theorem IsConvexComb.total_sub {c c' : G →₀ ℝ} (hc : IsConvexComb c) (hc' : IsConvexComb c') :
    total (c - c') = 0 := by
  rw [map_sub, hc.total_eq, hc'.total_eq, sub_self]

omit [Group G] in
theorem isConvexComb_single (g : G) : IsConvexComb (Finsupp.single g (1 : ℝ)) where
  nonneg x := by
    classical
    rw [Finsupp.single_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  total_eq := total_single g 1

theorem IsConvexComb.translate {c : G →₀ ℝ} (hc : IsConvexComb c) (s : G) :
    IsConvexComb (translate s c) where
  nonneg g := by
    rw [translate_apply]
    exact hc.nonneg _
  total_eq := by rw [total_translate, hc.total_eq]

omit [Group G] in
theorem IsConvexComb.mid {c c' : G →₀ ℝ} (hc : IsConvexComb c) (hc' : IsConvexComb c') :
    IsConvexComb ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • c') where
  nonneg g := by
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 := hc.nonneg g
    have h2 := hc'.nonneg g
    linarith
  total_eq := by
    rw [map_add, map_smul, map_smul, hc.total_eq, hc'.total_eq, smul_eq_mul]
    norm_num

/-! ## Invariant seminorms -/

/-- A translation invariant seminorm on the functions with sum `0`. -/
structure IsInvariantSeminorm (N : (G →₀ ℝ) → ℝ) : Prop where
  nonneg : ∀ a, total a = 0 → 0 ≤ N a
  smul : ∀ (t : ℝ) (a), total a = 0 → N (t • a) = |t| * N a
  add_le : ∀ a b, total a = 0 → total b = 0 → N (a + b) ≤ N a + N b
  map_translate : ∀ (s : G) (a), total a = 0 → N (translate s a) = N a

namespace IsInvariantSeminorm

variable {N : (G →₀ ℝ) → ℝ}

theorem zero (h : IsInvariantSeminorm N) : N 0 = 0 := by
  have h1 := h.smul 0 0 (map_zero _)
  rwa [zero_smul, abs_zero, zero_mul] at h1

theorem neg (h : IsInvariantSeminorm N) {a : G →₀ ℝ} (ha : total a = 0) : N (-a) = N a := by
  have h1 := h.smul (-1) a ha
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h1

/-- The triangle inequality for differences of functions with the same sum. -/
theorem sub_le (h : IsInvariantSeminorm N) {a b c : G →₀ ℝ} (hab : total (a - b) = 0)
    (hbc : total (b - c) = 0) : N (a - c) ≤ N (a - b) + N (b - c) := by
  have h1 := h.add_le _ _ hab hbc
  rwa [sub_add_sub_cancel] at h1

end IsInvariantSeminorm

/-- A seminorm with the parallelogram law is the norm of a map into an inner product space. -/
theorem exists_innerProductSpace {V : Type u} [AddCommGroup V] [Module ℝ V] (p : Seminorm ℝ V)
    (hp : ∀ x y, p (x + y) ^ 2 + p (x - y) ^ 2 ≤ 2 * (p x ^ 2 + p y ^ 2)) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (f : V → H),
      (∀ x, ‖f x‖ = p x) ∧ ∀ x y, ‖f x - f y‖ = p (x - y) := by
  have h2 : ∀ x : V, p ((2 : ℝ) • x) = 2 * p x := fun x => by
    rw [map_smul_eq_mul, Real.norm_of_nonneg zero_le_two]
  have hpar : ∀ x y : V,
      p (x + y) * p (x + y) + p (x - y) * p (x - y) = 2 * (p x * p x + p y * p y) := by
    intro x y
    have h3 := hp x y
    have h4 := hp (x + y) (x - y)
    have e1 : x + y + (x - y) = (2 : ℝ) • x := by module
    have e2 : x + y - (x - y) = (2 : ℝ) • y := by module
    rw [e1, e2, h2, h2] at h4
    exact le_antisymm (by linarith) (by linarith)
  letI : SeminormedAddCommGroup V := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : NormedSpace ℝ V := { norm_smul_le := fun a x => (map_smul_eq_mul p a x).le }
  letI : InnerProductSpace ℝ (SeparationQuotient V) := InnerProductSpace.ofNorm ℝ (by
    intro x y
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
    rw [← SeparationQuotient.mk_add, ← SeparationQuotient.mk_sub, SeparationQuotient.norm_mk,
      SeparationQuotient.norm_mk, SeparationQuotient.norm_mk, SeparationQuotient.norm_mk]
    exact hpar x y)
  refine ⟨SeparationQuotient V, inferInstance, inferInstance, SeparationQuotient.mk,
    fun x => SeparationQuotient.norm_mk x, fun x y => ?_⟩
  rw [← SeparationQuotient.mk_sub, SeparationQuotient.norm_mk]
  rfl

/-- The orbit of the point mass at `1` is bounded. -/
theorem IsInvariantSeminorm.exists_bound {N : (G →₀ ℝ) → ℝ} (h : IsInvariantSeminorm N)
    (hq : ∀ a b, total a = 0 → total b = 0 → N (a + b) ^ 2 + N (a - b) ^ 2 ≤ 2 * (N a ^ 2 + N b ^ 2))
    (hT : HasKazhdanPropertyT.{u, u} G) :
    ∃ R : ℝ, ∀ g : G, N (Finsupp.single g 1 - Finsupp.single 1 1) ^ 2 ≤ R := by
  obtain ⟨Q, ε, hQ⟩ := hT
  refine Delorme.bounded_of_gaussian_isPositiveDefinite hQ
    (fun g => N (Finsupp.single g 1 - Finsupp.single 1 1) ^ 2) ?_ (fun g => sq_nonneg _)
    fun t ht => ?_
  · rw [sub_self, h.zero, zero_pow two_ne_zero]
  · have hker : ∀ a : LinearMap.ker (total : (G →₀ ℝ) →ₗ[ℝ] ℝ), total (a : G →₀ ℝ) = 0 :=
      fun a => LinearMap.mem_ker.1 a.2
    let p : Seminorm ℝ (LinearMap.ker (total : (G →₀ ℝ) →ₗ[ℝ] ℝ)) :=
      Seminorm.of (fun a => N a) (fun a b => h.add_le _ _ (hker a) (hker b))
        fun r a => h.smul r _ (hker a)
    have hp : ∀ a, p a = N a := fun a => rfl
    obtain ⟨H, _, _, f, hf, hf'⟩ := exists_innerProductSpace p
      fun a b => hq _ _ (hker a) (hker b)
    let d : G → LinearMap.ker (total : (G →₀ ℝ) →ₗ[ℝ] ℝ) := fun g =>
      ⟨Finsupp.single g 1 - Finsupp.single 1 1, LinearMap.mem_ker.2
        ((isConvexComb_single g).total_sub (isConvexComb_single 1))⟩
    have hd : ∀ g, ‖f (d g)‖ = N (Finsupp.single g 1 - Finsupp.single 1 1) := fun g => hf (d g)
    have h1 : ∀ g k : G, ‖f (d (g⁻¹ * k))‖ = ‖f (d k) - f (d g)‖ := by
      intro g k
      have e1 : ‖f (d k) - f (d g)‖ = N ((Finsupp.single k 1 - Finsupp.single 1 1) -
          (Finsupp.single g 1 - Finsupp.single 1 1)) := hf' (d k) (d g)
      have e2 : translate g (Finsupp.single (g⁻¹ * k) (1 : ℝ) - Finsupp.single 1 1) =
          Finsupp.single k 1 - Finsupp.single g 1 := by
        rw [map_sub, translate_single, translate_single, mul_inv_cancel_left, mul_one]
      rw [e1, hd, sub_sub_sub_cancel_right, ← e2]
      exact (h.map_translate g _ ((isConvexComb_single _).total_sub (isConvexComb_single 1))).symm
    have h2 := GaussianKernel.isPositiveDefinite_exp_neg_norm_sq (fun g => f (d g)) h1 ht.le
    simpa only [hd] using h2

/-- **Almost fixed convex combinations**, for a seminorm with the parallelogram law. -/
theorem IsInvariantSeminorm.exists_almost_fixed {N : (G →₀ ℝ) → ℝ} (h : IsInvariantSeminorm N)
    (hq : ∀ a b, total a = 0 → total b = 0 → N (a + b) ^ 2 + N (a - b) ^ 2 ≤ 2 * (N a ^ 2 + N b ^ 2))
    (hT : HasKazhdanPropertyT.{u, u} G) {ε : ℝ} (hε : 0 < ε) :
    ∃ c, IsConvexComb c ∧ ∀ s : G, N (translate s c - c) ≤ ε := by
  obtain ⟨R, hR⟩ := h.exists_bound hq hT
  -- the square of the largest distance to the orbit
  let F : (G →₀ ℝ) → ℝ := fun c => ⨆ g : G, N (Finsupp.single g 1 - c) ^ 2
  have hbdd : ∀ c, IsConvexComb c →
      BddAbove (Set.range fun g : G => N (Finsupp.single g 1 - c) ^ 2) := by
    intro c hc
    refine ⟨2 * R + 2 * N (Finsupp.single 1 1 - c) ^ 2, ?_⟩
    rintro _ ⟨g, rfl⟩
    have t1 := (isConvexComb_single g).total_sub (isConvexComb_single 1)
    have t2 := (isConvexComb_single (1 : G)).total_sub hc
    have h1 := h.sub_le t1 t2
    have h2 := h.nonneg _ ((isConvexComb_single g).total_sub hc)
    have h3 := hR g
    have h4 := pow_le_pow_left₀ h2 h1 2
    change N (Finsupp.single g 1 - c) ^ 2 ≤ _
    nlinarith [sq_nonneg (N (Finsupp.single g 1 - Finsupp.single 1 1) - N (Finsupp.single 1 1 - c))]
  have hF : ∀ c, IsConvexComb c → ∀ g : G, N (Finsupp.single g 1 - c) ^ 2 ≤ F c :=
    fun c hc g => le_ciSup (hbdd c hc) g
  have hF0 : ∀ c, 0 ≤ F c := fun c => Real.iSup_nonneg fun g => sq_nonneg _
  let T : Set ℝ := F '' {c | IsConvexComb c}
  have hTb : BddBelow T := ⟨0, by
    rintro _ ⟨c, _, rfl⟩
    exact hF0 c⟩
  have hTn : T.Nonempty := ⟨_, Set.mem_image_of_mem F (isConvexComb_single 1)⟩
  obtain ⟨_, ⟨c, hc, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hTn (lt_add_of_pos_right (sInf T) (by positivity : 0 < ε ^ 2 / 4))
  refine ⟨c, hc, fun s => ?_⟩
  have hc' := hc.translate s
  have hm := hc.mid hc'
  have key : F ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • translate s c) ≤
      F c - N (translate s c - c) ^ 2 / 4 := by
    refine ciSup_le fun g => ?_
    have t1 := (isConvexComb_single g).total_sub hc
    have t2 := (isConvexComb_single g).total_sub hc'
    have t3 := hc'.total_sub hc
    have h1 := hq ((1 / 2 : ℝ) • (Finsupp.single g 1 - c))
      ((1 / 2 : ℝ) • (Finsupp.single g 1 - translate s c))
      (by rw [map_smul, t1, smul_zero]) (by rw [map_smul, t2, smul_zero])
    have e1 : (1 / 2 : ℝ) • (Finsupp.single g 1 - c) +
        (1 / 2 : ℝ) • (Finsupp.single g 1 - translate s c) =
        Finsupp.single g 1 - ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • translate s c) := by module
    have e2 : (1 / 2 : ℝ) • (Finsupp.single g 1 - c) -
        (1 / 2 : ℝ) • (Finsupp.single g 1 - translate s c) =
        (1 / 2 : ℝ) • (translate s c - c) := by module
    have e3 : translate s (Finsupp.single (s⁻¹ * g) (1 : ℝ) - c) =
        Finsupp.single g 1 - translate s c := by
      rw [map_sub, translate_single, mul_inv_cancel_left]
    have h2 : N (Finsupp.single g 1 - translate s c) ^ 2 ≤ F c := by
      rw [← e3, h.map_translate s _ ((isConvexComb_single _).total_sub hc)]
      exact hF c hc _
    have h3 := hF c hc g
    have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
    rw [e1, e2, h.smul _ _ t1, h.smul _ _ t2, h.smul _ _ t3, h12] at h1
    linarith
  have h1 : sInf T ≤ F ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • translate s c) :=
    csInf_le hTb (Set.mem_image_of_mem F hm)
  have h2 : N (translate s c - c) ^ 2 ≤ ε ^ 2 := by linarith
  exact le_of_sq_le_sq h2 hε.le

end HyperbolicLatticeCouplings.Lib.Taut.Integrable
