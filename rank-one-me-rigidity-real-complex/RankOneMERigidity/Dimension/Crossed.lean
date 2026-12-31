/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Dimension.Hull

/-!
# The von Neumann algebra of a measure preserving action

The tracial hull of the elements `f u_g`, `f` bounded measurable, with trace `∫ f` at `g = 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Dim

open MeasureTheory ComplexConjugate Finset
open scoped ComplexOrder

/-- Bounded measurable functions. -/
structure Bdd (Y : Type*) [MeasurableSpace Y] where
  f : Y → ℂ
  meas : Measurable f
  bdd : ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C

variable {Y : Type} [MeasurableSpace Y] {G : Type} [Group G] [MulAction G Y]
  [MeasurableConstSMul G Y]

namespace Bdd

@[ext] theorem ext {a b : Bdd Y} (h : a.f = b.f) : a = b := by
  cases a
  cases b
  congr

instance : One (Bdd Y) := ⟨⟨fun _ => 1, measurable_const, 1, fun _ => norm_one.le⟩⟩

instance : Add (Bdd Y) := ⟨fun a b => ⟨fun y => a.f y + b.f y, a.meas.add b.meas, by
  obtain ⟨C, hC⟩ := a.bdd
  obtain ⟨D, hD⟩ := b.bdd
  exact ⟨C + D, fun y => (norm_add_le _ _).trans (add_le_add (hC y) (hD y))⟩⟩⟩

instance : SMul ℂ (Bdd Y) := ⟨fun c a => ⟨fun y => c * a.f y, a.meas.const_mul c, by
  obtain ⟨C, hC⟩ := a.bdd
  exact ⟨‖c‖ * C, fun y => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)⟩⟩⟩

/-- `f · f'(g⁻¹ ·)`. -/
def tw (a : Bdd Y) (g : G) (b : Bdd Y) : Bdd Y :=
  ⟨fun y => a.f y * b.f (g⁻¹ • y), a.meas.mul (b.meas.comp (measurable_const_smul g⁻¹)), by
    obtain ⟨C, hC⟩ := a.bdd
    obtain ⟨D, hD⟩ := b.bdd
    exact ⟨C * D, fun y => by
      rw [norm_mul]
      exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC y))⟩⟩

/-- `conj f(g ·)`. -/
def adj (g : G) (a : Bdd Y) : Bdd Y :=
  ⟨fun y => conj (a.f (g • y)),
    Complex.continuous_conj.measurable.comp (a.meas.comp (measurable_const_smul g)), by
    obtain ⟨C, hC⟩ := a.bdd
    exact ⟨C, fun y => by
      rw [RCLike.norm_conj]
      exact hC _⟩⟩

theorem integrable (μ : Measure Y) [IsFiniteMeasure μ] (a : Bdd Y) : Integrable a.f μ := by
  obtain ⟨C, hC⟩ := a.bdd
  exact Integrable.of_bound a.meas.aestronglyMeasurable C (ae_of_all _ hC)

end Bdd

/-- The monomials `f u_g`. -/
@[ext] structure Mono (Y : Type) [MeasurableSpace Y] (G : Type) where
  fn : Bdd Y
  g : G

instance : Monoid (Mono Y G) where
  mul a b := ⟨a.fn.tw a.g b.fn, a.g * b.g⟩
  one := ⟨1, 1⟩
  mul_assoc a b c := by
    refine Mono.ext (Bdd.ext (funext fun y => ?_)) (mul_assoc _ _ _)
    change a.fn.f y * b.fn.f (a.g⁻¹ • y) * c.fn.f ((a.g * b.g)⁻¹ • y) =
      a.fn.f y * (b.fn.f (a.g⁻¹ • y) * c.fn.f (b.g⁻¹ • a.g⁻¹ • y))
    rw [mul_inv_rev, mul_smul, mul_assoc]
  one_mul a := by
    refine Mono.ext (Bdd.ext (funext fun y => ?_)) (one_mul _)
    change 1 * a.fn.f ((1 : G)⁻¹ • y) = a.fn.f y
    rw [inv_one, one_smul, one_mul]
  mul_one a := by
    refine Mono.ext (Bdd.ext (funext fun y => ?_)) (mul_one _)
    change a.fn.f y * 1 = a.fn.f y
    rw [mul_one]

theorem Mono.mul_def (a b : Mono Y G) : a * b = ⟨a.fn.tw a.g b.fn, a.g * b.g⟩ := rfl

instance : StarMul (Mono Y G) where
  star a := ⟨a.fn.adj a.g, a.g⁻¹⟩
  star_involutive a := by
    refine Mono.ext (Bdd.ext (funext fun y => ?_)) (inv_inv _)
    change conj (conj (a.fn.f (a.g • a.g⁻¹ • y))) = a.fn.f y
    rw [Complex.conj_conj, smul_inv_smul]
  star_mul a b := by
    refine Mono.ext (Bdd.ext (funext fun y => ?_)) (mul_inv_rev _ _)
    change conj (a.fn.f ((a.g * b.g) • y) * b.fn.f (a.g⁻¹ • (a.g * b.g) • y)) =
      conj (b.fn.f (b.g • y)) * conj (a.fn.f (a.g • (b.g⁻¹)⁻¹ • y))
    rw [mul_smul, inv_smul_smul, inv_inv, map_mul, mul_comm]

theorem Mono.star_def (a : Mono Y G) : star a = ⟨a.fn.adj a.g, a.g⁻¹⟩ := rfl

variable (μ : Measure Y) [IsFiniteMeasure μ] [SMulInvariantMeasure G Y μ]

open Classical in
/-- The trace of a monomial. -/
def phi (a : Mono Y G) : ℂ := if a.g = 1 then ∫ y, a.fn.f y ∂μ else 0

theorem phi_comm (a b : Mono Y G) : phi μ (a * b) = phi μ (b * a) := by
  classical
  have h : a.g * b.g = 1 ↔ b.g * a.g = 1 := mul_eq_one_comm
  unfold phi
  by_cases e : a.g * b.g = 1
  · change (if a.g * b.g = 1 then _ else _) = if b.g * a.g = 1 then _ else _
    rw [if_pos e, if_pos (h.1 e)]
    have hb : b.g = a.g⁻¹ := eq_inv_of_mul_eq_one_right e
    change ∫ y, a.fn.f y * b.fn.f (a.g⁻¹ • y) ∂μ = ∫ y, b.fn.f y * a.fn.f (b.g⁻¹ • y) ∂μ
    rw [← integral_smul_eq_self (μ := μ) (fun y => b.fn.f y * a.fn.f (b.g⁻¹ • y)) (g := a.g⁻¹)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [hb, inv_inv, smul_inv_smul, mul_comm]
  · change (if a.g * b.g = 1 then _ else _) = if b.g * a.g = 1 then _ else _
    rw [if_neg e, if_neg (mt h.2 e)]

open Classical in
theorem phi_star_mul (a b : Mono Y G) :
    phi μ (star a * b) = if a.g = b.g then ∫ y, conj (a.fn.f y) * b.fn.f y ∂μ else 0 := by
  unfold phi
  change (if a.g⁻¹ * b.g = 1 then
    ∫ y, conj (a.fn.f (a.g • y)) * b.fn.f ((a.g⁻¹)⁻¹ • y) ∂μ else 0) = _
  by_cases e : a.g = b.g
  · rw [if_pos e, if_pos (by rw [e, inv_mul_cancel])]
    rw [← integral_smul_eq_self (μ := μ) (fun y => conj (a.fn.f y) * b.fn.f y) (g := a.g)]
    simp only [inv_inv]
  · rw [if_neg e, if_neg (mt inv_mul_eq_one.1 e)]

open Classical in
/-- The sum of the functions with group element `h`. -/
def part (s : Finset (Mono Y G)) (c : Mono Y G → ℂ) (h : G) (y : Y) : ℂ :=
  ∑ a ∈ s.filter (fun a => a.g = h), c a * a.fn.f y

open Classical in
theorem integrable_part (s : Finset (Mono Y G)) (c : Mono Y G → ℂ) (h : G) :
    Integrable (fun y => ‖part s c h y‖ ^ 2) μ := by
  choose C hC using fun a : Mono Y G => a.fn.bdd
  have hm : Measurable fun y => part s c h y :=
    Finset.measurable_fun_sum _ fun a _ => a.fn.meas.const_mul (c a)
  refine Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable
    ((∑ a ∈ s, ‖c a‖ * C a) ^ 2) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ =>
      mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hC a y))))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC a y) (norm_nonneg _)

open Classical in
theorem form_phi (s : Finset (Mono Y G)) (c : Mono Y G → ℂ) :
    form (fun a b => phi μ (star a * b)) s c =
      ((∑ h ∈ s.image Mono.g, ∫ y, ‖part s c h y‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have key : ∀ h, ((∫ y, ‖part s c h y‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∑ a ∈ s.filter (fun a => a.g = h), ∑ b ∈ s.filter (fun a => a.g = h),
        conj (c a) * (∫ y, conj (a.fn.f y) * b.fn.f y ∂μ) * c b := by
    intro h
    have hi : ∀ a b : Mono Y G, Integrable
        (fun y => conj (c a) * (conj (a.fn.f y) * b.fn.f y) * c b) μ := by
      intro a b
      exact (((Bdd.integrable μ ((a.fn.adj (1 : G)).tw (1 : G) b.fn)).congr
        (ae_of_all _ fun y => by
          change conj (a.fn.f ((1 : G) • y)) * b.fn.f ((1 : G)⁻¹ • y) = _
          rw [inv_one, one_smul])).const_mul _).mul_const _
    rw [← integral_complex_ofReal]
    have e : ∀ y, ((‖part s c h y‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ s.filter (fun a => a.g = h), ∑ b ∈ s.filter (fun a => a.g = h),
          conj (c a) * (conj (a.fn.f y) * b.fn.f y) * c b := by
      intro y
      rw [Complex.ofReal_pow, ← Complex.conj_mul']
      unfold part
      rw [map_sum, sum_mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [map_mul]
      ring
    simp only [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hi a b]
    refine sum_congr rfl fun b _ => ?_
    rw [integral_mul_const, integral_const_mul]
  rw [Complex.ofReal_sum]
  simp only [key]
  unfold form
  rw [← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem Mono.g ha)]
  refine sum_congr rfl fun h _ => sum_congr rfl fun a ha => ?_
  rw [sum_filter]
  refine sum_congr rfl fun b _ => ?_
  dsimp only
  rw [phi_star_mul]
  have hah : a.g = h := (mem_filter.1 ha).2
  by_cases hb : b.g = h
  · rw [if_pos hb, if_pos (hah.trans hb.symm)]
  · rw [if_neg hb, if_neg (fun e => hb (e.symm.trans hah)), mul_zero, zero_mul]

/-- The tracial algebra of the action. -/
theorem exists_crossed :
    ∃ (N : Type) (_ : TracialVonNeumannAlgebra N) (π : Mono Y G →* N),
      (∀ a, π (star a) = star (π a)) ∧ (∀ a, τ (π a) = phi μ a) ∧
      ∀ x : N, Spans (Set.range π) x := by
  classical
  have herm : ∀ a b : Mono Y G, conj (phi μ (star b * a)) = phi μ (star a * b) := by
    intro a b
    rw [phi_star_mul, phi_star_mul]
    by_cases e : a.g = b.g
    · rw [if_pos e, if_pos e.symm, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [map_mul, Complex.conj_conj, mul_comm]
    · rw [if_neg e, if_neg (Ne.symm e), map_zero]
  have pos : ∀ (s : Finset (Mono Y G)) c, 0 ≤ form (fun a b => phi μ (star a * b)) s c := by
    intro s c
    rw [form_phi]
    exact Complex.zero_le_real.2 (sum_nonneg fun h _ => integral_nonneg fun y => sq_nonneg _)
  refine exists_hull (phi μ) (phi_comm μ) (posSemidef_of_form herm pos) fun x => ?_
  obtain ⟨C, hC⟩ := x.fn.bdd
  refine ⟨C, fun s c => ?_⟩
  -- the form of the translates
  have e : form (fun a b => phi μ (star (x * a) * (x * b))) s c =
      ((∑ h ∈ s.image Mono.g, ∫ y, ‖x.fn.f y * part s c h (x.g⁻¹ • y)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have h1 : form (fun a b => phi μ (star (x * a) * (x * b))) s c =
        form (fun a b => phi μ (star a * b)) (s.image (x * ·))
          (fun a' => ∑ a ∈ s.filter (fun a => x * a = a'), c a) := by
      unfold form
      have push : ∀ (F : Mono Y G → ℂ), ∑ a' ∈ s.image (x * ·),
          (∑ a ∈ s.filter (fun a => x * a = a'), c a) * F a' = ∑ a ∈ s, c a * F (x * a) := by
        intro F
        rw [← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (x * ·) ha)
          (fun a => c a * F (x * a))]
        refine sum_congr rfl fun a' _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]
      have push' : ∀ (F : Mono Y G → ℂ), ∑ a' ∈ s.image (x * ·),
          conj (∑ a ∈ s.filter (fun a => x * a = a'), c a) * F a' =
            ∑ a ∈ s, conj (c a) * F (x * a) := by
        intro F
        rw [← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (x * ·) ha)
          (fun a => conj (c a) * F (x * a))]
        refine sum_congr rfl fun a' _ => ?_
        rw [map_sum, sum_mul]
        exact sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]
      have inner : ∀ a : Mono Y G, ∑ b' ∈ s.image (x * ·),
          conj (∑ b ∈ s.filter (fun b => x * b = a), c b) * 0 = 0 := by
        intro a
        simp
      have h2 : ∀ a' : Mono Y G, ∑ b' ∈ s.image (x * ·), phi μ (star a' * b') *
          (∑ b ∈ s.filter (fun b => x * b = b'), c b) =
            ∑ b ∈ s, c b * phi μ (star a' * (x * b)) := by
        intro a'
        rw [← push fun y => phi μ (star a' * y)]
        exact sum_congr rfl fun b' _ => mul_comm _ _
      symm
      simp only [mul_assoc, ← mul_sum]
      rw [push']
      refine sum_congr rfl fun a _ => ?_
      rw [h2]
      congr 1
      exact sum_congr rfl fun b _ => mul_comm _ _
    have h3 : ∀ h y, part (s.image (x * ·))
        (fun a' => ∑ a ∈ s.filter (fun a => x * a = a'), c a) (x.g * h) y =
          x.fn.f y * part s c h (x.g⁻¹ • y) := by
      intro h y
      unfold part
      rw [mul_sum]
      have hs : (s.image (x * ·)).filter (fun a => a.g = x.g * h) =
          (s.filter (fun a => a.g = h)).image (x * ·) := by
        rw [filter_image]
        congr 1
        refine filter_congr fun a _ => ?_
        change x.g * a.g = x.g * h ↔ a.g = h
        exact mul_right_inj _
      rw [hs, ← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (x * ·) ha)
        (fun a => x.fn.f y * (c a * a.fn.f (x.g⁻¹ • y)))]
      refine sum_congr rfl fun a' ha' => ?_
      obtain ⟨a₀, ha₀, rfl⟩ := mem_image.1 ha'
      rw [sum_mul]
      have hf : (s.filter (fun a => a.g = h)).filter (fun a => x * a = x * a₀) =
          s.filter (fun a => x * a = x * a₀) := by
        rw [filter_filter]
        refine filter_congr fun a _ => ⟨And.right, fun e => ⟨?_, e⟩⟩
        have := congrArg Mono.g e
        rw [(mul_right_inj _).1 (show x.g * a.g = x.g * a₀.g from this)]
        exact (mem_filter.1 ha₀).2
      rw [hf]
      refine sum_congr rfl fun a ha => ?_
      rw [← (mem_filter.1 ha).2]
      change c a * (x.fn.f y * a.fn.f (x.g⁻¹ • y)) = x.fn.f y * (c a * a.fn.f (x.g⁻¹ • y))
      ring
    have h4 : (s.image (x * ·)).image Mono.g = (s.image Mono.g).image (x.g * ·) := by
      rw [image_image, image_image]
      rfl
    rw [h1, form_phi, h4, sum_image fun a _ b _ e => mul_left_cancel e]
    simp only [h3]
  rw [e, form_phi, Complex.ofReal_re, Complex.ofReal_re, mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [← integral_smul_eq_self (μ := μ) (fun y => ‖part s c h y‖ ^ 2) (g := x.g⁻¹), ← integral_const_mul]
  have hi : Integrable (fun y => ‖part s c h (x.g⁻¹ • y)‖ ^ 2) μ :=
    (measurePreserving_smul x.g⁻¹ μ).integrable_comp_of_integrable (integrable_part μ s c h)
  refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (hi.const_mul _)
    (ae_of_all _ fun y => ?_)
  dsimp only
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC y) 2) (sq_nonneg _)

end RankOneMERigidity.Lib.Dim
