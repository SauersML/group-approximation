/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Integrable.Statement
public import HyperbolicLatticeCouplings.Taut.Integrable.TreeKernel

/-!
# Quadratic forms of kernels that are almost positive semidefinite

A kernel `k` on a group `G` gives a bilinear form on the finitely supported functions on `G`
(`form`). `NearPSD F k e` says that on the finite set `F` the kernel `k` is within `e` of a positive
semidefinite one. Then the quadratic form satisfies the inequalities of a squared seminorm up to a
multiple of `e`: `NearPSD.abs_form_add_le`, `NearPSD.parallelogram`, `NearPSD.abs_form_le`.

`nearPSD_exp` is the case of the kernel `t ^ ρ` of a hyperbolic metric `ρ`.
-/

set_option autoImplicit false

@[expose] public section

namespace HyperbolicLatticeCouplings.Lib.Taut.Integrable

variable {G : Type*}

/-! ## The bilinear form of a kernel -/

/-- The bilinear form `∑ g, ∑ h, a g * b h * k g h`. -/
noncomputable def form (k : G → G → ℝ) : (G →₀ ℝ) →ₗ[ℝ] (G →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun g => Finsupp.linearCombination ℝ fun h => k g h

theorem form_single_single (k : G → G → ℝ) (g h : G) (s t : ℝ) :
    form k (Finsupp.single g s) (Finsupp.single h t) = s * (t * k g h) := by
  rw [form, Finsupp.linearCombination_single, LinearMap.smul_apply,
    Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul]

theorem form_eq_sum (k : G → G → ℝ) {a b : G →₀ ℝ} {F : Finset G} (ha : a.support ⊆ F)
    (hb : b.support ⊆ F) : form k a b = ∑ g ∈ F, ∑ h ∈ F, a g * b h * k g h := by
  have h1 := Finsupp.sum_of_support_subset a ha
    (fun g s => s • Finsupp.linearCombination ℝ fun h => k g h) fun g _ => zero_smul ℝ _
  rw [form, Finsupp.linearCombination_apply, h1, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h2 := Finsupp.sum_of_support_subset b hb (fun h s => s • k g h) fun h _ => zero_smul ℝ _
  rw [LinearMap.smul_apply, Finsupp.linearCombination_apply, h2, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [smul_eq_mul, mul_assoc]

theorem form_comm {k : G → G → ℝ} (hk : ∀ g h, k g h = k h g) (a b : G →₀ ℝ) :
    form k a b = form k b a := by
  classical
  have ha : a.support ⊆ a.support ∪ b.support := Finset.subset_union_left
  have hb : b.support ⊆ a.support ∪ b.support := Finset.subset_union_right
  rw [form_eq_sum k ha hb, form_eq_sum k hb ha, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  rw [hk h g, mul_comm (a h)]

theorem total_pointMass (g : G) (t : ℝ) : total (Finsupp.single g t) = t := by
  rw [total, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

/-- The form of the constant kernel. -/
theorem form_one (a b : G →₀ ℝ) : form (fun _ _ => (1 : ℝ)) a b = total a * total b := by
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply, zero_mul]
  | add a a' h h' => rw [map_add, map_add, LinearMap.add_apply, h, h', add_mul]
  | single g t =>
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, mul_zero]
    | add b b' h h' => rw [map_add, map_add, h, h', mul_add]
    | single h u => rw [form_single_single, total_pointMass, total_pointMass, mul_one]

section Translate

variable [Group G]

theorem translate_pointMass (s g : G) (t : ℝ) :
    translate s (Finsupp.single g t) = Finsupp.single (s * g) t := by
  rw [translate, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem total_translated (s : G) (a : G →₀ ℝ) : total (translate s a) = total a := by
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero]
  | add a a' h h' => rw [map_add, map_add, map_add, h, h']
  | single g t => rw [translate_pointMass, total_pointMass, total_pointMass]

theorem form_translate {k k' : G → G → ℝ} {s : G} (hk : ∀ g h, k' (s * g) (s * h) = k g h)
    (a b : G →₀ ℝ) : form k' (translate s a) (translate s b) = form k a b := by
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  | add a a' h h' =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h, h']
  | single g t =>
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add b b' h h' => rw [map_add, map_add, map_add, h, h']
    | single h u =>
      rw [translate_pointMass, translate_pointMass, form_single_single, form_single_single, hk]

end Translate

/-! ## The mass of a function -/

/-- The sum of the absolute values on `F`. -/
def massOn (F : Finset G) (a : G →₀ ℝ) : ℝ := ∑ g ∈ F, |a g|

theorem massOn_nonneg (F : Finset G) (a : G →₀ ℝ) : 0 ≤ massOn F a :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem massOn_add_le (F : Finset G) (a b : G →₀ ℝ) :
    massOn F (a + b) ≤ massOn F a + massOn F b := by
  rw [massOn, massOn, massOn, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g _ => by rw [Finsupp.add_apply]; exact abs_add_le _ _

theorem massOn_sub_le (F : Finset G) (a b : G →₀ ℝ) :
    massOn F (a - b) ≤ massOn F a + massOn F b := by
  rw [massOn, massOn, massOn, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g _ => by rw [Finsupp.sub_apply]; exact abs_sub _ _

theorem abs_form_le_of_abs_le {k : G → G → ℝ} {a b : G →₀ ℝ} {F : Finset G} {e : ℝ}
    (ha : a.support ⊆ F) (hb : b.support ⊆ F) (hk : ∀ g ∈ F, ∀ h ∈ F, |k g h| ≤ e) :
    |form k a b| ≤ massOn F a * massOn F b * e := by
  rw [form_eq_sum k ha hb]
  calc |∑ g ∈ F, ∑ h ∈ F, a g * b h * k g h|
      ≤ ∑ g ∈ F, ∑ h ∈ F, |a g| * |b h| * e := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h hh => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hk g hg h hh) (by positivity)
    _ = massOn F a * massOn F b * e := by
        rw [massOn, massOn, Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun g _ => by rw [Finset.sum_mul]

theorem form_sub_kernel (k K : G → G → ℝ) (a b : G →₀ ℝ) :
    form (fun g h => k g h - K g h) a b = form k a b - form K a b := by
  classical
  have ha : a.support ⊆ a.support ∪ b.support := Finset.subset_union_left
  have hb : b.support ⊆ a.support ∪ b.support := Finset.subset_union_right
  rw [form_eq_sum _ ha hb, form_eq_sum k ha hb, form_eq_sum K ha hb, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun h _ => by ring

theorem abs_form_sub_form_le {k K : G → G → ℝ} {a b : G →₀ ℝ} {F : Finset G} {e : ℝ}
    (ha : a.support ⊆ F) (hb : b.support ⊆ F) (hk : ∀ g ∈ F, ∀ h ∈ F, |k g h - K g h| ≤ e) :
    |form k a b - form K a b| ≤ massOn F a * massOn F b * e := by
  rw [← form_sub_kernel]
  exact abs_form_le_of_abs_le ha hb hk

/-! ## Kernels that are almost positive semidefinite -/

/-- On `F` the kernel `k` is within `e` of a symmetric positive semidefinite kernel. -/
def NearPSD (F : Finset G) (k : G → G → ℝ) (e : ℝ) : Prop :=
  ∃ K : G → G → ℝ, (∀ g h, K g h = K h g) ∧ (∀ a : G →₀ ℝ, a.support ⊆ F → 0 ≤ form K a a) ∧
    ∀ g ∈ F, ∀ h ∈ F, |k g h - K g h| ≤ e

theorem support_add_subset {F : Finset G} {a b : G →₀ ℝ} (ha : a.support ⊆ F)
    (hb : b.support ⊆ F) : (a + b).support ⊆ F := by
  classical
  exact Finsupp.support_add.trans (Finset.union_subset ha hb)

theorem support_sub_subset {F : Finset G} {a b : G →₀ ℝ} (ha : a.support ⊆ F)
    (hb : b.support ⊆ F) : (a - b).support ⊆ F := by
  classical
  exact Finsupp.support_sub.trans (Finset.union_subset ha hb)

section Near

variable {F : Finset G} {k : G → G → ℝ} {e : ℝ}

theorem form_add_add {K : G → G → ℝ} (hK : ∀ g h, K g h = K h g) (a b : G →₀ ℝ) :
    form K (a + b) (a + b) = form K a a + 2 * form K a b + form K b b := by
  rw [map_add (form K) a b, LinearMap.add_apply, map_add, map_add, form_comm hK b a]
  ring

theorem form_sub_sub {K : G → G → ℝ} (hK : ∀ g h, K g h = K h g) (a b : G →₀ ℝ) :
    form K (a - b) (a - b) = form K a a - 2 * form K a b + form K b b := by
  rw [map_sub (form K) a b, LinearMap.sub_apply, map_sub, map_sub, form_comm hK b a]
  ring

/-- The inequality `|2 B(a, b)| ≤ B(a, a) / t + t B(b, b)` for a positive semidefinite form. -/
theorem abs_two_mul_form_le {K : G → G → ℝ} (hK : ∀ g h, K g h = K h g)
    (hpos : ∀ a : G →₀ ℝ, a.support ⊆ F → 0 ≤ form K a a) {a b : G →₀ ℝ}
    (ha : a.support ⊆ F) (hb : b.support ⊆ F) {t : ℝ} (ht : 0 < t) :
    |2 * form K a b| ≤ form K a a / t + t * form K b b := by
  have htb : (t • b).support ⊆ F := Finsupp.support_smul.trans hb
  have h1 := hpos _ (support_add_subset ha htb)
  have h2 := hpos _ (support_sub_subset ha htb)
  rw [form_add_add hK] at h1
  rw [form_sub_sub hK] at h2
  have h3 : form K a (t • b) = t * form K a b := by rw [map_smul, smul_eq_mul]
  have h4 : form K (t • b) (t • b) = t * (t * form K b b) := by
    rw [map_smul (form K) t b, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
  rw [h3, h4] at h1 h2
  have h5 : form K a a / t + t * form K b b = (form K a a + t * (t * form K b b)) / t := by
    field_simp
  have h6 : |2 * form K a b| * t = |2 * form K a b * t| := by
    rw [abs_mul (2 * form K a b) t, abs_of_pos ht]
  rw [h5, le_div_iff₀ ht, h6, abs_le]
  constructor <;> linarith

/-- The quadratic form is subadditive in the sense of a squared seminorm, up to a multiple of
`e`. -/
theorem NearPSD.abs_form_add_le (h : NearPSD F k e) {a b : G →₀ ℝ} (ha : a.support ⊆ F)
    (hb : b.support ⊆ F) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    |form k (a + b) (a + b)| ≤ |form k a a| / t + |form k b b| / (1 - t) +
      (massOn F (a + b) ^ 2 + massOn F a ^ 2 / t + massOn F b ^ 2 / (1 - t)) * e := by
  obtain ⟨K, hK, hpos, hkK⟩ := h
  have hab := support_add_subset ha hb
  have ht' : 0 < 1 - t := by linarith
  have d1 := abs_le.1 (abs_form_sub_form_le ha ha hkK)
  have d2 := abs_le.1 (abs_form_sub_form_le hb hb hkK)
  have d3 := abs_le.1 (abs_form_sub_form_le hab hab hkK)
  have p3 := hpos _ hab
  have p1 := hpos _ ha
  have p2 := hpos _ hb
  -- the inequality for the positive semidefinite form
  have h1 := abs_two_mul_form_le hK hpos ha hb (div_pos ht0 ht')
  have h2 := (abs_le.1 h1).2
  have h3 : form K (a + b) (a + b) ≤ form K a a / t + form K b b / (1 - t) := by
    rw [form_add_add hK]
    have h4 : form K a a / t + form K b b / (1 - t) =
        form K a a + (form K a a / (t / (1 - t)) + t / (1 - t) * form K b b) + form K b b := by
      field_simp
      ring
    rw [h4]
    linarith
  have h5 : form K a a / t ≤ (|form k a a| + massOn F a * massOn F a * e) / t := by
    gcongr
    linarith [le_abs_self (form k a a)]
  have h6 : form K b b / (1 - t) ≤ (|form k b b| + massOn F b * massOn F b * e) / (1 - t) := by
    gcongr
    linarith [le_abs_self (form k b b)]
  have h7 : |form k (a + b) (a + b)| ≤
      form K (a + b) (a + b) + massOn F (a + b) * massOn F (a + b) * e := by
    rw [abs_le]
    constructor <;> linarith
  have h8 : |form k a a| / t + |form k b b| / (1 - t) +
      (massOn F (a + b) ^ 2 + massOn F a ^ 2 / t + massOn F b ^ 2 / (1 - t)) * e =
      (|form k a a| + massOn F a * massOn F a * e) / t +
        (|form k b b| + massOn F b * massOn F b * e) / (1 - t) +
        massOn F (a + b) * massOn F (a + b) * e := by
    ring
  rw [h8]
  linarith

/-- The parallelogram law, up to a multiple of `e`. -/
theorem NearPSD.parallelogram (h : NearPSD F k e) (hk : ∀ g h, k g h = k h g) {a b : G →₀ ℝ}
    (ha : a.support ⊆ F) (hb : b.support ⊆ F) :
    |form k (a + b) (a + b)| + |form k (a - b) (a - b)| ≤ 2 * |form k a a| + 2 * |form k b b| +
      2 * (massOn F (a + b) ^ 2 + massOn F (a - b) ^ 2) * e := by
  obtain ⟨K, hK, hpos, hkK⟩ := h
  have hab := support_add_subset ha hb
  have hab' := support_sub_subset ha hb
  have d3 := abs_le.1 (abs_form_sub_form_le hab hab hkK)
  have d4 := abs_le.1 (abs_form_sub_form_le hab' hab' hkK)
  have p3 := hpos _ hab
  have p4 := hpos _ hab'
  have h1 : |form k (a + b) (a + b)| ≤
      form k (a + b) (a + b) + 2 * (massOn F (a + b) * massOn F (a + b) * e) := by
    rw [abs_le]
    constructor <;> linarith
  have h2 : |form k (a - b) (a - b)| ≤
      form k (a - b) (a - b) + 2 * (massOn F (a - b) * massOn F (a - b) * e) := by
    rw [abs_le]
    constructor <;> linarith
  have h3 := form_add_add hk a b
  have h4 := form_sub_sub hk a b
  have h5 := le_abs_self (form k a a)
  have h6 := le_abs_self (form k b b)
  linarith

/-- The Cauchy-Schwarz inequality, up to a multiple of `e`. -/
theorem NearPSD.abs_form_le (h : NearPSD F k e) {a b : G →₀ ℝ} (ha : a.support ⊆ F)
    (hb : b.support ⊆ F) {t : ℝ} (ht : 0 < t) :
    |2 * form k a b| ≤ (|form k a a| + massOn F a ^ 2 * e) / t +
      t * (|form k b b| + massOn F b ^ 2 * e) + 2 * (massOn F a * massOn F b * e) := by
  obtain ⟨K, hK, hpos, hkK⟩ := h
  have d1 := abs_le.1 (abs_form_sub_form_le ha ha hkK)
  have d2 := abs_le.1 (abs_form_sub_form_le hb hb hkK)
  have d3 := abs_le.1 (abs_form_sub_form_le ha hb hkK)
  have h1 := abs_le.1 (abs_two_mul_form_le hK hpos ha hb ht)
  have h5 : form K a a / t ≤ (|form k a a| + massOn F a ^ 2 * e) / t := by
    gcongr
    linarith [le_abs_self (form k a a)]
  have h6 : t * form K b b ≤ t * (|form k b b| + massOn F b ^ 2 * e) := by
    gcongr
    linarith [le_abs_self (form k b b)]
  rw [abs_le]
  constructor <;> linarith

end Near

/-! ## The exponential kernel -/

/-- The kernel `t ^ ρ` of a pseudometric that is hyperbolic with constant `δ` on `F`. -/
theorem nearPSD_exp {F : Finset G} {ρ : G → G → ℕ} {δ : ℕ} (hρ : IsFourPointMetric ρ δ) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    NearPSD F (fun g h => t ^ ρ g h) ((t⁻¹) ^ (2 * δ * F.card) - 1) := by
  classical
  have hF : IsFourPointMetric (fun i j : F => ρ i j) δ :=
    ⟨fun i => hρ.self i, fun i j => hρ.comm i j, fun i j k => hρ.triangle i j k,
      fun w x y z => hρ.four w x y z⟩
  obtain ⟨K, hK, hpos, hb⟩ := exists_posSemidef_kernel hF ht0 ht1
  let K' : G → G → ℝ := fun g h =>
    if hg : g ∈ F then if hh : h ∈ F then K ⟨g, hg⟩ ⟨h, hh⟩ else 0 else 0
  have hK' : ∀ i j : F, K' i j = K i j := by
    intro i j
    simp only [K', dite_eq_left i.2, dite_eq_left j.2]
  refine ⟨K', fun g h => ?_, fun a ha => ?_, fun g hg h hh => ?_⟩
  · by_cases hg : g ∈ F
    · by_cases hh : h ∈ F
      · simp only [K', dite_eq_left hg, dite_eq_left hh]
        exact hK _ _
      · simp only [K', dite_eq_left hg, dite_eq_right hh]
    · by_cases hh : h ∈ F
      · simp only [K', dite_eq_right hg, dite_eq_left hh]
      · simp only [K', dite_eq_right hg, dite_eq_right hh]
  · rw [form_eq_sum K' ha ha, ← Finset.sum_coe_sort F]
    have h1 : ∀ i : F, ∑ h ∈ F, a i * a h * K' i h = ∑ j : F, a i * a j * K i j := by
      intro i
      rw [← Finset.sum_coe_sort F]
      exact Finset.sum_congr rfl fun j _ => by rw [hK']
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    exact hpos fun i => a i
  · obtain ⟨h1, h2⟩ := hb ⟨g, hg⟩ ⟨h, hh⟩
    have h3 : K' g h = K ⟨g, hg⟩ ⟨h, hh⟩ := hK' ⟨g, hg⟩ ⟨h, hh⟩
    rw [Fintype.card_coe] at h2
    have h4 : t ^ ρ g h ≤ 1 := pow_le_one₀ ht0.le ht1
    have h5 : 1 ≤ (t⁻¹) ^ (2 * δ * F.card) := one_le_pow₀ ((one_le_inv₀ ht0).2 ht1)
    rw [h3, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]
    have h6 : ((t⁻¹) ^ (2 * δ * F.card) - 1) * t ^ ρ g h ≤ (t⁻¹) ^ (2 * δ * F.card) - 1 :=
      mul_le_of_le_one_right (by linarith) h4
    have h7 : K ⟨g, hg⟩ ⟨h, hh⟩ - t ^ ρ g h ≤
        ((t⁻¹) ^ (2 * δ * F.card) - 1) * t ^ ρ g h := by
      rw [sub_mul, one_mul]
      exact sub_le_sub_right h2 _
    exact h7.trans h6

/-- A pseudometric that vanishes on `F` gives a positive semidefinite kernel. -/
theorem nearPSD_of_eq_one {F : Finset G} {k : G → G → ℝ} (hk : ∀ g ∈ F, ∀ h ∈ F, k g h = 1) :
    NearPSD F k 0 := by
  refine ⟨fun _ _ => 1, fun _ _ => rfl, fun a ha => ?_, fun g hg h hh => ?_⟩
  · rw [form_eq_sum _ ha ha]
    have h1 : ∑ g ∈ F, ∑ h ∈ F, a g * a h * 1 = (∑ g ∈ F, a g) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => mul_one _
    rw [h1]
    exact sq_nonneg _
  · rw [hk g hg h hh, sub_self, abs_zero]

end HyperbolicLatticeCouplings.Lib.Taut.Integrable
