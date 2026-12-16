/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/NaiveEntropy/Labels.lean` in the repository
SauersML/group-approximation (commit 59ef215f2).
-/
module

public import NaiveEntropy.Weights
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-!
# The entropy of a labelling on a set

`ent μ A φ` is the measure of `A` times the entropy of the labelling `φ` inside `A`.  For a labelling `P` of the
points and a finite set `E` of group elements, `code P E x` is the list of the labels of the points `e • x`,
`e ∈ E`.  These are the facts that the proof uses:

* `ent_code_translate`: right translates of `E` have no more entropy;
* `ent_code_le_translate`, `ent_code_union_translate`: where `g` fixes every point, `E`, `E g` and `E ∪ E g`
  give the same information;
* `ent_union_ge`, `ent_union_le'`, `ent_biUnion_le`: cutting the space into `r` parts changes the entropy by at
  most `r` bits;
* `ent_code_union`: the entropy of `E ∪ F` is at most the sum of the two entropies;
* `ent_code_le`, `ent_code_le_classes`: the number of possible lists bounds the entropy.
-/

@[expose] public section

set_option autoImplicit false

namespace NaiveEntropy

open MeasureTheory

/-- The measure of `A` times the entropy of `φ` inside `A`. -/
noncomputable def ent {X α : Type*} [MeasurableSpace X] (μ : Measure X) [Fintype α] (A : Set X) (φ : X → α) : ℝ :=
  L fun a => (μ.restrict A).real (φ ⁻¹' {a})

/-- The labels of the points `e • x`, `e ∈ E`. -/
def code {Γ X α : Type*} [SMul Γ X] (P : X → α) (E : Finset Γ) : X → E → α := fun x e => P ((e : Γ) • x)

section Ent

variable {X α β : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

theorem sum_weights {φ : X → α} (hφ : Measurable φ) (A : Set X) :
    ∑ a, (μ.restrict A).real (φ ⁻¹' {a}) = μ.real A := by
  rw [sum_measureReal_preimage_singleton (μ := μ.restrict A) Finset.univ fun a _ => hφ (measurableSet_singleton a),
    Finset.coe_univ, Set.preimage_univ, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]

omit [MeasurableSpace α] [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
theorem ent_nonneg (A : Set X) (φ : X → α) : 0 ≤ ent μ A φ := L_nonneg fun _ => measureReal_nonneg

omit [MeasurableSpace α] [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
theorem ent_empty (φ : X → α) : ent μ ∅ φ = 0 := by
  have h : (fun a => (μ.restrict ∅).real (φ ⁻¹' {a})) = fun _ => (0 : ℝ) := funext fun a => by
    simp [measureReal_def]
  rw [ent, h, L_zero]

/-- If `φ` takes only values in `s` on `A`, its entropy is at most `log |s|`. -/
theorem ent_le_card {φ : X → α} (hφ : Measurable φ) {A : Set X} (s : Finset α) (h : ∀ x ∈ A, φ x ∈ s) :
    ent μ A φ ≤ μ.real A * Real.log (s.card : ℝ) := by
  have h1 : ent μ A φ ≤ (∑ a, (μ.restrict A).real (φ ⁻¹' {a})) * Real.log (s.card : ℝ) :=
    L_le_card (fun _ => measureReal_nonneg) s fun a ha => by
      have h2 : φ ⁻¹' {a} ∩ A = ∅ := Set.eq_empty_of_forall_notMem fun x hx => ha (by
        have h3 : φ x = a := hx.1
        rw [← h3]
        exact h x hx.2)
      rw [measureReal_restrict_apply (hφ (measurableSet_singleton a)), h2, measureReal_empty]
  rwa [sum_weights μ hφ A] at h1

/-! ### Cutting the space -/

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem weights_union {A B : Set X} (hd : Disjoint A B) (hB : MeasurableSet B) (φ : X → α) :
    (fun a => (μ.restrict (A ∪ B)).real (φ ⁻¹' {a}))
      = fun a => (μ.restrict A).real (φ ⁻¹' {a}) + (μ.restrict B).real (φ ⁻¹' {a}) := funext fun a => by
  rw [Measure.restrict_union hd hB]
  exact measureReal_add_apply

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem ent_union_ge {A B : Set X} (hd : Disjoint A B) (hB : MeasurableSet B) (φ : X → α) :
    ent μ A φ + ent μ B φ ≤ ent μ (A ∪ B) φ := by
  have h : ent μ (A ∪ B) φ = L fun a => (μ.restrict A).real (φ ⁻¹' {a}) + (μ.restrict B).real (φ ⁻¹' {a}) :=
    congrArg L (weights_union μ hd hB φ)
  rw [h]
  exact L_add_ge (fun _ => measureReal_nonneg) fun _ => measureReal_nonneg

theorem ent_union_le {A B : Set X} (hd : Disjoint A B) (hB : MeasurableSet B) {φ : X → α} (hφ : Measurable φ) :
    ent μ (A ∪ B) φ ≤ ent μ A φ + ent μ B φ + Real.log 2 := by
  have h : ent μ (A ∪ B) φ = L fun a => (μ.restrict A).real (φ ⁻¹' {a}) + (μ.restrict B).real (φ ⁻¹' {a}) :=
    congrArg L (weights_union μ hd hB φ)
  rw [h]
  refine L_add_le (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg) ?_
  rw [sum_weights μ hφ A, sum_weights μ hφ B, ← measureReal_union (μ := μ) hd hB]
  exact measureReal_le_one

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem ent_mono {A B : Set X} (h : A ⊆ B) (hA : MeasurableSet A) (φ : X → α) : ent μ A φ ≤ ent μ B φ := by
  have h1 := ent_union_ge μ (Set.disjoint_sdiff_left : Disjoint (B \ A) A) hA φ
  rw [Set.sdiff_union_of_subset h] at h1
  linarith [ent_nonneg μ (B \ A) φ]

theorem ent_union_le' {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) {φ : X → α} (hφ : Measurable φ) :
    ent μ (A ∪ B) φ ≤ ent μ A φ + ent μ B φ + Real.log 2 := by
  have h1 := ent_union_le μ (Set.disjoint_sdiff_right : Disjoint A (B \ A)) (hB.diff hA) hφ
  rw [Set.union_sdiff_self] at h1
  linarith [ent_mono μ (Set.sdiff_subset : B \ A ⊆ B) (hB.diff hA) φ]

theorem ent_biUnion_le {ι : Type*} (s : Finset ι) {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i)) {φ : X → α}
    (hφ : Measurable φ) :
    ent μ (⋃ i ∈ s, A i) φ ≤ ∑ i ∈ s, ent μ (A i) φ + (s.card : ℝ) * Real.log 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : (⋃ i ∈ (∅ : Finset ι), A i) = ∅ := by simp
    rw [h, ent_empty, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
  | insert i s hi ih =>
    have h1 := ent_union_le' μ (hA i) (Finset.measurableSet_biUnion s fun j _ => hA j) hφ
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    push_cast
    linarith

/-! ### Labellings that know each other -/

/-- If on `A` the labelling `φ` determines `ψ`, then `ψ` has no more entropy than `φ`. -/
theorem ent_le_of_factor {φ : X → α} {ψ : X → β} (hφ : Measurable φ) (hψ : Measurable ψ) {A : Set X}
    (h : ∀ x ∈ A, ∀ y ∈ A, φ x = φ y → ψ x = ψ y) : ent μ A ψ ≤ ent μ A φ := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · rw [ent_empty, ent_empty]
  · obtain ⟨g, hg⟩ : ∃ g : α → β, ∀ x ∈ A, g (φ x) = ψ x := by
      refine ⟨fun a => if h' : ∃ y ∈ A, φ y = a then ψ h'.choose else ψ x₀, fun x hx => ?_⟩
      have h' : ∃ y ∈ A, φ y = φ x := ⟨x, hx, rfl⟩
      show (if h' : ∃ y ∈ A, φ y = φ x then ψ h'.choose else ψ x₀) = ψ x
      rw [dite_eq_left h']
      exact h _ h'.choose_spec.1 x hx h'.choose_spec.2
    have h1 : ∀ b, (μ.restrict A).real (ψ ⁻¹' {b}) = ∑ a with g a = b, (μ.restrict A).real (φ ⁻¹' {a}) := by
      intro b
      rw [sum_measureReal_preimage_singleton (μ := μ.restrict A) (Finset.univ.filter fun a => g a = b)
          fun a _ => hφ (measurableSet_singleton a),
        measureReal_restrict_apply (hψ (measurableSet_singleton b)),
        measureReal_restrict_apply (hφ (Finset.measurableSet _))]
      refine congrArg μ.real (Set.ext fun x => ⟨fun hx => ⟨?_, hx.2⟩, fun hx => ⟨?_, hx.2⟩⟩)
      · have h2 : ψ x = b := hx.1
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hg x hx.2).trans h2⟩)
      · have h2 : g (φ x) = b := (Finset.mem_filter.1 (Finset.mem_coe.1 hx.1)).2
        exact (hg x hx.2).symm.trans h2
    have h2 : ent μ A ψ = L fun b => ∑ a with g a = b, (μ.restrict A).real (φ ⁻¹' {a}) := congrArg L (funext h1)
    rw [h2]
    exact L_map_le g fun _ => measureReal_nonneg

theorem ent_prod_le {φ : X → α} {ψ : X → β} (hφ : Measurable φ) (hψ : Measurable ψ) (A : Set X) :
    ent μ A (fun x => (φ x, ψ x)) ≤ ent μ A φ + ent μ A ψ := by
  have h := L_prod_le (w := fun p : α × β => (μ.restrict A).real ((fun x => (φ x, ψ x)) ⁻¹' {p}))
    fun _ => measureReal_nonneg
  have hm : ∀ p : α × β, MeasurableSet ((fun x => (φ x, ψ x)) ⁻¹' {p}) := fun p =>
    (hφ.prodMk hψ) (measurableSet_singleton p)
  have h1 : ∀ a, ∑ b, (μ.restrict A).real ((fun x => (φ x, ψ x)) ⁻¹' {(a, b)})
      = (μ.restrict A).real (φ ⁻¹' {a}) := fun a => by
    have h2 := sum_measureReal_preimage_singleton (μ := μ.restrict A) (({a} : Finset α) ×ˢ (Finset.univ : Finset β))
      fun p _ => hm p
    rw [Finset.sum_product, Finset.sum_singleton] at h2
    rw [h2]
    exact congrArg (μ.restrict A).real (Set.ext fun x => by
      simp
      exact eq_comm)
  have h1' : ∀ b, ∑ a, (μ.restrict A).real ((fun x => (φ x, ψ x)) ⁻¹' {(a, b)})
      = (μ.restrict A).real (ψ ⁻¹' {b}) := fun b => by
    have h2 := sum_measureReal_preimage_singleton (μ := μ.restrict A) ((Finset.univ : Finset α) ×ˢ ({b} : Finset β))
      fun p _ => hm p
    rw [Finset.sum_product_right, Finset.sum_singleton] at h2
    rw [h2]
    exact congrArg (μ.restrict A).real (Set.ext fun x => by
      simp
      exact eq_comm)
  have h3 : L (fun a => ∑ b, (μ.restrict A).real ((fun x => (φ x, ψ x)) ⁻¹' {(a, b)})) = ent μ A φ :=
    congrArg L (funext h1)
  have h3' : L (fun b => ∑ a, (μ.restrict A).real ((fun x => (φ x, ψ x)) ⁻¹' {(a, b)})) = ent μ A ψ :=
    congrArg L (funext h1')
  rw [← h3, ← h3']
  exact h

/-- Lists of labels: at most `log |α|` for each entry. -/
theorem ent_fun_le {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : X → ι → α} (hφ : Measurable φ) (A : Set X) :
    ent μ A φ ≤ μ.real A * ((Fintype.card ι : ℝ) * Real.log (Fintype.card α : ℝ)) := by
  have h := ent_le_card μ hφ (A := A) Finset.univ fun x _ => Finset.mem_univ (φ x)
  rwa [Finset.card_univ, Fintype.card_fun, Nat.cast_pow, Real.log_pow] at h

end Ent

/-! ### The labels along a finite set of group elements -/

section Code

variable {Γ X α : Type*} [Group Γ] [DecidableEq Γ] [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  (μ : Measure X) [IsProbabilityMeasure μ]
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {P : X → α}

omit [DecidableEq Γ] [Fintype α] [MeasurableSingletonClass α] in
theorem measurable_code (hP : Measurable P) (E : Finset Γ) : Measurable (code P E) :=
  Measurable.of_eval fun e => hP.comp (MeasurableConstSMul.measurable_const_smul (e : Γ))

omit [DecidableEq Γ] [IsProbabilityMeasure μ] in
/-- The entropy on an invariant set does not change if we first move the points. -/
theorem ent_smul [SMulInvariantMeasure Γ X μ] (g : Γ) {A : Set X} (hA : ∀ x, g • x ∈ A ↔ x ∈ A)
    {φ : X → α} (hφ : Measurable φ) : ent μ A (fun x => φ (g • x)) = ent μ A φ := by
  refine congrArg L (funext fun a => ?_)
  show (μ.restrict A).real ((fun x => φ (g • x)) ⁻¹' {a}) = (μ.restrict A).real (φ ⁻¹' {a})
  have hm : MeasurableSet ((fun x => φ (g • x)) ⁻¹' {a}) :=
    (hφ.comp (MeasurableConstSMul.measurable_const_smul g)) (measurableSet_singleton a)
  have h : (fun x => φ (g • x)) ⁻¹' {a} ∩ A = (fun x => g • x) ⁻¹' (φ ⁻¹' {a} ∩ A) :=
    Set.ext fun x => ⟨fun h => ⟨h.1, (hA x).2 h.2⟩, fun h => ⟨h.1, (hA x).1 h.2⟩⟩
  rw [measureReal_restrict_apply hm, measureReal_restrict_apply (hφ (measurableSet_singleton a)), h,
    measureReal_def, measureReal_def, measure_preimage_smul]

theorem ent_code_union (hP : Measurable P) (E F : Finset Γ) (A : Set X) :
    ent μ A (code P (E ∪ F)) ≤ ent μ A (code P E) + ent μ A (code P F) := by
  refine (ent_le_of_factor μ ((measurable_code hP E).prodMk (measurable_code hP F)) (measurable_code hP _)
    fun x _ y _ h => funext fun e => ?_).trans (ent_prod_le μ (measurable_code hP E) (measurable_code hP F) A)
  have h1 : (code P E x, code P F x) = (code P E y, code P F y) := h
  rcases Finset.mem_union.1 e.2 with he | he
  · exact congrFun (Prod.mk.inj h1).1 ⟨e, he⟩
  · exact congrFun (Prod.mk.inj h1).2 ⟨e, he⟩

/-- Right translates: `P^{Es}(x) = P^E(s x)`. -/
theorem ent_code_translate [SMulInvariantMeasure Γ X μ] (hP : Measurable P) (E : Finset Γ) (s : Γ) {A : Set X}
    (hA : ∀ x, s • x ∈ A ↔ x ∈ A) : ent μ A (code P (E.image (· * s))) ≤ ent μ A (code P E) := by
  rw [← ent_smul μ s hA (measurable_code hP E)]
  refine ent_le_of_factor μ ((measurable_code hP E).comp (MeasurableConstSMul.measurable_const_smul s))
    (measurable_code hP _) fun x _ y _ h => funext fun e => ?_
  obtain ⟨e', he', hee⟩ : ∃ e' ∈ E, e' * s = (e : Γ) := Finset.mem_image.1 e.2
  have h1 : P (e' • s • x) = P (e' • s • y) := congrFun h ⟨e', he'⟩
  show P ((e : Γ) • x) = P ((e : Γ) • y)
  rw [← hee, mul_smul, mul_smul]
  exact h1

/-- Where `g` fixes every point, `E g` tells as much as `E`. -/
theorem ent_code_le_translate (hP : Measurable P) (E : Finset Γ) (g : Γ) {A : Set X} (hA : ∀ x ∈ A, g • x = x) :
    ent μ A (code P E) ≤ ent μ A (code P (E.image (· * g))) := by
  refine ent_le_of_factor μ (measurable_code hP _) (measurable_code hP _) fun x hx y hy h => funext fun e => ?_
  have h1 : P (((e : Γ) * g) • x) = P (((e : Γ) * g) • y) :=
    congrFun h ⟨(e : Γ) * g, Finset.mem_image_of_mem _ e.2⟩
  rw [mul_smul, mul_smul, hA x hx, hA y hy] at h1
  exact h1

/-- Where `g` fixes every point, `E ∪ E g` tells no more than `E`. -/
theorem ent_code_union_translate (hP : Measurable P) (E : Finset Γ) (g : Γ) {A : Set X}
    (hA : ∀ x ∈ A, g • x = x) : ent μ A (code P (E ∪ E.image (· * g))) ≤ ent μ A (code P E) := by
  refine ent_le_of_factor μ (measurable_code hP _) (measurable_code hP _) fun x hx y hy h => funext fun e => ?_
  show P ((e : Γ) • x) = P ((e : Γ) • y)
  rcases Finset.mem_union.1 e.2 with he | he
  · exact congrFun h ⟨e, he⟩
  · obtain ⟨e', he', hee⟩ : ∃ e' ∈ E, e' * g = (e : Γ) := Finset.mem_image.1 he
    rw [← hee, mul_smul, mul_smul, hA x hx, hA y hy]
    exact congrFun h ⟨e', he'⟩

theorem ent_code_le (hP : Measurable P) (E : Finset Γ) (A : Set X) :
    ent μ A (code P E) ≤ μ.real A * ((E.card : ℝ) * Real.log (Fintype.card α : ℝ)) := by
  have h := ent_fun_le μ (measurable_code hP E) A
  rwa [Fintype.card_coe] at h

/-- If on `A` the label of `e • x` depends only on the class `q e`, then only the number of classes counts. -/
theorem ent_code_le_classes {κ : Type*} [DecidableEq κ] (hP : Measurable P) (E : Finset Γ) (q : Γ → κ) {A : Set X}
    (h : ∀ x ∈ A, ∀ e ∈ E, ∀ f ∈ E, q e = q f → P (e • x) = P (f • x)) :
    ent μ A (code P E) ≤ μ.real A * (((E.image q).card : ℝ) * Real.log (Fintype.card α : ℝ)) := by
  have hr : ∀ c : E.image q, ∃ e ∈ E, q e = c := fun c => Finset.mem_image.1 c.2
  choose r hrE hrq using hr
  have hm : Measurable fun (x : X) (c : E.image q) => P (r c • x) :=
    Measurable.of_eval fun c => hP.comp (MeasurableConstSMul.measurable_const_smul (r c))
  have h1 := ent_fun_le μ hm A
  rw [Fintype.card_coe] at h1
  refine (ent_le_of_factor μ hm (measurable_code hP E) fun x hx y hy hxy => funext fun e => ?_).trans h1
  have hc : q e ∈ E.image q := Finset.mem_image_of_mem q e.2
  have h2 : P (r ⟨q e, hc⟩ • x) = P (r ⟨q e, hc⟩ • y) := congrFun hxy ⟨q e, hc⟩
  have h3 := h x hx _ (hrE ⟨q e, hc⟩) e e.2 (hrq ⟨q e, hc⟩)
  have h4 := h y hy _ (hrE ⟨q e, hc⟩) e e.2 (hrq ⟨q e, hc⟩)
  exact h3.symm.trans (h2.trans h4)

end Code

end NaiveEntropy
