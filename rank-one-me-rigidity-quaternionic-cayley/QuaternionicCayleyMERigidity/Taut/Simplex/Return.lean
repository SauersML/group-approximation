/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.Coupling
public import QuaternionicCayleyMERigidity.Taut.Frame.Sides
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The element that takes a point of a coupling back to a fundamental domain

`Γ × Γ` acts on `Ω`, and `X` is a fundamental domain for the elements that are trivial on side `i`.
For almost every `ω` there is one element `ret i X ω` of `Γ` that moves `ω` into `X` on the other
side. It is a measurable function of `ω`, it is equivariant (`ae_ret_smul`), and for an integrable
coupling the word length of `ret i X (a ω)` is integrable over `X` for each `a` on side `i`
(`integrable_ret`). The definitions for couplings are due to M. Gromov, integrable couplings to
U. Bader, A. Furman and R. Sauer.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Simplex

open Deform WordMetric

variable {Γ : Type*} [Group Γ]

/-- The element of `Γ × Γ` with `a` on side `i` and `b` on the other side. -/
def onSides (i : Bool) (a b : Γ) : Γ × Γ :=
  match i with
  | true => (a, b)
  | false => (b, a)

theorem onSides_mul (i : Bool) (a b a' b' : Γ) :
    onSides i a b * onSides i a' b' = onSides i (a * a') (b * b') := by
  cases i <;> rfl

theorem side_onSides (i : Bool) (a b : Γ) : side i (onSides i a b) = a := by
  cases i <;> rfl

theorem side_not_onSides (i : Bool) (a b : Γ) : side (!i) (onSides i a b) = b := by
  cases i <;> rfl

theorem onSides_side (i : Bool) (γ : Γ × Γ) : onSides i (side i γ) (side (!i) γ) = γ := by
  cases i <;> rfl

variable {Ω : Type*} [MulAction (Γ × Γ) Ω]

theorem onSides_smul_smul (i : Bool) (a b a' b' : Γ) (ω : Ω) :
    onSides i a b • onSides i a' b' • ω = onSides i (a * a') (b * b') • ω := by
  rw [smul_smul, onSides_mul]

/-- The points that `b`, and no other element, moves into `X` on the side that is not `i`. -/
def returnSet (i : Bool) (X : Set Ω) (b : Γ) : Set Ω :=
  {ω | onSides i 1 b • ω ∈ X ∧ ∀ b', onSides i 1 b' • ω ∈ X → b' = b}

open Classical in
/-- The element that moves `ω` into `X` on the side that is not `i`. -/
noncomputable def ret (i : Bool) (X : Set Ω) (ω : Ω) : Γ :=
  if h : ∃ b : Γ, ω ∈ returnSet i X b then h.choose else 1

variable {i : Bool} {X : Set Ω}

theorem ret_eq {ω : Ω} {b : Γ} (h : ω ∈ returnSet i X b) : ret i X ω = b := by
  have h1 : ∃ b : Γ, ω ∈ returnSet i X b := ⟨b, h⟩
  rw [ret, dif_pos h1]
  exact h.2 _ h1.choose_spec.1

theorem smul_mem_returnSet {ω : Ω} {b : Γ} (h : ω ∈ returnSet i X b) (c : Γ) :
    onSides i 1 c • ω ∈ returnSet i X (b * c⁻¹) := by
  refine ⟨?_, fun b' hb' => ?_⟩
  · rw [onSides_smul_smul, one_mul, inv_mul_cancel_right]
    exact h.1
  · rw [onSides_smul_smul, one_mul] at hb'
    exact eq_mul_inv_of_mul_eq (h.2 _ hb')

variable [MeasurableSpace Ω] {m : Measure Ω}

theorem measurableSet_returnSet [Countable Γ]
    (hm : ∀ g : Γ × Γ, Measurable fun ω : Ω => g • ω) (hX : MeasurableSet X) (b : Γ) :
    MeasurableSet (returnSet i X b) := by
  have h : returnSet i X b = (fun ω => onSides i 1 b • ω) ⁻¹' X ∩
      ⋂ b' : {b' : Γ // b' ≠ b}, ((fun ω => onSides i 1 (b' : Γ) • ω) ⁻¹' X)ᶜ := by
    ext ω
    simp only [returnSet, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_compl_iff,
      Subtype.forall]
    exact and_congr_right fun _ => ⟨fun h b' hb hb' => hb (h b' hb'), fun h b' hb' =>
      by_contra fun hb => h b' hb hb'⟩
  rw [h]
  exact (hm _ hX).inter (MeasurableSet.iInter fun b' => (hm _ hX).compl)

theorem measurable_ret [Countable Γ] (hm : ∀ g : Γ × Γ, Measurable fun ω : Ω => g • ω)
    (hX : MeasurableSet X) : @Measurable Ω Γ _ ⊤ (ret i X) := by
  letI : MeasurableSpace Γ := ⊤
  refine measurable_to_countable' fun b => ?_
  have h : ret i X ⁻¹' {b} = returnSet i X b ∪
      ({_ω | b = 1} ∩ (⋃ b' : Γ, returnSet i X b')ᶜ) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_setOf_eq,
      mem_compl_iff, mem_iUnion]
    constructor
    · intro hω
      by_cases h1 : ∃ b' : Γ, ω ∈ returnSet i X b'
      · obtain ⟨b', hb'⟩ := h1
        rw [ret_eq hb'] at hω
        exact Or.inl (hω ▸ hb')
      · rw [ret, dif_neg h1] at hω
        exact Or.inr ⟨hω.symm, h1⟩
    · rintro (hω | ⟨hb, h1⟩)
      · exact ret_eq hω
      · rw [ret, dif_neg h1, hb]
  rw [h]
  exact (measurableSet_returnSet hm hX b).union ((MeasurableSet.const _).inter
    (MeasurableSet.iUnion fun b' => measurableSet_returnSet hm hX b').compl)

theorem ae_mem_returnSet (hX : IsSideDomain (Γ := Γ) m i X) :
    ∀ᵐ ω ∂m, ∃ b : Γ, ω ∈ returnSet i X b := by
  filter_upwards [hX.existsUnique] with ω hω
  obtain ⟨γ, ⟨h1, h2⟩, hu⟩ := hω
  refine ⟨side (!i) γ, ?_, fun b' hb' => ?_⟩
  · rw [← h1, onSides_side]
    exact h2
  · rw [← hu (onSides i 1 b') ⟨side_onSides i 1 b', hb'⟩, side_not_onSides]

/-- `ret` is equivariant, for all translates `δ⁻¹ ω` at once. -/
theorem ae_ret_smul [Countable Γ] (hc : IsCoupling Γ Γ m) (hX : IsSideDomain (Γ := Γ) m i X)
    (γ : Γ × Γ) : ∀ᵐ ω ∂m, ∀ δ : Γ, ret i X (onSides i δ⁻¹ 1 • γ • ω) =
      ret i X (onSides i ((side i γ)⁻¹ * δ)⁻¹ 1 • ω) * (side (!i) γ)⁻¹ := by
  refine ae_all_iff.2 fun δ => ?_
  have h1 := (hc.measurePreserving (onSides i ((side i γ)⁻¹ * δ)⁻¹ 1)).quasiMeasurePreserving
  filter_upwards [h1.tendsto_ae.eventually (ae_mem_returnSet hX)] with ω hω
  obtain ⟨b, hb⟩ := hω
  have h2 : onSides i δ⁻¹ 1 • γ • ω =
      onSides i 1 (side (!i) γ) • onSides i ((side i γ)⁻¹ * δ)⁻¹ 1 • ω := by
    conv_lhs => rw [← onSides_side i γ]
    rw [onSides_smul_smul, onSides_smul_smul, one_mul, one_mul, mul_one, mul_inv_rev, inv_inv]
  rw [h2, ret_eq (smul_mem_returnSet hb _), ret_eq hb]

/-- An integrable coupling has for each side a fundamental domain with integrable cocycle. -/
theorem exists_domain (h : IsIntegrable Γ Γ m) (i : Bool) :
    ∃ (S : Finset Γ) (X : Set Ω), IsSymmetricGeneratingSet (S : Set Γ) ∧
      IsSideDomain (Γ := Γ) m i X ∧
      ∀ a : Γ, ∫⁻ ω in X, ⨅ (b : Γ) (_ : onSides i a b • ω ∈ X),
        (wordNorm (S : Set Γ) b : ℝ≥0∞) ∂m ≠ ∞ := by
  cases i with
  | true =>
    obtain ⟨S, X, hS, hX, hi⟩ := h.1
    exact ⟨S, X, hS, hX.isSideDomain, hi⟩
  | false =>
    obtain ⟨S, Y, hS, hY, hi⟩ := h.2
    exact ⟨S, Y, hS, hY.isSideDomain, hi⟩

theorem integrable_ret [Countable Γ] (hc : IsCoupling Γ Γ m) (hX : IsSideDomain (Γ := Γ) m i X)
    {S : Set Γ} {a : Γ}
    (hi : ∫⁻ ω in X, ⨅ (b : Γ) (_ : onSides i a b • ω ∈ X), (wordNorm S b : ℝ≥0∞) ∂m ≠ ∞) :
    Integrable (fun ω => (wordNorm S (ret i X (onSides i a 1 • ω)) : ℝ)) (m.restrict X) := by
  constructor
  · letI : MeasurableSpace Γ := ⊤
    have h1 : Measurable fun b : Γ => (wordNorm S b : ℝ) := measurable_from_top
    exact (h1.comp ((measurable_ret hc.measurable_smul hX.measurableSet).comp
      (hc.measurable_smul _))).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_enorm]
    have h1 := (hc.measurePreserving (onSides i a 1)).quasiMeasurePreserving
    have h2 : ∀ᵐ ω ∂m, ‖(wordNorm S (ret i X (onSides i a 1 • ω)) : ℝ)‖ₑ =
        ⨅ (b : Γ) (_ : onSides i a b • ω ∈ X), (wordNorm S b : ℝ≥0∞) := by
      filter_upwards [h1.tendsto_ae.eventually (ae_mem_returnSet hX)] with ω hω
      obtain ⟨b, hb⟩ := hω
      have h3 : ∀ b' : Γ, onSides i 1 b' • onSides i a 1 • ω = onSides i a b' • ω := fun b' => by
        rw [onSides_smul_smul, one_mul, mul_one]
      rw [Real.enorm_natCast, ret_eq hb]
      refine le_antisymm (le_iInf₂ fun b' hb' => ?_) (iInf₂_le b ?_)
      · rw [hb.2 b' (by rw [h3]; exact hb')]
      · rw [← h3]
        exact hb.1
    rw [lintegral_congr_ae (ae_restrict_of_ae h2)]
    exact hi.lt_top

/-! ### Word length -/

/-- A group with a finite generating set is countable. -/
theorem countable_of_generating {S : Finset Γ} (hS : IsSymmetricGeneratingSet (S : Set Γ)) :
    Countable Γ := by
  have h1 : ∀ l : List Γ, (∀ x ∈ l, x ∈ S) → ∃ l' : List S, (l'.map Subtype.val).prod = l.prod := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons s l ih =>
      intro h
      obtain ⟨l', hl'⟩ := ih fun x hx => h x (List.mem_cons_of_mem s hx)
      exact ⟨⟨s, h s List.mem_cons_self⟩ :: l', by rw [List.map_cons, List.prod_cons, hl',
        List.prod_cons]⟩
  refine Function.Surjective.countable (f := fun l : List S => (l.map Subtype.val).prod) fun g => ?_
  obtain ⟨l, hl⟩ := exists_isWord hS g
  obtain ⟨l', hl'⟩ := h1 l hl.letters
  exact ⟨l', hl'.trans hl.prod_eq⟩

/-- A function on the group with `f 1 ≤ 0` and `f (g h) ≤ f g + f h + c` grows at most like the word
length. -/
theorem exists_le_wordNorm {S : Finset Γ} (hS : IsSymmetricGeneratingSet (S : Set Γ)) {f : Γ → ℝ}
    {c : ℝ} (h1 : f 1 ≤ 0) (hf : ∀ g h, f (g * h) ≤ f g + f h + c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Γ, f g ≤ C * wordNorm (S : Set Γ) g := by
  refine ⟨∑ s ∈ S, |f s + c|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun g => ?_⟩
  have h2 : ∀ l : List Γ, (∀ x ∈ l, x ∈ S) → f l.prod ≤ (∑ s ∈ S, |f s + c|) * l.length := by
    intro l
    induction l with
    | nil =>
      intro _
      rw [List.prod_nil, List.length_nil, Nat.cast_zero, mul_zero]
      exact h1
    | cons s l ih =>
      intro h
      have h3 := ih fun x hx => h x (List.mem_cons_of_mem s hx)
      have h4 : |f s + c| ≤ ∑ s ∈ S, |f s + c| :=
        Finset.single_le_sum (f := fun s => |f s + c|) (fun _ _ => abs_nonneg _)
          (h s List.mem_cons_self)
      have h5 := le_abs_self (f s + c)
      have h6 := hf s l.prod
      rw [List.prod_cons, List.length_cons, Nat.cast_add_one, mul_add, mul_one]
      linarith
  obtain ⟨l, hl, hlen⟩ := exists_isWord_length_eq hS g
  rw [← hlen, ← hl.prod_eq]
  exact h2 l hl.letters

end QuaternionicCayleyMERigidity.Lib.Taut.Simplex
