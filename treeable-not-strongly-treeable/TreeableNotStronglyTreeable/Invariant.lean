/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TreeableNotStronglyTreeable.Choice
public import TreeableNotStronglyTreeable.Words

/-!
# Actions that preserve a measure, and word treeings

`Invariant G μ` says that the action of `G` preserves `μ`. `IsWordTreeing μ T` says that the oriented graph `T` on the
orbits is a forest and connects almost every point with its whole orbit, in the sense of words.

* `meas_gen`: what a measurable graph generates is measurable;
* `exists_wordTreeing`: a graph that is a tree on almost every orbit is a word treeing after a change on a null set;
* `exists_seq_of_step`: a sequence from a first term and a step from each term to a next one.
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable

open MeasureTheory Filter

variable {G : Type*} [Group G] {X : Type*} [MulAction G X] [MeasurableSpace X] {μ : Measure X}

theorem meas_allowed [Countable G] (hact : ∀ g : G, Measurable fun x : X => g • x) {D : X → G → Prop}
    (hD : ∀ g, Meas fun x => D x g) (w : List (G × Bool)) : Meas fun x => Allowed D w x := by
  simp only [allowed_iff]
  exact Meas.forall fun p => Meas.forall fun _ => (hD p.2).comp (hact p.1)

theorem meas_gen [Countable G] (hact : ∀ g : G, Measurable fun x : X => g • x) {D : X → G → Prop}
    (hD : ∀ g, Meas fun x => D x g) (g : G) : Meas fun x => Gen D x g := by
  simp only [gen_iff]
  exact Meas.exists fun w => (meas_allowed hact hD w).and (meas_const _)

/-- The action of `G` preserves the measure. -/
def Invariant (G : Type*) [Group G] {X : Type*} [MulAction G X] [MeasurableSpace X]
    (μ : Measure X) : Prop := ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ

theorem Invariant.measurable (hμ : Invariant G μ) (g : G) : Measurable fun x : X => g • x :=
  (hμ g).measurable

/-- A measurable oriented graph on the orbits that is a forest and connects almost every point with
its orbit, in the sense of words. -/
structure IsWordTreeing (μ : Measure X) (T : X → G → Prop) : Prop where
  meas : ∀ g, Meas fun x => T x g
  forest : IsForest T
  conn : ∀ᵐ x ∂μ, ∀ g, Gen T x g

theorem Invariant.ae_smul [Countable G] (hμ : Invariant G μ) {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ g : G, p (g • x) :=
  ae_all_iff.2 fun g => (hμ g).quasiMeasurePreserving.ae h

/-- A measurable graph that is a tree on almost every orbit, in the sense of words, becomes a word
treeing if it is removed from the bad orbits. -/
theorem exists_wordTreeing [Countable G] (hμ : Invariant G μ) {T : X → G → Prop}
    (hT : ∀ g, Meas fun x => T x g)
    (h1 : ∀ᵐ x ∂μ, ∀ w, Allowed T w x → wordVal w = 1 → FreeGroup.mk w = 1)
    (h2 : ∀ᵐ x ∂μ, ∀ g, Gen T x g) :
    ∃ T' : X → G → Prop, IsWordTreeing μ T' ∧ ∀ᵐ x ∂μ, ∀ g, T' x g ↔ T x g := by
  let R : X → Prop := fun x => ∀ w, Allowed T w x → wordVal w = 1 → FreeGroup.mk w = 1
  have hact := hμ.measurable
  have hR : Meas R := Meas.forall fun w => (meas_allowed hact hT w).imp (meas_const _)
  have hRae : ∀ᵐ x ∂μ, ∀ u : G, R (u • x) := hμ.ae_smul h1
  let T' : X → G → Prop := fun x g => T x g ∧ ∀ u : G, R (u • x)
  refine ⟨T', ⟨fun g => (hT g).and (Meas.forall fun u => hR.comp (hact u)), ?_, ?_⟩, ?_⟩
  · intro x φ hφ h
    by_cases hx : ∀ u : G, R (u • x)
    · obtain ⟨w, hw, rfl⟩ := hφ
      have h3 := hx 1
      rw [one_smul] at h3
      rw [prod_mk_eq] at h
      exact h3 w (hw.mono fun _ _ h => h.1) h
    · refine Path.induct (D := T') (x := x) (C := fun φ => φ = 1) rfl ?_ ?_ hφ
      · intro φ g _ hg _
        refine absurd (fun u => ?_) hx
        have h3 := hg.2 (u * (FreeGroup.prod φ)⁻¹)
        rwa [smul_smul, inv_mul_cancel_right] at h3
      · intro φ g _ hg _
        refine absurd (fun u => ?_) hx
        have h3 := hg.2 (u * (FreeGroup.prod φ)⁻¹ * g)
        rwa [smul_smul, mul_inv_cancel_right, smul_smul, inv_mul_cancel_right] at h3
  · filter_upwards [hRae, h2] with x hx hx2 g
    obtain ⟨w, hw, hg⟩ := gen_iff.1 (hx2 g)
    refine gen_iff.2 ⟨w, ?_, hg⟩
    rw [allowed_iff] at hw ⊢
    refine fun p hp => ⟨hw p hp, fun u => ?_⟩
    rw [smul_smul]
    exact hx _
  · filter_upwards [hRae] with x hx g
    exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩

theorem exists_seq_of_step {α : Type*} {P : ℕ → α → Prop} {R : ℕ → α → α → Prop}
    (h0 : ∃ a, P 0 a) (h : ∀ k a, P k a → ∃ b, P (k + 1) b ∧ R k a b) :
    ∃ s : ℕ → α, ∀ k, P k (s k) ∧ R k (s k) (s (k + 1)) := by
  obtain ⟨a, ha⟩ := h0
  have hne : Nonempty α := ⟨a⟩
  choose! f hf hR using h
  let s : ℕ → α := fun n => Nat.rec a (fun k b => f k b) n
  have hs : ∀ k, P k (s k) := by
    intro k
    induction k with
    | zero => exact ha
    | succ k ih => exact hf k (s k) ih
  exact ⟨s, fun k => ⟨hs k, hR k (s k) (hs k)⟩⟩

end TreeableNotStronglyTreeable
