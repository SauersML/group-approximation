/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Strict

/-!
# Composition of couplings

From a coupling `Ω₁` of `A` and `B` and a coupling `Ω₂` of `C` and `B` one obtains a coupling of `A`
and `C`: the quotient of `Ω₁ × Ω₂` by the diagonal action of `B`. The theorem also gives the
quotient map `r`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

universe u

theorem StrictCoupling.comp {A B C : Type*} [Group A] [Group B] [Group C] [Countable A]
    [Countable B] [Countable C] {Ω₁ Ω₂ : Type u} [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁]
    [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂] [MulAction (A × B) Ω₁] [MulAction (C × B) Ω₂]
    {m₁ : Measure Ω₁} {m₂ : Measure Ω₂} {Y₁ X₁ : Set Ω₁} {Y₂ X₂ : Set Ω₂}
    (h₁ : StrictCoupling A B m₁ Y₁ X₁) (h₂ : StrictCoupling C B m₂ Y₂ X₂) :
    ∃ (S : Type u) (_ : MeasurableSpace S) (_ : StandardBorelSpace S) (_ : MulAction (A × C) S)
      (M : Measure S) (r : Ω₁ × Ω₂ → S), IsCoupling A C M ∧
        (∀ (a : A) (c : C) (b : B) (ω₁ : Ω₁) (ω₂ : Ω₂),
          r ((a, b) • ω₁, (c, b) • ω₂) = (a, c) • r (ω₁, ω₂)) ∧
        Measurable r ∧ MeasureTheory.QuasiMeasurePreserving r (m₁.prod m₂) M := by
  haveI := h₁.sigmaFinite
  haveI := h₂.sigmaFinite
  letI act : MulAction ((A × C) × B) (Ω₁ × Ω₂) :=
    { smul := fun g p => ((g.1.1, g.2) • p.1, (g.1.2, g.2) • p.2)
      one_smul := fun p => Prod.ext (one_smul (A × B) p.1) (one_smul (C × B) p.2)
      mul_smul := fun g g' p => Prod.ext (mul_smul (g.1.1, g.2) (g'.1.1, g'.2) p.1)
        (mul_smul (g.1.2, g.2) (g'.1.2, g'.2) p.2) }
  have hM : ∀ g : (A × C) × B,
      MeasurePreserving (fun p : Ω₁ × Ω₂ => g • p) (m₁.prod m₂) (m₁.prod m₂) := fun g =>
    (h₁.mp (g.1.1, g.2)).prod (h₂.mp (g.1.2, g.2))
  let D : Set (Ω₁ × Ω₂) := Prod.fst ⁻¹' X₁
  have hDm : MeasurableSet D := measurable_fst h₁.measX
  have hD : ∀ z : Ω₁ × Ω₂, ∃! b : B, ((1 : A × C), b) • z ∈ D := fun z => h₁.domX z.1
  have hq := quasiMeasurePreserving_rep hD hM hDm
  obtain ⟨Y, hY, hYfin, hYd⟩ := exists_domain_quot hD (MonoidHom.inl A C) hM hDm
    (W := Y₁ ×ˢ X₂) (h₁.measY.prod h₂.measX)
    (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top h₁.finY h₂.finX)
    (by
      intro z
      obtain ⟨b, hb, hbu⟩ := h₂.domX z.2
      obtain ⟨a, ha, hau⟩ := h₁.domY (((1 : A), b) • z.1)
      have e : ∀ a' : A, (a', (1 : B)) • ((1 : A), b) • z.1 = (a', b) • z.1 := fun a' => by
        rw [smul_smul, Prod.mk_mul_mk, mul_one, one_mul]
      refine ⟨(a, b), ⟨?_, hb⟩, ?_⟩
      · change (a, b) • z.1 ∈ Y₁
        rw [← e]
        exact ha
      · rintro ⟨a', b'⟩ ⟨h1, h2⟩
        have hb' : b' = b := hbu b' h2
        have h1' : (a', b') • z.1 ∈ Y₁ := h1
        rw [hb'] at h1'
        have ha' : a' = a := hau a' (by
          change (a', (1 : B)) • ((1 : A), b) • z.1 ∈ Y₁
          rw [e]
          exact h1')
        rw [ha', hb'])
  obtain ⟨X, hX, hXfin, hXd⟩ := exists_domain_quot hD (MonoidHom.inr A C) hM hDm
    (W := X₁ ×ˢ Y₂) (h₁.measX.prod h₂.measY)
    (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top h₁.finX h₂.finY)
    (by
      intro z
      obtain ⟨b, hb, hbu⟩ := h₁.domX z.1
      obtain ⟨c, hc, hcu⟩ := h₂.domY (((1 : C), b) • z.2)
      have e : ∀ c' : C, (c', (1 : B)) • ((1 : C), b) • z.2 = (c', b) • z.2 := fun c' => by
        rw [smul_smul, Prod.mk_mul_mk, mul_one, one_mul]
      refine ⟨(c, b), ⟨hb, ?_⟩, ?_⟩
      · change (c, b) • z.2 ∈ Y₂
        rw [← e]
        exact hc
      · rintro ⟨c', b'⟩ ⟨h1, h2⟩
        have hb' : b' = b := hbu b' h1
        have h2' : (c', b') • z.2 ∈ Y₂ := h2
        rw [hb'] at h2'
        have hc' : c' = c := hcu c' (by
          change (c', (1 : B)) • ((1 : C), b) • z.2 ∈ Y₂
          rw [e]
          exact h2')
        rw [hc', hb'])
  letI actD : MulAction (A × C) D := quotAct hD
  refine ⟨D, inferInstance, hDm.standardBorel, actD, (m₁.prod m₂).comap ((↑) : D → Ω₁ × Ω₂),
    rep hD, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_,
    measurable_rep hD (fun g => (hM g).measurable) hDm, hq⟩
  · exact fun g => measurable_quotAct hD (fun g => (hM g).measurable) hDm g
  · exact fun g => map_quotAct hD hM hDm g
  · intro h0
    have h1 : (m₁.prod m₂) (rep hD ⁻¹' univ) = 0 := hq.preimage_null (by rw [h0]; simp)
    rw [preimage_univ, ← univ_prod_univ, Measure.prod_prod, mul_eq_zero,
      Measure.measure_univ_eq_zero, Measure.measure_univ_eq_zero] at h1
    exact h1.elim h₁.ne_zero h₂.ne_zero
  · exact ⟨Y, ⟨hY, hYfin, Filter.Eventually.of_forall hYd⟩⟩
  · exact ⟨X, ⟨hX, hXfin, Filter.Eventually.of_forall hXd⟩⟩
  · exact fun a c b ω₁ ω₂ => rep_smul hD (a, c) b (ω₁, ω₂)

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
