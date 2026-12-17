/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BurtonKechris324.Induced

/-!
# Counterexamples pull back along surjective homomorphisms

Let `p : Δ' → Δ` be a surjective homomorphism, `Γ` a subgroup of `Δ` and `Γ' = p⁻¹(Γ)`.  An action
of `Δ` on a space `X` is also an action of `Δ'`, through `p`.  The cosets of `Γ'` are the cosets
of `Γ` (`exists_cosetEquiv`), and with this identification of `X^(Δ'/Γ')` and `X^(Δ/Γ)` the two
co-induced actions are the same.

* `containedInCoinduced_of_comap`: if the action of `Δ'` is weakly contained in the action
  co-induced from its restriction to `Γ'`, for some choice of representatives, then the same holds
  for `Δ` and `Γ`.
* `IsCounterexample.comap`: a counterexample to the question for `Γ ≤ Δ` gives one for `Γ' ≤ Δ'`.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris324

open MeasureTheory

variable {Δ' Δ : Type} [Group Δ'] [Group Δ] {Γ : Subgroup Δ} {p : Δ' →* Δ}

/-- The cosets of the preimage of `Γ` are the cosets of `Γ`. -/
theorem exists_cosetEquiv (hp : Function.Surjective p) :
    ∃ e : Δ' ⧸ Γ.comap p ≃ Δ ⧸ Γ, (∀ g : Δ', e (QuotientGroup.mk g) = QuotientGroup.mk (p g)) ∧
      ∀ (g : Δ') (c : Δ' ⧸ Γ.comap p), e (g • c) = p g • e c := by
  have h : ∀ g k : Δ', (QuotientGroup.mk g : Δ' ⧸ Γ.comap p) = QuotientGroup.mk k ↔
      (QuotientGroup.mk (p g) : Δ ⧸ Γ) = QuotientGroup.mk (p k) := by
    intro g k
    rw [QuotientGroup.eq, QuotientGroup.eq, Subgroup.mem_comap, map_mul, map_inv]
  obtain ⟨f, hf⟩ : ∃ f : Δ' ⧸ Γ.comap p → Δ ⧸ Γ,
      ∀ g : Δ', f (QuotientGroup.mk g) = QuotientGroup.mk (p g) :=
    ⟨fun c => QuotientGroup.mk (p ((Quotient.out : Δ' ⧸ Γ.comap p → Δ') c)),
      fun g => (h _ g).1 (QuotientGroup.out_eq' (QuotientGroup.mk g))⟩
  have hinj : Function.Injective f := by
    intro c d hcd
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective d
    rw [hf, hf] at hcd
    exact (h g k).2 hcd
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨k, rfl⟩ := hp g
    exact ⟨QuotientGroup.mk k, hf k⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf, fun g c => ?_⟩
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective c
  change f (QuotientGroup.mk (g * k)) = p g • f (QuotientGroup.mk k)
  rw [hf, hf, map_mul]
  rfl

/-- **Weak containment in the co-induced action descends.**  Let `Δ'` act on `X` through the
surjective homomorphism `p : Δ' → Δ`.  If this action is weakly contained in the action that is
co-induced from its restriction to `p⁻¹(Γ)`, then the action of `Δ` is weakly contained in the
action that is co-induced from its restriction to `Γ`. -/
theorem containedInCoinduced_of_comap {X : Type} [MeasurableSpace X] [MulAction Δ X]
    [MulAction Δ' X] (hact : ∀ (g : Δ') (x : X), g • x = p g • x) (μ : Measure X)
    [IsProbabilityMeasure μ] (hp : Function.Surjective p)
    {σ': Δ' ⧸ Γ.comap p → Δ'} (hσ' : IsSection (Γ.comap p) σ')
    (h : ContainedInCoinduced (X := X) μ hσ') :
    ∃ (σ : Δ ⧸ Γ → Δ) (hσ : IsSection Γ σ), ContainedInCoinduced (X := X) μ hσ := by
  classical
  obtain ⟨e, he, hes⟩ := exists_cosetEquiv (Γ := Γ) hp
  -- the representatives for `Γ`
  have hσ : IsSection Γ fun c => p (σ' (e.symm c)) := fun c =>
    (he (σ' (e.symm c))).symm.trans ((congrArg e (hσ' (e.symm c))).trans (e.apply_symm_apply c))
  refine ⟨_, hσ, ?_⟩
  -- the two product spaces are the same
  let T : (Δ ⧸ Γ → X) ≃ᵐ (Δ' ⧸ Γ.comap p → X) :=
    { toEquiv := ⟨fun y c => y (e c), fun y c => y (e.symm c),
        fun y => funext fun c => congrArg y (e.apply_symm_apply c),
        fun y => funext fun c => congrArg y (e.symm_apply_apply c)⟩
      measurable_toFun := Measurable.of_eval fun c => measurable_pi_apply (e c)
      measurable_invFun := Measurable.of_eval fun c => measurable_pi_apply (e.symm c) }
  have hT : MeasurePreserving T (Measure.infinitePi fun _ : Δ ⧸ Γ => μ)
      (Measure.infinitePi fun _ : Δ' ⧸ Γ.comap p => μ) := measurePreserving_reindex μ e.injective
  -- and so are the two co-induced actions
  have hTact : ∀ (g : Δ') (y : Δ ⧸ Γ → X),
      coinduced (X := X) hσ' g (T y) = T (coinduced (X := X) hσ (p g) y) := by
    intro g y
    funext c
    have h1 : p (σ' (e.symm (e c))) = p (σ' c) := by rw [e.symm_apply_apply]
    have h2 : (p g)⁻¹ • e c = e (g⁻¹ • c) := by rw [hes, map_inv]
    have h3 : e.symm ((p g)⁻¹ • e c) = g⁻¹ • c := by rw [h2, e.symm_apply_apply]
    change ((σ' c)⁻¹ * (g * σ' (g⁻¹ • c))) • y (e (g⁻¹ • c))
      = ((p (σ' (e.symm (e c))))⁻¹ * (p g * p (σ' (e.symm ((p g)⁻¹ • e c))))) • y ((p g)⁻¹ • e c)
    rw [h1, h3, h2, hact, map_mul, map_inv, map_mul]
  intro n A hA F ε hε
  obtain ⟨s, hs⟩ : ∃ s : Δ → Δ', ∀ g, p (s g) = g := ⟨Function.surjInv hp, Function.surjInv_eq hp⟩
  obtain ⟨B, hB, hBε⟩ := h n A hA (F.image s) ε hε
  refine ⟨fun i => T ⁻¹' B i, fun i => T.measurable (hB i), fun g hg i j => ?_⟩
  have h1 := hBε (s g) (Finset.mem_image_of_mem s hg) i j
  have h2 : (fun x : X => s g • x) '' A i = (fun x : X => g • x) '' A i := by
    refine Set.image_congr fun x _ => ?_
    rw [hact, hs]
  have h3 : coinduced (X := X) hσ g '' (T ⁻¹' B i)
      = T ⁻¹' (coinduced (X := X) hσ' (s g) '' B i) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨T z, hz, ?_⟩
      rw [hTact, hs]
    · rintro ⟨w, hw, hwy⟩
      obtain ⟨z, rfl⟩ := T.surjective w
      refine ⟨z, hw, T.injective ?_⟩
      rw [← hwy, hTact, hs]
  have h4 : (Measure.infinitePi fun _ : Δ ⧸ Γ => μ).real
        (coinduced (X := X) hσ g '' (T ⁻¹' B i) ∩ T ⁻¹' B j)
      = (Measure.infinitePi fun _ : Δ' ⧸ Γ.comap p => μ).real
        (coinduced (X := X) hσ' (s g) '' B i ∩ B j) := by
    rw [h3, ← Set.preimage_inter, measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal (hT.measure_preimage_equiv _)
  change |μ.real ((fun x : X => g • x) '' A i ∩ A j) - (Measure.infinitePi fun _ : Δ ⧸ Γ => μ).real
    (coinduced (X := X) hσ g '' (T ⁻¹' B i) ∩ T ⁻¹' B j)| < ε
  rw [h4, ← h2]
  exact h1

/-- **Counterexamples pull back** along surjective homomorphisms. -/
theorem IsCounterexample.comap (h : IsCounterexample Δ Γ) [Countable Δ']
    (hp : Function.Surjective p) : IsCounterexample Δ' (Γ.comap p) := by
  obtain ⟨-, hn, hΓ, hq, ⟨m, hm0, hm1, hmadd, hminv⟩, X, i1, i2, i3, i4, μ, i5, hatom, i6, hno⟩ := h
  obtain ⟨e, -, hes⟩ := exists_cosetEquiv (Γ := Γ) hp
  have hsurj : Function.Surjective fun g : Γ.comap p => (⟨p g.1, g.2⟩ : Γ) := fun g => by
    obtain ⟨k, hk⟩ := hp g.1
    have hkΓ : p k ∈ Γ := by
      rw [hk]
      exact g.2
    exact ⟨⟨k, hkΓ⟩, Subtype.ext hk⟩
  have h1 : m (e '' Set.univ) = 1 := by
    rw [Set.image_univ, e.surjective.range_eq]
    exact hm1
  have h2 : ∀ s t : Set (Δ' ⧸ Γ.comap p), Disjoint s t →
      m (e '' (s ∪ t)) = m (e '' s) + m (e '' t) := by
    intro s t hst
    rw [Set.image_union]
    exact hmadd _ _ ((Set.disjoint_image_iff e.injective).mpr hst)
  have h3 : ∀ (g : Δ') (s : Set (Δ' ⧸ Γ.comap p)),
      m (e '' ((fun c => g • c) '' s)) = m (e '' s) := by
    intro g s
    have h4 : e '' ((fun c => g • c) '' s) = (fun c => p g • c) '' (e '' s) := by
      rw [Set.image_image, Set.image_image]
      exact Set.image_congr fun c _ => hes g c
    rw [h4]
    exact hminv _ _
  let i7 : MulAction Δ' X := MulAction.compHom X p
  have i8 : MeasurableConstSMul Δ' X := ⟨fun g => i4.measurable_const_smul (p g)⟩
  have i9 : SMulInvariantMeasure Δ' X μ := ⟨fun g _ hs => i6.measure_preimage_smul (p g) hs⟩
  refine ⟨inferInstance, hn.comap p, Infinite.of_surjective _ hsurj,
    Infinite.of_injective _ e.symm.injective,
    ⟨fun s => m (e '' s), fun s => hm0 _, h1, h2, h3⟩, X, i1, i2, i7, i8, μ, i5, hatom, i9,
    fun σ' hσ' hc => ?_⟩
  obtain ⟨σ, hσ, hh⟩ := containedInCoinduced_of_comap (fun _ _ => rfl) μ hp hσ' hc
  exact hno σ hσ hh

/-- A counterexample shows that the printed statement is false. -/
theorem IsCounterexample.not_problem324 (h : IsCounterexample Δ Γ) : ¬Problem324 := by
  intro hP
  obtain ⟨i0, -, hΓ, -, ham, X, i1, i2, i3, i4, μ, i5, hatom, i6, hno⟩ := h
  have hout : IsSection Γ (Quotient.out : Δ ⧸ Γ → Δ) := fun c => QuotientGroup.out_eq' c
  exact hno Quotient.out hout (hP Δ X μ hatom Γ Quotient.out hout ham)

end BurtonKechris324
