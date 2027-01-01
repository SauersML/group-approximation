/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Ergodic.Statement
public import QuaternionicCayleyMERigidity.Taut.Ergodic.Translate
public import Mathlib.Algebra.Group.Action.Prod

/-!
# Ergodicity on pairs of boundary points

The proof of `ErgodicityStatement`.  Let `E ⊆ Ω × B × B` be invariant.  The set `A` of the `(g, ω)`
with `(ω, g p, g q) ∈ E` is invariant under right translation by the element `a` that fixes `p` and
`q`.  By the argument of Mautner it is invariant under every `u` that `a` or `a⁻¹` contracts.  Such
a `u` fixes one of the two points and moves the other one anywhere.  So `(ω, b, b') ∈ E` does not
depend on `b'`, and it does not depend on `b`, almost everywhere.  Now ergodicity on `Ω` is enough.
-/

set_option autoImplicit false

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology symmDiff

namespace QuaternionicCayleyMERigidity.Lib.Taut.Ergodic

/-- If membership in `S` is the same at almost all pairs of points, then `S` is null or has a null
complement. -/
theorem null_or_null_compl {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [SFinite ρ] {S : Set Z}
    (h : ∀ᵐ z ∂ρ.prod ρ, z.1 ∈ S ↔ z.2 ∈ S) : ρ S = 0 ∨ ρ Sᶜ = 0 := by
  have h0 : ρ.prod ρ {z : Z × Z | ¬(z.1 ∈ S ↔ z.2 ∈ S)} = 0 :=
    (ae_iff (p := fun z : Z × Z ↦ (z.1 ∈ S ↔ z.2 ∈ S))).1 h
  have h1 : ρ.prod ρ (S ×ˢ Sᶜ) = 0 :=
    measure_mono_null (t := {z : Z × Z | ¬(z.1 ∈ S ↔ z.2 ∈ S)})
      (fun _ hz ↦ Set.mem_ofPred.2 fun hz' ↦ hz.2 (hz'.1 hz.1)) h0
  rw [Measure.prod_prod] at h1
  exact mul_eq_zero.1 h1

/-- Suppose that for almost every `c` the point `(ω, g c)` lies in `W` for almost all `(g, ω)`.
Then almost all points lie in `W`. -/
theorem ae_mem_of_translate {G C Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace C]
    [MeasurableSpace Ω] [MulAction G C] {κ : Measure C} [SFinite κ]
    (hsm : Measurable fun x : G × C ↦ x.1 • x.2)
    (hκ : ∀ g : G, QuasiMeasurePreserving (fun c : C ↦ g • c) κ κ)
    {μ : Measure G} [SFinite μ] [(ae μ).NeBot] {m : Measure Ω} [SFinite m]
    {W : Set (Ω × C)} (hW : MeasurableSet W)
    (h : ∀ᵐ c ∂κ, ∀ᵐ x ∂μ.prod m, (x.2, x.1 • c) ∈ W) : ∀ᵐ y ∂m.prod κ, y ∈ W := by
  have hf : Measurable fun y : C × G × Ω ↦ (y.2.2, y.2.1 • y.1) :=
    measurable_snd.snd.prodMk (hsm.comp (measurable_snd.fst.prodMk measurable_fst))
  have h1 : ∀ᵐ x ∂μ.prod m, ∀ᵐ c ∂κ, (x.2, x.1 • c) ∈ W :=
    (Measure.ae_ae_comm (p := fun (c : C) (x : G × Ω) ↦ (x.2, x.1 • c) ∈ W) (hf hW)).1 h
  obtain ⟨g, hg⟩ := (Measure.ae_ae_of_ae_prod h1).exists
  refine (Measure.ae_prod_mem_iff_ae_ae_mem hW).2 (hg.mono fun ω hω ↦ ?_)
  filter_upwards [(hκ g⁻¹).ae hω] with c hc
  simpa only [smul_inv_smul] using hc

section Fixed

variable {G B : Type*} [Group G] [TopologicalSpace G] [MulAction G B] (N : NorthSouth G B)

theorem NorthSouth.pow_smul_p (n : ℕ) : N.a ^ n • N.p = N.p := by
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih => rw [pow_succ, mul_smul, N.smul_p, ih]

theorem NorthSouth.pow_smul_q (n : ℕ) : N.a ^ n • N.q = N.q := by
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih => rw [pow_succ, mul_smul, N.smul_q, ih]

theorem NorthSouth.inv_pow_smul_p (n : ℕ) : (N.a ^ n)⁻¹ • N.p = N.p :=
  inv_smul_eq_iff.2 (N.pow_smul_p n).symm

theorem NorthSouth.inv_pow_smul_q (n : ℕ) : (N.a ^ n)⁻¹ • N.q = N.q :=
  inv_smul_eq_iff.2 (N.pow_smul_q n).symm

end Fixed

section Core

variable {G B Ω Λ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [MulAction G B] [ContinuousSMul G B] [MulAction.IsPretransitive G B]
  [Group Λ] [Countable Λ] [MulAction Λ G] [IsScalarTower Λ G G] [MulAction Λ B]
  [IsScalarTower Λ G B] [MeasurableSpace Ω] [MulAction Λ Ω] [MeasurableConstSMul Λ Ω]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {m : Measure Ω} [SFinite m]
  [SMulInvariantMeasure Λ Ω m] {F : Set (G × Ω)}

omit [T2Space B] [SecondCountableTopology B] in
/-- The main step: membership in `E` depends on neither of the two boundary points. -/
theorem ae_mem_iff_of_invariant (N : NorthSouth G B) (hF : IsFundamentalDomain Λ F (μ.prod m))
    (hfin : μ.prod m F ≠ ∞) {E : Set (Ω × B × B)} (hE : MeasurableSet E)
    (hinv : ∀ (l : Λ) (ω : Ω) (b b' : B), (l • ω, l • b, l • b') ∈ E ↔ (ω, b, b') ∈ E)
    {c d c' d' : B} (h₁ : c ≠ d) (h₂ : c ≠ d') (h₃ : c' ≠ d') :
    ∀ᵐ x ∂μ.prod m, (x.2, x.1 • c, x.1 • d) ∈ E ↔ (x.2, x.1 • c', x.1 • d') ∈ E := by
  have hsm : ∀ b : B, Measurable fun x : G × Ω ↦ x.1 • b := fun b ↦
    (continuous_id.smul continuous_const).measurable.comp measurable_fst
  let A : Set (G × Ω) := {x | (x.2, x.1 • N.p, x.1 • N.q) ∈ E}
  have hA : MeasurableSet A := (measurable_snd.prodMk ((hsm N.p).prodMk (hsm N.q))) hE
  have hAinv : ∀ (l : Λ) (x : G × Ω), l • x ∈ A ↔ x ∈ A := fun l x ↦ by
    have h := hinv l x.2 (x.1 • N.p) (x.1 • N.q)
    simpa only [A, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_assoc] using h
  -- the second point can be changed while the first one is `p`
  have hP : ∀ b, b ≠ N.p → ∀ᵐ x ∂μ.prod m,
      (x.2, x.1 • N.p, x.1 • b) ∈ E ↔ (x.2, x.1 • N.p, x.1 • N.q) ∈ E := by
    intro b hb
    obtain ⟨u, hup, huq, hu⟩ := N.exists_fix_p b hb
    have h := ae_rtr_mem_iff hF hfin hA hAinv (c := fun n ↦ N.a ^ n) (fun n x ↦ by
      simp only [A, rtr, mem_ofPred_eq, mul_smul, N.pow_smul_p, N.pow_smul_q]) hu
    filter_upwards [h] with x hx
    simpa only [A, rtr, mem_ofPred_eq, mul_smul, hup, huq] using hx
  -- the first point can be changed while the second one is `q`
  have hQ : ∀ b, b ≠ N.q → ∀ᵐ x ∂μ.prod m,
      (x.2, x.1 • b, x.1 • N.q) ∈ E ↔ (x.2, x.1 • N.p, x.1 • N.q) ∈ E := by
    intro b hb
    obtain ⟨u, huq, hup, hu⟩ := N.exists_fix_q b hb
    have h := ae_rtr_mem_iff hF hfin hA hAinv (c := fun n ↦ (N.a ^ n)⁻¹) (fun n x ↦ by
      simp only [A, rtr, mem_ofPred_eq, mul_smul, N.inv_pow_smul_p, N.inv_pow_smul_q])
      (u := u) (by simpa only [inv_inv] using hu)
    filter_upwards [h] with x hx
    simpa only [A, rtr, mem_ofPred_eq, mul_smul, hup, huq] using hx
  have hP' : ∀ c d d' : B, c ≠ d → c ≠ d' → ∀ᵐ x ∂μ.prod m,
      (x.2, x.1 • c, x.1 • d) ∈ E ↔ (x.2, x.1 • c, x.1 • d') ∈ E := by
    intro c d d' hd hd'
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G N.p c
    have hne : ∀ e : B, h • N.p ≠ e → h⁻¹ • e ≠ N.p := fun e he he' ↦
      he (by rw [← he', smul_inv_smul])
    have hq := (measurePreserving_rtr (μ := μ) (m := m) h).quasiMeasurePreserving
    filter_upwards [hq.ae (hP _ (hne d hd)), hq.ae (hP _ (hne d' hd'))] with x hx hx'
    simp only [rtr, mul_smul, smul_inv_smul] at hx hx'
    exact hx.trans hx'.symm
  have hQ' : ∀ c c' d : B, c ≠ d → c' ≠ d → ∀ᵐ x ∂μ.prod m,
      (x.2, x.1 • c, x.1 • d) ∈ E ↔ (x.2, x.1 • c', x.1 • d) ∈ E := by
    intro c c' d hc hc'
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G N.q d
    have hne : ∀ e : B, e ≠ h • N.q → h⁻¹ • e ≠ N.q := fun e he he' ↦
      he (by rw [← he', smul_inv_smul])
    have hq := (measurePreserving_rtr (μ := μ) (m := m) h).quasiMeasurePreserving
    filter_upwards [hq.ae (hQ _ (hne c hc)), hq.ae (hQ _ (hne c' hc'))] with x hx hx'
    simp only [rtr, mul_smul, smul_inv_smul] at hx hx'
    exact hx.trans hx'.symm
  filter_upwards [hP' c d d' h₁ h₂, hQ' c c' d' h₂ h₃] with x hx hx'
  exact hx.trans hx'

/-- Ergodicity on `Ω × B × B` for one group `Λ` that acts on `G × Ω` with a fundamental domain of
finite measure. -/
theorem null_or_conull_of_invariant (N : NorthSouth G B)
    (hF : IsFundamentalDomain Λ F (μ.prod m)) (hfin : μ.prod m F ≠ ∞)
    {ν : Measure B} [SFinite ν] [NullSingletonClass ν]
    (hν : ∀ g : G, QuasiMeasurePreserving (fun b : B ↦ g • b) ν ν)
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ (l : Λ) (ω : Ω), l • ω ∈ s ↔ ω ∈ s) →
      m s = 0 ∨ m sᶜ = 0)
    {E : Set (Ω × B × B)} (hE : MeasurableSet E)
    (hinv : ∀ (l : Λ) (ω : Ω) (b b' : B), (l • ω, l • b, l • b') ∈ E ↔ (ω, b, b') ∈ E) :
    m.prod (ν.prod ν) E = 0 ∨ m.prod (ν.prod ν) Eᶜ = 0 := by
  have hν2 : ∀ g : G, QuasiMeasurePreserving (fun z : B × B ↦ g • z)
      (ν.prod ν) (ν.prod ν) := fun g ↦ QuasiMeasurePreserving.prodMap (hν g) (hν g)
  -- almost all pairs of pairs are in general position
  have hd : ∀ᵐ z ∂ν.prod ν, z.1 ≠ z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
      (Eventually.of_forall fun b ↦ by
        have h : ({b}ᶜ : Set B) ∈ ae ν := compl_mem_ae_iff.2 (measure_singleton b)
        filter_upwards [h] with b' hb' e using hb' e.symm)
  have hgen : ∀ᵐ y ∂(ν.prod ν).prod (ν.prod ν),
      y.1.1 ≠ y.1.2 ∧ y.1.1 ≠ y.2.2 ∧ y.2.1 ≠ y.2.2 := by
    have h2 : QuasiMeasurePreserving (Prod.map Prod.fst Prod.snd)
        ((ν.prod ν).prod (ν.prod ν)) (ν.prod ν) :=
      QuasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_fst
        Measure.quasiMeasurePreserving_snd
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hd, h2.ae hd,
      Measure.quasiMeasurePreserving_snd.ae hd] with y h3 h4 h5
    exact ⟨h3, h4, h5⟩
  -- so membership in `E` is the same at almost all pairs of pairs
  let W : Set (Ω × (B × B) × (B × B)) := {y | (y.1, y.2.1) ∈ E ↔ (y.1, y.2.2) ∈ E}
  have hW : MeasurableSet W := by
    have h1 : MeasurableSet {y : Ω × (B × B) × (B × B) | (y.1, y.2.1) ∈ E} :=
      (measurable_fst.prodMk measurable_snd.fst) hE
    have h2 : MeasurableSet {y : Ω × (B × B) × (B × B) | (y.1, y.2.2) ∈ E} :=
      (measurable_fst.prodMk measurable_snd.snd) hE
    have h3 : W = ({y : Ω × (B × B) × (B × B) | (y.1, y.2.1) ∈ E} ∆
        {y : Ω × (B × B) × (B × B) | (y.1, y.2.2) ∈ E})ᶜ := by
      ext y
      simp only [W, mem_compl_iff, mem_symmDiff, mem_ofPred_eq]
      tauto
    rw [h3]
    exact (h1.symmDiff h2).compl
  have hae : ∀ᵐ y ∂m.prod ((ν.prod ν).prod (ν.prod ν)), y ∈ W :=
    ae_mem_of_translate (G := G) (μ := μ) continuous_smul.measurable
      (fun g ↦ QuasiMeasurePreserving.prodMap (hν2 g) (hν2 g)) hW
      (hgen.mono fun y hy ↦ ae_mem_iff_of_invariant N hF hfin hE hinv hy.1 hy.2.1 hy.2.2)
  have hdich : ∀ᵐ ω ∂m, ν.prod ν (Prod.mk ω ⁻¹' E) = 0 ∨ ν.prod ν (Prod.mk ω ⁻¹' E)ᶜ = 0 :=
    (Measure.ae_ae_of_ae_prod hae).mono fun ω hω ↦ null_or_null_compl hω
  -- the set of the `ω` for which almost all pairs belong to `E`
  let E₀ : Set Ω := {ω | ν.prod ν (Prod.mk ω ⁻¹' E) ≠ 0}
  have hE₀ : MeasurableSet E₀ :=
    (measurable_measure_prodMk_left hE (measurableSet_singleton 0)).compl
  have hnull : ∀ (l : Λ) (ω : Ω), ν.prod ν (Prod.mk ω ⁻¹' E) = 0 →
      ν.prod ν (Prod.mk (l • ω) ⁻¹' E) = 0 := by
    intro l ω h
    have h1 : Prod.mk (l • ω) ⁻¹' E =
        (fun z : B × B ↦ (l⁻¹ • (1 : G)) • z) ⁻¹' (Prod.mk ω ⁻¹' E) := by
      ext z
      have h2 := hinv l ω (l⁻¹ • z.1) (l⁻¹ • z.2)
      rw [smul_inv_smul, smul_inv_smul] at h2
      have h3 : (l⁻¹ • (1 : G)) • z = (l⁻¹ • z.1, l⁻¹ • z.2) :=
        Prod.ext (smul_one_smul G l⁻¹ z.1) (smul_one_smul G l⁻¹ z.2)
      rw [mem_preimage, mem_preimage, h3]
      exact h2
    rw [h1]
    exact (hν2 _).preimage_null h
  have hE₀inv : ∀ (l : Λ) (ω : Ω), l • ω ∈ E₀ ↔ ω ∈ E₀ := fun l ω ↦
    not_congr ⟨fun h ↦ by simpa only [inv_smul_smul] using hnull l⁻¹ (l • ω) h, hnull l ω⟩
  rcases herg E₀ hE₀ hE₀inv with h | h
  · refine Or.inl ((Measure.measure_prod_null hE).2 ?_)
    filter_upwards [compl_mem_ae_iff.2 h] with ω hω
    exact not_not.1 hω
  · refine Or.inr ((Measure.measure_prod_null hE.compl).2 ?_)
    have h' : E₀ ∈ ae m := h
    filter_upwards [h', hdich] with ω hω hω'
    exact hω'.resolve_left hω

end Core

/-- **Ergodicity on pairs of boundary points.** -/
theorem ergodicityStatement : ErgodicityStatement := by
  intro G B Ω Γ₁ Γ₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ D m _ _ _ Y
    ν _ _ N hD hDfin hY hYfin hν herg E hE hinv
  have := isMulRightInvariant_of_fundamentalDomain hD hDfin
  letI : MulAction (Γ₁ × Γ₂) G := MulAction.compHom G (MonoidHom.fst Γ₁ Γ₂)
  letI : MulAction (Γ₁ × Γ₂) B := MulAction.compHom B (MonoidHom.fst Γ₁ Γ₂)
  letI : MulAction (Γ₁ × Γ₂) Ω := MulAction.prodOfSMulCommClass Γ₁ Γ₂ Ω
  have : IsScalarTower (Γ₁ × Γ₂) G G := ⟨fun l g g' ↦ smul_assoc l.1 g g'⟩
  have : IsScalarTower (Γ₁ × Γ₂) G B := ⟨fun l g b ↦ smul_assoc l.1 g b⟩
  have : MeasurableConstSMul (Γ₁ × Γ₂) Ω :=
    ⟨fun l ↦ (measurable_const_smul l.1).comp (measurable_const_smul l.2)⟩
  have : SMulInvariantMeasure (Γ₁ × Γ₂) Ω m :=
    ⟨fun l s hs ↦ ((measurePreserving_smul l.1 m).comp
      (measurePreserving_smul l.2 m)).measure_preimage hs.nullMeasurableSet⟩
  have := measurableConstSMul_prod G (Γ₁ × Γ₂) Ω
  have := smulInvariantMeasure_prod (Γ₁ × Γ₂) μ m
  have hF : IsFundamentalDomain (Γ₁ × Γ₂) (D ×ˢ Y) (μ.prod m) :=
    isFundamentalDomain_prod (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hD hY
  refine null_or_conull_of_invariant N hF ?_ hν
    (fun s hs h ↦ herg s hs fun g h' ω ↦ h (g, h') ω) hE fun l ω b b' ↦ hinv l.1 l.2 ω b b'
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top hDfin hYfin

end QuaternionicCayleyMERigidity.Lib.Taut.Ergodic
