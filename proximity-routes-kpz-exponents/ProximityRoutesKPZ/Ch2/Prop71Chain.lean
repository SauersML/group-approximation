/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Chains
public import ProximityRoutesKPZ.Ch2.Prop71Junction

/-!
# Long chains near a highway are rare

The probability of a `WChain` of the junction lemma, for a Poisson process and a set `H` of points
near the places `c + j / 2`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Metric Set
open scoped Nat ENNReal

namespace ProximityRoutesKPZ
namespace P71

universe u

/-- The first point and the steps from the anchors. -/
noncomputable def shear {n : ℕ} (F : Fin n → ℂ → ℂ) (y : Fin (n + 1) → ℂ) : ℂ × (Fin n → ℂ) :=
  (y 0, fun i => y i.succ - F i (y i.castSucc))

lemma shear_cons {n : ℕ} (F : Fin (n + 1) → ℂ → ℂ) (x : ℂ) (g : Fin (n + 1) → ℂ) :
    (shear F (Fin.cons x g : Fin (n + 2) → ℂ)).2
      = Fin.cons (g 0 - F 0 x) (shear (fun i => F i.succ) g).2 := by
  funext i
  induction i using Fin.cases with
  | zero => simp [shear]
  | succ i => simp [shear, ← Fin.succ_castSucc]

/-- The shear keeps the volume. -/
lemma measurePreserving_shear (n : ℕ) (F : Fin n → ℂ → ℂ) (hF : ∀ i, Measurable (F i)) :
    MeasurePreserving (shear F) volume volume := by
  have hsplit : ∀ m : ℕ, MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0) volume volume :=
    fun m => volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0
  induction n with
  | zero =>
    have e : shear F = MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => ℂ) 0 := by
      funext f
      exact Prod.ext rfl (Subsingleton.elim _ _)
    rw [e]
    exact hsplit 0
  | succ n ih =>
    have h1 : MeasurePreserving (Prod.map (id : ℂ → ℂ) (shear fun i => F i.succ)) volume volume :=
      (MeasurePreserving.id volume).prod (ih _ fun i => hF _)
    have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℂ) (β := ℂ)
        (γ := Fin n → ℂ)).symm volume volume :=
      (volume_preserving_prodAssoc (α₁ := ℂ) (β₁ := ℂ) (γ₁ := Fin n → ℂ)).symm _
    have h30 : MeasurePreserving (fun z : ℂ × ℂ => (z.1, z.2 - F 0 z.1)) volume volume := by
      refine MeasurePreserving.skew_product (g := fun x y => y - F 0 x)
        (MeasurePreserving.id volume) ?_ (ae_of_all _ fun x => ?_)
      · exact measurable_snd.sub ((hF 0).comp measurable_fst)
      · exact (measurePreserving_sub_right volume (F 0 x)).map_eq
    have h3 : MeasurePreserving (Prod.map (fun z : ℂ × ℂ => (z.1, z.2 - F 0 z.1))
        (id : (Fin n → ℂ) → Fin n → ℂ)) volume volume := h30.prod (MeasurePreserving.id volume)
    have h4 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℂ) (β := ℂ) (γ := Fin n → ℂ))
        volume volume := volume_preserving_prodAssoc
    have h5 : MeasurePreserving (Prod.map (id : ℂ → ℂ)
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm) volume volume :=
      (MeasurePreserving.id volume).prod ((hsplit n).symm _)
    have h := h5.comp (h4.comp (h3.comp (h2.comp (h1.comp (hsplit (n + 1))))))
    have e : shear F
        = Prod.map (id : ℂ → ℂ) (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm
          ∘ MeasurableEquiv.prodAssoc (α := ℂ) (β := ℂ) (γ := Fin n → ℂ)
          ∘ Prod.map (fun z : ℂ × ℂ => (z.1, z.2 - F 0 z.1)) (id : (Fin n → ℂ) → Fin n → ℂ)
          ∘ (MeasurableEquiv.prodAssoc (α := ℂ) (β := ℂ) (γ := Fin n → ℂ)).symm
          ∘ Prod.map (id : ℂ → ℂ) (shear fun i => F i.succ)
          ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℂ) 0 := by
      funext f
      obtain ⟨x, g, rfl⟩ : ∃ x g, f = Fin.cons x g := ⟨f 0, Fin.tail f, (Fin.cons_self_tail f).symm⟩
      have ha : ∀ (m : ℕ) (f : Fin (m + 1) → ℂ),
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0 f = (f 0, Fin.tail f) := by
        intro m f
        change (f 0, Fin.removeNth 0 f) = _
        rw [Fin.removeNth_zero]
      have hb : ∀ (m : ℕ) (y : ℂ) (k : Fin m → ℂ),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) 0).symm (y, k)
            = Fin.cons y k := by
        intro m y k
        change Fin.insertNth (α := fun _ => ℂ) 0 y k = _
        rw [Fin.insertNth_zero']
      have e0 : shear F (Fin.cons x g : Fin (n + 2) → ℂ)
          = (x, Fin.cons (g 0 - F 0 x) (shear (fun i => F i.succ) g).2) :=
        Prod.ext rfl (shear_cons F x g)
      rw [e0]
      simp only [Function.comp_apply, Prod.map_apply, id_eq, ha, Fin.cons_zero, Fin.tail_cons]
      exact Prod.ext rfl (hb n _ _).symm
    rw [e]
    exact h

/-- The offsets of the highway points near a point. -/
noncomputable def reach (D : ℝ) : ℕ := ⌈2 * D⌉₊ + 3

/-- Where a step starts: at the point itself, or at a highway point near it. -/
noncomputable def anchor (c : ℂ) (D : ℝ) (g : ℤ → ℂ) (o : Option (Fin (2 * reach D + 1)))
    (y : ℂ) : ℂ :=
  match o with
  | none => y
  | some o => g (⌊2 * (y.re - c.re)⌋ + (o : ℕ) - reach D)

lemma measurable_anchor (c : ℂ) (D : ℝ) (g : ℤ → ℂ) (o : Option (Fin (2 * reach D + 1))) :
    Measurable (anchor c D g o) := by
  cases o with
  | none => exact measurable_id
  | some o =>
    have h1 : Measurable fun y : ℂ => ⌊2 * (y.re - c.re)⌋ :=
      Int.measurable_floor.comp ((Complex.measurable_re.sub_const _).const_mul _)
    exact (measurable_from_top (f := fun n : ℤ => g (n + (o : ℕ) - reach D))).comp h1

lemma exists_anchor {c : ℂ} {D : ℝ} {g : ℤ → ℂ} {y a : ℂ} {j : ℤ} (ha : a = g j)
    (hj : |a.re - c.re - j / 2| ≤ 1 / 4) (hd : dist y a < D) :
    ∃ o, anchor c D g (some o) y = a := by
  have h1 : |y.re - a.re| < D := by
    refine lt_of_le_of_lt ?_ hd
    rw [← Complex.sub_re, dist_eq_norm]
    exact Complex.abs_re_le_norm _
  set f := ⌊2 * (y.re - c.re)⌋ with hf
  have f1 := Int.floor_le (2 * (y.re - c.re))
  have f2 := Int.lt_floor_add_one (2 * (y.re - c.re))
  rw [← hf] at f1 f2
  rw [abs_lt] at h1
  rw [abs_le] at hj
  have hR : 2 * D + 3 ≤ (reach D : ℝ) := by
    unfold reach
    push_cast
    have := Nat.le_ceil (2 * D)
    linarith
  have k1 : -(reach D : ℤ) ≤ j - f := by
    have : -(reach D : ℝ) ≤ j - f := by linarith [hj.1, hj.2, h1.1, h1.2]
    exact_mod_cast this
  have k2 : j - f ≤ (reach D : ℤ) := by
    have : (j : ℝ) - f ≤ reach D := by linarith [hj.1, hj.2, h1.1, h1.2]
    exact_mod_cast this
  refine ⟨⟨(j - f + reach D).toNat, by omega⟩, ?_⟩
  have e : f + ((j - f + reach D).toNat : ℤ) - reach D = j := by omega
  change g (f + ((j - f + reach D).toNat : ℤ) - reach D) = a
  rw [e, ha]

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ} [IsProbabilityMeasure P]

/-- **Long chains near the highway are rare.** -/
theorem measure_wchain_le (h : IsPoissonProcess P ω) (c : ℂ) (D : ℝ) (g : ℤ → ℂ) {H : Set ℂ}
    (hH : ∀ a ∈ H, ∃ j : ℤ, a = g j ∧ |a.re - c.re - j / 2| ≤ 1 / 4) (x : ℂ) (ρ : ℝ) (m : ℕ) :
    P {w | ∃ V : Set ℂ, V \ H ⊆ ω w ∧ WChain V H D x ρ m}
      ≤ ((2 * reach D + 2 : ℕ) : ℝ≥0∞) ^ m * (volume (closedBall x ρ)
          * (volume (ball (0 : ℂ) D) ^ m / (m ! : ℝ≥0∞))) := by
  set F : (Fin m → Option (Fin (2 * reach D + 1))) → Fin m → ℂ → ℂ :=
    fun σ i => anchor c D g (σ i) with hF
  set B : (Fin m → Option (Fin (2 * reach D + 1))) → Set (Fin (m + 1) → ℂ) :=
    fun σ => shear (F σ) ⁻¹' (closedBall x ρ ×ˢ descSteps m D) with hB
  have hm : ∀ σ i, Measurable (F σ i) := fun σ i => measurable_anchor c D g (σ i)
  have hBm : ∀ σ, MeasurableSet (B σ) := fun σ =>
    (measurableSet_closedBall.prod (measurableSet_descSteps m D)).preimage
      (measurePreserving_shear m (F σ) (hm σ)).measurable
  have hsub : {w | ∃ V : Set ℂ, V \ H ⊆ ω w ∧ WChain V H D x ρ m}
      ⊆ ⋃ σ, {w | (tuples (ω w) (m + 1) ∩ B σ).Nonempty} := by
    rintro w ⟨V, hV, y, a, hinj, hy, h0, ha, -, had, hanti⟩
    have key : ∀ i : Fin m, ∃ o, anchor c D g o (y i.castSucc) = a i := by
      intro i
      rcases ha i with e | ⟨haH, hd⟩
      · exact ⟨none, e.symm⟩
      · obtain ⟨j, hj1, hj2⟩ := hH _ haH
        obtain ⟨o, ho⟩ := exists_anchor (D := D) hj1 hj2 hd
        exact ⟨some o, ho⟩
    choose σ hσ using key
    refine mem_iUnion.2 ⟨σ, y, ⟨hinj, fun i => hV (hy i)⟩, ?_⟩
    have e : ∀ i : Fin m, ‖(shear (F σ) y).2 i‖ = dist (a i) (y i.succ) := by
      intro i
      change ‖y i.succ - anchor c D g (σ i) (y i.castSucc)‖ = _
      rw [hσ i, dist_comm, dist_eq_norm]
    refine ⟨mem_closedBall'.2 h0, fun i => ?_, fun i j hij => ?_⟩
    · rw [e]; exact had i
    · simp only [e]; exact hanti hij
  have hvol : ∀ σ, volume (B σ) ≤ volume (closedBall x ρ)
      * (volume (ball (0 : ℂ) D) ^ m / (m ! : ℝ≥0∞)) := by
    intro σ
    rw [hB]
    dsimp only
    rw [(measurePreserving_shear m (F σ) (hm σ)).measure_preimage
      (measurableSet_closedBall.prod (measurableSet_descSteps m D)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (Nat.factorial_ne_zero m)))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    exact factorial_mul_volume_descSteps m D
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun σ _ => (h.measure_exists_tuple_le (hBm σ)).trans (hvol σ)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

end P71
end ProximityRoutesKPZ
