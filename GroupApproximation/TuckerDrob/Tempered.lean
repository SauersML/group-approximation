import GroupApproximation.Analysis.WeaklyRegular
import GroupApproximation.TuckerDrob.Main

/-!
# The action of `SL₂(ℤ)` on the torus is tempered

`tempered_torusAction`: the unitary representation of `SL₂(ℤ)` on the functions in `L²(𝕋²)` with
integral `0` is weakly contained in the regular representation. With `not_specialQuestion` from
`TuckerDrob/Main.lean` this also answers the first sentence of Tucker-Drob's Question 3.9
(arXiv:1211.6395v3): `not_generalQuestion`.

Just before Question 3.9 the author writes that they do not know whether each tempered measure
preserving action is weakly contained in `s_Γ`. The action on the torus shows that this is not so.

That the action on the torus is tempered is not new. It is stated in Remark 3.7 of the paper, and it
follows from Theorem 3.8 there, which is due to A. S. Kechris: an action of a countably infinite
group by automorphisms on a compact Polish group is tempered if and only if the stabilisers of all
nontrivial irreducible representations are amenable.

Here is the proof for the torus. The characters of the torus are an orthonormal basis of `L²(𝕋²)`,
and `SL₂(ℤ)` permutes them as it permutes `ℤ²`. If `m ∈ ℤ²` is not `0`, then the stabiliser of `m`
embeds in `ℤ`: on the stabiliser the map `g ↦ g₀₁ - g₁₀` is an injective homomorphism
(`isAmenable_stabilizer`). So all stabilisers that matter are amenable, and
`WeaklyRegular.isWeaklyRegular_lp` applies to the family of Fourier coefficients.
-/

set_option autoImplicit false

namespace GroupApproximation.TuckerDrob

open MeasureTheory MulAction
open scoped MatrixGroups ComplexConjugate ENNReal

/-! ### The action on the frequencies -/

/-- The frequencies: the characters of the torus `𝕋²` are numbered by `ℤ²`. -/
def Freq : Type := Fin 2 → ℤ

/-- A matrix acts on the frequencies by the transpose of its inverse. -/
instance : MulAction SL(2, ℤ) Freq where
  smul g m := fun j => ∑ i, (g⁻¹).1 i j * m i
  one_smul m := by
    refine funext fun j => ?_
    change ∑ i, ((1 : SL(2, ℤ))⁻¹).1 i j * m i = m j
    have h : ∀ i, (1 : Matrix (Fin 2) (Fin 2) ℤ) i j * m i = if i = j then m i else 0 := by
      intro i
      rw [Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [inv_one, Matrix.SpecialLinearGroup.coe_one, Finset.sum_congr rfl fun i _ => h i,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
  mul_smul g h m := by
    refine funext fun j => ?_
    change ∑ i, ((g * h)⁻¹).1 i j * m i = ∑ k, (g⁻¹).1 k j * ∑ i, (h⁻¹).1 i k * m i
    have h1 : ∀ i, ((g * h)⁻¹).1 i j * m i
        = ∑ k, (g⁻¹).1 k j * ((h⁻¹).1 i k * m i) := by
      intro i
      rw [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm

theorem inv_smul_freq (g : SL(2, ℤ)) (m : Freq) (j : Fin 2) :
    (g⁻¹ • m : Freq) j = m 0 * g.1 0 j + m 1 * g.1 1 j := by
  have h : (g⁻¹ • m : Freq) j = ∑ i, ((g⁻¹)⁻¹).1 i j * m i := rfl
  rw [h, inv_inv, Fin.sum_univ_two]
  ring

/-! ### The stabiliser of a nonzero frequency embeds in `ℤ` -/

section Stabilizer

variable {m : Freq}

theorem fixed_eq {g : SL(2, ℤ)} (hg : g ∈ stabilizer SL(2, ℤ) m) (j : Fin 2) :
    m 0 * g.1 0 j + m 1 * g.1 1 j = m j := by
  have h : g⁻¹ • m = m := inv_smul_eq_iff.mpr (mem_stabilizer_iff.mp hg).symm
  exact (inv_smul_freq g m j).symm.trans (congrArg (fun k : Freq => k j) h)

theorem eq_zero_of_freq (hm : ¬(m 0 = 0 ∧ m 1 = 0)) {k : ℤ} (h0 : k * m 0 = 0)
    (h1 : k * m 1 = 0) : k = 0 := by
  by_contra hk
  exact hm ⟨(mul_eq_zero.mp h0).resolve_left hk, (mul_eq_zero.mp h1).resolve_left hk⟩

theorem trace_eq_two (hm : ¬(m 0 = 0 ∧ m 1 = 0)) {g : SL(2, ℤ)}
    (hg : g ∈ stabilizer SL(2, ℤ) m) : g.1 0 0 + g.1 1 1 = 2 := by
  have h0 := fixed_eq hg 0
  have h1 := fixed_eq hg 1
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := (Matrix.det_fin_two g.1).symm.trans g.2
  have h : 2 - g.1 0 0 - g.1 1 1 = 0 := by
    refine eq_zero_of_freq hm ?_ ?_
    · linear_combination (g.1 1 1 - 1) * h0 - g.1 1 0 * h1 - m 0 * hdet
    · linear_combination (g.1 0 0 - 1) * h1 - g.1 0 1 * h0 - m 1 * hdet
  linarith

/-- On the stabiliser of a nonzero frequency the map `g ↦ g₀₁ - g₁₀` is a homomorphism. -/
theorem offDiag_mul (hm : ¬(m 0 = 0 ∧ m 1 = 0)) {g h : SL(2, ℤ)}
    (hg : g ∈ stabilizer SL(2, ℤ) m) (hh : h ∈ stabilizer SL(2, ℤ) m) :
    (g * h).1 0 1 - (g * h).1 1 0 = g.1 0 1 - g.1 1 0 + (h.1 0 1 - h.1 1 0) := by
  have e : ∀ i j, (g * h).1 i j = g.1 i 0 * h.1 0 j + g.1 i 1 * h.1 1 j := by
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 := fixed_eq hg 0
  have h1 := fixed_eq hg 1
  have k0 := fixed_eq hh 0
  have k1 := fixed_eq hh 1
  have hg2 := trace_eq_two hm hg
  have hh2 := trace_eq_two hm hh
  rw [e 0 1, e 1 0, ← sub_eq_zero]
  refine eq_zero_of_freq hm ?_ ?_
  · linear_combination (g.1 0 0 - 1) * k1 - (h.1 0 0 - 1) * h1 - g.1 1 0 * k0 + h.1 1 0 * h0
      + (m 0 * g.1 0 1 - (g.1 0 0 - 1) * m 1) * hh2 + ((h.1 0 0 - 1) * m 1 - m 0 * h.1 1 0) * hg2
  · linear_combination g.1 0 1 * k1 - h.1 0 1 * h1 - (h.1 0 0 - 1) * h0 + (g.1 0 0 - 1) * k0
      + (h.1 0 1 * m 1 - h.1 1 0 * m 1) * hg2

/-- This homomorphism is injective. -/
theorem eq_one_of_offDiag (hm : ¬(m 0 = 0 ∧ m 1 = 0)) {g : SL(2, ℤ)}
    (hg : g ∈ stabilizer SL(2, ℤ) m) (h : g.1 0 1 - g.1 1 0 = 0) : g = 1 := by
  have h0 := fixed_eq hg 0
  have h1 := fixed_eq hg 1
  have hg2 := trace_eq_two hm hg
  have hsq : (g.1 0 0 - 1) * (m 0 * m 0 + m 1 * m 1) = 0 := by
    linear_combination m 0 * h0 - m 1 * h1 + m 1 * m 1 * hg2 + m 0 * m 1 * h
  have ha : g.1 0 0 - 1 = 0 :=
    (mul_eq_zero.mp hsq).resolve_right fun h2 => hm (mul_self_add_mul_self_eq_zero.mp h2)
  have hb : g.1 0 1 = 0 := by
    refine eq_zero_of_freq hm ?_ ?_
    · linear_combination h1 - m 1 * hg2 + m 1 * ha
    · linear_combination h0 - m 0 * ha + m 1 * h
  have ha' : g.1 0 0 = 1 := by linarith
  have hc' : g.1 1 0 = 0 := by linarith
  have hd' : g.1 1 1 = 1 := by linarith
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine Subtype.ext ?_
  rw [Matrix.SpecialLinearGroup.coe_one]
  refine Matrix.ext (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
  · exact ha'.trans (Matrix.one_apply_eq 0).symm
  · exact hb.trans (Matrix.one_apply_ne h01).symm
  · exact hc'.trans (Matrix.one_apply_ne h01.symm).symm
  · exact hd'.trans (Matrix.one_apply_eq 1).symm

/-- The stabiliser of a nonzero frequency is amenable. -/
theorem isAmenable_stabilizer (hm : ¬(m 0 = 0 ∧ m 1 = 0)) :
    Amenability.IsAmenable (stabilizer SL(2, ℤ) m) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : stabilizer SL(2, ℤ) m →* Multiplicative ℤ,
      ∀ g : stabilizer SL(2, ℤ) m, φ g = Multiplicative.ofAdd (g.1.1 0 1 - g.1.1 1 0) :=
    ⟨MonoidHom.mk' (fun g : stabilizer SL(2, ℤ) m =>
      Multiplicative.ofAdd (g.1.1 0 1 - g.1.1 1 0)) fun g h =>
        (congrArg Multiplicative.ofAdd (offDiag_mul hm g.2 h.2)).trans (ofAdd_add _ _),
      fun _ => rfl⟩
  have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun g hg =>
    Subtype.ext (eq_one_of_offDiag hm g.2 (ofAdd_eq_one.mp ((hφ g).symm.trans hg)))
  exact SoficByAmenablePermanence.isAmenable_of_mulEquiv (MonoidHom.ofInjective hinj)
    (SoficByAmenablePermanence.isAmenable_int.subgroup φ.range)

end Stabilizer

/-! ### Characters of the torus -/

theorem fourier_add_right (n : ℤ) (x y : UnitAddCircle) :
    (fourier n (x + y) : ℂ) = fourier n x * fourier n y := by
  have h : ((AddCircle.toCircle (n • (x + y)) : Circle) : ℂ)
      = ((AddCircle.toCircle (n • x) * AddCircle.toCircle (n • y) : Circle) : ℂ) :=
    congrArg (fun z : Circle => (z : ℂ))
      ((congrArg AddCircle.toCircle (smul_add n x y)).trans (AddCircle.toCircle_add _ _))
  rw [fourier_apply, fourier_apply, fourier_apply]
  exact h.trans (Circle.coe_mul _ _)

theorem fourier_zsmul_right (n k : ℤ) (x : UnitAddCircle) :
    (fourier n (k • x) : ℂ) = fourier (n * k) x := by
  rw [fourier_apply, fourier_apply]
  exact congrArg (fun y : UnitAddCircle => ((AddCircle.toCircle y : Circle) : ℂ)) (smul_smul n k x)

theorem mFourier_two (n : Fin 2 → ℤ) (t : UnitAddTorus (Fin 2)) :
    (UnitAddTorus.mFourier n t : ℂ) = fourier (n 0) (t 0) * fourier (n 1) (t 1) :=
  Fin.prod_univ_two fun i => (fourier (n i) (t i) : ℂ)

/-- The automorphism `g` of the torus permutes the characters. -/
theorem mFourier_torusMap (g : SL(2, ℤ)) (n : Freq) (t : UnitAddTorus (Fin 2)) :
    (UnitAddTorus.mFourier n (torusMap g t) : ℂ)
      = UnitAddTorus.mFourier (g⁻¹ • n : Freq) t := by
  have e : ∀ i, torusMap g t i = g.1 i 0 • t 0 + g.1 i 1 • t 1 := fun i =>
    (torusMap_apply g t i).trans (Fin.sum_univ_two _)
  rw [mFourier_two, mFourier_two, e, e, inv_smul_freq, inv_smul_freq, fourier_add_right,
    fourier_add_right, fourier_zsmul_right, fourier_zsmul_right, fourier_zsmul_right,
    fourier_zsmul_right, fourier_add, fourier_add]
  ring

/-! ### Fourier coefficients -/

/-- The Haar measure of the torus, as it is written in Mathlib's file on Fourier series. -/
theorem volume_torus : (volume : Measure (UnitAddTorus (Fin 2)))
    = Measure.pi fun _ : Fin 2 => (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  have h : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  exact congrArg (fun μ : Measure UnitAddCircle => Measure.pi fun _ : Fin 2 => μ) h

/-- The Fourier coefficient of `f` at the frequency `n`. -/
noncomputable def coeff (f : UnitAddTorus (Fin 2) → ℂ) (n : Fin 2 → ℤ) : ℂ :=
  ∫ t, conj (UnitAddTorus.mFourier n t) * f t

theorem coeff_eq_zero {f : UnitAddTorus (Fin 2) → ℂ} (hf : ∫ t, f t = 0) {n : Fin 2 → ℤ}
    (hn : ∀ i, n i = 0) : coeff f n = 0 := by
  have h0 : n = 0 := funext hn
  have h : ∀ t, conj (UnitAddTorus.mFourier n t) * f t = f t := by
    intro t
    rw [h0, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, map_one, one_mul]
  exact (congrArg (fun F : UnitAddTorus (Fin 2) → ℂ => ∫ t, F t) (funext h)).trans hf

/-- The automorphism `g` of the torus, as an equivalence of measurable spaces. -/
noncomputable def torusEquiv (g : SL(2, ℤ)) : UnitAddTorus (Fin 2) ≃ᵐ UnitAddTorus (Fin 2) where
  toFun := torusMap g
  invFun := torusMap g⁻¹
  left_inv x := by rw [← torusMap_mul, inv_mul_cancel, torusMap_one]
  right_inv x := by rw [← torusMap_mul, mul_inv_cancel, torusMap_one]
  measurable_toFun := (continuous_torusMap g).measurable
  measurable_invFun := (continuous_torusMap g⁻¹).measurable

/-- The matrix `g` permutes the Fourier coefficients. -/
theorem coeff_comp (g : SL(2, ℤ)) (f : UnitAddTorus (Fin 2) → ℂ) (n : Freq) :
    coeff (fun t => f (torusMap g⁻¹ t)) n = coeff f (g⁻¹ • n : Freq) := by
  have h := MeasurePreserving.integral_comp (torusAction.measurePreserving g⁻¹)
    (torusEquiv g⁻¹).measurableEmbedding
    (fun t => conj (UnitAddTorus.mFourier n (torusMap g t)) * f t)
  have h1 : ∀ t, conj (UnitAddTorus.mFourier n t) * f (torusMap g⁻¹ t)
      = conj (UnitAddTorus.mFourier n (torusMap g (torusMap g⁻¹ t))) * f (torusMap g⁻¹ t) := by
    intro t
    rw [← torusMap_mul, mul_inv_cancel, torusMap_one]
  have h2 : ∀ t, conj (UnitAddTorus.mFourier n (torusMap g t)) * f t
      = conj (UnitAddTorus.mFourier (g⁻¹ • n : Freq) t) * f t := by
    intro t
    rw [mFourier_torusMap]
  exact (congrArg (fun F : UnitAddTorus (Fin 2) → ℂ => ∫ t, F t) (funext h1)).trans
    (h.trans (congrArg (fun F : UnitAddTorus (Fin 2) → ℂ => ∫ t, F t) (funext h2)))

/-- The measure in the statements of Mathlib's file on Fourier series. -/
local notation "haar₂" =>
  (Measure.pi fun _ : Fin 2 => (AddCircle.haarAddCircle : Measure UnitAddCircle))

theorem memLp_haar {f : UnitAddTorus (Fin 2) → ℂ} (hf : MemLp f 2 volume) : MemLp f 2 haar₂ :=
  (congrArg (fun μ : Measure (UnitAddTorus (Fin 2)) => MemLp f 2 μ) volume_torus).mp hf

theorem mFourierCoeff_toLp {f : UnitAddTorus (Fin 2) → ℂ} (hf : MemLp f 2 haar₂)
    (n : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff (⇑(hf.toLp f)) n = coeff f n := by
  have h1 : coeff f n = ∫ t, conj (UnitAddTorus.mFourier n t) * f t ∂haar₂ :=
    congrArg (fun μ : Measure (UnitAddTorus (Fin 2)) =>
      ∫ t, conj (UnitAddTorus.mFourier n t) * f t ∂μ) volume_torus
  have h2 : ∫ t, conj (UnitAddTorus.mFourier n t) * hf.toLp f t ∂haar₂
      = ∫ t, conj (UnitAddTorus.mFourier n t) * f t ∂haar₂ := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht]
  have h3 : ∀ t, UnitAddTorus.mFourier (-n) t • hf.toLp f t
      = conj (UnitAddTorus.mFourier n t) * hf.toLp f t := by
    intro t
    rw [UnitAddTorus.mFourier_neg, smul_eq_mul]
  have h4 : UnitAddTorus.mFourierCoeff (⇑(hf.toLp f)) n
      = ∫ t, conj (UnitAddTorus.mFourier n t) * hf.toLp f t ∂haar₂ :=
    congrArg (fun F : UnitAddTorus (Fin 2) → ℂ => ∫ t, F t ∂haar₂) (funext h3)
  exact h4.trans (h2.trans h1.symm)

/-- **Parseval's identity** for two square integrable functions on the torus. -/
theorem hasSum_coeff {f g : UnitAddTorus (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    HasSum (fun n : Fin 2 → ℤ => coeff g n * conj (coeff f n)) (∫ t, g t * conj (f t)) := by
  have hf' := memLp_haar hf
  have hg' := memLp_haar hg
  have h := UnitAddTorus.hasSum_prod_mFourierCoeff (d := Fin 2) (hf'.toLp f) (hg'.toLp g)
  have h1 : ∫ t, g t * conj (f t) = ∫ t, g t * conj (f t) ∂haar₂ :=
    congrArg (fun μ : Measure (UnitAddTorus (Fin 2)) => ∫ t, g t * conj (f t) ∂μ) volume_torus
  have h2 : ∫ t, conj (hf'.toLp f t) * hg'.toLp g t ∂haar₂ = ∫ t, g t * conj (f t) ∂haar₂ := by
    refine integral_congr_ae ?_
    filter_upwards [hf'.coeFn_toLp, hg'.coeFn_toLp] with t h3 h4
    rw [h3, h4, mul_comm]
  have h3 : (fun n : Fin 2 → ℤ => conj (UnitAddTorus.mFourierCoeff (⇑(hf'.toLp f)) n)
      * UnitAddTorus.mFourierCoeff (⇑(hg'.toLp g)) n) = fun n => coeff g n * conj (coeff f n) :=
    funext fun n => by rw [mFourierCoeff_toLp, mFourierCoeff_toLp, mul_comm]
  exact (congrArg₂ (fun (a : (Fin 2 → ℤ) → ℂ) (s : ℂ) => HasSum a s) h3 (h2.trans h1.symm)).mp h

/-! ### The result -/

/-- **The action of `SL₂(ℤ)` on the torus is tempered.** -/
theorem tempered_torusAction : Tempered torusAction := by
  intro f hf hf0 F ε hε
  have hf' := memLp_haar hf
  obtain ⟨x, hx⟩ : ∃ x : lp (fun _ : Freq => ℂ) 2, ∀ n : Freq, x n = coeff f n :=
    ⟨(UnitAddTorus.mFourierBasis (d := Fin 2)).repr (hf'.toLp f), fun n =>
      (UnitAddTorus.mFourierBasis_repr (d := Fin 2) (hf'.toLp f) n).trans
        (mFourierCoeff_toLp hf' n)⟩
  have hst : ∀ n : Freq, x n ≠ 0 → Amenability.IsAmenable (stabilizer SL(2, ℤ) n) := by
    intro n hn
    refine isAmenable_stabilizer fun h => hn ?_
    rw [hx]
    exact coeff_eq_zero hf0 (Fin.forall_fin_two.mpr h)
  obtain ⟨n, v, hv, h⟩ := WeaklyRegular.isWeaklyRegular_lp x hst F ε hε
  refine ⟨n, v, hv, fun g hg => ?_⟩
  have hsum := hasSum_coeff hf (hf.comp_measurePreserving (torusAction.measurePreserving g⁻¹))
  have h1 : ∀ i : Freq, x (g⁻¹ • i) * conj (x i)
      = coeff (fun t => f (torusMap g⁻¹ t)) i * conj (coeff f i) := by
    intro i
    rw [hx, hx, coeff_comp g f i]
  have h2 : ∫ t, f (torusAction.act g⁻¹ t) * conj (f t) = ∑' i : Freq, x (g⁻¹ • i) * conj (x i) :=
    hsum.tsum_eq.symm.trans (tsum_congr fun i => (h1 i).symm)
  exact (congrArg (fun z : ℂ => ‖z - ∑ k, ∑' h, v k (g⁻¹ * h) * conj (v k h)‖ < ε) h2).mpr (h g hg)

instance : Countable SL(2, ℤ) := by
  have h : Function.Injective fun (g : SL(2, ℤ)) (i j : Fin 2) => g.1 i j := fun g h hgh =>
    Subtype.ext (Matrix.ext fun i j => congrFun (congrFun hgh i) j)
  exact h.countable

/-- **The answer to the first sentence of Question 3.9 is no**: the action of `SL₂(ℤ)` on the torus
is tempered, but it is not weakly contained in the Bernoulli shift. -/
theorem not_generalQuestion : ¬GeneralQuestion := fun h =>
  not_specialQuestion (h SL(2, ℤ) (UnitAddTorus (Fin 2)) volume torusAction
    (fun g => ⟨continuous_torusMap g, map_add (torusMap g)⟩) tempered_torusAction)

end GroupApproximation.TuckerDrob
