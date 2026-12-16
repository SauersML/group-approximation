import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Winding numbers of closed curves in the plane

`Winds γ k` says that the curve `γ` in the complex plane avoids `0` and goes `k` times round it:
`γ` is `exp ∘ ℓ` for a continuous `ℓ` that grows by `2πik`.

* `exists_winds`: a closed curve that avoids `0` has a winding number.
* `Winds.unique`: it has only one.
* `Winds.homotopy`: it does not change under deformation.
* `exists_winds_congr`: if `f / g` has a limit different from `0` at `x`, then `f` and `g` give the
  same winding numbers to all small closed curves around `x`.
-/

namespace GroupApproximation.LochNess

open Set Filter Topology

/-- The curve `γ` avoids `0` and goes `k` times round `0`. -/
def Winds (γ : unitInterval → ℂ) (k : ℤ) : Prop :=
  ∃ ℓ : unitInterval → ℂ, Continuous ℓ ∧ (∀ s, Complex.exp (ℓ s) = γ s) ∧
    ℓ 1 - ℓ 0 = k * (2 * Real.pi * Complex.I)

/-- A function without zeros on a simply connected space has a continuous logarithm. -/
theorem exists_log {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {f : A → ℂ} (hf : Continuous f) (h0 : ∀ a, f a ≠ 0) (a₀ : A) :
    ∃ ℓ : A → ℂ, Continuous ℓ ∧ ∀ a, Complex.exp (ℓ a) = f a := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨f, hf⟩ (Complex.exp_log (h0 a₀)) (fun a => h0 a)
  exact ⟨F, F.continuous, fun a => congrFun hF a⟩

theorem exists_winds {γ : unitInterval → ℂ} (hγ : Continuous γ) (h0 : ∀ s, γ s ≠ 0)
    (h1 : γ 0 = γ 1) : ∃ k, Winds γ k := by
  obtain ⟨ℓ, hℓ, h⟩ := exists_log (A := ℝ)
    (hγ.comp (continuous_projIcc (h := zero_le_one' ℝ))) (fun t => h0 _) 0
  have h' : ∀ t, Complex.exp (ℓ t) = γ (projIcc 0 1 (zero_le_one' ℝ) t) := h
  have h2 : Complex.exp (ℓ 1) = Complex.exp (ℓ 0) := by
    rw [h', h', projIcc_left, projIcc_right]
    exact h1.symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  refine ⟨k, fun s => ℓ s, hℓ.comp continuous_subtype_val, fun s => ?_, ?_⟩
  · change Complex.exp (ℓ s) = γ s
    rw [h', projIcc_val]
  · change ℓ 1 - ℓ 0 = _
    rw [hk]
    ring

theorem Winds.ne_zero {γ : unitInterval → ℂ} {k : ℤ} (h : Winds γ k) (s : unitInterval) :
    γ s ≠ 0 := by
  obtain ⟨ℓ, -, h2, -⟩ := h
  rw [← h2 s]
  exact Complex.exp_ne_zero _

theorem Winds.unique {γ : unitInterval → ℂ} {k m : ℤ} (hk : Winds γ k) (hm : Winds γ m) :
    k = m := by
  have h0 := hk.ne_zero
  obtain ⟨ℓ, h1, h2, h3⟩ := hk
  obtain ⟨ℓ', h1', h2', h3'⟩ := hm
  have h4 : ∀ s, Complex.exp (ℓ s - ℓ' s) = 1 := fun s => by
    rw [Complex.exp_sub, h2, h2', div_self (h0 s)]
  have h5 : ℓ 1 - ℓ' 1 = ℓ 0 - ℓ' 0 :=
    Complex.isCoveringMap_exp.const_of_comp (h1.sub h1')
      (fun s t => Subtype.ext ((h4 s).trans (h4 t).symm)) 1 0
  have h6 : ((k : ℂ) - m) * (2 * Real.pi * Complex.I) = 0 := by
    linear_combination h5 - h3 + h3'
  have h7 := (mul_eq_zero.1 h6).resolve_right Complex.two_pi_I_ne_zero
  exact_mod_cast sub_eq_zero.1 h7

theorem Winds.mul {γ δ : unitInterval → ℂ} {k m : ℤ} (hk : Winds γ k) (hm : Winds δ m) :
    Winds (fun s => γ s * δ s) (k + m) := by
  obtain ⟨ℓ, h1, h2, h3⟩ := hk
  obtain ⟨ℓ', h1', h2', h3'⟩ := hm
  refine ⟨fun s => ℓ s + ℓ' s, h1.add h1', fun s => ?_, ?_⟩
  · rw [Complex.exp_add, h2, h2']
  · push_cast
    linear_combination h3 + h3'

/-- The complex conjugate of a curve goes round `0` in the other direction. -/
theorem Winds.conj {γ : unitInterval → ℂ} {k : ℤ} (h : Winds γ k) :
    Winds (fun s => starRingEnd ℂ (γ s)) (-k) := by
  obtain ⟨ℓ, h1, h2, h3⟩ := h
  refine ⟨fun s => starRingEnd ℂ (ℓ s), Complex.continuous_conj.comp h1, fun s => ?_, ?_⟩
  · rw [Complex.exp_conj, h2]
  · rw [← map_sub, h3]
    simp only [map_mul, map_intCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
    ring

theorem winds_const {a : ℂ} (ha : a ≠ 0) : Winds (fun _ => a) 0 :=
  ⟨fun _ => Complex.log a, continuous_const, fun _ => Complex.exp_log ha, by simp⟩

/-- A closed curve in the right half-plane does not go round `0`. -/
theorem winds_of_re_pos {γ : unitInterval → ℂ} (hγ : Continuous γ) (h0 : ∀ s, 0 < (γ s).re)
    (h1 : γ 0 = γ 1) : Winds γ 0 := by
  have h2 : ∀ s, γ s ∈ Complex.slitPlane := fun s => Complex.mem_slitPlane_iff.2 (Or.inl (h0 s))
  exact ⟨fun s => Complex.log (γ s), hγ.clog h2,
    fun s => Complex.exp_log (Complex.slitPlane_ne_zero (h2 s)), by simp [h1]⟩

/-- The winding number does not change under deformation. -/
theorem Winds.homotopy {H : ℝ → unitInterval → ℂ}
    (hH : Continuous fun q : ℝ × unitInterval => H q.1 q.2) (h0 : ∀ t s, H t s ≠ 0)
    (h1 : ∀ t, H t 0 = H t 1) {k : ℤ} {t : ℝ} (hk : Winds (H t) k) (t' : ℝ) : Winds (H t') k := by
  have hc : Continuous fun q : ℝ × ℝ => H q.1 (projIcc 0 1 (zero_le_one' ℝ) q.2) :=
    hH.comp (continuous_fst.prodMk
      ((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_snd))
  obtain ⟨ℓ, hℓ, h⟩ := exists_log hc (fun q => h0 _ _) (0, 0)
  have h' : ∀ a b, Complex.exp (ℓ (a, b)) = H a (projIcc 0 1 (zero_le_one' ℝ) b) :=
    fun a b => h (a, b)
  have hw : ∀ a, Complex.exp (ℓ (a, 1)) = Complex.exp (ℓ (a, 0)) := fun a => by
    rw [h', h', projIcc_left, projIcc_right]
    exact (h1 a).symm
  have hw' : ∀ a, Complex.exp (ℓ (a, 1) - ℓ (a, 0)) = 1 := fun a => by
    rw [Complex.exp_sub, hw, div_self (Complex.exp_ne_zero _)]
  have hg : ∀ a b, ℓ (a, 1) - ℓ (a, 0) = ℓ (b, 1) - ℓ (b, 0) :=
    Complex.isCoveringMap_exp.const_of_comp
      ((hℓ.comp (continuous_id.prodMk continuous_const)).sub
        (hℓ.comp (continuous_id.prodMk continuous_const)))
      (fun a b => Subtype.ext ((hw' a).trans (hw' b).symm))
  have hW : ∀ a (m : ℤ), ℓ (a, 1) - ℓ (a, 0) = m * (2 * Real.pi * Complex.I) → Winds (H a) m := by
    intro a m hm
    refine ⟨fun s => ℓ (a, s), hℓ.comp (continuous_const.prodMk continuous_subtype_val),
      fun s => ?_, hm⟩
    change Complex.exp (ℓ (a, s)) = H a s
    rw [h', projIcc_val]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hw t)
  have hm' : ℓ (t, 1) - ℓ (t, 0) = m * (2 * Real.pi * Complex.I) := by
    rw [hm]
    ring
  obtain rfl : m = k := (hW t m hm').unique hk
  exact hW t' m ((hg t' t).trans hm')

/-- If `f / g` has a limit different from `0` at `x`, then `f` goes round `0` as often as `g`, along
every small closed curve around `x`. -/
theorem exists_winds_congr {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hf : Continuous f)
    (hg : Continuous g) {x : X} {a : ℂ} (ha : a ≠ 0)
    (h : Tendsto (fun y => f y / g y) (𝓝[≠] x) (𝓝 a)) :
    ∃ V ∈ 𝓝 x, ∀ γ : unitInterval → X, Continuous γ → (∀ s, γ s ∈ V ∧ γ s ≠ x) → γ 0 = γ 1 →
      ∀ k, Winds (fun s => g (γ s)) k → Winds (fun s => f (γ s)) k := by
  have h1 : Tendsto (fun y => (f y / g y / a).re) (𝓝[≠] x) (𝓝 1) := by
    have h2 := (Complex.continuous_re.tendsto _).comp (h.div_const a)
    rw [div_self ha, Complex.one_re] at h2
    exact h2
  have h3 : ∀ᶠ y in 𝓝 x, y ≠ x → 0 < (f y / g y / a).re :=
    eventually_nhdsWithin_iff.1 (h1.eventually (lt_mem_nhds one_pos))
  refine ⟨_, h3, fun γ hγ hs hc k hk => ?_⟩
  have h4 : ∀ s, g (γ s) ≠ 0 := hk.ne_zero
  have h5 : Winds (fun s => f (γ s) / g (γ s) / a) 0 :=
    winds_of_re_pos (((hf.comp hγ).div (hg.comp hγ) h4).div_const a)
      (fun s => (hs s).1 (hs s).2) (congrArg (fun q => f q / g q / a) hc)
  have h6 := (hk.mul (winds_const ha)).mul h5
  rw [add_zero, add_zero] at h6
  have h7 : (fun s => g (γ s) * a * (f (γ s) / g (γ s) / a)) = fun s => f (γ s) := by
    funext s
    have := h4 s
    field_simp
  rwa [h7] at h6

end GroupApproximation.LochNess
