/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Graph

/-!
# The point of the graph depends smoothly on the data

`lem:graph` gives one point `(θ, m)` for each `a`.  If the numbers `δ u` depend smoothly on `a`, so
does this point (`contDiffAt_graph`).
-/

@[expose] public section

open Set Filter Topology
open scoped BigOperators ContDiff Real

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

/-- A solution that is the only one near `q₀` depends smoothly on the parameter. -/
theorem contDiffAt_of_unique_solution {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (G : P × Q → Q) (a₀ : P) (q₀ : Q) (hG : ContDiffAt ℝ ∞ G (a₀, q₀))
    (hinj : ∀ V : Q, fderiv ℝ G (a₀, q₀) (0, V) = 0 → V = 0) (s : P → Q) (O : Set Q) (hO : IsOpen O)
    (hq₀ : q₀ ∈ O) (huniq : ∀ᶠ a in 𝓝 a₀, ∀ q ∈ O, G (a, q) = G (a₀, q₀) → q = s a) :
    ContDiffAt ℝ ∞ s a₀ := by
  set F : P × Q → P × Q := fun x => (x.1, G x) with hF
  have hFs : ContDiffAt ℝ ∞ F (a₀, q₀) := contDiffAt_fst.prodMk hG
  have hGd : HasFDerivAt G (fderiv ℝ G (a₀, q₀)) (a₀, q₀) :=
    (hG.differentiableAt (by simp)).hasFDerivAt
  set L : P × Q →L[ℝ] P × Q := (ContinuousLinearMap.fst ℝ P Q).prod (fderiv ℝ G (a₀, q₀)) with hL
  have hFd : HasFDerivAt F L (a₀, q₀) := hasFDerivAt_fst.prodMk hGd
  have hLinj : Function.Injective (L : P × Q →ₗ[ℝ] P × Q) := by
    refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun V hV => ?_)
    rw [LinearMap.mem_ker] at hV
    have h1 : V.1 = 0 := congrArg Prod.fst hV
    have h2 : fderiv ℝ G (a₀, q₀) V = 0 := congrArg Prod.snd hV
    have h3 : V = (0, V.2) := Prod.ext h1 rfl
    rw [h3] at h2
    rw [h3, hinj _ h2]
    rfl
  set e : (P × Q) ≃L[ℝ] (P × Q) :=
    (LinearEquiv.ofInjectiveEndo (L : P × Q →ₗ[ℝ] P × Q) hLinj).toContinuousLinearEquiv with he
  have heL : (e : P × Q →L[ℝ] P × Q) = L := ContinuousLinearMap.ext fun x => rfl
  have hFe : HasFDerivAt F (e : P × Q →L[ℝ] P × Q) (a₀, q₀) := heL.symm ▸ hFd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hstrict := hFs.hasStrictFDerivAt' hFe hn
  set inv := hFs.localInverse hFe hn with hinv
  have hinvs : ContDiffAt ℝ ∞ inv (F (a₀, q₀)) := hFs.to_localInverse hFe hn
  set g : P → Q := fun a => (inv (a, G (a₀, q₀))).2 with hg
  have hmap : ContDiffAt ℝ ∞ (fun a : P => (a, G (a₀, q₀))) a₀ :=
    contDiffAt_id.prodMk contDiffAt_const
  have hgs : ContDiffAt ℝ ∞ g a₀ := by
    refine contDiffAt_snd.comp a₀ (ContDiffAt.comp a₀ (g := inv) ?_ hmap)
    exact hinvs
  have hright : ∀ᶠ y in 𝓝 (F (a₀, q₀)), F (inv y) = y := hstrict.eventually_right_inverse
  have hinv0 : inv (F (a₀, q₀)) = (a₀, q₀) := hstrict.localInverse_apply_image
  have htend : Tendsto (fun a : P => (a, G (a₀, q₀))) (𝓝 a₀) (𝓝 (F (a₀, q₀))) :=
    hmap.continuousAt
  have hg0 : g a₀ = q₀ := by
    change (inv (F (a₀, q₀))).2 = q₀
    rw [hinv0]
  have hgO : ∀ᶠ a in 𝓝 a₀, g a ∈ O :=
    hgs.continuousAt.eventually (hg0.symm ▸ hO.mem_nhds hq₀)
  refine hgs.congr_of_eventuallyEq ?_
  filter_upwards [huniq, hgO, htend.eventually hright] with a h1 h2 h3
  refine (h1 (g a) h2 ?_).symm
  have h4 : (inv (a, G (a₀, q₀))).1 = a := congrArg Prod.fst h3
  have h5 : G (inv (a, G (a₀, q₀))) = G (a₀, q₀) := congrArg Prod.snd h3
  have h6 : inv (a, G (a₀, q₀)) = (a, g a) := Prod.ext h4 rfl
  rwa [h6] at h5

/-- **The point of the graph is smooth.** -/
theorem contDiffAt_graph (N : ℕ) : ∃ θ₁ κ : ℝ, 0 < θ₁ ∧ 0 < κ ∧ θ₁ ≤ 1 / 20 ∧
    ∀ (U : Type) [Fintype U], Fintype.card U ≤ N → ∀ (P : Type) [NormedAddCommGroup P]
      [NormedSpace ℝ P] [FiniteDimensional ℝ P] (δ : P → U → ℂ) (v : U) (a₀ : P),
      (∀ u, ContDiff ℝ ∞ fun a => δ a u) →
      (∀ᶠ a in 𝓝 a₀, δ a v = 0 ∧ ∀ u, δ a u = 0 ∨ |(δ a u).arg| ≤ κ) → ∀ r : ℝ, 0 < r →
      ∀ s : P → ℝ × ℝ,
        (∀ᶠ a in 𝓝 a₀, |(s a).1| ≤ θ₁ ∧ 0 ≤ (s a).2 ∧ gsum r (δ a) (s a) = 1 ∧
          gang r (δ a) (s a) = 0) → ContDiffAt ℝ ∞ s a₀ := by
  obtain ⟨θ₁, κ, hθ, hκ, hκθ, hθ20, H⟩ := exists_unique_graph N
  refine ⟨θ₁, κ, hθ, hκ, hθ20, fun U _ hU P _ _ _ δ v a₀ hδs hδ r hr s hs => ?_⟩
  obtain ⟨hv₀, hδ₀⟩ := hδ.self_of_nhds
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hs.self_of_nhds
  obtain ⟨-, hprop⟩ := H U hU (δ a₀) v hv₀ hδ₀ r hr
  obtain ⟨h1, h2, -, -, hsm, hinj⟩ := hprop (s a₀) hs1 hs2 hs3 hs4
  set G : P × (ℝ × ℝ) → ℝ × ℝ := fun x => (gsum r (δ x.1) x.2, gang r (δ x.1) x.2) with hG
  have hwpt : ∀ u, ContDiff ℝ ∞ fun x : P × (ℝ × ℝ) => wpt (δ x.1) u x.2.1 x.2.2 := by
    intro u
    unfold wpt
    have e1 : ContDiff ℝ ∞ fun x : P × (ℝ × ℝ) => (x.2.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have e2 : ContDiff ℝ ∞ fun x : P × (ℝ × ℝ) => (x.2.2 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
    exact ((hδs u).comp contDiff_fst).add
      (e2.mul (Complex.contDiff_exp.comp (e1.mul contDiff_const)))
  have hGsum : ContDiff ℝ ∞ fun x : P × (ℝ × ℝ) => gsum r (δ x.1) x.2 := by
    refine ContDiff.sum fun u _ => contDiff_const.mul ((contDiff_bump r).comp ?_)
    have h := hwpt u
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.comp h).mul (Complex.reCLM.contDiff.comp h)).add
      ((Complex.imCLM.contDiff.comp h).mul (Complex.imCLM.contDiff.comp h))
  have hre : ∀ u, 0 < (wpt (δ a₀) u (s a₀).1 (s a₀).2).re := by
    intro u
    rw [wpt, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have e1 : 0 ≤ (δ a₀ u).re := by
      rcases hδ₀ u with h | h
      · rw [h, Complex.zero_re]
      · have hκ2 : κ ≤ π / 2 := by
          linarith [Real.pi_gt_three]
        exact Complex.abs_arg_le_pi_div_two_iff.1 (h.trans hκ2)
    have e2 : 0 < Real.cos (s a₀).1 := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;>
        linarith [(abs_le.1 hs1).1, (abs_le.1 hs1).2, Real.pi_gt_three]
    have := mul_pos h2 e2
    linarith
  have hGang : ContDiffAt ℝ ∞ (fun x : P × (ℝ × ℝ) => gang r (δ x.1) x.2) (a₀, s a₀) := by
    refine ContDiffAt.sum fun u _ => ?_
    have hw : ContDiffAt ℝ ∞ (fun x : P × (ℝ × ℝ) => wpt (δ x.1) u x.2.1 x.2.2) (a₀, s a₀) :=
      (hwpt u).contDiffAt
    have h5 : ContDiffAt ℝ ∞ Complex.arg (wpt (δ a₀) u (s a₀).1 (s a₀).2) :=
      contDiffAt_arg (Or.inl (hre u))
    exact ((contDiff_chi r).contDiffAt.comp (a₀, s a₀) hw).mul
      (ContDiffAt.comp (a₀, s a₀) (g := Complex.arg) h5 hw)
  have hGs : ContDiffAt ℝ ∞ G (a₀, s a₀) := hGsum.contDiffAt.prodMk hGang
  have hG0 : G (a₀, s a₀) = (1, 0) := Prod.ext hs3 hs4
  refine contDiffAt_of_unique_solution G a₀ (s a₀) hGs (fun V hV => ?_) s
    {q | |q.1| < θ₁ ∧ 0 < q.2} ?_ ⟨h1, h2⟩ ?_
  · have hGd : HasFDerivAt G (fderiv ℝ G (a₀, s a₀)) (a₀, s a₀) :=
      (hGs.differentiableAt (by simp)).hasFDerivAt
    have hin : HasFDerivAt (fun q : ℝ × ℝ => (a₀, q))
        (ContinuousLinearMap.inr ℝ P (ℝ × ℝ)) (s a₀) := hasFDerivAt_prodMk_right a₀ (s a₀)
    have hc := hGd.comp (s a₀) hin
    have hp : HasFDerivAt (fun q : ℝ × ℝ => (gsum r (δ a₀) q, gang r (δ a₀) q))
        ((fderiv ℝ (gsum r (δ a₀)) (s a₀)).prod (fderiv ℝ (gang r (δ a₀)) (s a₀))) (s a₀) :=
      ((((contDiff_gsum r (δ a₀)).differentiable (by simp)) _).hasFDerivAt).prodMk
        (hsm.differentiableAt (by simp)).hasFDerivAt
    have heq := DFunLike.congr_fun (hc.unique hp) V
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hV] at heq
    exact hinj V (congrArg Prod.fst heq).symm (congrArg Prod.snd heq).symm
  · exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)
  · filter_upwards [hδ, hs] with a ⟨hv, hδa⟩ ⟨ha1, ha2, ha3, ha4⟩ q hq hqG
    rw [hG0] at hqG
    obtain ⟨huniq, -⟩ := H U hU (δ a) v hv hδa r hr
    exact huniq.unique ⟨hq.1.le, hq.2.le, congrArg Prod.fst hqG, congrArg Prod.snd hqG⟩
      ⟨ha1, ha2, ha3, ha4⟩

end SmoothAsphericalDimFour.Geometry
