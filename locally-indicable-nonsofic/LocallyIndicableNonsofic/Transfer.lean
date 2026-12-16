/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Model
public import LocallyIndicableNonsofic.Cube

/-!
# From exact representations to approximate models

Suppose a quadratic inequality `∑ ‖aₖ v‖² ≤ c ∑ ‖bₗ v‖²` between finitely many real combinations of group elements holds for every vector of every
representation of `G` by isometries of a real inner product space.  Then, up to any `ε > 0`, it holds for all bounded lists of all good enough models,
with no dependence on the number of entries.  The proof takes a limit of the pairings `⟨a Z, b Z⟩` along an ultrafilter; the limit is an invariant
positive form on the group algebra, that is, an exact representation.
-/

@[expose] public section


open Filter Matrix Topology
open scoped Matrix ComplexOrder

namespace LocallyIndicableNonsofic

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type} [Group G]

/-- The family of pairings to which the limit is applied. -/
structure FormFamily (G : Type) [Group G] (X : Type) where
  q : X → MonoidAlgebra ℝ G → MonoidAlgebra ℝ G → ℝ
  symm : ∀ x a b, q x a b = q x b a
  add : ∀ x a b c, q x (a + b) c = q x a c + q x b c
  smul : ∀ x (r : ℝ) a c, q x (r • a) c = r * q x a c
  nonneg : ∀ x a, 0 ≤ q x a a
  bound : ∀ a b, ∃ C, ∀ x, |q x a b| ≤ C

/-- Limits of asymptotically invariant positive forms are exact representations. -/
theorem FormFamily.exists_limit {X : Type} (Q : FormFamily G X) (U : Ultrafilter X)
    (hinv : ∀ g a, Tendsto (fun x => √(Q.q x (MonoidAlgebra.single g 1 * a) (MonoidAlgebra.single g 1 * a)) - √(Q.q x a a)) U (𝓝 0)) :
    ∃ (H : Type) (_ : SeminormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (v : H), IsIso Φ ∧
        ∀ a, Tendsto (fun x => Q.q x a a) U (𝓝 (‖Φ a v‖ ^ 2)) := by
  have hlim : ∀ a b, ∃ r, Tendsto (fun x => Q.q x a b) U (𝓝 r) := by
    intro a b
    obtain ⟨C, hC⟩ := Q.bound a b
    obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (U.map fun x => Q.q x a b)
      (le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun x => abs_le.1 (hC x))))
    exact ⟨r, hr⟩
  choose L hL using hlim
  let core : PreInnerProductSpace.Core ℝ (MonoidAlgebra ℝ G) :=
    { inner := L
      conj_inner_symm := fun a b => by
        rw [RCLike.conj_to_real]
        exact tendsto_nhds_unique (hL b a) (by simpa only [Q.symm _ b a] using hL a b)
      re_inner_nonneg := fun a => ge_of_tendsto (hL a a) (Eventually.of_forall fun x => Q.nonneg x a)
      add_left := fun a b c => tendsto_nhds_unique (hL (a + b) c) (by
        simpa only [Q.add] using (hL a c).add (hL b c))
      smul_left := fun a b r => by
        rw [RCLike.conj_to_real]
        exact tendsto_nhds_unique (hL (r • a) b) (by simpa only [Q.smul] using (hL a b).const_mul r) }
  letI i1 : SeminormedAddCommGroup (MonoidAlgebra ℝ G) := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ _ _ _ _ core
  letI i2 : InnerProductSpace ℝ (MonoidAlgebra ℝ G) := InnerProductSpace.ofCore core
  have hnorm : ∀ a : MonoidAlgebra ℝ G, ‖a‖ = √(L a a) := fun a => rfl
  have hLn : ∀ a, 0 ≤ L a a := fun a => core.re_inner_nonneg a
  refine ⟨MonoidAlgebra ℝ G, i1, i2, Algebra.lmul ℝ (MonoidAlgebra ℝ G), 1, ?_, ?_⟩
  · intro g a
    change ‖MonoidAlgebra.single g 1 * a‖ = ‖a‖
    rw [hnorm, hnorm]
    have h1 := ((hL (MonoidAlgebra.single g 1 * a) (MonoidAlgebra.single g 1 * a)).sqrt).sub (hL a a).sqrt
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 (hinv g a))
  · intro a
    change Tendsto _ _ (𝓝 (‖a * 1‖ ^ 2))
    rw [mul_one, hnorm, Real.sq_sqrt (hLn a)]; exact hL a a

/-- **Transfer.** Quadratic inequalities valid in all exact representations hold up to `ε` on bounded lists. -/
theorem transfer {κ μ : Type} [Fintype κ] [Fintype μ] (a : κ → MonoidAlgebra ℝ G) (b : μ → MonoidAlgebra ℝ G) (c : ℝ)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H),
      IsIso Φ → ∀ v, ∑ k, ‖Φ (a k) v‖ ^ 2 ≤ c * ∑ l, ‖Φ (b l) v‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      ∑ k, lsq (act M.2 Z (a k)) ≤ c * ∑ l, lsq (act M.2 Z (b l)) + ε := by
  by_contra hcon
  rw [not_eventually, frequently_iff_neBot] at hcon
  set S : Set (Model G) := {M | ¬ ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      ∑ k, lsq (act M.2 Z (a k)) ≤ c * ∑ l, lsq (act M.2 Z (b l)) + ε} with hS
  have hdata : ∀ M : Model G, ∃ (ι : Type) (_ : Fintype ι) (Z : ι → Mat M.1), Bdd Z ∧
      (M ∈ S → c * ∑ l, lsq (act M.2 Z (b l)) + ε < ∑ k, lsq (act M.2 Z (a k))) := by
    intro M
    by_cases hM : M ∈ S
    · have hM' := hM
      simp only [hS, Set.mem_ofPred_eq, not_forall, not_le] at hM'
      obtain ⟨ι, _, Z, hZ, h1⟩ := hM'
      exact ⟨ι, _, Z, hZ, fun _ => h1⟩
    · exact ⟨Unit, inferInstance, 0, Bdd.zero, fun h1 => absurd h1 hM⟩
  choose ι inst Z hZ hbad using hdata
  let Q : FormFamily G (Model G) :=
    { q := fun M x y => lip (act M.2 (Z M) x) (act M.2 (Z M) y)
      symm := fun M x y => lip_comm _ _
      add := fun M x y z => by rw [map_add, lip_add_left]
      smul := fun M r x z => by rw [map_smul, lip_smul_left]
      nonneg := fun M x => by rw [lip_self]; exact lsq_nonneg _
      bound := fun x y => ⟨wt x * wt y, fun M => (abs_lip_le _ _).trans
        (mul_le_mul (lnorm_act_le _ (hZ M) _) (lnorm_act_le _ (hZ M) _) (lnorm_nonneg _) (wt_nonneg _))⟩ }
  have hq : ∀ M x, Q.q M x x = lsq (act M.2 (Z M) x) := fun M x => lip_self _
  have hq' : ∀ M x, √(Q.q M x x) = lnorm (act M.2 (Z M) x) := fun M x => by rw [hq, lnorm]
  haveI := hcon
  let U : Ultrafilter (Model G) := Ultrafilter.of (late G ⊓ 𝓟 S)
  have hU : (U : Filter (Model G)) ≤ late G ⊓ 𝓟 S := Ultrafilter.of_le _
  have hUl : (U : Filter (Model G)) ≤ late G := hU.trans inf_le_left
  have hUS : ∀ᶠ M in (U : Filter (Model G)), M ∈ S := hU (mem_inf_of_right (mem_principal_self S))
  obtain ⟨H, i1, i2, Φ, v, hΦ, hlim⟩ := Q.exists_limit U (by
    intro g x
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hUl (late_act_mul g x (half_pos hη))] with M hM
    have h1 := hM (ι M) (Z M) (hZ M)
    rw [hq', hq', dist_zero_right, Real.norm_eq_abs, abs_lt]
    have h2 := lnorm_le_add (act M.2 (Z M) (MonoidAlgebra.single g 1 * x)) (lconj (M.2 g) (act M.2 (Z M) x))
    have h3 := lnorm_le_add (lconj (M.2 g) (act M.2 (Z M) x)) (act M.2 (Z M) (MonoidAlgebra.single g 1 * x))
    rw [lnorm_sub_rev] at h3
    rw [lnorm_lconj] at h2 h3
    constructor <;> linarith)
  have hA : Tendsto (fun M => ∑ k, lsq (act M.2 (Z M) (a k))) U (𝓝 (∑ k, ‖Φ (a k) v‖ ^ 2)) :=
    tendsto_finsetSum _ fun k _ => by simpa only [hq] using hlim (a k)
  have hB : Tendsto (fun M => c * ∑ l, lsq (act M.2 (Z M) (b l)) + ε) U (𝓝 (c * ∑ l, ‖Φ (b l) v‖ ^ 2 + ε)) :=
    ((tendsto_finsetSum _ fun l _ => by simpa only [hq] using hlim (b l)).const_mul c).add_const ε
  have h1 := le_of_tendsto_of_tendsto hB hA (hUS.mono fun M hM => (hbad M hM).le)
  have h2 := h H Φ hΦ v
  linarith

end

end LocallyIndicableNonsofic
