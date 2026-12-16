/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/CoInduction/Induced.lean` in the repository
SauersML/group-approximation (commit 00b98d18d).
-/
module

public import BurtonKechris324.Dual
public import BurtonKechris324.Trig

/-!
# Characters on the co-induced space

Let `Δ` act on a countable vector space `A` over `ℤ/2`, let `Γ` be a subgroup and `σ` a choice of
representatives of the cosets. The group `Δ` acts on `TwoDual A`, and so it acts on the space of all
functions `y : Δ/Γ → TwoDual A` by the co-induced action. For a function `k : Δ/Γ → A` with finite
support let `psi σ k y` be the product of `chi (k c) (σ c • y c)` over all cosets `c`.

* `isWalsh_psi`: these functions form a Walsh system for the product measure.
* `psi_coinduced`: the co-induced action permutes them, `δ` maps `psi σ k` to `psi σ (tr δ k)` with
  `tr δ k c = δ • k (δ⁻¹ • c)`. This holds for every choice of representatives.
* `generateFrom_trig`: they generate the measurable sets.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris324

open MeasureTheory

section Permute

variable {Δ A C : Type} [Group Δ] [AddCommGroup A] [DistribMulAction Δ A] [MulAction Δ C]

/-- The action of `Δ` on the functions with finite support: `(tr δ k) c = δ • k (δ⁻¹ • c)`. -/
noncomputable def trFun (δ : Δ) (k : C →₀ A) : C →₀ A :=
  Finsupp.equivMapDomain (MulAction.toPerm δ) (Finsupp.mapRange (fun v => δ • v) (smul_zero δ) k)

theorem trFun_apply (δ : Δ) (k : C →₀ A) (c : C) : trFun δ k c = δ • k (δ⁻¹ • c) := rfl

/-- The same as a permutation. -/
noncomputable def tr (δ : Δ) : Equiv.Perm (C →₀ A) where
  toFun := trFun δ
  invFun := trFun δ⁻¹
  left_inv k := by
    refine Finsupp.ext fun c => ?_
    rw [trFun_apply, trFun_apply, inv_inv, inv_smul_smul, inv_smul_smul]
  right_inv k := by
    refine Finsupp.ext fun c => ?_
    rw [trFun_apply, trFun_apply, inv_inv, smul_inv_smul, smul_inv_smul]

theorem tr_symm_apply (δ : Δ) (k : C →₀ A) (c : C) : (tr δ).symm k c = δ⁻¹ • k (δ • c) := by
  change trFun δ⁻¹ k c = δ⁻¹ • k (δ • c)
  rw [trFun_apply, inv_inv]

end Permute

/-! ### Coordinates -/

/-- A choice of different coordinates preserves the product measure. -/
theorem measurePreserving_reindex {ι κ X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {j : ι → κ} (hj : Function.Injective j) :
    MeasurePreserving (fun (z : κ → X) (i : ι) => z (j i)) (Measure.infinitePi fun _ : κ => μ)
      (Measure.infinitePi fun _ : ι => μ) := by
  classical
  have hm : Measurable fun (z : κ → X) (i : ι) => z (j i) :=
    Measurable.of_eval fun i => measurable_pi_apply (j i)
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have h : (fun (z : κ → X) (i : ι) => z (j i)) ⁻¹' (Set.pi (s : Set ι) t)
      = Set.pi ((s.image j : Finset κ) : Set κ) (Function.extend j t fun _ => Set.univ) := by
    ext z
    constructor
    · intro hz k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hk)
      rw [hj.extend_apply]
      have hz' : ∀ i ∈ (s : Set ι), z (j i) ∈ t i := hz
      exact hz' i hi
    · intro hz i hi
      have h2 := hz (j i) (Finset.mem_coe.mpr (Finset.mem_image_of_mem j (Finset.mem_coe.mp hi)))
      rw [hj.extend_apply] at h2
      exact h2
  have hs : ∀ k ∈ s.image j, MeasurableSet (Function.extend j t (fun _ => Set.univ) k) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    rw [hj.extend_apply]
    exact ht i hi
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i hi =>
      ht i (Finset.mem_coe.mp hi)), h,
    Measure.infinitePi_pi _ hs, Finset.prod_image hj.injOn]
  exact Finset.prod_congr rfl fun i _ => by rw [hj.extend_apply]

/-- Measure preserving maps in all coordinates preserve the product measure. -/
theorem measurePreserving_coordinates {ι X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : ι → X → X} (hf : ∀ i, MeasurePreserving (f i) μ μ) :
    MeasurePreserving (fun (z : ι → X) i => f i (z i)) (Measure.infinitePi fun _ : ι => μ)
      (Measure.infinitePi fun _ : ι => μ) := by
  refine ⟨Measurable.of_eval fun i => (hf i).measurable.comp (measurable_pi_apply i), ?_⟩
  rw [Measure.infinitePi_map_pi _ fun i => (hf i).measurable]
  exact congrArg Measure.infinitePi (funext fun i => (hf i).map_eq)

/-! ### The co-induced action -/

section Coind

variable {Δ X : Type} [Group Δ] [MulAction Δ X] {Γ : Subgroup Δ} {σ : Δ ⧸ Γ → Δ}

/-- The action that is co-induced from the restriction to `Γ` of an action of the whole group. -/
abbrev coind (hσ : IsSection Γ σ) (δ : Δ) (y : Δ ⧸ Γ → X) : Δ ⧸ Γ → X :=
  coinduced (X := X) hσ δ y

theorem coinduced_apply (hσ : IsSection Γ σ) (δ : Δ) (y : Δ ⧸ Γ → X) (c : Δ ⧸ Γ) :
    coind hσ δ y c = ((σ c)⁻¹ * (δ * σ (δ⁻¹ • c))) • y (δ⁻¹ • c) :=
  Subgroup.mk_smul _ _ _

theorem coinduced_spec (hσ : IsSection Γ σ) (δ : Δ) (y : Δ ⧸ Γ → X) (c : Δ ⧸ Γ) :
    σ c • coind hσ δ y c = δ • σ (δ⁻¹ • c) • y (δ⁻¹ • c) := by
  rw [coinduced_apply, smul_smul, mul_inv_cancel_left, mul_smul]

theorem coinduced_one (hσ : IsSection Γ σ) (y : Δ ⧸ Γ → X) : coind hσ 1 y = y := by
  funext c
  refine smul_left_cancel (σ c) ?_
  rw [coinduced_spec, inv_one, one_smul, one_smul]

theorem coinduced_mul (hσ : IsSection Γ σ) (g h : Δ) (y : Δ ⧸ Γ → X) :
    coind hσ (g * h) y = coind hσ g (coind hσ h y) := by
  funext c
  refine smul_left_cancel (σ c) ?_
  rw [coinduced_spec, coinduced_spec, coinduced_spec, mul_inv_rev, mul_smul, mul_smul]

theorem coinduced_inv (hσ : IsSection Γ σ) (δ : Δ) (y : Δ ⧸ Γ → X) :
    coind hσ δ⁻¹ (coind hσ δ y) = y := by
  rw [← coinduced_mul, inv_mul_cancel, coinduced_one]

theorem coinduced_inv' (hσ : IsSection Γ σ) (δ : Δ) (y : Δ ⧸ Γ → X) :
    coind hσ δ (coind hσ δ⁻¹ y) = y := by
  rw [← coinduced_mul, mul_inv_cancel, coinduced_one]

end Coind

section Induced

variable {Δ A : Type} [Group Δ] [AddCommGroup A] [DistribMulAction Δ A] {Γ : Subgroup Δ}
  {σ : Δ ⧸ Γ → Δ}

theorem measurePreserving_coinduced [Countable A] (hσ : IsSection Γ σ) (δ : Δ) :
    MeasurePreserving (coind (X := TwoDual A) hσ δ) (Measure.infinitePi fun _ => haar A)
      (Measure.infinitePi fun _ => haar A) := by
  have h1 := measurePreserving_reindex (haar A)
    (MulAction.injective (β := Δ ⧸ Γ) δ⁻¹)
  have h2 := measurePreserving_coordinates (haar A) (ι := Δ ⧸ Γ)
    (f := fun c x => ((σ c)⁻¹ * (δ * σ (δ⁻¹ • c))) • x)
    fun c => measurePreserving_act ((σ c)⁻¹ * (δ * σ (δ⁻¹ • c)))
  have h3 : coind (X := TwoDual A) hσ δ
      = fun y c => ((σ c)⁻¹ * (δ * σ (δ⁻¹ • c))) • y (δ⁻¹ • c) :=
    funext fun y => funext fun c => coinduced_apply hσ δ y c
  rw [h3]
  exact h2.comp h1

/-! ### Characters -/

/-- The character of the co-induced space that belongs to `k : Δ/Γ → A`. -/
noncomputable def psi (σ : Δ ⧸ Γ → Δ) (k : Δ ⧸ Γ →₀ A) (y : Δ ⧸ Γ → TwoDual A) : ℝ :=
  k.prod fun c v => chi v (σ c • y c)

theorem psi_coinduced (hσ : IsSection Γ σ) (δ : Δ) (k : Δ ⧸ Γ →₀ A) (y : Δ ⧸ Γ → TwoDual A) :
    psi σ k (coind hσ δ⁻¹ y) = psi σ (tr δ k) y := by
  have h1 : psi σ (tr δ k) y = k.prod fun c v => chi (δ • v) (σ (δ • c) • y (δ • c)) := by
    change (Finsupp.equivMapDomain (MulAction.toPerm δ)
      (Finsupp.mapRange (fun v => δ • v) (smul_zero δ) k)).prod (fun c v => chi v (σ c • y c)) = _
    exact (Finsupp.prod_equivMapDomain (MulAction.toPerm δ) _ _).trans
      (Finsupp.prod_mapRange_index (h := fun c v => chi v (σ (δ • c) • y (δ • c)))
        fun c => chi_zero_left _)
  have h2 : ∀ c, chi (k c) (σ c • coind hσ δ⁻¹ y c) = chi (δ • k c) (σ (δ • c) • y (δ • c)) := by
    intro c
    rw [coinduced_spec, chi_smul, inv_inv]
  rw [h1]
  exact Finset.prod_congr rfl fun c _ => h2 c

theorem psi_add (σ : Δ ⧸ Γ → Δ) (k l : Δ ⧸ Γ →₀ A) (y : Δ ⧸ Γ → TwoDual A) :
    psi σ (k + l) y = psi σ k y * psi σ l y := by
  unfold psi
  exact Finsupp.prod_add_index' (h := fun c v => chi v (σ c • y c)) (fun c => chi_zero_left _)
    fun c v w => chi_add_left v w _

theorem measurable_psi [Countable A] (σ : Δ ⧸ Γ → Δ) (k : Δ ⧸ Γ →₀ A) : Measurable (psi σ k) := by
  have h : psi σ k = fun y => ∏ c ∈ k.support, chi (k c) (σ c • y c) := rfl
  rw [h]
  exact Finset.measurable_fun_prod _ fun c _ => (measurable_chi (k c)).comp
    ((measurePreserving_act (σ c)).measurable.comp (measurable_pi_apply c))

theorem isWalsh_psi [Module (ZMod 2) A] [Countable A] (σ : Δ ⧸ Γ → Δ) :
    IsWalsh (Measure.infinitePi fun _ : Δ ⧸ Γ => haar A) (psi σ) where
  measurable := measurable_psi σ
  map_zero _ := Finsupp.prod_zero_index
  map_add := psi_add σ
  add_self k := by
    refine Finsupp.ext fun c => ?_
    exact ZModModule.add_self (k c)
  integral_eq k hk := by
    classical
    obtain ⟨c₀, hc₀⟩ := Finsupp.support_nonempty_iff.mpr hk
    obtain ⟨x₀, hx₀⟩ := exists_dual (Finsupp.mem_support_iff.mp hc₀)
    obtain ⟨z, hz⟩ : ∃ z : Δ ⧸ Γ → TwoDual A, z = fun c => if c = c₀ then (σ c)⁻¹ • x₀ else 0 :=
      ⟨_, rfl⟩
    have hz₀ : z c₀ = (σ c₀)⁻¹ • x₀ := (congrFun hz c₀).trans (ite_eq_left rfl)
    have hz₁ : ∀ c, c ≠ c₀ → z c = 0 := fun c hc => (congrFun hz c).trans (ite_eq_right hc)
    have hmp : MeasurePreserving (fun (y : Δ ⧸ Γ → TwoDual A) c => z c + y c)
        (Measure.infinitePi fun _ : Δ ⧸ Γ => haar A) (Measure.infinitePi fun _ => haar A) :=
      measurePreserving_coordinates (haar A) (f := fun c x => z c + x)
        fun c => measurePreserving_add_left (haar A) (z c)
    have hz1 : ∏ c ∈ k.support, chi (k c) (σ c • z c) = -1 := by
      rw [Finset.prod_eq_single c₀]
      · rw [hz₀, smul_inv_smul]
        exact (congrArg sgn hx₀).trans sgn_one
      · intro c _ hc
        rw [hz₁ c hc, TwoDual.smul_zero, chi_zero_right]
      · intro h
        exact absurd hc₀ h
    have h1 : ∀ y : Δ ⧸ Γ → TwoDual A, psi σ k (fun c => z c + y c) = -psi σ k y := by
      intro y
      have h2 : psi σ k (fun c => z c + y c)
          = (∏ c ∈ k.support, chi (k c) (σ c • z c)) * psi σ k y := by
        change ∏ c ∈ k.support, chi (k c) (σ c • (z c + y c))
          = (∏ c ∈ k.support, chi (k c) (σ c • z c)) * ∏ c ∈ k.support, chi (k c) (σ c • y c)
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun c _ => by rw [TwoDual.smul_add, chi_add_right]
      rw [h2, hz1, neg_one_mul]
    have h3 : ∫ y, psi σ k y ∂(Measure.infinitePi fun _ : Δ ⧸ Γ => haar A)
        = ∫ y, psi σ k (fun c => z c + y c) ∂(Measure.infinitePi fun _ : Δ ⧸ Γ => haar A) := by
      have h4 := integral_map (μ := Measure.infinitePi fun _ : Δ ⧸ Γ => haar A)
        hmp.measurable.aemeasurable
        (f := psi σ k) (measurable_psi σ k).aestronglyMeasurable
      rw [hmp.map_eq] at h4
      exact h4
    rw [integral_congr_ae (ae_of_all _ h1), integral_neg] at h3
    linarith

/-- The sets with a finite sum of characters as indicator generate the measurable sets. -/
theorem generateFrom_trig [Module (ZMod 2) A] [Countable A] (σ : Δ ⧸ Γ → Δ) :
    (MeasurableSpace.pi : MeasurableSpace (Δ ⧸ Γ → TwoDual A))
      = MeasurableSpace.generateFrom {S | IsTrig (psi σ) S} := by
  have hw := isWalsh_psi (A := A) σ
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun S hS => IsTrig.measurableSet hw hS)
  have htrig : ∀ k, IsTrig (psi σ) {y : Δ ⧸ Γ → TwoDual A | psi σ k y = 1} := isTrig_character hw
  obtain ⟨m, hm⟩ : ∃ m : MeasurableSpace (Δ ⧸ Γ → TwoDual A),
      m = MeasurableSpace.generateFrom {S | IsTrig (psi σ) S} := ⟨_, rfl⟩
  rw [← hm]
  -- the coordinates
  have hZ : ∀ (c : Δ ⧸ Γ) (v : A), MeasurableSet[m] {y : Δ ⧸ Γ → TwoDual A | (y c).1 v = 0} := by
    intro c v
    have h1 : {y : Δ ⧸ Γ → TwoDual A | (y c).1 v = 0}
        = {y | psi σ (Finsupp.single c (σ c • v)) y = 1} := by
      ext y
      have h2 : psi σ (Finsupp.single c (σ c • v)) y = sgn ((y c).1 v) := by
        have h3 : psi σ (Finsupp.single c (σ c • v)) y = chi (σ c • v) (σ c • y c) :=
          Finsupp.prod_single_index (chi_zero_left _)
        rw [h3, chi_smul, inv_smul_smul]
        rfl
      change (y c).1 v = 0 ↔ psi σ (Finsupp.single c (σ c • v)) y = 1
      rw [h2]
      exact (sgn_eq_one_iff _).symm
    rw [h1, hm]
    exact MeasurableSpace.measurableSet_generateFrom (htrig _)
  have hcoord : ∀ (c : Δ ⧸ Γ) (v : A),
      @Measurable _ _ m _ (fun y : Δ ⧸ Γ → TwoDual A => (y c).1 v) := by
    intro c v T _
    by_cases h0 : (0 : ZMod 2) ∈ T
    · by_cases h1 : (1 : ZMod 2) ∈ T
      · have h2 : (fun y : Δ ⧸ Γ → TwoDual A => (y c).1 v) ⁻¹' T = Set.univ := by
          refine Set.eq_univ_of_forall fun y => ?_
          change (y c).1 v ∈ T
          rcases two_cases ((y c).1 v) with h | h
          · rw [h]
            exact h0
          · rw [h]
            exact h1
        rw [h2]
        exact @MeasurableSet.univ _ m
      · have h2 : (fun y : Δ ⧸ Γ → TwoDual A => (y c).1 v) ⁻¹' T
            = {y : Δ ⧸ Γ → TwoDual A | (y c).1 v = 0} := by
          ext y
          change (y c).1 v ∈ T ↔ (y c).1 v = 0
          rcases two_cases ((y c).1 v) with h | h
          · rw [h]
            exact ⟨fun _ => rfl, fun _ => h0⟩
          · rw [h]
            exact ⟨fun h3 => absurd h3 h1, fun h3 => absurd h3 (by decide)⟩
        rw [h2]
        exact hZ c v
    · by_cases h1 : (1 : ZMod 2) ∈ T
      · have h2 : (fun y : Δ ⧸ Γ → TwoDual A => (y c).1 v) ⁻¹' T
            = {y : Δ ⧸ Γ → TwoDual A | (y c).1 v = 0}ᶜ := by
          ext y
          change (y c).1 v ∈ T ↔ ¬(y c).1 v = 0
          rcases two_cases ((y c).1 v) with h | h
          · rw [h]
            exact ⟨fun h3 => absurd h3 h0, fun h3 => absurd rfl h3⟩
          · rw [h]
            exact ⟨fun _ => by decide, fun _ => h1⟩
        rw [h2]
        exact @MeasurableSet.compl _ _ m (hZ c v)
      · have h2 : (fun y : Δ ⧸ Γ → TwoDual A => (y c).1 v) ⁻¹' T = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun y hy => ?_
          have h3 : (y c).1 v ∈ T := hy
          rcases two_cases ((y c).1 v) with h | h
          · rw [h] at h3
            exact h0 h3
          · rw [h] at h3
            exact h1 h3
        rw [h2]
        exact @MeasurableSet.empty _ m
  refine iSup_le fun c => ?_
  rintro S ⟨T, ⟨U, hU, rfl⟩, rfl⟩
  have h1 : @Measurable _ _ m _ (fun y : Δ ⧸ Γ → TwoDual A => (y c).1) :=
    @Measurable.of_eval _ _ _ m _ _ fun v => hcoord c v
  exact h1 hU

end Induced

end BurtonKechris324
