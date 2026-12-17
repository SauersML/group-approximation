/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JewettKriegerFreeGroups.Generators
public import JewettKriegerFreeGroups.Links

/-!
# The action of the free group: ergodic, essentially free, close to matrices on far levels

The free group with the generators `0, 1, 2, ...` acts on the space. The generator `0` acts by the
links between the levels, followed by the matrix `gen 0 = (1 0; 3 1)` on each level. Every other
generator `n` acts on each level by its matrix `gen n`; in particular `gen 1 = (10 33; 3 10)`.

* `measurePreserving_action`: the action preserves the measure.
* `tendsto_lam_dev`: for every element `g` of the free group, the part of the level `n` where `g`
  does not act as its matrix has a measure that tends to zero.
* `essentiallyFree_action`: the action is essentially free.
* `null_or_conull_of_invariant`: a set that is invariant under the generators `0` and `1` is null or
  has a null complement.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped symmDiff ENNReal

noncomputable section

namespace JewettKriegerFreeGroups

/-! ### Matrices on each level -/

/-- A matrix acts on each level. -/
def levelwise (M : SL2Z) (x : Space) : Space := (x.1, act M x.2)

theorem levelwise_inv_left (M : SL2Z) (x : Space) : levelwise M⁻¹ (levelwise M x) = x :=
  Prod.ext rfl (act_inv_act M x.2)

theorem levelwise_inv_right (M : SL2Z) (x : Space) : levelwise M (levelwise M⁻¹ x) = x :=
  Prod.ext rfl (act_act_inv M x.2)

theorem measurable_levelwise (M : SL2Z) : Measurable (levelwise M) :=
  measurable_fst.prodMk ((measurable_act M).comp measurable_snd)

theorem measurePreserving_levelwise (M : SL2Z) : MeasurePreserving (levelwise M) mu mu := by
  refine ⟨measurable_levelwise M, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply (measurable_levelwise M) hS, mu_apply (measurable_levelwise M hS),
    mu_apply hS]
  refine tsum_congr fun n => ?_
  have h : lam (lev n (levelwise M ⁻¹' S)) = lam (lev n S) :=
    (measurePreserving_act M).measure_preimage (measurableSet_lev n hS).nullMeasurableSet
  rw [h]

/-! ### The action -/

/-- A matrix acts on each level, as a permutation of the space. -/
def permLevel (M : SL2Z) : Equiv.Perm Space :=
  ⟨levelwise M, levelwise M⁻¹, levelwise_inv_left M, levelwise_inv_right M⟩

/-- The links, followed by a matrix on each level, as a permutation of the space. -/
def permLink (M : SL2Z) : Equiv.Perm Space :=
  ⟨fun x => levelwise M (link x), fun x => link (levelwise M⁻¹ x),
    fun x => by
      change link (levelwise M⁻¹ (levelwise M (link x))) = x
      rw [levelwise_inv_left, link_link],
    fun x => by
      change levelwise M (link (link (levelwise M⁻¹ x))) = x
      rw [link_link, levelwise_inv_right]⟩

/-- The permutations of the generators: the generator `0` uses the links, the others do not. -/
def perms : ℕ → Equiv.Perm Space
  | 0 => permLink (gen 0)
  | n + 1 => permLevel (gen (n + 1))

/-- The action as a homomorphism to the permutations of the space. -/
def tau : FN →* Equiv.Perm Space := FreeGroup.lift perms

/-- **The action of the free group.** -/
instance spaceAction : MulAction FN Space where
  smul g x := tau g x
  one_smul x := by
    change tau 1 x = x
    rw [map_one]
    rfl
  mul_smul g h x := by
    change tau (g * h) x = tau g (tau h x)
    rw [map_mul]
    rfl

theorem tau_of (n : ℕ) : tau (FreeGroup.of n) = perms n := FreeGroup.lift_apply_of

theorem of_zero_smul (x : Space) : (FreeGroup.of 0 : FN) • x = levelwise (gen 0) (link x) :=
  DFunLike.congr_fun (tau_of 0) x

theorem of_succ_smul (n : ℕ) (x : Space) :
    (FreeGroup.of (n + 1) : FN) • x = levelwise (gen (n + 1)) x :=
  DFunLike.congr_fun (tau_of (n + 1)) x

theorem of_one_smul (x : Space) : (FreeGroup.of 1 : FN) • x = levelwise (gen 1) x :=
  of_succ_smul 0 x

/-- **The action preserves the measure.** -/
theorem measurePreserving_action (g : FN) : MeasurePreserving (fun x : Space => g • x) mu mu := by
  refine measurePreserving_of_generators (S := ℕ) (fun n => ?_) g
  cases n with
  | zero =>
    have e : (fun x : Space => (FreeGroup.of 0 : FN) • x) = levelwise (gen 0) ∘ link :=
      funext of_zero_smul
    have e' : (fun x : Space => (FreeGroup.of 0 : FN)⁻¹ • x) = link ∘ levelwise (gen 0)⁻¹ := by
      refine funext fun x => inv_smul_eq_iff.mpr ?_
      rw [of_zero_smul, Function.comp_apply, link_link, levelwise_inv_right]
    rw [e, e']
    exact ⟨(measurePreserving_levelwise _).comp measurePreserving_link,
      measurePreserving_link.comp (measurePreserving_levelwise _)⟩
  | succ n =>
    have e : (fun x : Space => (FreeGroup.of (n + 1) : FN) • x) = levelwise (gen (n + 1)) :=
      funext (of_succ_smul n)
    have e' : (fun x : Space => (FreeGroup.of (n + 1) : FN)⁻¹ • x) = levelwise (gen (n + 1))⁻¹ :=
      funext fun _ => inv_smul_eq_iff.mpr (by rw [of_succ_smul, levelwise_inv_right])
    rw [e, e']
    exact ⟨measurePreserving_levelwise _, measurePreserving_levelwise _⟩

instance : MeasurableConstSMul FN Space := ⟨fun g => (measurePreserving_action g).measurable⟩

instance : SMulInvariantMeasure FN Space mu :=
  ⟨fun g _ hs => (measurePreserving_action g).measure_preimage hs.nullMeasurableSet⟩

/-! ### The action is close to the matrices on far levels -/

/-- The points of the level `n` where `g` does not act as its matrix. -/
def dev (g : FN) (n : ℕ) : Set Torus := {z | g • ((n, z) : Space) ≠ (n, act (rho g) z)}

theorem smul_eq_of_notMem_dev {g : FN} {n : ℕ} {z : Torus} (h : z ∉ dev g n) :
    g • ((n, z) : Space) = (n, act (rho g) z) := not_not.mp h

/-- Comparison of sequences that tend to zero. -/
theorem tendsto_zero_of_le {f h : ℕ → ℝ≥0∞} (hh : Tendsto h atTop (𝓝 0)) (hfh : ∀ n, f n ≤ h n) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le) hfh

theorem dev_succ (k n : ℕ) : dev (FreeGroup.of (k + 1)) n = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => hz ?_
  rw [rho_of]
  exact of_succ_smul k (n, z)

theorem dev_zero_subset (n : ℕ) : dev (FreeGroup.of 0) n ⊆ arc n ∪ lev n down := by
  intro z hz
  by_contra hcon
  have h1 : ((n, z) : Space) ∉ up := fun h => hcon (Or.inl h.1)
  have h2 : ((n, z) : Space) ∉ down := fun h => hcon (Or.inr h)
  refine hz ?_
  rw [rho_of]
  exact (of_zero_smul (n, z)).trans (congrArg (levelwise (gen 0)) (link_fix h1 h2))

theorem dev_inv_subset (g : FN) (n : ℕ) : dev g⁻¹ n ⊆ act (rho g⁻¹) ⁻¹' dev g n := by
  intro z hz
  by_contra hcon
  have h1 : g • ((n, act (rho g⁻¹) z) : Space) = (n, act (rho g) (act (rho g⁻¹) z)) :=
    smul_eq_of_notMem_dev hcon
  have h2 : act (rho g) (act (rho g⁻¹) z) = z := by
    rw [← act_mul, ← map_mul, mul_inv_cancel, map_one, act_one]
  rw [h2] at h1
  exact hz (inv_smul_eq_iff.mpr h1.symm)

theorem dev_mul_subset (g h : FN) (n : ℕ) :
    dev (g * h) n ⊆ dev h n ∪ act (rho h) ⁻¹' dev g n := by
  intro z hz
  by_contra hcon
  have h1 : h • ((n, z) : Space) = (n, act (rho h) z) :=
    smul_eq_of_notMem_dev fun h' => hcon (Or.inl h')
  have h2 : g • ((n, act (rho h) z) : Space) = (n, act (rho g) (act (rho h) z)) :=
    smul_eq_of_notMem_dev fun h' => hcon (Or.inr h')
  refine hz ?_
  rw [mul_smul, h1, h2, map_mul, act_mul]

/-- **On far levels the action is close to the matrices.** -/
theorem tendsto_lam_dev : ∀ g : FN, Tendsto (fun n => lam (dev g n)) atTop (𝓝 0) := by
  refine freeGroup_induction ?_ (fun k => ?_) ?_ ?_
  · have e : ∀ n, dev 1 n = ∅ := fun _ => Set.eq_empty_of_forall_notMem fun _ hz =>
      hz (by rw [one_smul, map_one, act_one])
    simp only [e, measure_empty]
    exact tendsto_const_nhds
  · cases k with
    | zero =>
      have h1 : Tendsto (fun n => lam (lev n down)) atTop (𝓝 0) := by
        refine (tendsto_add_atTop_iff_nat 1).mp ?_
        simp only [lev_down_succ]
        exact tendsto_lam_arc
      have h2 : Tendsto (fun n => lam (arc n) + lam (lev n down)) atTop (𝓝 0) := by
        have h3 := tendsto_lam_arc.add h1
        rw [add_zero] at h3
        exact h3
      exact tendsto_zero_of_le h2 fun n => (measure_mono (dev_zero_subset n)).trans
        (measure_union_le _ _)
    | succ k =>
      simp only [dev_succ, measure_empty]
      exact tendsto_const_nhds
  · intro g hg
    exact tendsto_zero_of_le hg fun n => (measure_mono (dev_inv_subset g n)).trans
      ((measurePreserving_act _).measure_preimage_le _)
  · intro g h hg hh
    have h2 : Tendsto (fun n => lam (dev h n) + lam (dev g n)) atTop (𝓝 0) := by
      have h3 := hh.add hg
      rw [add_zero] at h3
      exact h3
    exact tendsto_zero_of_le h2 fun n => ((measure_mono (dev_mul_subset g h n)).trans
      (measure_union_le _ _)).trans
        (add_le_add le_rfl ((measurePreserving_act _).measure_preimage_le _))

/-! ### Freeness -/

/-- The second factor of `act M z` depends only on the second factor of `z`. -/
theorem act_second {M : SL2Z} {z w : Torus} (h : ∀ i : Fin 2, z (i, 1) = w (i, 1)) (i : Fin 2) :
    act M z (i, 1) = act M w (i, 1) := by
  change M.1 i 0 • z (0, 1) + M.1 i 1 • z (1, 1) = M.1 i 0 • w (0, 1) + M.1 i 1 • w (1, 1)
  rw [h 0, h 1]

/-- On the second factor of the torus every element acts exactly as its matrix. -/
theorem smul_second : ∀ (g : FN) (x : Space) (i : Fin 2),
    (g • x).2 (i, 1) = act (rho g) x.2 (i, 1) := by
  refine freeGroup_induction ?_ (fun k => ?_) ?_ ?_
  · intro x i
    rw [one_smul, map_one, act_one]
  · intro x i
    rw [rho_of]
    cases k with
    | zero =>
      rw [of_zero_smul]
      exact act_second (link_second x) i
    | succ k => exact congrArg (fun y : Space => y.2 (i, 1)) (of_succ_smul k x)
  · intro g hg x i
    have h : ∀ i : Fin 2, x.2 (i, 1) = act (rho g) (g⁻¹ • x).2 (i, 1) := by
      intro i
      have h1 := hg (g⁻¹ • x) i
      rw [smul_inv_smul] at h1
      exact h1
    have h2 := act_second (M := rho g⁻¹) h i
    rw [← act_mul, ← map_mul, inv_mul_cancel, map_one, act_one] at h2
    exact h2.symm
  · intro g h hg hh x i
    rw [mul_smul, hg, act_second (hh x) i, ← act_mul, ← map_mul]

/-- **The action is essentially free.** -/
theorem essentiallyFree_action : EssentiallyFree FN mu := by
  intro g hg
  have hM : rho g ≠ 1 := fun h => hg (rho_injective (h.trans (map_one rho).symm))
  have hm : MeasurableSet {z : Torus | ∀ i : Fin 2, act (rho g) z (i, 1) = z (i, 1)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_eq_fun
      ((measurable_pi_apply _).comp (measurable_act _)) (measurable_pi_apply _)
  have hS : MeasurableSet {x : Space | ∀ i : Fin 2, act (rho g) x.2 (i, 1) = x.2 (i, 1)} :=
    measurable_snd hm
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) ((mu_eq_zero_iff hS).mpr fun _ => null_fixed hM)
  intro i
  have h : g • x = x := not_not.mp hx
  have h1 := smul_second g x i
  rw [h] at h1
  exact h1.symm

/-! ### Ergodicity -/

/-- An invariant set cannot be conull in one level and null in the next one, because the links
move a set of positive measure from one level to the other. -/
theorem levels_alike {s : Set Space} (hs : MeasurableSet s)
    (hinv : mu (((fun x : Space => (FreeGroup.of 0 : FN) • x) ⁻¹' s) ∆ s) = 0) (n : ℕ)
    (h0 : lam (lev n s)ᶜ = 0) (h1 : lam (lev (n + 1) s) = 0) : False := by
  have hB : MeasurableSet ((fun x : Space => (FreeGroup.of 0 : FN) • x) ⁻¹' s) :=
    (measurePreserving_action _).measurable hs
  have h2 := (mu_eq_zero_iff (hB.symmDiff hs)).mp hinv n
  have hL := measurableSet_lev (n + 1) hs
  have h3 : lam (dbl ⁻¹' (act (gen 0) ⁻¹' lev (n + 1) s)) = 0 := by
    rw [measurePreserving_dbl.measure_preimage (measurable_act _ hL).nullMeasurableSet,
      (measurePreserving_act _).measure_preimage hL.nullMeasurableSet, h1]
  have h4 : lam (low ∩ dbl ⁻¹' arc n) = 0 := by
    refine measure_mono_null ?_ (measure_union_null h0 (measure_union_null h2 h3))
    rintro z ⟨hl, hz⟩
    have hz' : z ∈ arc n := dbl_mem_arc.mp hz
    have e : (FreeGroup.of 0 : FN) • ((n, z) : Space) = (n + 1, act (gen 0) (dbl z)) :=
      (of_zero_smul (n, z)).trans (congrArg (levelwise (gen 0)) (link_up hz' hl))
    by_cases h5 : ((n, z) : Space) ∈ s
    · by_cases h6 : (FreeGroup.of 0 : FN) • ((n, z) : Space) ∈ s
      · refine Or.inr (Or.inr ?_)
        change ((n + 1, act (gen 0) (dbl z)) : Space) ∈ s
        rw [← e]
        exact h6
      · exact Or.inr (Or.inl (Or.inr ⟨h5, h6⟩))
    · exact Or.inl h5
  rw [lam_low_inter (measurableSet_arc n)] at h4
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) (lam_arc_ne_zero n) h4

/-- **The action is ergodic**, and only the generators `0` and `1` are needed for this. -/
theorem null_or_conull_of_invariant {s : Set Space} (hs : MeasurableSet s)
    (h1 : (fun x : Space => (FreeGroup.of 1 : FN) • x) ⁻¹' s =ᵐ[mu] s)
    (h0 : (fun x : Space => (FreeGroup.of 0 : FN) • x) ⁻¹' s =ᵐ[mu] s) :
    EventuallyEmptyOrUniv s (ae mu) := by
  have hA : ∀ n, lam (lev n s) = 0 ∨ lam (lev n s)ᶜ = 0 := by
    intro n
    refine null_or_conull (measurableSet_lev n hs) ?_
    have e : (fun x : Space => (FreeGroup.of 1 : FN) • x) = levelwise (gen 1) :=
      funext of_one_smul
    have h2 : mu ((levelwise (gen 1) ⁻¹' s) ∆ s) = 0 := by
      rw [← e]
      exact measure_symmDiff_eq_zero_iff.mpr h1
    exact (mu_eq_zero_iff ((measurable_levelwise _ hs).symmDiff hs)).mp h2 n
  have hB : mu (((fun x : Space => (FreeGroup.of 0 : FN) • x) ⁻¹' s) ∆ s) = 0 :=
    measure_symmDiff_eq_zero_iff.mpr h0
  have hB' : mu (((fun x : Space => (FreeGroup.of 0 : FN) • x) ⁻¹' sᶜ) ∆ sᶜ) = 0 := by
    rw [Set.preimage_compl, compl_symmDiff_compl]
    exact hB
  rw [eventuallyEmptyOrUniv_iff]
  rcases hA 0 with h2 | h2
  · right
    have hall : ∀ n, lam (lev n s) = 0 := by
      intro n
      induction n with
      | zero => exact h2
      | succ n ih =>
        rcases hA (n + 1) with h | h
        · exact h
        · have e : (lev n sᶜ)ᶜ = lev n s := compl_compl (lev n s)
          exact (levels_alike hs.compl hB' n (by rw [e, ih]) h).elim
    exact measure_eq_zero_iff_ae_notMem.mp ((mu_eq_zero_iff hs).mpr hall)
  · left
    have hall : ∀ n, lam (lev n sᶜ) = 0 := by
      intro n
      induction n with
      | zero => exact h2
      | succ n ih =>
        rcases hA (n + 1) with h | h
        · exact (levels_alike hs hB n ih h).elim
        · exact h
    exact ae_iff.mpr ((mu_eq_zero_iff hs.compl).mpr hall)

end JewettKriegerFreeGroups
