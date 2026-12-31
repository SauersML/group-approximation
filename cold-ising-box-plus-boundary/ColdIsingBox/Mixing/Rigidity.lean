/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.CylinderHeights
public import ColdIsingBox.Ising.Frame.Region
public import ColdIsingBox.Ising.Spins
public import ColdIsingBox.Mixing.Barrier

/-!
# Paths of one spin do not cross a flat interface

In a box over a base `Q`, with plus outside from the height `0` on and minus below:

* `spins_of_reach`: along a path of equal spins from outside the box, the spins are those of the
  interface alone.
* `reach_le_chance`: so a deep path is at most as likely as an interface that leaves a slab.
* `exists_reach_small`: by the rigidity of the interface (R. L. Dobrushin), this is at most
  `M L' ^ k exp (-L / 8)`.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open Contours (Site Bond Escapes NoBubble Far bd spins bdry near)
open Bubbles (prob farSets massOf)
open ColdIsing.Frame (cylinder flatInterfaces InSlab chance Sizes)
open ColdIsing.Stages ColdIsing.Spins

namespace ColdIsing.Mixing

noncomputable section

variable {k : ℕ}

/-- Plus from the height `h` on, minus below. -/
def flatB (h : ℤ) (x : Site (k + 1)) : Bool :=
  decide (h ≤ x 0)

theorem signs_flatB : signs (flatB (k := k) 0) = Frame.ground k := by
  funext x
  unfold signs flatB Frame.ground
  by_cases h : x 0 < 0
  · have h' : ¬ (0 : ℤ) ≤ x 0 := not_le.2 h
    simp [h, h']
  · have h' : (0 : ℤ) ≤ x 0 := not_lt.1 h
    simp [h, h']

theorem mem_cylinder' {Q : Finset (Site k)} {p q : ℕ} {x : Site (k + 1)} :
    x ∈ cylinder Q p q ↔ (-(p : ℤ) ≤ x 0 ∧ x 0 < (q : ℤ)) ∧ Fin.tail x ∈ Q := by
  unfold cylinder
  rw [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_product, mem_Ico] at hy
    exact ⟨hy.1, by rw [Fin.tail_cons]; exact hy.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(x 0, Fin.tail x), mem_product.2 ⟨mem_Ico.2 h1, h2⟩, Fin.cons_self_tail x⟩

/-- Lines lead away from a box. -/
theorem escapes_cyl {Q : Finset (Site k)} (hQ : Escapes (0 : Site k → ZMod 2) Q) (p q : ℕ) :
    Escapes (Frame.ground k) (cylinder Q p q) := by
  intro x hx
  by_cases hQx : Fin.tail x ∈ Q
  · have h0 : ¬(-(p : ℤ) ≤ x 0 ∧ x 0 < (q : ℤ)) := fun h ↦ hx (mem_cylinder'.2 ⟨h, hQx⟩)
    have key : ∀ t : ℤ, ¬(-(p : ℤ) ≤ x 0 + t ∧ x 0 + t < (q : ℤ)) → (x 0 + t < 0 ↔ x 0 < 0) →
        x + (Pi.single 0 t : Site (k + 1)) ∉ cylinder Q p q ∧
          Frame.ground k (x + (Pi.single 0 t : Site (k + 1))) = Frame.ground k x := by
      intro t ht hs
      have e : (x + (Pi.single 0 t : Site (k + 1))) 0 = x 0 + t := by
        rw [Pi.add_apply, Pi.single_eq_same]
      refine ⟨fun h ↦ ht (e ▸ (mem_cylinder'.1 h).1), ?_⟩
      unfold Frame.ground
      rw [e]
      exact if_congr hs rfl rfl
    refine ⟨0, ?_⟩
    by_cases h : x 0 < 0
    · exact Or.inr fun t ↦ key _ (by omega) (by omega)
    · exact Or.inl fun t ↦ key _ (by omega) (by omega)
  · obtain ⟨i, hi⟩ := hQ _ hQx
    have key : ∀ t : ℤ, Fin.tail x + (Pi.single i t : Site k) ∉ Q →
        x + (Pi.single i.succ t : Site (k + 1)) ∉ cylinder Q p q ∧
          Frame.ground k (x + (Pi.single i.succ t : Site (k + 1))) = Frame.ground k x := by
      intro t ht
      have e0 : (x + (Pi.single i.succ t : Site (k + 1))) 0 = x 0 := by
        rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, add_zero]
      have et : Fin.tail (x + (Pi.single i.succ t : Site (k + 1))) =
          Fin.tail x + (Pi.single i t : Site k) := by
        funext j
        change x j.succ + (Pi.single i.succ t : Site (k + 1)) j.succ =
          x j.succ + (Pi.single i t : Site k) j
        by_cases h : j = i
        · rw [h, Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' ↦ h (Fin.succ_injective _ h')]
      refine ⟨fun h ↦ ht (et ▸ (mem_cylinder'.1 h).2), ?_⟩
      unfold Frame.ground
      rw [e0]
    refine ⟨i.succ, ?_⟩
    rcases hi with hi | hi
    · exact Or.inl fun t ↦ key _ (hi t).1
    · exact Or.inr fun t ↦ key _ (hi t).1

/-- The spins of the set `W`, as plus and minus. -/
def plusOf (W : Finset (Site (k + 1))) (x : Site (k + 1)) : Bool :=
  decide (spins (Frame.ground k) W x = 0)

theorem two_vals : ∀ a b : ZMod 2, decide (a = 0) = decide (b = 0) → a = b := by decide

theorem add_eq_of : ∀ a b c d : ZMod 2, a + b + (c + d) = 0 → b + d = 0 → a + c = 0 := by
  decide

/-- **Along a path of equal spins the bubbles are not entered.** -/
theorem spins_of_reach (hk : 1 ≤ k) {D U V : Finset (Site (k + 1))} (hU : U ⊆ D) (hV : V ⊆ D)
    (hfar : Far (bd (spins (Frame.ground k) U)) (bdry V)) {val : Bool} {x : Site (k + 1)}
    (h : Reach (plusOf (symmDiff U V)) D val x) :
    Contours.ind V x = 0 ∧ plusOf U x = val := by
  have hsp : ∀ y, spins (Frame.ground k) (symmDiff U V) y = spins (Frame.ground k) U y + Contours.ind V y := by
    intro y
    unfold Contours.spins
    rw [Contours.ind_symmDiff, add_assoc]
  induction h with
  | @base x hx hv =>
    have h1 : Contours.ind V x = 0 := Contours.ind_of_notMem fun h ↦ hx (hV h)
    refine ⟨h1, ?_⟩
    unfold plusOf at hv ⊢
    rwa [hsp, h1, add_zero] at hv
  | @step x y hx hxy hv ih =>
    have hxv := hx.spin_eq
    have heq : spins (Frame.ground k) (symmDiff U V) x = spins (Frame.ground k) (symmDiff U V) y :=
      two_vals _ _ (hxv.trans hv.symm)
    rw [hsp, hsp] at heq
    obtain ⟨j, hj⟩ := hxy
    have key : ∀ z w : Site (k + 1), w = z + (Pi.single j 1 : Site (k + 1)) →
        spins (Frame.ground k) U z + Contours.ind V z + (spins (Frame.ground k) U w + Contours.ind V w) = 0 →
          Contours.ind V z + Contours.ind V w = 0 ∧ spins (Frame.ground k) U z + spins (Frame.ground k) U w = 0 := by
      intro z w hw hsum
      have hbd : Contours.ind V z + Contours.ind V w = 0 := by
        by_contra hne
        have hb : ((z, j) : Bond (k + 1)) ∈ bdry V := by
          rw [Contours.mem_bdry]
          unfold Contours.bd
          rw [← hw]
          exact hne
        have h0 := hfar _ hb _ (Contours.near_refl (by omega) _)
        unfold Contours.bd at h0
        rw [← hw] at h0
        refine hne ?_
        have h2 := add_eq_of _ _ _ _ (show Contours.ind V z + spins (Frame.ground k) U z +
          (Contours.ind V w + spins (Frame.ground k) U w) = 0 by
            rw [add_comm (Contours.ind V z), add_comm (Contours.ind V w)]
            exact hsum) h0
        exact h2
      exact ⟨hbd, add_eq_of _ _ _ _ hsum hbd⟩
    have hself : ∀ a : ZMod 2, a + a = 0 := by decide
    have hzero : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    have h1 : Contours.ind V x + Contours.ind V y = 0 ∧ spins (Frame.ground k) U x + spins (Frame.ground k) U y = 0 := by
      rcases hj with hj | hj
      · exact key x y hj (by rw [heq, hself])
      · obtain ⟨a, b⟩ := key y x hj (by rw [← heq, hself])
        exact ⟨by rwa [add_comm], by rwa [add_comm]⟩
    refine ⟨(hzero _ _ h1.1) ▸ ih.1, ?_⟩
    have h2 := hzero _ _ h1.2
    have h3 := ih.2
    unfold plusOf at h3 ⊢
    rwa [← h2]

/-- A site far from the level is not reached if the interface stays in the slab. -/
theorem not_reach_of_inSlab (hk : 1 ≤ k) {D U V : Finset (Site (k + 1))} (hU : U ⊆ D)
    (hV : V ⊆ D) (hfar : Far (bd (spins (Frame.ground k) U)) (bdry V)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : InSlab r U) {val : Bool} {v : Site (k + 1)}
    (hv : val = true ∧ ((v 0 : ℤ) : ℝ) < -r ∨ val = false ∧ r ≤ ((v 0 : ℤ) : ℝ))
    (h : Reach (plusOf (symmDiff U V)) D val v) : False := by
  have h1 := (spins_of_reach hk hU hV hfar h).2
  have hout : v ∉ U := by
    intro hvU
    have h2 := hr v hvU
    rcases hv with ⟨_, h3⟩ | ⟨_, h3⟩ <;> linarith [h2.1, h2.2]
  have h4 : plusOf U v = decide (Frame.ground k v = 0) := by
    unfold plusOf Contours.spins
    rw [Contours.ind_of_notMem hout, add_zero]
  rw [h4] at h1
  unfold Frame.ground at h1
  rcases hv with ⟨hval, h3⟩ | ⟨hval, h3⟩
  · have h5 : v 0 < 0 := by
      have h6 : ((v 0 : ℤ) : ℝ) < 0 := by linarith
      exact_mod_cast h6
    rw [ite_eq_left h5, hval] at h1
    exact absurd h1 (by decide)
  · have h5 : ¬ v 0 < 0 := by
      have h6 : (0 : ℝ) ≤ ((v 0 : ℤ) : ℝ) := by linarith
      exact not_lt.2 (by exact_mod_cast h6)
    rw [ite_eq_right h5, hval] at h1
    exact absurd h1 (by decide)

theorem plusOf_flipped (D : Finset (Site (k + 1))) (σ : D → Bool) :
    plusOf (flipped (flatB 0) D σ) = glue (flatB 0) D σ := by
  funext x
  have h : ∀ a c : Bool,
      decide ((if c then (0 : ZMod 2) else 1) + (if a ≠ c then 1 else 0) = 0) = a := by decide
  have e : Frame.ground k x = if flatB (k := k) 0 x then 0 else 1 := by
    rw [← signs_flatB]
    rfl
  have e' : Contours.ind (flipped (flatB 0) D σ) x =
      if glue (flatB (k := k) 0) D σ x ≠ flatB 0 x then 1 else 0 := by
    by_cases hx : glue (flatB (k := k) 0) D σ x ≠ flatB 0 x
    · have hxD : x ∈ D := by
        by_contra hxD
        exact hx (glue_of_notMem σ hxD)
      rw [ite_eq_left hx, Contours.ind_of_mem (mem_flipped.2 ⟨hxD, hx⟩)]
    · rw [ite_eq_right hx, Contours.ind_of_notMem fun h' ↦ hx (mem_flipped.1 h').2]
  unfold plusOf Contours.spins
  rw [e, e']
  exact h _ _

/-- **A deep path is at most as likely as an interface that leaves the slab.** -/
theorem reach_le_chance (hk : 1 ≤ k) (b : ℝ) {D : Finset (Site (k + 1))}
    (hD : Escapes (Frame.ground k) D) {r : ℝ} (hr0 : 0 ≤ r) {val : Bool} {v : Site (k + 1)}
    (hv : val = true ∧ ((v 0 : ℤ) : ℝ) < -r ∨ val = false ∧ r ≤ ((v 0 : ℤ) : ℝ))
    [DecidablePred fun σ : D → Bool ↦ Reach (glue (flatB 0) D σ) D val v] :
    (mean (law b ⟨D, flatB 0⟩) fun σ ↦
        if Reach (glue (flatB 0) D σ) D val v then 1 else 0) ≤
      chance (flatInterfaces D) (massOf b (Frame.ground k) D) fun U ↦ ¬ InSlab r U := by
  classical
  have hd : 2 ≤ k + 1 := by omega
  obtain ⟨F, hF⟩ : ∃ F : Finset (Site (k + 1)) → ℝ,
      ∀ W, F W = prob b (Frame.ground k) D W * if Reach (plusOf W) D val v then 1 else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have h1 : (mean (law b ⟨D, flatB 0⟩) fun σ ↦
      if Reach (glue (flatB 0) D σ) D val v then 1 else 0) = ∑ W ∈ D.powerset, F W := by
    unfold mean
    refine sum_bij (fun σ _ ↦ flipped (flatB 0) D σ)
      (fun σ _ ↦ mem_powerset.2 (flipped_subset σ)) (fun σ _ τ _ e ↦ ?_)
      (fun W hW ↦ ?_) fun σ _ ↦ ?_
    · rw [← config_flipped (η := flatB 0) σ, ← config_flipped (η := flatB 0) τ, e]
    · exact ⟨config (flatB 0) D W, mem_univ _, flipped_config (mem_powerset.1 hW)⟩
    · rw [hF, plusOf_flipped, ← signs_flatB, prob_flipped, gibbs_apply]
      beta_reduce
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [law_eq, part_eq]
        exact congrArg₂ (· / ·) rfl (sum_congr (by ext; simp) fun _ _ ↦ rfl)
      · split_ifs <;> rfl
  have h2 : ∀ U ∈ flatInterfaces D, massOf b (Frame.ground k) D U =
      ∑ V ∈ farSets (Frame.ground k) D U, prob b (Frame.ground k) D (symmDiff U V) := fun _ _ ↦ rfl
  have hsplit : ∀ G : Finset (Site (k + 1)) → ℝ, ∑ W ∈ D.powerset, G W =
      ∑ U ∈ flatInterfaces D, ∑ V ∈ farSets (Frame.ground k) D U, G (symmDiff U V) := by
    intro G
    rw [Contours.sum_split hd hD G]
    unfold flatInterfaces Bubbles.farSets
    exact sum_congr (filter_congr fun _ _ ↦ Iff.rfl) fun U _ ↦
      sum_congr (filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦ rfl
  have htot : ∑ U ∈ flatInterfaces D, massOf b (Frame.ground k) D U = 1 := by
    rw [sum_congr rfl h2, ← hsplit]
    exact Bubbles.sum_prob
  rw [h1, hsplit]
  unfold ColdIsing.Frame.chance ColdIsing.Frame.avg
  rw [htot, div_one]
  refine sum_le_sum fun U hU ↦ ?_
  have hUD : U ⊆ D := mem_powerset.1 (mem_filter.1 hU).1
  beta_reduce
  by_cases hs : InSlab r U
  · rw [ite_eq_right (not_not_intro hs), mul_zero]
    refine le_of_eq (sum_eq_zero fun V hV ↦ ?_)
    have hV' := Bubbles.mem_farSets.1 hV
    rw [hF, ite_eq_right, mul_zero]
    exact fun h ↦ not_reach_of_inSlab hk hUD hV'.1 hV'.2 hr0 hs hv h
  · rw [ite_eq_left hs, mul_one]
    refine sum_le_sum fun V _ ↦ ?_
    rw [hF]
    refine mul_le_of_le_one_right ?_ ?_
    · unfold Bubbles.prob
      exact div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    · split_ifs
      · exact le_rfl
      · exact zero_le_one

theorem chance_mass_nonneg (b : ℝ) (D : Finset (Site (k + 1)))
    (E : Finset (Site (k + 1)) → Prop) :
    0 ≤ chance (flatInterfaces D) (massOf b (Frame.ground k) D) E := by
  classical
  have h : ∀ U, 0 ≤ massOf b (Frame.ground k) D U := fun U ↦ by
    unfold Bubbles.massOf Bubbles.prob
    exact sum_nonneg fun _ _ ↦
      div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  unfold ColdIsing.Frame.chance ColdIsing.Frame.avg
  refine div_nonneg (sum_nonneg fun U _ ↦ mul_nonneg (h U) ?_) (sum_nonneg fun U _ ↦ h U)
  beta_reduce
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- **Rigidity of the interface, for the paths.**  Let `Q` be a base in the cube of side `L`, and
`D` the box of heights `-p, …, q - 1` over `Q`.  A path of the spins of the other side does not go
deeper than `2 r` into a phase, except with a chance exponentially small in `r`. -/
theorem exists_reach_small (hk : 2 ≤ k) : ∃ c β₀ : ℝ, 0 ≤ c ∧ ∀ b ≥ β₀,
    ∀ (L : ℕ) (Q : Finset (Site k)), Sizes k L (max (L ^ k) (8 * L * L)) L Q →
    ∀ (p q : ℕ) (r : ℝ), 2 ≤ r → 4 * r ≤ p → 4 * r ≤ q →
      p ≤ max (L ^ k) (8 * L * L) → q ≤ max (L ^ k) (8 * L * L) →
    ∀ (δ' : ℝ), δ' = c * (c * L ^ k * Real.exp (-((b - c) * (r - 1))) +
        Real.exp (-(b * (max (L ^ k) (8 * L * L) : ℕ) / 8)) +
        Q.card * Real.exp (-((b - c) * r / 2))) → δ' ≤ 1 →
    ∀ (val : Bool) (v : Site (k + 1)),
      val = true ∧ ((v 0 : ℤ) : ℝ) < -(2 * r) ∨ val = false ∧ 2 * r ≤ ((v 0 : ℤ) : ℝ) →
    ∀ [DecidablePred fun σ : cylinder Q p q → Bool ↦
        Reach (glue (flatB 0) (cylinder Q p q) σ) (cylinder Q p q) val v],
      (mean (law b ⟨cylinder Q p q, flatB 0⟩) fun σ ↦
        if Reach (glue (flatB 0) (cylinder Q p q) σ) (cylinder Q p q) val v then 1 else 0) ≤ δ' := by
  obtain ⟨c₁, β₁, h₁⟩ := ColdIsing.Frame.cylinderHeights hk
  obtain ⟨c₂, β₂, h₂⟩ := ColdIsing.TrueLaw.trueLaw (one_le_two.trans hk)
  refine ⟨max (max c₁ c₂) 0, max β₁ β₂, le_max_right _ _, ?_⟩
  intro b hb L Q hsz p q r hr hrp hrq hp hq δ' hδ' hle val v hv _
  have hc1 : c₁ ≤ max (max c₁ c₂) 0 := (le_max_left _ _).trans (le_max_left _ _)
  have hc2 : c₂ ≤ max (max c₁ c₂) 0 := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max (max c₁ c₂) 0 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = max (L ^ k) (8 * L * L) := ⟨_, rfl⟩
  rw [← hC] at hc1 hc2 hδ'
  rw [← hH] at hsz hp hq hδ'
  have hC0 : 0 ≤ C := hC ▸ le_max_right _ _
  have hb1 : β₁ ≤ b := (le_max_left _ _).trans hb
  have hb2 : β₂ ≤ b := (le_max_right _ _).trans hb
  have hD : Escapes (Frame.ground k) (cylinder Q p q) := escapes_cyl hsz.outside p q
  have hreg : ColdIsing.Frame.IsRegion Q H (4 * r) (cylinder Q p q) := by
    refine ⟨fun x hx ↦ ?_, fun x hx h1 h2 ↦ ?_, hD⟩
    · have h := mem_cylinder'.1 hx
      exact mem_cylinder'.2 ⟨by omega, h.2⟩
    · have h := mem_cylinder'.1 hx
      refine mem_cylinder'.2 ⟨⟨?_, ?_⟩, h.2⟩
      · have h3 : -((p : ℕ) : ℝ) ≤ ((x 0 : ℤ) : ℝ) := by linarith
        exact_mod_cast h3
      · have h3 : ((x 0 : ℤ) : ℝ) + 1 ≤ ((q : ℕ) : ℝ) := by linarith
        have h4 : x 0 + 1 ≤ (q : ℤ) := by exact_mod_cast h3
        omega
  have hcyl := (h₁ b hb1 L H L Q hsz).1 r hr
  have htrue := (h₂ b hb2 Q H r _ (c₂ * ((c₁ * L ^ k * Real.exp (-((b - c₁) * (r - 1))) +
      Real.exp (-(b * H / 8))) + Q.card * Real.exp (-((b - c₂) * r / 2))))
      (cylinder Q p q) hr hreg hcyl rfl)
  have hmono : c₂ * ((c₁ * L ^ k * Real.exp (-((b - c₁) * (r - 1))) +
      Real.exp (-(b * H / 8))) + Q.card * Real.exp (-((b - c₂) * r / 2))) ≤ δ' := by
    rw [hδ']
    have e1 : Real.exp (-((b - c₁) * (r - 1))) ≤ Real.exp (-((b - C) * (r - 1))) := by
      refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      linarith
    have e2 : Real.exp (-((b - c₂) * r / 2)) ≤ Real.exp (-((b - C) * r / 2)) := by
      refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (by linarith)) zero_le_two))
      linarith
    have e3 : c₁ * L ^ k * Real.exp (-((b - c₁) * (r - 1))) ≤
        C * L ^ k * Real.exp (-((b - C) * (r - 1))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc1 (by positivity)) e1 (Real.exp_pos _).le
        (mul_nonneg hC0 (by positivity))
    have e4 : (Q.card : ℝ) * Real.exp (-((b - c₂) * r / 2)) ≤
        Q.card * Real.exp (-((b - C) * r / 2)) :=
      mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg _)
    have e5 : (c₁ * L ^ k * Real.exp (-((b - c₁) * (r - 1))) + Real.exp (-(b * H / 8))) +
        Q.card * Real.exp (-((b - c₂) * r / 2)) ≤
        C * L ^ k * Real.exp (-((b - C) * (r - 1))) + Real.exp (-(b * H / 8)) +
          Q.card * Real.exp (-((b - C) * r / 2)) := by linarith
    have e6 : 0 ≤ C * L ^ k * Real.exp (-((b - C) * (r - 1))) + Real.exp (-(b * H / 8)) +
        Q.card * Real.exp (-((b - C) * r / 2)) := by
      have := mul_nonneg hC0 (show (0 : ℝ) ≤ L ^ k by positivity)
      positivity
    have hX : 0 ≤ (c₁ * L ^ k * Real.exp (-((b - c₁) * (r - 1))) + Real.exp (-(b * H / 8))) +
        Q.card * Real.exp (-((b - c₂) * r / 2)) := by
      have h0 := chance_mass_nonneg b (cylinder Q H H) fun U ↦ ¬ InSlab r U
      have h7 : (0 : ℝ) ≤ Q.card * Real.exp (-((b - c₂) * r / 2)) := by positivity
      linarith
    exact mul_le_mul hc2 e5 hX hC0
  have h3 := htrue (hmono.trans hle)
  exact (reach_le_chance (one_le_two.trans hk) b hD (by linarith) hv).trans (h3.1.trans hmono)

end

end ColdIsing.Mixing
