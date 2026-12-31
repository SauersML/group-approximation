/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.PathCount
public import ColdIsingBox.Stepped.Tall

/-!
# The loss of probability on the carried paths

* `cost_lift`: the carried states cost as much more than the interface as the flat states do.
* `base_le`, `sum_base_le`: a standard group is far from the plaquettes of the base, so that only
  boundedly many of them are seen from each cell near the group.
* `exists_step_loss`: the loss of a stepped interface, seen from the cells near a standard group,
  is at most a constant times the scale.
* `exists_step_paths`: **removal paths for the typical stepped interfaces**, with a polynomial
  loss of probability and polynomially many labels.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose
open Contours (Site Bond bd bdry spins ind cost touching NoBubble Isolated Escapes)
open ColdIsing.Columns (ground site)
open ColdIsing.Frame (cylinder mem_cylinder InSlab groupsOf groupExcess wallsOf)
open ColdIsing.GroupSetting (nearCells covered)
open ColdIsing.Removal (Known Trace)
open ColdIsing.TypicalInterfaces (IsTypical typicalInterfaces seen seenBound mem_typicalInterfaces)
open Compare (Shifted loss visible)
open Bubbles (Labelled massOf)

variable {k : ℕ} {g : Cell k → ℤ} {G : Finset (Cell k → Col)} {U W : Finset (Site (k + 1))}

/-! ## 1. The numbers of plaquettes -/

theorem within_covered {y : Cell k} (h : y ∈ covered G) : Within G 1 y :=
  ⟨y, Or.inr h, fun j ↦ by
    rw [sub_self, abs_zero]
    exact zero_le_one⟩

theorem within_mono {r r' : ℤ} {y : Cell k} (h : Within G r y) (hr : r ≤ r') : Within G r' y := by
  obtain ⟨w, hw, hd⟩ := h
  exact ⟨w, hw, fun j ↦ (hd j).trans hr⟩

/-- Next to the group, carrying a site commutes with a step to a neighbour. -/
theorem upSite_add (hk : 2 ≤ k) (hA : Apart g (baseWall g U) (walls g U) (stdW g U) G) (v : Site (k + 1))
    (i : Fin (k + 1)) (hp : Within G 2 (Fin.tail v))
    (hq : Within G 2 (Fin.tail (v + (Pi.single i 1 : Site (k + 1))))) :
    upSite (spec g U) v + (Pi.single i 1 : Site (k + 1)) =
      upSite (spec g U) (v + (Pi.single i 1 : Site (k + 1))) := by
  obtain ⟨y, e₂⟩ : ∃ y, y = v + (Pi.single i 1 : Site (k + 1)) := ⟨_, rfl⟩
  rw [← e₂] at hq ⊢
  have h₁ := clear_within hk hA hp
  have hy : ∀ j : Fin k, (Fin.tail y : Cell k) j =
      (Fin.tail v : Cell k) j + (Pi.single i 1 : Site (k + 1)) j.succ := by
    intro j
    rw [e₂]
    rfl
  have hb : spec g U (Fin.tail y) = spec g U (Fin.tail v) := by
    refine Fin.cases (motive := fun i ↦ y = v + (Pi.single i 1 : Site (k + 1)) →
      spec g U (Fin.tail y) = spec g U (Fin.tail v)) ?_ ?_ i e₂
    · intro e
      have e' : (Fin.tail y : Cell k) = Fin.tail v := by
        funext j
        rw [e]
        change v j.succ + (Pi.single 0 1 : Site (k + 1)) j.succ = v j.succ
        rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), add_zero]
      rw [e']
    · intro i e
      have e' : (Fin.tail y : Cell k) = Fin.tail v + Walls.dir i := by
        funext j
        rw [e]
        change v j.succ + (Pi.single i.succ 1 : Site (k + 1)) j.succ =
          v j.succ + (Pi.single i 1 : Cell k) j
        rcases eq_or_ne j i with h | h
        · rw [h, Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun e ↦ h (Fin.succ_injective _ e))]
      rw [e']
      exact (eq_of_clear_face hk (isFamily_subset hA.family Finset.sdiff_subset) h₁).symm
  unfold upSite
  rw [hb]
  funext j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · change v 0 + height (spec g U (Fin.tail v)) + (Pi.single i 1 : Site (k + 1)) 0 =
      y 0 + height (spec g U (Fin.tail v))
    rw [e₂, Pi.add_apply]
    omega
  · change (Fin.tail v : Cell k) j + (Pi.single i 1 : Site (k + 1)) j.succ = (Fin.tail y : Cell k) j
    exact (hy j).symm

/-- Both sites of a plaquette that touches a set over the covered cells are next to the group. -/
theorem within_touching {Δ : Finset (Site (k + 1))} (hΔ : ∀ y ∈ Δ, (Fin.tail y : Cell k) ∈ covered G)
    {b : Bond (k + 1)} (hb : b ∈ touching Δ) : Within G 2 (Fin.tail b.1) ∧
      Within G 2 (Fin.tail (b.1 + (Pi.single b.2 1 : Site (k + 1)))) := by
  rcases Contours.mem_touching.1 hb with h | h
  · exact within_of_of (Or.inl rfl) (within_covered (hΔ _ h))
  · exact within_of_of (Or.inr rfl) (within_covered (hΔ _ h))

theorem touching_image (hk : 2 ≤ k) (hA : Apart g (baseWall g U) (walls g U) (stdW g U) G)
    {Δ : Finset (Site (k + 1))} (hΔ : ∀ y ∈ Δ, (Fin.tail y : Cell k) ∈ covered G) :
    touching (Δ.image (upSite (spec g U))) =
      (touching Δ).image fun b ↦ ((upSite (spec g U) b.1, b.2) : Bond (k + 1)) := by
  refine Finset.ext fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · refine Finset.mem_image.2 ?_
    rcases Contours.mem_touching.1 hb with h | h
    · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h
      exact ⟨(w, b.2), Contours.mem_touching.2 (Or.inl hw), Prod.ext e rfl⟩
    · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h
      obtain ⟨v, hv⟩ : ∃ v, v = w - (Pi.single b.2 1 : Site (k + 1)) := ⟨_, rfl⟩
      have ew : v + (Pi.single b.2 1 : Site (k + 1)) = w := by rw [hv, sub_add_cancel]
      have h₁ : Within G 1 (Fin.tail w) := within_covered (hΔ _ hw)
      have h₂ : Within G 2 (Fin.tail v) := by
        refine within_two h₁ fun j ↦ ?_
        have h₃ := Stack.step_le b.2 j.succ
        have h₄ : (Fin.tail v : Cell k) j =
            (Fin.tail w : Cell k) j - (Pi.single b.2 1 : Site (k + 1)) j.succ := by
          rw [hv]
          rfl
        rw [abs_le]
        constructor <;> omega
      have h₅ := upSite_add hk hA v b.2 h₂ (by rw [ew]; exact within_mono h₁ one_le_two)
      rw [ew, e] at h₅
      refine ⟨(v, b.2), Contours.mem_touching.2 (Or.inr (by rwa [ew])), ?_⟩
      exact Prod.ext (add_right_cancel h₅) rfl
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    refine Contours.mem_touching.2 ?_
    rcases Contours.mem_touching.1 hc with h | h
    · exact Or.inl (Finset.mem_image_of_mem _ h)
    · have h₁ := within_touching hΔ hc
      refine Or.inr (Finset.mem_image.2 ⟨_, h, ?_⟩)
      exact (upSite_add hk hA _ _ h₁.1 h₁.2).symm

/-- The numbers of plaquettes of two states differ only where they are different. -/
theorem cost_add {d : ℕ} (η : Site d → ZMod 2) {Λ V₁ V₂ : Finset (Site d)}
    (h : symmDiff V₁ V₂ ⊆ Λ) :
    cost η Λ V₂ + ((touching (symmDiff V₁ V₂)).filter fun b ↦ bd (spins η V₁) b ≠ 0).card =
      cost η Λ V₁ + ((touching (symmDiff V₁ V₂)).filter fun b ↦ bd (spins η V₂) b ≠ 0).card := by
  have hsub : touching (symmDiff V₁ V₂) ⊆ touching Λ := fun b hb ↦
    Contours.mem_touching.2 ((Contours.mem_touching.1 hb).imp (fun x ↦ h x) fun x ↦ h x)
  have hout : ∀ b ∈ touching Λ \ touching (symmDiff V₁ V₂),
      bd (spins η V₁) b = bd (spins η V₂) b := by
    intro b hb
    have h' := (Finset.mem_sdiff.1 hb).2
    rw [Contours.mem_touching, not_or] at h'
    refine Pieces.bd_congr fun y hy ↦ ?_
    have hyn : y ∉ symmDiff V₁ V₂ := by
      rcases hy with e | e
      · rw [e]
        exact h'.1
      · rw [e]
        exact h'.2
    rw [Finset.mem_symmDiff] at hyn
    have e : (y ∈ V₁ ↔ y ∈ V₂) := by tauto
    unfold spins ind
    exact congrArg _ (ite_congr (propext e) (fun _ ↦ rfl) fun _ ↦ rfl)
  unfold cost
  simp only [Finset.card_filter]
  have h₁ := Finset.sum_sdiff (f := fun b ↦ if bd (spins η V₁) b ≠ 0 then 1 else 0) hsub
  have h₂ := Finset.sum_sdiff (f := fun b ↦ if bd (spins η V₂) b ≠ 0 then 1 else 0) hsub
  have h₃ : (∑ b ∈ touching Λ \ touching (symmDiff V₁ V₂),
        if bd (spins η V₁) b ≠ 0 then 1 else 0) =
      ∑ b ∈ touching Λ \ touching (symmDiff V₁ V₂),
        if bd (spins η V₂) b ≠ 0 then 1 else 0 :=
    Finset.sum_congr rfl fun b hb ↦ by rw [hout b hb]
  omega

/-- **The carried states cost as much more as the flat states.** -/
theorem cost_lift (hk : 2 ≤ k) (hg : Tame g) (hA : Apart g (baseWall g U) (walls g U) (stdW g U) G)
    {W₁ W₂ D Ds : Finset (Site (k + 1))} (h₁ : Away g U G W₁) (h₂ : Away g U G W₂)
    (hD₁ : W₁ ⊆ D) (hD₂ : W₂ ⊆ D) (hs₁ : liftState g U W₁ ⊆ Ds) (hs₂ : liftState g U W₂ ⊆ Ds)
    {m : ℕ} (hc : cost (Frame.ground k) D W₂ ≤ cost (Frame.ground k) D W₁ + m) :
    cost (ground g) Ds (liftState g U W₂) ≤ cost (ground g) Ds (liftState g U W₁) + m := by
  have hΔ : ∀ y ∈ symmDiff W₁ W₂, (Fin.tail y : Cell k) ∈ covered G := by
    intro y hy
    refine tail_mem_covered h₁ h₂ fun e ↦ ?_
    rw [Finset.mem_symmDiff] at hy
    tauto
  have eΔ : symmDiff (liftState g U W₁) (liftState g U W₂) =
      (symmDiff W₁ W₂).image (upSite (spec g U)) := by
    unfold liftState
    rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, bot_symmDiff,
      ← Finset.image_symmDiff _ _ (upSite_injective _), symmDiff_symmDiff_symmDiff_comm,
      symmDiff_self, bot_symmDiff]
  have hsubs : symmDiff (liftState g U W₁) (liftState g U W₂) ⊆ Ds := fun y hy ↦ by
    rcases Finset.mem_symmDiff.1 hy with ⟨h, -⟩ | ⟨h, -⟩
    · exact hs₁ h
    · exact hs₂ h
  have hsub : symmDiff W₁ W₂ ⊆ D := fun y hy ↦ by
    rcases Finset.mem_symmDiff.1 hy with ⟨h, -⟩ | ⟨h, -⟩
    · exact hD₁ h
    · exact hD₂ h
  have key : ∀ W : Finset (Site (k + 1)),
      ((touching (symmDiff (liftState g U W₁) (liftState g U W₂))).filter fun b ↦
        bd (spins (ground g) (liftState g U W)) b ≠ 0).card =
      ((touching (symmDiff W₁ W₂)).filter fun b ↦ bd (spins (Frame.ground k) W) b ≠ 0).card := by
    intro W
    rw [eΔ, touching_image hk hA hΔ, Finset.filter_image, Finset.card_image_of_injective]
    · refine congrArg _ (Finset.filter_congr fun b hb ↦ ?_)
      have h := within_touching hΔ hb
      rw [bd_lift hk hg hA W h.1 h.2]
    · intro b c e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      exact Prod.ext (upSite_injective _ e₁) e₂
  have a := cost_add (ground g) hsubs
  have b := cost_add (Frame.ground k) hsub
  rw [key, key] at a
  omega

/-! ## 2. The plaquettes of the base and special walls that are seen from the group -/

theorem special_le (hk : 2 ≤ k) {b₀ : Cell k → Col} {F T : Finset (Cell k → Col)}
    (hA : Apart g b₀ F T G) {x : Cell k} (hx : Within G 1 x) (v : Cell k) :
    (Groups.load Groups.plaqs (insert b₀ (F \ T)) v : ℝ) ≤ (dist x v + 1) ^ k := by
  have h₀ : (0 : ℝ) ≤ (dist x v + 1) ^ k := pow_nonneg (add_nonneg dist_nonneg zero_le_one) _
  by_cases hv : Groups.load Groups.plaqs (insert b₀ (F \ T)) v = 0
  · rw [hv, Nat.cast_zero]
    exact h₀
  obtain ⟨a, ha, hav⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ a ∈ insert b₀ (F \ T), Groups.plaqs a v ≠ 0 from hv)
  obtain ⟨w, hw, hd⟩ := hx
  have h₁ : dist w x ≤ 1 := by
    refine dist_cell_le zero_le_one fun j ↦ ?_
    have h : |w j - x j| ≤ 1 := by
      rw [abs_sub_comm]
      exact hd j
    exact_mod_cast h
  have h₂ : dist w v ≤ dist x v + 1 := by
    have h := dist_triangle w x v
    linarith
  obtain ⟨w', hw', h₃⟩ : ∃ w' ∈ nearCells G, dist w' v ≤ dist x v + 1 := by
    rcases hw with hw | hw
    · exact ⟨w, hw, h₂⟩
    · obtain ⟨w', hw', h⟩ := exists_nearCell hk hA.separate hw (hA.outer a ha v hav)
      exact ⟨w', hw', h.trans h₂⟩
  obtain ⟨b, hb, hw''⟩ := Finset.mem_biUnion.1 hw'
  have hbc := (hA.separate.1 b hb).config
  have hwn : Groups.plaqs b w' ≠ 0 :=
    (Groups.plaqs_ne_zero hbc).2 ((Groups.mem_support hbc).1 hw'')
  have h₄ := hA.far a ha b hb v w' hav hwn
  rw [dist_comm v w'] at h₄
  have h₅ := Groups.one_le_root hk _ (Groups.one_le_load (n := Groups.plaqs) hb hwn)
  have h₆ : Groups.root k (Groups.load Groups.plaqs (insert b₀ (F \ T)) v) ≤ dist w' v := by
    linarith
  have h₇ : (0 : ℝ) ≤ Groups.root k (Groups.load Groups.plaqs (insert b₀ (F \ T)) v) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h₈ := pow_le_pow_left₀ h₇ h₆ k
  unfold Groups.root at h₈
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)] at h₈
  exact h₈.trans (pow_le_pow_left₀ dist_nonneg h₃ _)

/-- The sum of `exp (-dist / 2)` over cells is bounded. -/
theorem exists_sum_half (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (u : Cell k) (V : Finset (Cell k)),
    ∑ v ∈ V, Real.exp (-(dist u v / 2)) ≤ A := by
  obtain ⟨A, hA, h₁, -⟩ := Typical.exists_sum_exp_neg_dist_le k
  refine ⟨Real.exp (1 / 2) * (2 ^ k * A), by positivity, fun u V ↦ ?_⟩
  obtain ⟨half, hhalf⟩ : ∃ half : Cell k → Cell k, ∀ v j, half v j = v j / 2 :=
    ⟨fun v j ↦ v j / 2, fun _ _ ↦ rfl⟩
  have hd : ∀ v, dist (half u) (half v) ≤ dist u v / 2 + 1 / 2 := by
    intro v
    refine (dist_pi_le_iff (add_nonneg (div_nonneg dist_nonneg zero_le_two)
      (by norm_num))).2 fun j ↦ ?_
    have h := dist_le_pi_dist u v j
    rw [Int.dist_eq] at h ⊢
    rw [hhalf, hhalf]
    have h' : 2 * |u j / 2 - v j / 2| ≤ |u j - v j| + 1 := by
      have a := le_abs_self (u j - v j)
      have b := neg_abs_le (u j - v j)
      have c : |u j / 2 - v j / 2| ≤ (|u j - v j| + 1) / 2 := by
        rw [abs_le]
        constructor <;> omega
      omega
    have h'' : (2 : ℝ) * |((u j / 2 : ℤ) : ℝ) - ((v j / 2 : ℤ) : ℝ)| ≤
        |((u j : ℤ) : ℝ) - ((v j : ℤ) : ℝ)| + 1 := by exact_mod_cast h'
    linarith
  have h₂ : ∀ v, Real.exp (-(dist u v / 2)) ≤
      Real.exp (1 / 2) * Real.exp (-dist (half u) (half v)) := by
    intro v
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h := hd v
    linarith
  refine (Finset.sum_le_sum fun v _ ↦ h₂ v).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Finset.sum_comp (fun t ↦ Real.exp (-dist (half u) t)) half]
  have h₃ : ∀ t ∈ V.image half, (V.filter fun v ↦ half v = t).card ≤ 2 ^ k := by
    intro t _
    have hsub : (V.filter fun v ↦ half v = t) ⊆
        Fintype.piFinset fun j ↦ ({2 * t j, 2 * t j + 1} : Finset ℤ) := by
      intro v hv
      refine Fintype.mem_piFinset.2 fun j ↦ ?_
      have e := congrFun (Finset.mem_filter.1 hv).2 j
      rw [hhalf] at e
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Fintype.card_piFinset]
    refine (Finset.prod_le_prod' fun j _ ↦ Finset.card_le_two).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine le_trans (Finset.sum_le_sum (g := fun t ↦ 2 ^ k * Real.exp (-dist (half u) t))
    fun t ht ↦ ?_) ?_
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact_mod_cast h₃ t ht
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h₁ _ _) (by positivity)

/-- The sum over cells of a power of the distance times `exp (-dist)` is bounded. -/
theorem exists_sum_base (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Cell k) (V : Finset (Cell k)),
    ∑ v ∈ V, (dist u v + 1) ^ k * Real.exp (-dist u v) ≤ B := by
  obtain ⟨A, hA, h⟩ := exists_sum_half k
  refine ⟨2 ^ k * k.factorial * Real.exp (1 / 2) * A, by positivity, fun u V ↦ ?_⟩
  have h₁ : ∀ v, (dist u v + 1) ^ k * Real.exp (-dist u v) ≤
      2 ^ k * k.factorial * Real.exp (1 / 2) * Real.exp (-(dist u v / 2)) := by
    intro v
    have hd : (0 : ℝ) ≤ dist u v := dist_nonneg
    have h₂ := Real.pow_div_factorial_le_exp ((dist u v + 1) / 2) (by linarith) k
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h₂
    have e : Real.exp ((dist u v + 1) / 2) * Real.exp (-dist u v) =
        Real.exp (1 / 2) * Real.exp (-(dist u v / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans (le_of_eq ?_)
    have e' : Real.exp ((dist u v + 1) / 2) * k.factorial * 2 ^ k * Real.exp (-dist u v) =
        2 ^ k * k.factorial * (Real.exp ((dist u v + 1) / 2) * Real.exp (-dist u v)) := by ring
    rw [e', e]
    ring
  refine (Finset.sum_le_sum fun v _ ↦ h₁ v).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h u V) (by positivity)

/-! ## 3. The loss of a stepped interface -/

theorem card_nearby_le (J : Finset (Cell k)) :
    (SweepPaths.nearby J 1).card ≤ J.card * 3 ^ k := by
  unfold SweepPaths.nearby
  refine Finset.card_biUnion_le_card_mul _ _ _ fun w _ ↦ ?_
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_prod' (g := fun _ ↦ 3) fun j _ ↦ ?_).trans ?_
  · rw [Int.card_Icc]
    omega
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The loss of a stepped interface, seen from the cells near a standard group.** -/
theorem exists_step_loss (hk : 2 ≤ k) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    ∀ (g : Cell k → ℤ) (β l s : ℝ) (U Ds : Finset (Site (k + 1)))
      (G : Finset (Cell k → Col)) (J I : Finset (Cell k)) (𝒥 : Finset (Finset (Cell k)))
      (m r : ℝ) (n : ℕ), Tame g → 4 ≤ β → Apart g (baseWall g U) (walls g U) (stdW g U) G →
      G ∈ groupsOf (flatOf g U) → IsTypical m r s 𝒥 (flatOf g U) → I ∈ 𝒥 → J ⊆ I →
      J ⊆ covered G →
      loss β (SweepPaths.nearby (nearCells G ∪ J) 1) n (visible Ds (spins (ground g) U)) ≤
        a * (seenBound k * ((nearCells G).card + s) + seenBound k * (I.card + s)) +
          b * ((nearCells G).card + J.card) +
          (visible Ds (spins (ground g) U)).card * Real.exp (-β / 4 * n) := by
  obtain ⟨B, hB, hsum⟩ := exists_sum_base k
  refine ⟨3 ^ k * Real.exp 1, 3 ^ k * B, by positivity, by positivity, ?_⟩
  intro g β l s U Ds G J I 𝒥 m r n hg hβ hA hG hT hI hJI hJ
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = SweepPaths.nearby (nearCells G ∪ J) 1 := ⟨_, rfl⟩
  rw [← hQ]
  obtain ⟨P, hP⟩ : ∃ P, P = visible Ds (spins (ground g) U) := ⟨_, rfl⟩
  rw [← hP]
  obtain ⟨V, hV⟩ : ∃ V : Finset (Cell k), V = P.image fun p ↦ Fin.tail p.1 := ⟨_, rfl⟩
  have hw : wallsOf (flatOf g U) = stdW g U := wallsOf_flatOf hk hg U
  obtain ⟨Sp, hSp⟩ : ∃ Sp, Sp = insert (baseWall g U) (walls g U \ stdW g U) := ⟨_, rfl⟩
  have hN : ∀ v ∈ V, ((P.filter fun p ↦ Fin.tail p.1 = v).card : ℝ) ≤
      (1 + (Groups.load Groups.plaqs (wallsOf (flatOf g U)) v : ℝ)) +
        Groups.load Groups.plaqs Sp v := by
    intro v _
    have h := card_visible_family (Λ := Ds) hk (isFamily_walls hk hg U) v
    rw [cols_eq_compose hk hg, spinsOf_cols, ← hP] at h
    have h' : Groups.load Groups.plaqs (insert (baseWall g U) (walls g U)) v ≤
        Groups.load Groups.plaqs Sp v + Groups.load Groups.plaqs (stdW g U) v := by
      have e : insert (baseWall g U) (walls g U) = Sp ∪ stdW g U := by
        rw [hSp, Finset.insert_union, Finset.sdiff_union_of_subset (stdW_subset g U)]
      have h₀ := Finset.sum_union_inter (s₁ := Sp) (s₂ := stdW g U)
        (f := fun b ↦ Groups.plaqs b v)
      unfold Groups.load
      rw [e]
      exact le_trans (Nat.le_add_right _ _) (le_of_eq h₀)
    rw [hw]
    have h'' : (P.filter fun p ↦ Fin.tail p.1 = v).card ≤
        1 + Groups.load Groups.plaqs (stdW g U) v + Groups.load Groups.plaqs Sp v := by
      have h₁ : ((P.filter fun p ↦ Fin.tail p.1 = v).card : ℤ) ≤
          1 + ((Groups.load Groups.plaqs Sp v + Groups.load Groups.plaqs (stdW g U) v : ℕ) : ℤ) :=
        h.trans (by exact_mod_cast Nat.add_le_add_left h' 1)
      omega
    exact_mod_cast h''
  have h₁ := PathMass.loss_le_sum (Q := Q) (P := P) hβ n (V := V)
    (fun p hp ↦ by
      rw [hV]
      exact Finset.mem_image_of_mem _ hp) hN
  refine h₁.trans (add_le_add ?_ le_rfl)
  have h₂ : ∑ u ∈ Q, ∑ v ∈ V, ((1 + (Groups.load Groups.plaqs (wallsOf (flatOf g U)) v : ℝ)) +
        Groups.load Groups.plaqs Sp v) * Real.exp (-dist u v) =
      seen (flatOf g U) Q V +
        ∑ u ∈ Q, ∑ v ∈ V, (Groups.load Groups.plaqs Sp v : ℝ) * Real.exp (-dist u v) := by
    unfold seen
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ add_mul _ _ _
  rw [h₂]
  refine add_le_add ?_ ?_
  · rw [hQ]
    refine (GroupLoad.seen_nearby_le (U := flatOf g U) (nearCells G ∪ J) V).trans ?_
    exact mul_le_mul_of_nonneg_left (GroupLoad.seen_near_le hG hT hI hJI V) (by positivity)
  · have hQw : ∀ u ∈ Q, Within G 1 u := by
      intro u hu
      rw [hQ] at hu
      obtain ⟨w, hwm, hd⟩ := SweepPaths.mem_nearby.1 hu
      exact ⟨w, (Finset.mem_union.1 hwm).imp_right fun h ↦ hJ h, hd⟩
    have h₃ : ∀ u ∈ Q, ∑ v ∈ V, (Groups.load Groups.plaqs Sp v : ℝ) * Real.exp (-dist u v) ≤ B :=
      fun u hu ↦ (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right
        (hSp ▸ special_le hk hA (hQw u hu) v) (Real.exp_pos _).le).trans (hsum u V)
    refine (Finset.sum_le_sum h₃).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h₄ : (Q.card : ℝ) ≤ (((nearCells G).card + J.card) * 3 ^ k : ℕ) := by
      rw [hQ]
      exact_mod_cast (card_nearby_le _).trans
        (Nat.mul_le_mul_right _ (Finset.card_union_le _ _))
    refine (mul_le_mul_of_nonneg_right h₄ hB).trans (le_of_eq ?_)
    push_cast
    ring

end ColdIsing.Stepped
