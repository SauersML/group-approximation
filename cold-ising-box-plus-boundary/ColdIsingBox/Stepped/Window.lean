/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Weight
public import ColdIsingBox.Stepped.Chain

/-!
# The x-part of a field, time by time (P7 L12)

The local form of `∑_R x_R` is a sum over times.  It is additive, moves with translations,
and on a glued field it is that of the two parts.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j t T Y : ℤ} {σ τ : ℤ → ℤ} {a b : Cell 2 → Col} {r rm N₀ ρ₀ : ℕ} {c : ℝ}

/-- The large cells of the time `t`. -/
def largeAt (s : ℤ) (N₀ : ℕ) (a : Cell 2 → Col) (t : ℤ) : Set (Cell 2) :=
  {u | tm s u = t ∧ N₀ < Groups.plaqs a u}

/-- **The x-part of the time `t`.** -/
noncomputable def xT (rm ρ₀ N₀ : ℕ) (c : ℝ) (s : ℤ) (a : Cell 2 → Col) (t : ℤ) : ℝ :=
  (∑ᶠ p ∈ tpieces s a t, (platesOver a p : ℝ) * psiBar (psiR c) rm ρ₀ p) +
    ∑ᶠ u ∈ largeAt s N₀ a t, chi (psiR c) ρ₀ u (Groups.plaqs a u)

theorem largeAt_empty (h : NearPath s σ a) (load : 27 ≤ N₀)
    (z : ∀ k, t - 3 ≤ k → k ≤ t + 2 → texc s a k = 0) : largeAt s N₀ a t = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
  have e : tm s u = t := hu.1
  have := straight_plaqs_le h (u := u) fun k k1 k2 ↦ z k (by omega) (by omega)
  have := hu.2
  omega

/-- The x-part of a time depends on the pieces of that time and the large cells. -/
theorem xT_congr (h : ∀ x, t ≤ tm s x → tm s x ≤ t + 1 → a x = b x)
    (large : largeAt s N₀ a t = largeAt s N₀ b t)
    (loads : ∀ u ∈ largeAt s N₀ a t, Groups.plaqs a u = Groups.plaqs b u) :
    xT rm ρ₀ N₀ c s a t = xT rm ρ₀ N₀ c s b t := by
  have cells : ∀ p : Piece 2, ptime s p = t → ∀ x ∈ cellsOf p, a x = b x := by
    intro p e x hx
    have := tm_cellsOf (s := s) hx
    exact h x (by omega) (by omega)
  have set : tpieces s a t = tpieces s b t := by
    ext p
    change (p ∈ bad a ∧ ptime s p = t) ↔ (p ∈ bad b ∧ ptime s p = t)
    exact and_congr_left fun e ↦ bad_congr (cells p e)
  unfold xT
  rw [← set, ← large]
  refine congrArg₂ _ (finsum_mem_congr rfl fun p hp ↦ ?_) (finsum_mem_congr rfl fun u hu ↦ ?_)
  · rw [plates_congr (cells p hp.2)]
  · rw [loads u hu]

theorem xT_tr (w : Cell 2) (t : ℤ) :
    xT rm ρ₀ N₀ c s ((tr w).map a) (t + (w 0 - w 1)) = xT rm ρ₀ N₀ c s a t := by
  have set : tpieces s ((tr w).map a) (t + (w 0 - w 1)) = shiftPiece w '' tpieces s a t := by
    ext q
    obtain ⟨p, rfl⟩ := (shiftPiece w).surjective q
    rw [(shiftPiece w).injective.mem_set_image]
    change (shiftPiece w p ∈ bad ((tr w).map a) ∧ ptime s (shiftPiece w p) = _) ↔
      (p ∈ bad a ∧ ptime s p = t)
    rw [(tr w).bad_map, ptime_shift]
    change ((tr w).π p ∈ (tr w).π '' bad a ∧ _) ↔ _
    rw [(tr w).π.injective.mem_set_image, add_left_inj]
  have time : ∀ u : Cell 2, tm s ((tr w).ρ u) = tm s u + (w 0 - w 1) := by
    intro u
    change tm s (u + w) = _
    simp only [tm, Pi.add_apply]
    ring
  have large : largeAt s N₀ ((tr w).map a) (t + (w 0 - w 1)) = (tr w).ρ '' largeAt s N₀ a t := by
    ext v
    obtain ⟨u, rfl⟩ := (tr w).ρ.surjective v
    rw [(tr w).ρ.injective.mem_set_image]
    change (tm s ((tr w).ρ u) = _ ∧ N₀ < Groups.plaqs ((tr w).map a) ((tr w).ρ u)) ↔
      (tm s u = t ∧ N₀ < Groups.plaqs a u)
    rw [time, (tr w).plaqs_map, add_left_inj]
  unfold xT
  rw [set, large, finsum_mem_image (shiftPiece w).injective.injOn,
    finsum_mem_image (tr w).ρ.injective.injOn]
  refine congrArg₂ _ (finsum_mem_congr rfl fun p _ ↦ ?_) (finsum_mem_congr rfl fun u _ ↦ ?_)
  · have e : platesOver ((tr w).map a) (shiftPiece w p) = platesOver a p := plates_tr p
    have f : psiBar (psiR c) rm ρ₀ (shiftPiece w p) = psiBar (psiR c) rm ρ₀ p :=
      psiBar_map (tr w) c rm ρ₀ p
    rw [e, f]
  · rw [(tr w).plaqs_map, chi_map]

namespace Junction

variable (h : Junction r N₀ s j σ τ a b) (ta : Tail s a) (tb : Tail s b)
include h

/-- Near the junction neither the parts nor the glued field have large cells. -/
theorem large_near (u₁ : j - 4 < t) (u₂ : t < j + 4) :
    largeAt s N₀ (glue s j a b) t = ∅ ∧ largeAt s N₀ a t = ∅ ∧ largeAt s N₀ b t = ∅ := by
  have room := h.room
  refine ⟨largeAt_empty h.near h.load fun k k1 k2 ↦ ?_,
    largeAt_empty h.left h.load fun k k1 k2 ↦ h.clear_left.straight k (by omega) (by omega),
    largeAt_empty h.right h.load fun k k1 k2 ↦ h.clear_right.straight k (by omega) (by omega)⟩
  rw [h.texc_left (by omega)]
  exact h.clear_left.straight k (by omega) (by omega)

theorem xT_lt (ht : t < j) : xT rm ρ₀ N₀ c s (glue s j a b) t = xT rm ρ₀ N₀ c s a t := by
  have room := h.room
  have x : ∀ x, t ≤ tm s x → tm s x ≤ t + 1 → glue s j a b x = a x :=
    fun x _ hx ↦ h.glue_left (by omega)
  rcases le_or_gt t (j - 4) with far | near
  · refine xT_congr x (Set.ext fun u ↦ ?_) fun u hu ↦ ?_
    · refine and_congr_right fun e ↦ ?_
      rw [h.plaqs_lt (by omega)]
    · exact h.plaqs_lt (by
        have e : tm s u = t := hu.1
        omega)
  · obtain ⟨e1, e2, -⟩ := h.large_near (t := t) near (by omega)
    refine xT_congr x (e1.trans e2.symm) fun u hu ↦ ?_
    rw [e1] at hu
    exact absurd hu (Set.notMem_empty u)

theorem xT_ge (ht : j ≤ t) : xT rm ρ₀ N₀ c s (glue s j a b) t = xT rm ρ₀ N₀ c s b t := by
  have x : ∀ x, t ≤ tm s x → tm s x ≤ t + 1 → glue s j a b x = b x :=
    fun x hx _ ↦ h.glue_right (by omega)
  rcases le_or_gt (j + 4) t with far | near
  · refine xT_congr x (Set.ext fun u ↦ ?_) fun u hu ↦ ?_
    · refine and_congr_right fun e ↦ ?_
      rw [h.plaqs_gt (by omega)]
    · exact h.plaqs_gt (by
        have e : tm s u = t := hu.1
        omega)
  · obtain ⟨e1, -, e3⟩ := h.large_near (t := t) (by omega) near
    refine xT_congr x (e1.trans e3.symm) fun u hu ↦ ?_
    rw [e1] at hu
    exact absurd hu (Set.notMem_empty u)

end Junction

/-- The x-part of an attached block. -/
theorem xT_attach (room : 7 ≤ r) (load : 27 ≤ N₀) (h : Front r N₀ s T Y σ a)
    (B : Block r N₀ s) (t : ℤ) :
    xT rm ρ₀ N₀ c s (attach T Y a B) t =
      if t < T then xT rm ρ₀ N₀ c s a t else xT rm ρ₀ N₀ c s B.b (t - T) := by
  obtain ⟨e1, -⟩ := place_spec h.at_time.1 B.at_start.1
  have J := junction_attach room load h B
  unfold attach
  split_ifs with q
  · exact Junction.xT_lt J q
  · rw [Junction.xT_ge J (not_lt.1 q), ← xT_tr (a := B.b) (place T Y B.u) (t - T), e1,
      sub_add_cancel]

/-- The x-part of a block is the sum over its times. -/
theorem Block.xB_eq (B : Block r N₀ s) (room : 7 ≤ r) (load : 27 ≤ N₀)
    (large : ∀ u, N₀ < Groups.plaqs B.b u → 0 ≤ tm s u → tm s u < B.n → u ∈ B.large) :
    B.xB rm ρ₀ c = ∑ t ∈ Ico (0 : ℤ) B.n, xT rm ρ₀ N₀ c s B.b t := by
  have near := B.good.near
  have disj : (Ico (0 : ℤ) B.n : Set ℤ).PairwiseDisjoint fun t ↦
      (finite_tpieces near t).toFinset := by
    intro t _ t' _ ne
    change Disjoint (finite_tpieces near t).toFinset (finite_tpieces near t').toFinset
    rw [disjoint_left]
    intro p hp hp'
    rw [mem_toFinset_tpieces near _ p] at hp hp'
    exact ne (hp.2.symm.trans hp'.2)
  have maps : ∀ u ∈ B.large, tm s u ∈ Ico (0 : ℤ) B.n := by
    intro u hu
    unfold Block.large at hu
    rw [mem_filter] at hu
    rw [Finset.mem_Ico]
    exact hu.2.2
  unfold Block.xB winP xT
  rw [sum_biUnion disj, ← sum_fiberwise_of_maps_to maps, sum_add_distrib]
  refine congrArg₂ _ (sum_congr rfl fun t _ ↦ ?_) (sum_congr rfl fun t ht ↦ ?_)
  · rw [finsum_mem_eq_finite_toFinset_sum _ (finite_tpieces near t)]
  · have e : largeAt s N₀ B.b t = ↑(B.large.filter fun u ↦ tm s u = t) := by
      ext u
      rw [coe_filter]
      constructor
      · rintro ⟨e, big⟩
        rw [Finset.mem_Ico] at ht
        exact ⟨large u big (by omega) (by omega), e⟩
      · rintro ⟨hu, e⟩
        unfold Block.large at hu
        rw [mem_filter] at hu
        exact ⟨e, hu.2.1⟩
    rw [e, finsum_mem_coe_finset]

/-- The x-part of a list of blocks. -/
noncomputable def chainX (rm ρ₀ : ℕ) (c : ℝ) (l : List (Block r N₀ s)) : ℝ :=
  (l.map fun B ↦ B.xB rm ρ₀ c).sum

section
variable (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
include room load big

theorem xT_chain_lt (l : List (Block r N₀ s)) :
    ∀ (T Y : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col), Front r N₀ s T Y σ a → ∀ t < T,
      xT rm ρ₀ N₀ c s (chain T Y a l) t = xT rm ρ₀ N₀ c s a t := by
  induction l with
  | nil => intro T Y σ a _ t _; rfl
  | cons B l ih =>
    intro T Y σ a h t ht
    obtain ⟨σ', f⟩ := front_attach room load big h B
    change xT rm ρ₀ N₀ c s (chain _ _ (attach T Y a B) l) t = _
    rw [ih _ _ _ _ f t (by omega), xT_attach room load h B, if_pos ht]

/-- **The x-parts add up.** -/
theorem sum_xT_chain (large : ∀ (B : Block r N₀ s) (u : Cell 2), N₀ < Groups.plaqs B.b u →
      0 ≤ tm s u → tm s u < B.n → u ∈ B.large) (l : List (Block r N₀ s)) :
    ∀ (T Y : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col), Front r N₀ s T Y σ a →
      ∑ t ∈ Ico T (T + chainTime l), xT rm ρ₀ N₀ c s (chain T Y a l) t = chainX rm ρ₀ c l := by
  induction l with
  | nil =>
    intro T Y σ a _
    simp [chainTime, chainX]
  | cons B l ih =>
    intro T Y σ a h
    obtain ⟨σ', f⟩ := front_attach room load big h B
    have n0 := chainTime_nonneg l
    have split : Ico T (T + chainTime (B :: l)) =
        Ico T (T + B.n) ∪ Ico (T + B.n) (T + B.n + chainTime l) := by
      rw [chainTime_cons, Ico_union_Ico_eq_Ico (by omega) (by omega), add_assoc]
    have cons : chainX rm ρ₀ c (B :: l) = B.xB rm ρ₀ c + chainX rm ρ₀ c l := by
      simp [chainX]
    rw [split, sum_union (Ico_disjoint_Ico_consecutive _ _ _), cons]
    change ∑ t ∈ Ico T (T + B.n), xT rm ρ₀ N₀ c s (chain _ _ (attach T Y a B) l) t +
      ∑ t ∈ Ico (T + B.n) (T + B.n + chainTime l),
        xT rm ρ₀ N₀ c s (chain _ _ (attach T Y a B) l) t = _
    rw [ih _ _ _ _ f]
    congr 1
    rw [B.xB_eq room load (large B)]
    refine (sum_bij (fun (i : ℤ) _ ↦ T + i) (fun i hi ↦ ?_) (fun i _ k _ e ↦ ?_)
      (fun t ht ↦ ?_) fun i hi ↦ ?_).symm
    · rw [Finset.mem_Ico] at hi ⊢
      omega
    · omega
    · rw [Finset.mem_Ico] at ht
      exact ⟨t - T, Finset.mem_Ico.2 (by omega), by omega⟩
    · rw [Finset.mem_Ico] at hi
      rw [xT_chain_lt room load big l _ _ _ _ f _ (by omega), xT_attach room load h B,
        if_neg (by omega), add_sub_cancel_left]

end

end ColdIsing.Stepped
