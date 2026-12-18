/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Frame.Surface
public import ColdIsingPlusStart.Ising.TrueLaw

/-!
# From the long cylinder to the true law, in the language of the frame

`Ising/TrueLaw` compares the law of the interface in a finite set `C` with that in a subset `D`, in
every dimension and with the heights as whole numbers.  Here `C` is the long cylinder over a base in
`ℤ^k`, the ground state is flat, and `D` is a region in the sense of the frame.

* `massOf_eq_law`: the law of the frame is the law of `Ising/InterfaceLaw`.
* `escapes_cylinder`, `layer_card_le`: the long cylinder has the properties that are needed.
* `trueLaw`, `b7`: the statements `Frame.TrueLaw` and `Frame.B7`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.TrueLaw

open Contours LinkedSets

/-! ## 1. The two notions of a law -/

section Laws

variable {d : ℕ} {η : Site d → ZMod 2} {C Λ U : Finset (Site d)} {β : ℝ}

/-- Plaquettes that touch `C` but not `Λ` count the same for all configurations in `Λ`. -/
theorem exists_cost (η : Site d → ZMod 2) (hΛC : Λ ⊆ C) :
    ∃ c₀ : ℕ, ∀ W ⊆ Λ, cost η C W = cost η Λ W + c₀ := by
  refine ⟨((touching C \ touching Λ).filter fun b ↦ bd η b ≠ 0).card, fun W hW ↦ ?_⟩
  have key : ∀ b : Bond d, b ∉ touching Λ → bd (spins η W) b = bd η b := by
    intro b hb
    have h₁ : b.1 ∉ W := fun h ↦ hb (mem_touching.2 (Or.inl (hW h)))
    have h₂ : b.1 + (Pi.single b.2 1 : Site d) ∉ W := fun h ↦
      hb (mem_touching.2 (Or.inr (hW h)))
    change η b.1 + ind W b.1 + (η (b.1 + (Pi.single b.2 1 : Site d)) +
      ind W (b.1 + (Pi.single b.2 1 : Site d))) = η b.1 + η (b.1 + (Pi.single b.2 1 : Site d))
    rw [ind_of_notMem h₁, ind_of_notMem h₂, add_zero, add_zero]
  have hsub : ∀ b ∈ touching Λ, b ∈ touching C := fun b hb ↦
    mem_touching.2 ((mem_touching.1 hb).imp (fun h ↦ hΛC h) fun h ↦ hΛC h)
  unfold cost
  refine Eq.trans (congrArg Finset.card (Finset.ext fun b ↦ ?_))
    (Finset.card_union_eq_card_add_card.2 (Finset.disjoint_left.2 fun b hb hb' ↦ ?_))
  · rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_sdiff]
    by_cases hb : b ∈ touching Λ
    · exact ⟨fun h ↦ Or.inl ⟨hb, h.2⟩, fun h ↦ ⟨hsub b hb, h.elim (fun h ↦ h.2) fun h ↦
        absurd hb h.1.2⟩⟩
    · rw [key b hb]
      exact ⟨fun h ↦ Or.inr ⟨⟨h.1, hb⟩, h.2⟩, fun h ↦ h.elim (fun h ↦ absurd h.1 hb) fun h ↦
        ⟨h.1.1, h.2⟩⟩
  · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hb').1).2 (Finset.mem_filter.1 hb).1

/-- The law does not depend on the set `C` in which the plaquettes are counted. -/
theorem massOf_eq_law (hΛC : Λ ⊆ C) (hU : U ⊆ Λ) : Bubbles.massOf β η Λ U = law η C Λ β U := by
  obtain ⟨c₀, hc₀⟩ := exists_cost η hΛC
  have e₁ : ∀ W ⊆ Λ, weight η C β W = Real.exp (-β * c₀) * Real.exp (-β * cost η Λ W) := by
    intro W hW
    unfold weight
    rw [hc₀ W hW, ← Real.exp_add, Nat.cast_add]
    congr 1
    ring
  have hsub : ∀ V ∈ bubbles η Λ U, symmDiff U V ⊆ Λ := by
    intro V hV x hx
    rcases Finset.mem_symmDiff.1 hx with h | h
    · exact hU h.1
    · exact (mem_bubbles.1 hV).1 h.1
  have e₂ : Bubbles.farSets η Λ U = bubbles η Λ U :=
    Finset.ext fun V ↦ by rw [Bubbles.mem_farSets, mem_bubbles]
  have e₃ : total η C Λ β =
      Real.exp (-β * c₀) * ∑ W ∈ Λ.powerset, Real.exp (-β * cost η Λ W) := by
    unfold total
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun W hW ↦ e₁ W (Finset.mem_powerset.1 hW)
  have e₄ : mass η C Λ β U =
      Real.exp (-β * c₀) * ∑ V ∈ bubbles η Λ U, Real.exp (-β * cost η Λ (symmDiff U V)) := by
    unfold mass
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun V hV ↦ e₁ _ (hsub V hV)
  unfold law Bubbles.massOf Bubbles.prob
  rw [e₂, e₃, e₄, ← Finset.sum_div, mul_div_mul_left _ _ (Real.exp_pos _).ne']

end Laws

/-! ## 2. The flat ground state and the long cylinder -/

section Flat

variable {k : ℕ} {C Λ : Finset (Site (k + 1))} {β : ℝ}

theorem ground_of_neg {x : Site (k + 1)} (h : x 0 < 0) : Frame.ground k x = 1 := by
  unfold Frame.ground
  exact ite_eq_left h

theorem ground_of_nonneg {x : Site (k + 1)} (h : ¬ x 0 < 0) : Frame.ground k x = 0 := by
  unfold Frame.ground
  exact ite_eq_right h

open scoped Classical in
theorem flatInterfaces_eq (Λ : Finset (Site (k + 1))) :
    Frame.flatInterfaces Λ = interfaces (Frame.ground k) Λ := by
  refine Finset.ext fun U ↦ ?_
  rw [mem_interfaces]
  unfold Frame.flatInterfaces
  rw [Finset.mem_filter, Finset.mem_powerset]

theorem avg_eq (hd : 2 ≤ k + 1) (hΛ : Escapes (Frame.ground k) Λ) (hΛC : Λ ⊆ C) (β : ℝ)
    (f : Finset (Site (k + 1)) → ℝ) :
    Frame.avg (Frame.flatInterfaces Λ) (Bubbles.massOf β (Frame.ground k) Λ) f =
      ∑ U ∈ interfaces (Frame.ground k) Λ, law (Frame.ground k) C Λ β U * f U := by
  have e : ∀ U ∈ interfaces (Frame.ground k) Λ,
      Bubbles.massOf β (Frame.ground k) Λ U = law (Frame.ground k) C Λ β U :=
    fun U hU ↦ massOf_eq_law hΛC (mem_interfaces.1 hU).1
  have e' : ∑ U ∈ interfaces (Frame.ground k) Λ, Bubbles.massOf β (Frame.ground k) Λ U = 1 :=
    (Finset.sum_congr rfl e).trans (sum_law hd hΛ C β)
  unfold Frame.avg
  rw [flatInterfaces_eq, e', div_one]
  exact Finset.sum_congr rfl fun U hU ↦ by rw [e U hU]

theorem vari_eq (hd : 2 ≤ k + 1) (hΛ : Escapes (Frame.ground k) Λ) (hΛC : Λ ⊆ C) (β : ℝ)
    (f : Finset (Site (k + 1)) → ℝ) :
    Frame.vari (Frame.flatInterfaces Λ) (Bubbles.massOf β (Frame.ground k) Λ) f =
      ∑ U ∈ interfaces (Frame.ground k) Λ, law (Frame.ground k) C Λ β U *
        (f U - ∑ V ∈ interfaces (Frame.ground k) Λ, law (Frame.ground k) C Λ β V * f V) ^ 2 := by
  unfold Frame.vari
  rw [avg_eq hd hΛ hΛC β f]
  exact avg_eq hd hΛ hΛC β _

open scoped Classical in
theorem chance_eq (hd : 2 ≤ k + 1) (hΛ : Escapes (Frame.ground k) Λ) (hΛC : Λ ⊆ C) (β : ℝ)
    (p : Finset (Site (k + 1)) → Prop) :
    Frame.chance (Frame.flatInterfaces Λ) (Bubbles.massOf β (Frame.ground k) Λ) p =
      lawOf (Frame.ground k) C Λ β p := by
  unfold Frame.chance lawOf
  rw [avg_eq hd hΛ hΛC β, Finset.sum_filter]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  by_cases h : p U
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem mem_cylinder {Q : Finset (Site k)} {p q : ℕ} {x : Site (k + 1)} :
    x ∈ Frame.cylinder Q p q ↔ -(p : ℤ) ≤ x 0 ∧ x 0 < q ∧ Fin.tail x ∈ Q := by
  unfold Frame.cylinder
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, e⟩
    have h := Finset.mem_product.1 hy
    have h₁ := Finset.mem_Ico.1 h.1
    have e₁ : x 0 = y.1 := by
      subst e
      exact Fin.cons_zero (α := fun _ ↦ ℤ) y.1 y.2
    have e₂ : Fin.tail x = y.2 := by
      subst e
      exact Fin.tail_cons (α := fun _ ↦ ℤ) y.1 y.2
    rw [e₁, e₂]
    exact ⟨h₁.1, h₁.2, h.2⟩
  · intro h
    exact ⟨(x 0, Fin.tail x), Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨h.1, h.2.1⟩, h.2.2⟩,
      Fin.cons_self_tail x⟩

/-- From each site outside the long cylinder a vertical line leads to infinity, upwards from the
heights `0, 1, …` and downwards from the others. -/
theorem escapes_cylinder (Q : Finset (Site k)) (H : ℕ) :
    Escapes (Frame.ground k) (Frame.cylinder Q H H) := by
  intro x hx
  have htail : ∀ a : ℤ, Fin.tail (x + (Pi.single 0 a : Site (k + 1))) = Fin.tail x :=
    fun a ↦ funext fun j ↦ add_single_ne x (Fin.succ_ne_zero j) a
  refine ⟨0, ?_⟩
  by_cases h : x 0 < 0
  · refine Or.inr fun n ↦ ?_
    have h₁ := add_single_same x 0 (-(n : ℤ))
    have h₂ : (x + (Pi.single 0 (-(n : ℤ)) : Site (k + 1))) 0 < 0 := by
      rw [h₁]
      omega
    refine ⟨fun hmem ↦ hx ?_, ?_⟩
    · obtain ⟨h₃, _, h₅⟩ := mem_cylinder.1 hmem
      rw [h₁] at h₃
      rw [htail] at h₅
      exact mem_cylinder.2 ⟨by omega, by omega, h₅⟩
    · rw [ground_of_neg h₂, ground_of_neg h]
  · refine Or.inl fun n ↦ ?_
    have h₁ := add_single_same x 0 (n : ℤ)
    have h₂ : ¬ (x + (Pi.single 0 (n : ℤ) : Site (k + 1))) 0 < 0 := by
      rw [h₁]
      omega
    refine ⟨fun hmem ↦ hx ?_, ?_⟩
    · obtain ⟨_, h₄, h₅⟩ := mem_cylinder.1 hmem
      rw [h₁] at h₄
      rw [htail] at h₅
      exact mem_cylinder.2 ⟨by omega, by omega, h₅⟩
    · rw [ground_of_nonneg h₂, ground_of_nonneg h]

/-- A layer of the cylinder has at most `2 * (k + 1)` plaquettes for each cell of the base. -/
theorem layer_card_le (Q : Finset (Site k)) (H : ℕ) (s : ℤ) :
    ((layer 0 (Frame.cylinder Q H H) s).card : ℝ) ≤ 2 * (((k + 1 : ℕ) : ℝ) * Q.card) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset (Site k × Fin (k + 1)), T = Q ×ˢ Finset.univ := ⟨_, rfl⟩
  have hTcard : T.card = Q.card * (k + 1) := by
    rw [hT, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hsub : layer 0 (Frame.cylinder Q H H) s ⊆
      T.image (fun q ↦ ((Fin.cons s q.1 : Site (k + 1)), q.2)) ∪
        T.image fun q ↦ ((Fin.cons (s + (Pi.single q.2 1 : Site (k + 1)) 0) q.1 : Site (k + 1)) -
          (Pi.single q.2 1 : Site (k + 1)), q.2) := by
    intro b hb
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 hb
    rcases mem_touching.1 h₁ with h | h
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(Fin.tail b.1, b.2), ?_, ?_⟩)
      · rw [hT]
        exact Finset.mem_product.2 ⟨(mem_cylinder.1 h).2.2, Finset.mem_univ _⟩
      · refine Prod.ext ?_ rfl
        rw [← h₂]
        exact Fin.cons_self_tail b.1
    · refine Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(Fin.tail (b.1 + (Pi.single b.2 1 : Site (k + 1))), b.2), ?_, ?_⟩)
      · rw [hT]
        exact Finset.mem_product.2 ⟨(mem_cylinder.1 h).2.2, Finset.mem_univ _⟩
      · refine Prod.ext ?_ rfl
        rw [← h₂]
        exact sub_eq_of_eq_add (Fin.cons_self_tail (b.1 + (Pi.single b.2 1 : Site (k + 1))))
  have h₁ : (layer 0 (Frame.cylinder Q H H) s).card ≤ T.card + T.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le))
  rw [hTcard] at h₁
  have h₂ : ((layer 0 (Frame.cylinder Q H H) s).card : ℝ) ≤
      Q.card * ((k + 1 : ℕ) : ℝ) + Q.card * ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast h₁
  linarith

/-- The slab in whole numbers. -/
theorem not_inSlab_iff (ρ : ℝ) (U : Finset (Site (k + 1))) :
    ¬ Frame.InSlab ρ U ↔ ∃ x ∈ U, ⌊ρ⌋ - 1 < x 0 ∨ x 0 ≤ -⌊ρ⌋ - 1 := by
  constructor
  · intro h
    by_contra hcon
    refine h fun x hx ↦ ⟨?_, ?_⟩
    · have h₁ : -x 0 ≤ ⌊ρ⌋ := by
        by_contra h'
        exact hcon ⟨x, hx, Or.inr (by omega)⟩
      have h₂ := Int.le_floor.1 h₁
      rw [Int.cast_neg] at h₂
      linarith
    · have h₁ : x 0 + 1 ≤ ⌊ρ⌋ := by
        by_contra h'
        exact hcon ⟨x, hx, Or.inl (by omega)⟩
      have h₂ := Int.le_floor.1 h₁
      rwa [Int.cast_add, Int.cast_one] at h₂
  · rintro ⟨x, hx, h⟩ hU
    obtain ⟨h₁, h₂⟩ := hU x hx
    have h₃ : -x 0 ≤ ⌊ρ⌋ := Int.le_floor.2 (by rw [Int.cast_neg]; linarith)
    have h₄ : x 0 + 1 ≤ ⌊ρ⌋ := Int.le_floor.2 (by rw [Int.cast_add, Int.cast_one]; exact h₂)
    omega

theorem floor_add_le {x y : ℝ} {n : ℕ} (h : x + n ≤ y) : ⌊x⌋ + (n : ℤ) ≤ ⌊y⌋ := by
  refine Int.le_floor.2 ?_
  rw [Int.cast_add, Int.cast_natCast]
  linarith [Int.floor_le x]

end Flat

/-! ## 3. The statement of the frame -/

/-- **From the long cylinder to the true law.** -/
theorem trueLaw {k : ℕ} (hk : 1 ≤ k) : Frame.TrueLaw k := by
  refine ⟨120 * ((k + 1 : ℕ) : ℝ), 120 * ((k + 1 : ℕ) : ℝ),
    fun β hβ Q H r δ δ' D hr hD hH hδ' hle ↦ ?_⟩
  have hd : 2 ≤ k + 1 := by omega
  obtain ⟨C, hCdef⟩ : ∃ C, C = Frame.cylinder Q H H := ⟨_, rfl⟩
  have hC : Escapes (Frame.ground k) C := by
    rw [hCdef]
    exact escapes_cylinder Q H
  have hDC : D ⊆ C := by
    rw [hCdef]
    exact hD.inside
  have hfree : ∀ x ∈ C, -(4 * r) ≤ ((x 0 : ℤ) : ℝ) → ((x 0 : ℤ) : ℝ) + 1 ≤ 4 * r → x ∈ D := by
    rw [hCdef]
    exact hD.free
  have hA : ∀ s, ((layer 0 C s).card : ℝ) ≤ 2 * (((k + 1 : ℕ) : ℝ) * Q.card) := by
    rw [hCdef]
    exact layer_card_le Q H
  rw [← hCdef] at hH ⊢
  rw [chance_eq hd hC (Finset.Subset.refl C) β] at hH
  -- the numbers
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, (n : ℝ) ≤ r ∧ r < n + 1 :=
    ⟨⌊r⌋₊, Nat.floor_le (by linarith), Nat.lt_floor_add_one r⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-((β - 120 * ((k + 1 : ℕ) : ℝ)) * r / 2)) := ⟨_, rfl⟩
  rw [← hE] at hδ'
  subst hδ'
  have hE₀ : 0 ≤ E := by
    rw [hE]
    exact (Real.exp_pos _).le
  have hK : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 (by omega)
  have hβ' : 120 * ((k + 1 : ℕ) : ℝ) ≤ β := hβ
  have hH' : lawOf (Frame.ground k) C C β
      (fun U ↦ ∃ x ∈ U, ⌊r⌋ - 1 < x 0 ∨ x 0 ≤ -⌊r⌋ - 1) ≤ δ := by
    refine le_trans (lawOf_mono fun U _ hU ↦ ?_) hH
    exact (not_inSlab_iff r U).2 hU
  have hδ₀ : 0 ≤ δ := (lawOf_nonneg _ _ _ _ _).trans hH'
  have hδK : δ ≤ ((k + 1 : ℕ) : ℝ) * δ := le_mul_of_one_le_left hδ₀ hK
  have hX : 0 ≤ ((k + 1 : ℕ) : ℝ) * (Q.card * E) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hE₀)
  have hR : 2 * (((k + 1 : ℕ) : ℝ) * Q.card) * Real.exp (-(β - 24 * ((k + 1 : ℕ) : ℝ)) * n) ≤
      2 * (((k + 1 : ℕ) : ℝ) * Q.card) * E := by
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    rw [hE, Real.exp_le_exp]
    have h : (β - 120 * ((k + 1 : ℕ) : ℝ)) * (r / 2) ≤ (β - 24 * ((k + 1 : ℕ) : ℝ)) * n :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  -- the heights
  have hr₁ : (2 : ℤ) ≤ ⌊r⌋ := Int.le_floor.2 (by rw [Int.cast_ofNat]; exact hr)
  have hr₂ : ⌊r⌋ + (n : ℤ) ≤ ⌊2 * r⌋ := floor_add_le (by linarith)
  have hr₃ : ⌊2 * r⌋ + ((n + 1 : ℕ) : ℤ) ≤ ⌊4 * r⌋ :=
    floor_add_le (by rw [Nat.cast_add, Nat.cast_one]; linarith)
  rw [Nat.cast_add, Nat.cast_one] at hr₃
  have hup : ∀ x ∈ C, x ∉ D → Frame.ground k x = 0 → ⌊4 * r⌋ - 1 < x 0 := by
    intro x hx hxD hη
    have h₀ : ¬ x 0 < 0 := fun h ↦ zero_ne_one_mod (hη.symm.trans (ground_of_neg h))
    by_contra hcon
    have h₁ : x 0 + 1 ≤ ⌊4 * r⌋ := by omega
    have h₂ := Int.le_floor.1 h₁
    rw [Int.cast_add, Int.cast_one] at h₂
    have h₃ : (0 : ℝ) ≤ ((x 0 : ℤ) : ℝ) := Int.cast_nonneg (not_lt.1 h₀)
    exact hxD (hfree x hx (by linarith) h₂)
  have hdown : ∀ x ∈ C, x ∉ D → Frame.ground k x = 1 → x 0 ≤ -⌊4 * r⌋ - 1 := by
    intro x hx hxD hη
    have h₀ : x 0 < 0 := by
      by_contra h
      exact zero_ne_one_mod ((ground_of_nonneg h).symm.trans hη)
    by_contra hcon
    have h₁ : -x 0 ≤ ⌊4 * r⌋ := by omega
    have h₂ := Int.le_floor.1 h₁
    rw [Int.cast_neg] at h₂
    have h₃ : ((x 0 + 1 : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.2 (by omega)
    rw [Int.cast_add, Int.cast_one, Int.cast_zero] at h₃
    exact hxD (hfree x hx (by linarith) (by linarith))
  obtain ⟨main₁, main₂⟩ := true_law (k := (0 : Fin (k + 1))) (n := n) (a₁ := ⌊r⌋ - 1)
    (a₂ := ⌊2 * r⌋ - 1) (a₃ := ⌊4 * r⌋ - 1) (b₁ := -⌊r⌋ - 1) (b₂ := -⌊2 * r⌋ - 1)
    (b₃ := -⌊4 * r⌋ - 1) hd hC hD.escapes hDC (by linarith) hA hR (by linarith) (by linarith)
    (by omega) (by omega) (by omega) (by omega)
    (fun x hx ↦ ground_of_nonneg (by omega)) (fun x hx ↦ ground_of_neg (by omega))
    hup hdown hH'
  have bad : lawOf (Frame.ground k) C D β (fun U ↦ ¬ Frame.InSlab (2 * r) U) ≤
      120 * ((k + 1 : ℕ) : ℝ) * (δ + Q.card * E) := by
    refine le_trans (lawOf_mono fun U _ hU ↦ ?_) (main₁.trans (by linarith))
    exact (not_inSlab_iff (2 * r) U).1 hU
  have good : ∀ U : Finset (Site (k + 1)), Frame.InSlab (2 * r) U →
      ¬ ∃ x ∈ U, ⌊2 * r⌋ - 1 < x 0 ∨ x 0 ≤ -⌊2 * r⌋ - 1 :=
    fun U hU h ↦ (not_inSlab_iff (2 * r) U).2 h hU
  refine ⟨?_, fun U hU hslab ↦ ?_, fun g a b hg ↦ ?_⟩
  · rw [chance_eq hd hD.escapes hDC β]
    exact bad
  · rw [flatInterfaces_eq] at hU
    have hUD := (mem_interfaces.1 hU).1
    rw [massOf_eq_law (Finset.Subset.refl C) (hUD.trans hDC), massOf_eq_law hDC hUD]
    exact main₂ U (good U hslab)
  · classical
    rw [vari_eq hd hD.escapes hDC β g, vari_eq hd hC (Finset.Subset.refl C) β]
    refine variance_compare (S := Frame.InSlab (2 * r)) (fun U _ ↦ law_nonneg _ _ _ _ U)
      (fun U _ ↦ law_nonneg _ _ _ _ U) (sum_law hd hC C β) (sum_law hd hD.escapes C β)
      (fun U hU hslab ↦ ⟨?_, (main₂ U (good U hslab)).2⟩) (le_trans (le_of_eq ?_) bad) hg
      (fun U ↦ ?_) fun U hslab ↦ ?_
    · have hU' := mem_interfaces.1 hU
      exact mem_interfaces.2 ⟨hU'.1.trans hDC, hU'.2⟩
    · unfold lawOf
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      by_cases h : Frame.InSlab (2 * r) U
      · rw [ite_eq_left h, ite_eq_right (not_not.2 h)]
      · rw [ite_eq_right h, ite_eq_left h]
    · unfold Frame.cutOff
      split_ifs
      · exact hg U
      · exact hg ∅
    · unfold Frame.cutOff
      exact ite_eq_left hslab

/-- The part `B7` of the frame. -/
theorem b7 : Frame.B7 := fun _ hk ↦ trueLaw (one_le_two.trans hk)

end ColdIsing.TrueLaw
