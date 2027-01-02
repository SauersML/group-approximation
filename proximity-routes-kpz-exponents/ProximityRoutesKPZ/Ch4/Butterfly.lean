/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Chapter 4: Reimer's butterfly theorem

For butterflies with distinct tips, there are at least as many points lying both in some red cube
and in some yellow cube as there are butterflies (D. Reimer, *Proof of the van den Berg-Kesten
conjecture*, 2000). The proof is linear algebra: three families of tensor products are pairwise
orthogonal, and each is linearly independent.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace ProximityRoutesKPZ
namespace Ch4

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `e₀ = (1, 1)`, `e₁ = (0, 1)`. -/
def evec (s t : Bool) : ℤ := if s then (if t then 1 else 0) else 1

/-- `f₀ = (1, 0)`, `f₁ = (1, -1)`: `f s` is orthogonal to `e (!s)`. -/
def fvec (s t : Bool) : ℤ := if s then (if t then -1 else 1) else (if t then 0 else 1)

/-- The tensor product of one vector for each coordinate. -/
def tens (u : ι → Bool → ℤ) (x : ι → Bool) : ℝ := ∏ i, (u i (x i) : ℝ)

lemma sum_tens_mul (u v : ι → Bool → ℤ) :
    ∑ x, tens u x * tens v x = ∏ i, ∑ t : Bool, (u i t : ℝ) * (v i t : ℝ) := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun x _ => prod_mul_distrib.symm

lemma ortho_zero (u v : ι → Bool → ℤ) (i : ι) (h : ∑ t : Bool, u i t * v i t = 0) :
    ∑ x, tens u x * tens v x = 0 := by
  rw [sum_tens_mul]
  refine prod_eq_zero (mem_univ i) ?_
  exact_mod_cast h

lemma evec_fvec {s s' : Bool} (h : s ≠ s') : ∑ t : Bool, evec s t * fvec s' t = 0 := by
  revert h
  revert s s'
  decide

lemma evec_fvec_self (s : Bool) : ∑ t : Bool, evec s t * fvec s t ≠ 0 := by
  revert s
  decide

/-- The tensor products of the `e`'s are dual to those of the `f`'s. -/
lemma dual (x y : ι → Bool) :
    (∑ z, tens (fun i => evec (x i)) z * tens (fun i => fvec (y i)) z = 0) ↔ x ≠ y := by
  constructor
  · intro h e
    subst e
    rw [sum_tens_mul, prod_eq_zero_iff] at h
    obtain ⟨i, -, hi⟩ := h
    exact evec_fvec_self (x i) (by exact_mod_cast hi)
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact ortho_zero _ _ i (evec_fvec hi)

lemma indep_of_dual {κ : Type*} [Fintype κ] (v w : κ → (ι → Bool) → ℝ)
    (off : ∀ k k', k ≠ k' → ∑ z, v k z * w k' z = 0) (on : ∀ k, ∑ z, v k z * w k z ≠ 0)
    (c : κ → ℝ) (h : ∀ z, ∑ k, c k * v k z = 0) : c = 0 := by
  funext k'
  have a : ∑ z, (∑ k, c k * v k z) * w k' z = 0 :=
    sum_eq_zero fun z _ => by rw [h z, zero_mul]
  have b : ∑ z, (∑ k, c k * v k z) * w k' z = c k' * ∑ z, v k' z * w k' z := by
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum]
    refine sum_eq_single k' (fun k _ ne => ?_) (fun n => absurd (mem_univ _) n)
    rw [off k k' ne, mul_zero]
  rw [b] at a
  exact (mul_eq_zero.1 a).resolve_right (on k')

/-! ### The butterflies -/

/-- The vector of the butterfly with body `a` and tip `b`, coordinate by coordinate. -/
def gvec (a b : ι → Bool) (i : ι) : Bool → ℤ := if a i = b i then fvec (a i) else evec (a i)

lemma coord_mod2 (a b b' t : Bool) :
    ((if b = false then (1 : ZMod 2) else if t = false then 1 else 0)
      * (((if a = b' then fvec a else evec a) t : ℤ) : ZMod 2))
    = (if b = false then 1 else if t = false then 1 else 0)
      * (if b' = true then 1 else if t = (a != b') then 1 else 0) := by
  revert a b b' t
  decide

lemma coord_sum (a b b' : Bool) :
    (∑ t : Bool, (if b = false then (1 : ZMod 2) else if t = false then 1 else 0)
      * (if b' = true then 1 else if t = (a != b') then 1 else 0))
    = if b = false then (if b' = false then 1 else 0)
      else (if b' = true then 1 else if a = false then 1 else 0) := by
  revert a b b'
  decide

/-- Modulo 2 the vectors of the butterflies are triangular. -/
lemma indep_mod2 (a : (ι → Bool) → ι → Bool) (c : (ι → Bool) → ZMod 2)
    (h : ∀ x : ι → Bool, ∑ b, (((∏ i, gvec (a b) b i (x i)) : ℤ) : ZMod 2) * c b = 0) :
    c = 0 := by
  by_contra ne
  set Z : (ι → Bool) → Finset ι := fun b => univ.filter fun i => b i = false with hZ
  have some : (univ.filter fun b => c b ≠ 0).Nonempty := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 ne
    exact ⟨b, mem_filter.2 ⟨mem_univ _, by simpa using hb⟩⟩
  obtain ⟨b, hb, top⟩ := exists_max_image _ (fun b => (Z b).card) some
  have cb : c b ≠ 0 := (mem_filter.1 hb).2
  set w : (ι → Bool) → ZMod 2 := fun x =>
    ∏ i, (if b i = false then (1 : ZMod 2) else if x i = false then 1 else 0) with hw
  have value : ∀ b', ∑ x, w x * (((∏ i, gvec (a b') b' i (x i)) : ℤ) : ZMod 2)
      = ∏ i, (if b i = false then (if b' i = false then (1 : ZMod 2) else 0)
        else (if b' i = true then 1 else if a b' i = false then 1 else 0)) := by
    intro b'
    have e : ∀ x : ι → Bool, w x * (((∏ i, gvec (a b') b' i (x i)) : ℤ) : ZMod 2)
        = ∏ i, ((if b i = false then (1 : ZMod 2) else if x i = false then 1 else 0)
          * (if b' i = true then 1 else if x i = (a b' i != b' i) then 1 else 0)) := by
      intro x
      rw [hw, Int.cast_prod, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => coord_mod2 (a b' i) (b i) (b' i) (x i)
    simp only [e]
    rw [← Fintype.prod_sum (fun i (t : Bool) =>
      (if b i = false then (1 : ZMod 2) else if t = false then 1 else 0)
        * (if b' i = true then 1 else if t = (a b' i != b' i) then 1 else 0))]
    exact prod_congr rfl fun i _ => coord_sum (a b' i) (b i) (b' i)
  have total : ∑ b', (∑ x, w x * (((∏ i, gvec (a b') b' i (x i)) : ℤ) : ZMod 2)) * c b' = 0 := by
    have : ∑ x, w x * (∑ b', (((∏ i, gvec (a b') b' i (x i)) : ℤ) : ZMod 2) * c b') = 0 :=
      sum_eq_zero fun x _ => by rw [h x, mul_zero]
    simp only [mul_sum, ← mul_assoc] at this
    rw [sum_comm] at this
    simpa only [sum_mul] using this
  rw [sum_eq_single b] at total
  · rw [value b] at total
    have one : ∏ i, (if b i = false then (if b i = false then (1 : ZMod 2) else 0)
        else (if b i = true then 1 else if a b i = false then 1 else 0)) = 1 := by
      refine prod_eq_one fun i _ => ?_
      cases b i <;> simp
    rw [one, one_mul] at total
    exact cb total
  · intro b' _ ne'
    by_cases z : c b' = 0
    · rw [z, mul_zero]
    rw [value b']
    have : ∃ i, b i = false ∧ b' i = true := by
      by_contra no
      push Not at no
      have sub : Z b ⊆ Z b' := by
        intro i hi
        have h1 : b i = false := (mem_filter.1 hi).2
        exact mem_filter.2 ⟨mem_univ _, by simpa using no i h1⟩
      have eq := eq_of_subset_of_card_le sub
        (top b' (mem_filter.2 ⟨mem_univ _, z⟩))
      refine ne' (funext fun i => ?_)
      have m : i ∈ Z b ↔ i ∈ Z b' := by rw [eq]
      simp only [hZ, mem_filter, mem_univ, true_and] at m
      revert m
      cases b i <;> cases b' i <;> simp
    obtain ⟨i, h1, h2⟩ := this
    rw [prod_eq_zero (mem_univ i), zero_mul]
    simp [h1, h2]
  · exact fun n => absurd (mem_univ _) n

/-- The vectors of butterflies with distinct tips are linearly independent. -/
lemma indep_butterfly (a : (ι → Bool) → ι → Bool) (c : (ι → Bool) → ℝ)
    (h : ∀ x : ι → Bool, ∑ b, c b * tens (gvec (a b) b) x = 0) : c = 0 := by
  set M : Matrix (ι → Bool) (ι → Bool) ℤ := fun x b => ∏ i, gvec (a b) b i (x i) with hM
  have d2 : ((Int.castRingHom (ZMod 2)).mapMatrix M).det ≠ 0 := by
    intro z
    obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 z
    refine v0 (indep_mod2 a v fun x => ?_)
    exact congrFun hv x
  have d : M.det ≠ 0 := by
    intro z
    apply d2
    rw [← RingHom.map_det, z, map_zero]
  have dR : ((Int.castRingHom ℝ).mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    simpa using d
  refine eq_zero_of_mulVec_eq_zero dR (funext fun x => ?_)
  rw [Pi.zero_apply, ← h x]
  refine sum_congr rfl fun b _ => ?_
  change (((∏ i, gvec (a b) b i (x i)) : ℤ) : ℝ) * c b = c b * tens (gvec (a b) b) x
  rw [tens, Int.cast_prod, mul_comm]

/-- **Reimer's butterfly theorem.** The butterflies have the tips `b ∈ F` and the bodies `a b`.
The red cube fixes the coordinates where body and tip agree, the yellow cube those where they
differ, both to the value of the body. -/
theorem butterfly (F : Finset (ι → Bool)) (a : (ι → Bool) → ι → Bool)
    (S : Finset (ι → Bool))
    (hS : ∀ x : ι → Bool, (∃ b ∈ F, ∀ i, a b i = b i → x i = a b i) →
      (∃ b ∈ F, ∀ i, a b i ≠ b i → x i = a b i) → x ∈ S) :
    F.card ≤ S.card := by
  classical
  set Y : Finset (ι → Bool) :=
    univ.filter fun x => ¬ ∃ b ∈ F, ∀ i, a b i ≠ b i → x i = a b i with hY
  set R : Finset (ι → Bool) :=
    univ.filter fun x => x ∉ S ∧ x ∉ Y with hR
  let v : R ⊕ (Y ⊕ F) → (ι → Bool) → ℝ :=
    Sum.elim (fun x => tens fun i => evec (x.1 i))
      (Sum.elim (fun y => tens fun i => fvec (y.1 i)) (fun b => tens (gvec (a b.1) b.1)))
  have li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hz : ∀ z, ∑ k, g k * v k z = 0 := fun z => by
      have := congrFun hg z
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
    set p : (ι → Bool) → ℝ := fun z => ∑ x : R, g (.inl x) * tens (fun i => evec (x.1 i)) z
      with hp
    set q : (ι → Bool) → ℝ := fun z => ∑ y : Y, g (.inr (.inl y)) * tens (fun i => fvec (y.1 i)) z
      with hq
    set r : (ι → Bool) → ℝ := fun z => ∑ b : F, g (.inr (.inr b)) * tens (gvec (a b.1) b.1) z
      with hr
    have sum0 : ∀ z, p z + q z + r z = 0 := by
      intro z
      have := hz z
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
      rw [add_assoc]
      exact this
    have cross : ∀ {κ κ' : Type _} [Fintype κ] [Fintype κ'] (c : κ → ℝ) (c' : κ' → ℝ)
        (u : κ → (ι → Bool) → ℝ) (u' : κ' → (ι → Bool) → ℝ),
        (∀ k k', ∑ z, u k z * u' k' z = 0) →
        ∑ z, (∑ k, c k * u k z) * (∑ k', c' k' * u' k' z) = 0 := by
      intro κ κ' _ _ c c' u u' o
      simp only [sum_mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun k _ => ?_
      rw [sum_comm]
      refine sum_eq_zero fun k' _ => ?_
      have e : ∀ z, c k * u k z * (c' k' * u' k' z) = c k * c' k' * (u k z * u' k' z) :=
        fun z => by ring
      simp only [e, ← mul_sum]
      rw [o k k', mul_zero]
    have RnotY : ∀ x : R, x.1 ∉ Y := fun x => (mem_filter.1 x.2).2.2
    have pq : ∑ z, p z * q z = 0 := by
      refine cross _ _ _ _ fun x y => (dual x.1 y.1).2 fun e => ?_
      exact RnotY x (e ▸ y.2)
    have pr : ∑ z, p z * r z = 0 := by
      refine cross _ _ _ _ fun x b => ?_
      have red : ¬ ∀ i, a b.1 i = b.1 i → x.1 i = a b.1 i := by
        intro red
        have yel : ∃ b ∈ F, ∀ i, a b i ≠ b i → x.1 i = a b i := by
          by_contra no
          exact RnotY x (mem_filter.2 ⟨mem_univ _, no⟩)
        exact (mem_filter.1 x.2).2.1 (hS _ ⟨b.1, b.2, red⟩ yel)
      push Not at red
      obtain ⟨i, same, ne⟩ := red
      refine ortho_zero _ _ i ?_
      have e : gvec (a b.1) b.1 i = fvec (a b.1 i) := if_pos same
      rw [e]
      exact evec_fvec ne
    have qr : ∑ z, q z * r z = 0 := by
      refine cross _ _ _ _ fun y b => ?_
      have yel : ¬ ∀ i, a b.1 i ≠ b.1 i → y.1 i = a b.1 i := fun h =>
        (mem_filter.1 y.2).2 ⟨b.1, b.2, h⟩
      push Not at yel
      obtain ⟨i, differ, ne⟩ := yel
      refine ortho_zero _ _ i ?_
      have e : gvec (a b.1) b.1 i = evec (a b.1 i) := if_neg differ
      rw [e]
      simp only [mul_comm (fvec _ _)]
      exact evec_fvec (Ne.symm ne)
    have zero : ∀ s t u : (ι → Bool) → ℝ, (∀ z, s z + t z + u z = 0) → ∑ z, s z * t z = 0 →
        ∑ z, s z * u z = 0 → ∀ z, s z = 0 := by
      intro s t u h h1 h2 z
      have e : ∑ z, s z * s z = 0 := by
        have k : ∑ z, s z * (s z + t z + u z) = 0 :=
          sum_eq_zero fun z _ => by rw [h z, mul_zero]
        simp only [mul_add, sum_add_distrib] at k
        linarith
      have := (sum_eq_zero_iff_of_nonneg fun z _ => mul_self_nonneg (s z)).1 e z (mem_univ _)
      exact mul_self_eq_zero.1 this
    have p0 := zero p q r sum0 pq pr
    have q0 := zero q p r (fun z => by linarith [sum0 z])
      (by simpa only [mul_comm] using pq) qr
    have r0 : ∀ z, r z = 0 := fun z => by linarith [sum0 z, p0 z, q0 z]
    have cp : (fun x : R => g (.inl x)) = 0 := by
      refine indep_of_dual (fun x : R => tens fun i => evec (x.1 i))
        (fun x : R => tens fun i => fvec (x.1 i)) (fun x x' ne => ?_) (fun x h => ?_) _ p0
      · exact (dual x.1 x'.1).2 fun e => ne (Subtype.ext e)
      · exact (dual x.1 x.1).1 h rfl
    have cq : (fun y : Y => g (.inr (.inl y))) = 0 := by
      refine indep_of_dual (fun y : Y => tens fun i => fvec (y.1 i))
        (fun y : Y => tens fun i => evec (y.1 i)) (fun y y' ne => ?_) (fun y h => ?_) _ q0
      · simp only [mul_comm (tens (fun i => fvec _) _)]
        exact (dual y'.1 y.1).2 fun e => ne (Subtype.ext e.symm)
      · simp only [mul_comm (tens (fun i => fvec _) _)] at h
        exact (dual y.1 y.1).1 h rfl
    have cr : (fun b => if h : b ∈ F then g (.inr (.inr ⟨b, h⟩)) else 0) = 0 := by
      refine indep_butterfly a _ fun x => ?_
      rw [← r0 x, hr]
      dsimp only
      rw [← sum_subset (subset_univ F) fun b _ n => by rw [dif_neg n, zero_mul],
        ← sum_coe_sort F]
      exact sum_congr rfl fun b _ => by rw [dif_pos b.2]
    rintro (x | y | b)
    · exact congrFun cp x
    · exact congrFun cq y
    · have := congrFun cr b.1
      simpa [b.2] using this
  have count := li.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at count
  have cover : Fintype.card (ι → Bool) ≤ R.card + Y.card + S.card := by
    have : (univ : Finset (ι → Bool)) ⊆ R ∪ Y ∪ S := by
      intro x _
      simp only [mem_union, hR, mem_filter, mem_univ, true_and]
      by_cases h1 : x ∈ S
      · exact Or.inr h1
      by_cases h2 : x ∈ Y
      · exact Or.inl (Or.inr h2)
      exact Or.inl (Or.inl ⟨h1, h2⟩)
    have := card_le_card this
    rw [card_univ] at this
    exact this.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  omega

end Ch4
end ProximityRoutesKPZ
