/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.Ell
public import RankOneMERigidity.Chains.Rips

/-!
# Cochains of the ordered Rips complex of a group
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Pull

open ContinuousLinearMap Finset Finsupp Lib.Chains
open scoped InnerProductSpace ComplexConjugate

/-- A set of pairs which may lie in a common simplex, invariant and with finite neighbourhoods. -/
structure Sc (G : Type) [Group G] where
  near : G → G → Prop
  mul : ∀ s a b : G, near (s * a) (s * b) ↔ near a b
  finite : {g : G | near 1 g}.Finite

variable {G : Type} [Group G] (R : Sc G)

/-- The vertices of a simplex are pairwise near. -/
def Rips {n : ℕ} (t : Fin n → G) : Prop := ∀ i j, R.near (t i) (t j)

/-- The simplices with `n` vertices. -/
abbrev Tup (n : ℕ) := {t : Fin n → G // Rips R t}

theorem rips_mul {n : ℕ} (s : G) (t : Fin n → G) : Rips R ((s * ·) ∘ t) ↔ Rips R t :=
  forall_congr' fun _ => forall_congr' fun _ => R.mul _ _ _

theorem rips_comp {n m : ℕ} {t : Fin n → G} (h : Rips R t) (f : Fin m → Fin n) :
    Rips R (t ∘ f) := fun _ _ => h _ _

/-- Translation of simplices. -/
def tact (s : G) (n : ℕ) : Tup R n ≃ Tup R n where
  toFun t := ⟨(s * ·) ∘ t.1, (rips_mul R s t.1).2 t.2⟩
  invFun t := ⟨(s⁻¹ * ·) ∘ t.1, (rips_mul R s⁻¹ t.1).2 t.2⟩
  left_inv t := Subtype.ext (funext fun _ => inv_mul_cancel_left _ _)
  right_inv t := Subtype.ext (funext fun _ => mul_inv_cancel_left _ _)

/-- The elements near `1`. -/
def ball : Finset G := R.finite.toFinset

theorem near_mem_ball {a b : G} (h : R.near a b) : a⁻¹ * b ∈ ball R := by
  rw [ball, Set.Finite.mem_toFinset]
  change R.near 1 (a⁻¹ * b)
  rw [← R.mul a, mul_one, mul_inv_cancel_left]
  exact h

open Classical in
/-- The simplices with first vertex in `F`. -/
def starts (F : Finset G) (n : ℕ) : Finset (Tup R (n + 1)) :=
  ((F ×ˢ Fintype.piFinset fun _ : Fin (n + 1) => ball R).image
    fun p i => p.1 * p.2 i).subtype (Rips R)

theorem mem_starts {F : Finset G} {n : ℕ} {t : Tup R (n + 1)} (h : t.1 0 ∈ F) :
    t ∈ starts R F n := by
  classical
  rw [starts, mem_subtype, mem_image]
  refine ⟨(t.1 0, fun i => (t.1 0)⁻¹ * t.1 i), mem_product.2 ⟨h, Fintype.mem_piFinset.2
    fun i => near_mem_ball R (t.2 0 i)⟩, funext fun i => mul_inv_cancel_left _ _⟩

theorem card_starts (F : Finset G) (n : ℕ) :
    (starts R F n).card ≤ F.card * (ball R).card ^ (n + 1) := by
  classical
  rw [starts, card_subtype]
  refine (card_filter_le _ _).trans (card_image_le.trans_eq ?_)
  rw [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

/-- The values of a cochain, extended by zero. -/
def ext0 {n : ℕ} (v : L2 (Tup R n)) (t : Fin n → G) : ℂ :=
  open Classical in if h : Rips R t then v ⟨t, h⟩ else 0

theorem ext0_val {n : ℕ} (v : L2 (Tup R n)) (t : Tup R n) : ext0 R v t.1 = v t := by
  unfold ext0
  rw [dif_pos t.2]

/-- A cochain evaluated on a chain. -/
def ev {n : ℕ} (v : L2 (Tup R n)) : Ch G n →ₗ[ℝ] ℂ := linearCombination ℝ (ext0 R v)

theorem ev_single {n : ℕ} (v : L2 (Tup R n)) (t : Fin n → G) :
    ev R v (single t 1) = ext0 R v t := by
  rw [ev, linearCombination_single, one_smul]

/-- The row of a chain. -/
def row {n : ℕ} (c : Ch G n) : Tup R n →₀ ℝ := by
  classical exact c.subtypeDomain (Rips R)

@[simp] theorem row_apply {n : ℕ} (c : Ch G n) (t : Tup R n) : row R c t = c t.1 := by
  classical rfl

theorem rowv_row {I : Type*} {n : ℕ} (c : I → Ch G n) (v : L2 (Tup R n)) (i : I)
    (h : ∀ t ∈ (c i).support, Rips R t) :
    rowv (fun i => row R (c i)) v i = ev R v (c i) := by
  classical
  rw [ev, linearCombination_apply, Finsupp.sum, rowv]
  refine sum_bij (fun t _ => t.1) (fun t ht => ?_) (fun a _ b _ h => Subtype.ext h)
    (fun t ht => ?_) fun t _ => ?_
  · rw [Finsupp.mem_support_iff] at ht ⊢
    rwa [row_apply] at ht
  · refine ⟨⟨t, h t ht⟩, ?_, rfl⟩
    rw [Finsupp.mem_support_iff, row_apply]
    exact Finsupp.mem_support_iff.1 ht
  · rw [row_apply, ext0_val, Complex.real_smul]

theorem card_row_le {n : ℕ} (c : Ch G n) (s : Finset (Tup R n))
    (h : ∀ t : Tup R n, c t.1 ≠ 0 → t ∈ s) : (row R c).support.card ≤ s.card :=
  card_le_card fun t ht => h t (by rwa [Finsupp.mem_support_iff, row_apply] at ht)

/-! ### The coboundary -/

theorem rips_of_mem_bd {n : ℕ} {t : Fin (n + 1) → G} (ht : Rips R t) {y : Fin n → G}
    (hy : y ∈ (bd n (single t 1)).support) : ∃ i : Fin (n + 1), y = t ∘ i.succAbove := by
  classical
  rw [bd_single] at hy
  obtain ⟨i, -, hi⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hy)
  exact ⟨i, mem_singleton.1 (support_single_subset (support_smul hi))⟩

theorem rips_bd {n : ℕ} {t : Fin (n + 1) → G} (ht : Rips R t) :
    ∀ y ∈ (bd n (single t 1)).support, Rips R y := fun y hy => by
  obtain ⟨i, rfl⟩ := rips_of_mem_bd R ht hy
  exact rips_comp R ht _

theorem abs_bd_le {n : ℕ} (t : Fin (n + 1) → G) (y : Fin n → G) :
    |bd n (single t 1) y| ≤ (n + 1 : ℕ) := by
  classical
  rw [bd_single, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_ :
    _ ≤ ∑ _i : Fin (n + 1), (1 : ℝ)).trans_eq (by simp))
  rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]
  split <;> simp

/-- The rows of the coboundary. -/
def dRow (n : ℕ) : Tup R (n + 1) → Tup R n →₀ ℝ := fun t => row R (bd n (single t.1 1))

theorem sparse_dRow (n : ℕ) : ∃ N, Sparse (dRow R (n + 1)) N := by
  classical
  set N := (n + 2) + (ball R).card ^ (n + 3) with hN
  refine ⟨N, ⟨fun t => ?_, fun s => ?_, fun t s => ?_⟩⟩
  · refine (card_row_le R _ ((univ.image fun i : Fin (n + 2) => t.1 ∘ i.succAbove).subtype
      (Rips R)) fun y hy => ?_).trans ?_
    · obtain ⟨i, hi⟩ := rips_of_mem_bd R t.2 (Finsupp.mem_support_iff.2 hy)
      rw [mem_subtype, mem_image]
      exact ⟨i, mem_univ _, hi.symm⟩
    · rw [card_subtype]
      refine (card_filter_le _ _).trans (card_image_le.trans ?_)
      rw [card_univ, Fintype.card_fin]
      exact Nat.le_add_right _ _
  · refine ⟨starts R ((ball R).image fun b => s.1 0 * b⁻¹) (n + 1), ?_, fun t ht => ?_⟩
    · exact (card_starts R _ _).trans ((Nat.mul_le_mul_right _ card_image_le).trans
        (by rw [← pow_succ']; exact le_add_self))
    · rw [dRow, row_apply] at ht
      obtain ⟨i, hi⟩ := rips_of_mem_bd R t.2 (Finsupp.mem_support_iff.2 ht)
      refine mem_starts R (mem_image.2 ⟨(t.1 0)⁻¹ * s.1 0, near_mem_ball R ?_, by group⟩)
      rw [hi]
      exact t.2 _ _
  · rw [dRow, row_apply]
    refine (abs_bd_le _ _).trans ?_
    exact_mod_cast Nat.le_add_right _ _

/-- The coboundary. -/
def dop (n : ℕ) : L2 (Tup R n) →L[ℂ] L2 (Tup R (n + 1)) := sop (dRow R n)

theorem dop_apply (n : ℕ) (v : L2 (Tup R (n + 1))) (t : Tup R (n + 2)) :
    dop R (n + 1) v t = ev R v (bd (n + 1) (single t.1 1)) := by
  obtain ⟨N, h⟩ := sparse_dRow R n
  rw [dop, sop_apply h]
  exact rowv_row R (fun t : Tup R (n + 2) => bd (n + 1) (single t.1 1)) v t (rips_bd R t.2)

/-! ### Translations -/

/-- The translation of cochains: `(tr s v) (s t) = v t`. -/
def tr (s : G) (n : ℕ) : L2 (Tup R n) ≃ₗᵢ[ℂ] L2 (Tup R n) := perm (tact R s n)

theorem tr_apply (s : G) {n : ℕ} (v : L2 (Tup R n)) (t : Tup R n) :
    tr R s n v (tact R s n t) = v t := by
  rw [tr, perm_apply, Equiv.symm_apply_apply]

theorem tr_apply' (s : G) {n : ℕ} (v : L2 (Tup R n)) (t : Tup R n) :
    tr R s n v t = v (tact R s⁻¹ n t) := rfl

theorem ext0_tr (s : G) {n : ℕ} (v : L2 (Tup R n)) (t : Fin n → G) :
    ext0 R (tr R s n v) ((s * ·) ∘ t) = ext0 R v t := by
  unfold ext0
  by_cases h : Rips R t
  · rw [dif_pos ((rips_mul R s t).2 h), dif_pos h]
    exact tr_apply R s v ⟨t, h⟩
  · rw [dif_neg (mt (rips_mul R s t).1 h), dif_neg h]

theorem ev_tr (s : G) {n : ℕ} (v : L2 (Tup R n)) (c : Ch G n) :
    ev R (tr R s n v) (push (s * ·) n c) = ev R v c := by
  have h : (ev R (tr R s n v)).comp (push (s * ·) n) = ev R v := by
    refine lhom_ext' fun x => LinearMap.ext_ring ?_
    change ev R (tr R s n v) (push (s * ·) n (single x 1)) = ev R v (single x 1)
    rw [push_single, ev_single, ev_single, ext0_tr]
  exact LinearMap.congr_fun h c

theorem dop_tr (s : G) (n : ℕ) (v : L2 (Tup R (n + 1))) :
    dop R (n + 1) (tr R s _ v) = tr R s _ (dop R (n + 1) v) := by
  ext t
  obtain ⟨u, rfl⟩ := (tact R s (n + 2)).surjective t
  rw [tr_apply, dop_apply, dop_apply]
  have e : single (tact R s (n + 2) u).1 (1 : ℝ) = push (s * ·) (n + 2) (single u.1 1) := by
    rw [push_single]
    rfl
  rw [e, bd_push, ev_tr]

end RankOneMERigidity.Lib.Pull
