/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch4.Reimer

/-!
# Chapter 4: Reimer's inequality for finite products of finite probability spaces

From the cube: code each factor by `m` fair bits, with frequencies that tend to its weights.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter
open scoped Topology

namespace ProximityRoutesKPZ
namespace Ch4

/-- Frequencies with denominator `2^m` for the weights `w` of a finite type. -/
lemma dyadic_counts {α : Type*} [Fintype α] (w : α → ℝ) (w0 : ∀ a, 0 ≤ w a)
    (w1 : ∑ a, w a = 1) :
    ∃ c : ℕ → α → ℕ, (∀ m, ∑ a, c m a = 2 ^ m) ∧
      ∀ a, Tendsto (fun m => (c m a : ℝ) / 2 ^ m) atTop (𝓝 (w a)) := by
  set k := Fintype.card α with hk
  set e := Fintype.equivFin α with he
  set v : ℕ → ℝ := fun j => if h : j < k then w (e.symm ⟨j, h⟩) else 0 with hv
  set S : ℕ → ℝ := fun j => ∑ i ∈ range j, v i with hS
  have v0 : ∀ j, 0 ≤ v j := by
    intro j
    simp only [hv]
    split
    · exact w0 _
    · exact le_rfl
  have S0 : ∀ j, 0 ≤ S j := fun j => sum_nonneg fun i _ => v0 i
  have vfin : ∀ i : Fin k, v i.1 = w (e.symm i) := fun i => dif_pos i.2
  have Sk : S k = 1 := by
    simp only [hS]
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [vfin]
    rw [Equiv.sum_comp e.symm w, w1]
  set F : ℕ → ℕ → ℕ := fun m j => ⌊(2 : ℝ) ^ m * S j⌋₊ with hF
  have mono : ∀ m, Monotone (F m) := by
    intro m i j ij
    refine Nat.floor_le_floor (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact sum_le_sum_of_subset_of_nonneg (range_mono ij) fun i _ _ => v0 i
  refine ⟨fun m a => F m ((e a).1 + 1) - F m (e a).1, fun m => ?_, fun a => ?_⟩
  · rw [Equiv.sum_comp e (fun i : Fin k => F m (i.1 + 1) - F m i.1),
      Fin.sum_univ_eq_sum_range (fun i => F m (i + 1) - F m i), sum_range_tsub (mono m)]
    have z : F m 0 = 0 := by simp [hF, hS]
    have top : F m k = 2 ^ m := by
      simp only [hF, Sk, mul_one]
      rw [show (2 : ℝ) ^ m = ((2 ^ m : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    rw [z, top, Nat.sub_zero]
  · have lim : ∀ j, Tendsto (fun m => (F m j : ℝ) / 2 ^ m) atTop (𝓝 (S j)) := by
      intro j
      have t : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt one_lt_two
      have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (S0 j)).comp t
      simpa only [Function.comp_def, mul_comm, hF] using this
    have d := (lim ((e a).1 + 1)).sub (lim (e a).1)
    have val : S ((e a).1 + 1) - S (e a).1 = w a := by
      simp only [hS, sum_range_succ, add_sub_cancel_left]
      rw [vfin (e a), Equiv.symm_apply_apply]
    rw [val] at d
    refine d.congr fun m => ?_
    rw [Nat.cast_sub (mono m (Nat.le_succ _)), sub_div]

/-- A coding of `α` by `m` bits with given frequencies. -/
lemma code_of_counts {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ) (c : α → ℕ)
    (h : ∑ a, c a = 2 ^ m) :
    ∃ π : (Fin m → Bool) → α, ∀ a, (univ.filter fun u => π u = a).card = c a := by
  have card : Fintype.card (Σ a, Fin (c a)) = Fintype.card (Fin m → Bool) := by
    simp [h]
  set e := Fintype.equivOfCardEq card with he
  refine ⟨fun u => (e.symm u).1, fun a => ?_⟩
  rw [← Fintype.card_fin (c a), ← card_univ]
  refine (card_bij (fun i _ => e ⟨a, i⟩) (fun i _ => ?_) (fun i _ j _ ij => ?_)
    fun u hu => ?_).symm
  · exact mem_filter.2 ⟨mem_univ _, by rw [Equiv.symm_apply_apply]⟩
  · have := e.injective ij
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  · have key : ∀ p : Σ a, Fin (c a), p.1 = a → ∃ i : Fin (c a), ∃ _ : i ∈ univ, e ⟨a, i⟩ = e p := by
      rintro ⟨b, i⟩ rfl
      exact ⟨i, mem_univ _, rfl⟩
    obtain ⟨i, hi, q⟩ := key (e.symm u) (mem_filter.1 hu).2
    exact ⟨i, hi, q.trans (e.apply_symm_apply u)⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  [∀ i, DecidableEq (α i)]

/-- The coordinates `K` of `x` alone force the event `A`, in a product. -/
def ForcesPi (A : Finset (∀ i, α i)) (x : ∀ i, α i) (K : Finset ι) : Prop :=
  ∀ y : ∀ i, α i, (∀ i ∈ K, y i = x i) → y ∈ A

/-- The weight of an event in the product. -/
def weight (w : ∀ i, α i → ℝ) (E : Finset (∀ i, α i)) : ℝ := ∑ x ∈ E, ∏ i, w i (x i)

/-- **Reimer's inequality** for a finite product of finite probability spaces. -/
theorem reimer_pi (w : ∀ i, α i → ℝ) (w0 : ∀ i a, 0 ≤ w i a) (w1 : ∀ i, ∑ a, w i a = 1)
    (A B D : Finset (∀ i, α i))
    (hD : ∀ x ∈ D, ∃ K J : Finset ι, Disjoint K J ∧ ForcesPi A x K ∧ ForcesPi B x J) :
    weight w D ≤ weight w A * weight w B := by
  classical
  choose c total lim using fun i => dyadic_counts (w i) (w0 i) (w1 i)
  have conv : ∀ E : Finset (∀ i, α i),
      Tendsto (fun m => weight (fun i a => (c i m a : ℝ) / 2 ^ m) E) atTop (𝓝 (weight w E)) :=
    fun E => tendsto_finsetSum _ fun x _ => tendsto_finsetProd _ fun i _ => lim i (x i)
  refine le_of_tendsto_of_tendsto' (conv D) ((conv A).mul (conv B)) fun m => ?_
  choose π hπ using fun i => code_of_counts m (c i m) (total i m)
  set Φ : (ι × Fin m → Bool) → ∀ i, α i := fun z i => π i fun j => z (i, j) with hΦ
  set pull : Finset (∀ i, α i) → Finset (ι × Fin m → Bool) :=
    fun E => univ.filter fun z => Φ z ∈ E with hpull
  have fib : ∀ x : ∀ i, α i, (univ.filter fun z => Φ z = x).card = ∏ i, c i m (x i) := by
    intro x
    have : (univ.filter fun z => Φ z = x).card
        = (Fintype.piFinset fun i => univ.filter fun u => π i u = x i).card := by
      refine card_equiv (Equiv.curry ι (Fin m) Bool) fun z => ?_
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      exact funext_iff
    rw [this, Fintype.card_piFinset]
    exact prod_congr rfl fun i _ => hπ i (x i)
  have size : ∀ E, ((pull E).card : ℝ)
      = (2 ^ m) ^ Fintype.card ι * weight (fun i a => (c i m a : ℝ) / 2 ^ m) E := by
    intro E
    have a : (pull E).card = ∑ x ∈ E, ∏ i, c i m (x i) := by
      rw [card_eq_sum_card_fiberwise (f := Φ) (t := E) fun z hz => (mem_filter.1 hz).2]
      refine sum_congr rfl fun x hx => ?_
      rw [← fib x]
      congr 1
      ext z
      simp only [hpull, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro h
      rw [h]
      exact hx
    rw [a, weight, mul_sum, Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [prod_div_distrib, prod_const, card_univ, Nat.cast_prod]
    field_simp
  have cube := reimer (pull A) (pull B) (pull D) (fun z hz => by
    obtain ⟨K, J, dis, hA, hB⟩ := hD _ (mem_filter.1 hz).2
    have force : ∀ (E : Finset (∀ i, α i)) (K : Finset ι), ForcesPi E (Φ z) K →
        Forces (pull E) z (K ×ˢ univ) := by
      intro E K h y hy
      refine mem_filter.2 ⟨mem_univ _, h _ fun i hi => ?_⟩
      change π i (fun j => y (i, j)) = π i (fun j => z (i, j))
      congr 1
      funext j
      exact hy (i, j) (mem_product.2 ⟨hi, mem_univ _⟩)
    refine ⟨K ×ˢ univ, J ×ˢ univ, ?_, force A K hA, force B J hB⟩
    exact disjoint_left.2 fun p h1 h2 =>
      disjoint_left.1 dis (mem_product.1 h1).1 (mem_product.1 h2).1)
  have cubeR : (Fintype.card (ι × Fin m → Bool) : ℝ) * (pull D).card
      ≤ (pull A).card * (pull B).card := by exact_mod_cast cube
  have N : (Fintype.card (ι × Fin m → Bool) : ℝ) = (2 ^ m) ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    rw [← pow_mul, mul_comm]
  rw [N, size, size, size] at cubeR
  have p : (0 : ℝ) < (2 ^ m) ^ Fintype.card ι := by positivity
  refine le_of_mul_le_mul_left ?_ (mul_pos p p)
  calc _ = (2 ^ m) ^ Fintype.card ι * ((2 ^ m) ^ Fintype.card ι
        * weight (fun i a => (c i m a : ℝ) / 2 ^ m) D) := by ring
    _ ≤ _ := cubeR
    _ = _ := by ring

end Ch4
end ProximityRoutesKPZ
