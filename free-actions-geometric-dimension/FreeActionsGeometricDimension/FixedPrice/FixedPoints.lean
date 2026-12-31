/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic
public import FreeActionsGeometricDimension.FixedPrice.Words

/-!
# Fixed points of words in random permutations

Take a permutation of a set of `n` points for each letter of a finite alphabet, in all possible ways.  For a
word `g ≠ 1` of length `ℓ`, the average number of fixed points of `g` is at most `n ℓ² / (n - ℓ)`
(`sum_fixed_le`).  So for large `n` most families give `g` few fixed points (`eventually_few_fixed`).

The proof follows the path of a point, one letter after the other, up to the first return to a point
`c` that it has visited.  If one changes the permutation of this step such that it leads to a new point `y`
instead, then the path before does not change, because the word is reduced, and the old family can be found again
from the new one.  There are at least `n - ℓ` choices of `y`.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension.FixedPrice

open Equiv Filter

/-! ### The path of a point -/

section Path

variable {β V : Type}

/-- A permutation is undone by its inverse. -/
theorem perm_inv_apply_self {X : Type*} (f : Equiv.Perm X) (x : X) : f⁻¹ (f x) = x :=
  Equiv.Perm.inv_eq_iff_eq.2 rfl

/-- The inverse of a permutation is undone by the permutation. -/
theorem perm_apply_inv_self {X : Type*} (f : Equiv.Perm X) (x : X) : f (f⁻¹ x) = x :=
  Equiv.Perm.eq_inv_iff_eq.1 rfl

/-- The path of `v`: at the step `i` the letter `a i` is applied. -/
def pos (σ : β → Perm V) (a : ℕ → β × Bool) (v : V) : ℕ → V
  | 0 => v
  | i + 1 => stp σ (a i) (pos σ a v i)

theorem pos_succ (σ : β → Perm V) (a : ℕ → β × Bool) (v : V) (i : ℕ) :
    pos σ a v (i + 1) = stp σ (a i) (pos σ a v i) := rfl

/-- A path that ends where it begins has a first return. -/
theorem exists_return {σ : β → Perm V} {a : ℕ → β × Bool} {v : V} {n : ℕ} (hn : 0 < n)
    (h : pos σ a v n = v) : ∃ t < n, ∃ s ≤ t,
      (∀ i ≤ t, ∀ j ≤ t, pos σ a v i = pos σ a v j → i = j) ∧
        pos σ a v (t + 1) = pos σ a v s := by
  classical
  have hn1 : n - 1 + 1 = n := by omega
  have h0 : pos σ a v (n - 1 + 1) = pos σ a v 0 := (congrArg (pos σ a v) hn1).trans h
  have hex : ∃ t, ∃ s ≤ t, pos σ a v (t + 1) = pos σ a v s := ⟨n - 1, 0, Nat.zero_le _, h0⟩
  obtain ⟨s, hs, hts⟩ := Nat.find_spec hex
  have hlt : Nat.find hex < n := by
    have h1 : Nat.find hex ≤ n - 1 := Nat.find_min' hex ⟨0, Nat.zero_le _, h0⟩
    omega
  have key : ∀ i j, i < j → j ≤ Nat.find hex → pos σ a v i ≠ pos σ a v j := by
    intro i j hij hj h1
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact Nat.find_min hex (m := k) (by omega) ⟨i, by omega, h1.symm⟩
  refine ⟨_, hlt, s, hs, fun i hi j hj h1 => ?_, hts⟩
  rcases Nat.lt_trichotomy i j with h2 | h2 | h2
  · exact absurd h1 (key i j h2 hj)
  · exact h2
  · exact absurd h1.symm (key j i h2 hi)

variable [DecidableEq β] [DecidableEq V]

/-- Change the permutation of the letter `l` such that `l` leads to `y` where it led to `c`, and back. -/
def redirect (σ : β → Perm V) (l : β × Bool) (c y : V) : β → Perm V :=
  Function.update σ l.1 (cond l.2 (swap c y * σ l.1) (swap c y * (σ l.1)⁻¹)⁻¹)

theorem stp_redirect_self (σ : β → Perm V) (l : β × Bool) (c y : V) :
    stp (redirect σ l c y) l = swap c y * stp σ l := by
  obtain ⟨b, s⟩ := l
  cases s
  · change (Function.update σ b (swap c y * (σ b)⁻¹)⁻¹ b)⁻¹ = swap c y * (σ b)⁻¹
    rw [Function.update_self, inv_inv]
  · change Function.update σ b (swap c y * σ b) b = swap c y * σ b
    rw [Function.update_self]

theorem redirect_of_ne (σ : β → Perm V) {l : β × Bool} (c y : V) {b : β} (h : b ≠ l.1) :
    redirect σ l c y b = σ b :=
  Function.update_of_ne h _ _

theorem stp_redirect_of_ne (σ : β → Perm V) {l m : β × Bool} (c y : V) (h : m.1 ≠ l.1) :
    stp (redirect σ l c y) m = stp σ m := by
  rw [stp, stp, redirect_of_ne σ c y h]

/-- If the last step of a path without returns is redirected to a new point, the path before it stays. -/
theorem pos_redirect {σ : β → Perm V} {a : ℕ → β × Bool} {v y : V} {t : ℕ}
    (hred : ∀ i, i + 1 ≤ t → a (i + 1) ≠ bar (a i))
    (hinj : ∀ i ≤ t, ∀ j ≤ t, pos σ a v i = pos σ a v j → i = j)
    (hy : ∀ i ≤ t, pos σ a v i ≠ y) :
    (∀ i ≤ t, pos (redirect σ (a t) (pos σ a v (t + 1)) y) a v i = pos σ a v i) ∧
      pos (redirect σ (a t) (pos σ a v (t + 1)) y) a v (t + 1) = y := by
  obtain ⟨c, hc⟩ : ∃ c, c = pos σ a v (t + 1) := ⟨_, rfl⟩
  have hc' : c = stp σ (a t) (pos σ a v t) := hc
  rw [← hc]
  have h1 : ∀ i ≤ t, pos (redirect σ (a t) c y) a v i = pos σ a v i := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [pos_succ, ih (by omega), pos_succ]
      by_cases hb : (a i).1 = (a t).1
      · rcases eq_or_eq_bar hb with h | h
        · have h2 : pos σ a v (i + 1) ≠ c := by
            intro h3
            rw [pos_succ, h, hc'] at h3
            have h4 := hinj i (by omega) t le_rfl ((stp σ (a t)).injective h3)
            omega
          have h5 := swap_apply_of_ne_of_ne h2 (hy (i + 1) hi)
          rw [pos_succ, h] at h5
          rw [h, stp_redirect_self, Perm.mul_apply, h5]
        · have h2 : pos σ a v i ≠ c := by
            intro h3
            have h4 : pos σ a v (i + 1) = pos σ a v t := by
              rw [pos_succ, h, stp_bar, h3, hc', perm_inv_apply_self]
            have h5 := hinj (i + 1) hi t le_rfl h4
            refine hred i hi ?_
            rw [h, bar_bar, h5]
          have h5 := swap_apply_of_ne_of_ne h2 (hy i (by omega))
          rw [h, stp_bar, stp_bar, stp_redirect_self, mul_inv_rev, Perm.mul_apply, swap_inv, h5]
      · rw [stp_redirect_of_ne σ c y hb]
  refine ⟨h1, ?_⟩
  rw [pos_succ, h1 t le_rfl, stp_redirect_self, Perm.mul_apply, ← hc', swap_apply_left]

end Path

/-! ### Counting -/

section Count

variable {β V : Type} [Fintype β] [DecidableEq β] [Fintype V] [DecidableEq V]

open Classical in
/-- The families for which the path of `v` has its first return after `t + 1` steps, to the point of the
step `s`. -/
noncomputable def returns (a : ℕ → β × Bool) (v : V) (t s : ℕ) : Finset (β → Perm V) :=
  Finset.univ.filter fun σ => (∀ i ≤ t, ∀ j ≤ t, pos σ a v i = pos σ a v j → i = j) ∧
    pos σ a v (t + 1) = pos σ a v s

theorem mem_returns {a : ℕ → β × Bool} {v : V} {t s : ℕ} {σ : β → Perm V} :
    σ ∈ returns a v t s ↔ (∀ i ≤ t, ∀ j ≤ t, pos σ a v i = pos σ a v j → i = j) ∧
      pos σ a v (t + 1) = pos σ a v s := by
  rw [returns, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ σ)

theorem card_returns_mul_le {a : ℕ → β × Bool} {v : V} {t s : ℕ} (hs : s ≤ t)
    (hred : ∀ i, i + 1 ≤ t → a (i + 1) ≠ bar (a i)) :
    (returns a v t s).card * (Fintype.card V - (t + 1)) ≤ Fintype.card (β → Perm V) := by
  obtain ⟨Y, hY⟩ : ∃ Y : (β → Perm V) → Finset V,
      ∀ σ, Y σ = ((Finset.range (t + 1)).image (pos σ a v))ᶜ := ⟨_, fun _ => rfl⟩
  have hYm : ∀ σ, ∀ y ∈ Y σ, ∀ i ≤ t, pos σ a v i ≠ y := by
    intro σ y hy i hi h
    rw [hY, Finset.mem_compl] at hy
    exact hy (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), h⟩)
  have hYc : ∀ σ ∈ returns a v t s, Fintype.card V - (t + 1) ≤ (Y σ).card := by
    intro σ _
    have h1 : ((Finset.range (t + 1)).image (pos σ a v)).card ≤ t + 1 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_range]
    rw [hY, Finset.card_compl]
    omega
  have h1 : (returns a v t s).card * (Fintype.card V - (t + 1)) ≤
      ((returns a v t s).sigma Y).card := by
    rw [Finset.card_sigma, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hYc
  refine h1.trans ?_
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun z => redirect z.1 (a t) (pos z.1 a v (t + 1)) z.2) (fun _ _ => Finset.mem_univ _) ?_
  rintro ⟨σ₁, y₁⟩ hz₁ ⟨σ₂, y₂⟩ hz₂ heq
  obtain ⟨m₁, n₁⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hz₁)
  obtain ⟨m₂, n₂⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hz₂)
  dsimp only at heq m₁ n₁ m₂ n₂
  obtain ⟨i₁, r₁⟩ := mem_returns.1 m₁
  obtain ⟨i₂, r₂⟩ := mem_returns.1 m₂
  obtain ⟨p₁, q₁⟩ := pos_redirect hred i₁ (hYm σ₁ y₁ n₁)
  obtain ⟨p₂, q₂⟩ := pos_redirect hred i₂ (hYm σ₂ y₂ n₂)
  rw [heq] at p₁ q₁
  have hy : y₁ = y₂ := q₁.symm.trans q₂
  have hc : pos σ₁ a v (t + 1) = pos σ₂ a v (t + 1) := by
    rw [r₁, r₂, ← p₁ s hs, p₂ s hs]
  rw [hy, hc] at heq
  have hσ : σ₁ = σ₂ := by
    funext b
    by_cases hb : b = (a t).1
    · have h2 := congrArg (fun σ => stp σ (a t)) heq
      rw [stp_redirect_self, stp_redirect_self] at h2
      have h3 := mul_left_cancel h2
      rw [hb]
      rw [stp, stp] at h3
      cases h4 : (a t).2 <;> rw [h4] at h3
      · exact inv_injective h3
      · exact h3
    · have h2 := congrFun heq b
      rwa [redirect_of_ne _ _ _ hb, redirect_of_ne _ _ _ hb] at h2
  rw [hσ, hy]

/-- The number of fixed points of a reduced word, summed over all families. -/
theorem sum_fixed_le {a : ℕ → β × Bool} {n : ℕ} (hn : 0 < n)
    (hred : ∀ i, i + 1 < n → a (i + 1) ≠ bar (a i)) :
    (∑ σ : β → Perm V, (Finset.univ.filter fun v => pos σ a v n = v).card) *
      (Fintype.card V - n) ≤ Fintype.card V * (n ^ 2 * Fintype.card (β → Perm V)) := by
  have h1 : ∑ σ : β → Perm V, (Finset.univ.filter fun v => pos σ a v n = v).card =
      ∑ v : V, (Finset.univ.filter fun σ : β → Perm V => pos σ a v n = v).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h2 : ∀ v : V, (Finset.univ.filter fun σ : β → Perm V => pos σ a v n = v).card *
      (Fintype.card V - n) ≤ n ^ 2 * Fintype.card (β → Perm V) := by
    intro v
    obtain ⟨I, hI⟩ : ∃ I : Finset (ℕ × ℕ),
        I = (Finset.range n ×ˢ Finset.range n).filter fun q => q.2 ≤ q.1 := ⟨_, rfl⟩
    have hIc : I.card ≤ n ^ 2 := by
      rw [hI]
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_range, sq]
    have hIm : ∀ q ∈ I, q.1 < n ∧ q.2 ≤ q.1 := by
      intro q hq
      rw [hI, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨Finset.mem_range.1 hq.1.1, hq.2⟩
    have hsub : (Finset.univ.filter fun σ : β → Perm V => pos σ a v n = v) ⊆
        I.biUnion fun q => returns a v q.1 q.2 := by
      intro σ hσ
      obtain ⟨t, ht, s, hs, h3, h4⟩ := exists_return hn (Finset.mem_filter.1 hσ).2
      refine Finset.mem_biUnion.2 ⟨(t, s), ?_, mem_returns.2 ⟨h3, h4⟩⟩
      rw [hI, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Finset.mem_range.2 ht, Finset.mem_range.2 (lt_of_le_of_lt hs ht)⟩, hs⟩
    calc (Finset.univ.filter fun σ : β → Perm V => pos σ a v n = v).card * (Fintype.card V - n)
        ≤ (∑ q ∈ I, (returns a v q.1 q.2).card) * (Fintype.card V - n) :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ q ∈ I, (returns a v q.1 q.2).card * (Fintype.card V - n) := Finset.sum_mul _ _ _
      _ ≤ ∑ _q ∈ I, Fintype.card (β → Perm V) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨h3, h4⟩ := hIm q hq
          refine (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (by omega : q.1 + 1 ≤ n) _)).trans ?_
          exact card_returns_mul_le h4 fun i hi => hred i (by omega)
      _ = I.card * Fintype.card (β → Perm V) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n ^ 2 * Fintype.card (β → Perm V) := Nat.mul_le_mul_right _ hIc
  rw [h1, Finset.sum_mul]
  refine (Finset.sum_le_sum fun v _ => h2 v).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Few families give many fixed points. -/
theorem card_many_fixed_le {a : ℕ → β × Bool} {n : ℕ} (hn : 0 < n)
    (hred : ∀ i, i + 1 < n → a (i + 1) ≠ bar (a i)) (hV : 0 < Fintype.card V) (m : ℕ) :
    (Finset.univ.filter fun σ : β → Perm V =>
        Fintype.card V < m * (Finset.univ.filter fun v => pos σ a v n = v).card).card *
      (Fintype.card V - n) ≤ m * (n ^ 2 * Fintype.card (β → Perm V)) := by
  obtain ⟨B, hB⟩ : ∃ B, B = Finset.univ.filter fun σ : β → Perm V =>
      Fintype.card V < m * (Finset.univ.filter fun v => pos σ a v n = v).card := ⟨_, rfl⟩
  rw [← hB]
  have h1 : B.card * Fintype.card V ≤
      m * ∑ σ : β → Perm V, (Finset.univ.filter fun v => pos σ a v n = v).card := by
    rw [Finset.mul_sum, ← smul_eq_mul]
    refine (Finset.card_nsmul_le_sum B
      (fun σ => m * (Finset.univ.filter fun v => pos σ a v n = v).card) _ fun σ hσ => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ B))
    rw [hB] at hσ
    exact (Finset.mem_filter.1 hσ).2.le
  have h2 := sum_fixed_le (V := V) hn hred
  refine Nat.le_of_mul_le_mul_left ?_ hV
  calc Fintype.card V * (B.card * (Fintype.card V - n))
      = (B.card * Fintype.card V) * (Fintype.card V - n) := by ring
    _ ≤ (m * ∑ σ : β → Perm V, (Finset.univ.filter fun v => pos σ a v n = v).card) *
        (Fintype.card V - n) := Nat.mul_le_mul_right _ h1
    _ = m * ((∑ σ : β → Perm V, (Finset.univ.filter fun v => pos σ a v n = v).card) *
        (Fintype.card V - n)) := by ring
    _ ≤ m * (Fintype.card V * (n ^ 2 * Fintype.card (β → Perm V))) := Nat.mul_le_mul_left _ h2
    _ = Fintype.card V * (m * (n ^ 2 * Fintype.card (β → Perm V))) := by ring

end Count

/-! ### Elements of the free group -/

section Free

variable {β : Type}

/-- The letters of an element of the free group, in the order in which they are applied. -/
theorem exists_letters {g : FreeGroup β} (hg : g ≠ 1) : ∃ (a : ℕ → β × Bool) (n : ℕ), 0 < n ∧
    (∀ i, i + 1 < n → a (i + 1) ≠ bar (a i)) ∧
      ∀ (V : Type) (σ : β → Perm V) (v : V), pos σ a v n = FreeGroup.lift σ g v := by
  classical
  obtain ⟨w, hw, hred⟩ : ∃ w : List (β × Bool), FreeGroup.mk w = g ∧ FreeGroup.IsReduced w :=
    ⟨g.toWord, FreeGroup.mk_toWord, FreeGroup.isReduced_toWord⟩
  have hw0 : w ≠ [] := by
    intro h
    rw [h] at hw
    exact hg (hw.symm.trans FreeGroup.one_eq_mk.symm)
  have hlen : 0 < w.length := List.length_pos_iff.2 hw0
  obtain ⟨a, ha⟩ : ∃ a : ℕ → β × Bool, ∀ i (h : w.length - 1 - i < w.length),
      a i = w[w.length - 1 - i] :=
    ⟨fun i => w[w.length - 1 - i]'(by omega), fun _ _ => rfl⟩
  refine ⟨a, w.length, hlen, fun i hi h => ?_, fun V σ v => ?_⟩
  · have h1 := List.isChain_iff_getElem.1 hred (w.length - 2 - i) (by omega)
    have e1 : a (i + 1) = w[w.length - 2 - i] := by
      rw [ha (i + 1) (by omega)]
      congr 1
      omega
    have e2 : a i = w[w.length - 2 - i + 1] := by
      rw [ha i (by omega)]
      congr 1
      omega
    rw [← e1, ← e2, h] at h1
    exact bar_ne (a i) (Prod.ext rfl (h1 rfl))
  · have key : ∀ i ≤ w.length, pos σ a v i = val σ (w.drop (w.length - i)) v := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [Nat.sub_zero, List.drop_length, val_nil]
        rfl
      | succ i ih =>
        intro hi
        have h1 : w.length - (i + 1) < w.length := by omega
        have h2 : w.length - (i + 1) + 1 = w.length - i := by omega
        have h3 : a i = w[w.length - (i + 1)] := by
          rw [ha i (by omega)]
          congr 1
          omega
        rw [pos_succ, ih (by omega), List.drop_eq_getElem_cons h1, val_cons, Perm.mul_apply, h2, h3]
    rw [key _ le_rfl, Nat.sub_self, List.drop_zero, ← lift_mk_eq_val, hw]

variable [Fintype β] [DecidableEq β]

/-- For large `n` most families of permutations of `n` points give `g ≠ 1` few fixed points. -/
theorem eventually_few_fixed {g : FreeGroup β} (hg : g ≠ 1) (m M : ℕ) : ∀ᶠ n : ℕ in atTop,
    M * (Finset.univ.filter fun σ : β → Perm (Fin n) =>
      n < m * (Finset.univ.filter fun v => FreeGroup.lift σ g v = v).card).card ≤
        Fintype.card (β → Perm (Fin n)) := by
  obtain ⟨a, l, hl, hred, ha⟩ := exists_letters hg
  filter_upwards [eventually_ge_atTop (l + 1 + M * (m * l ^ 2))] with n hn
  have h1 := card_many_fixed_le (V := Fin n) hl hred (by rw [Fintype.card_fin]; omega) m
  simp only [Fintype.card_fin, ha] at h1
  obtain ⟨B, hB⟩ : ∃ B, B = (Finset.univ.filter fun σ : β → Perm (Fin n) =>
      n < m * (Finset.univ.filter fun v => FreeGroup.lift σ g v = v).card).card := ⟨_, rfl⟩
  rw [← hB] at h1 ⊢
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have h2 : B = 0 := by
      rw [hB, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _
      rw [hm, zero_mul]
      exact Nat.not_lt_zero n
    rw [h2, mul_zero]
    exact Nat.zero_le _
  · have h2 : 0 < m * l ^ 2 := Nat.mul_pos hm (Nat.pow_pos hl)
    refine Nat.le_of_mul_le_mul_left ?_ h2
    calc m * l ^ 2 * (M * B) = B * (M * (m * l ^ 2)) := by ring
      _ ≤ B * (n - l) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ m * (l ^ 2 * Fintype.card (β → Perm (Fin n))) := h1
      _ = m * l ^ 2 * Fintype.card (β → Perm (Fin n)) := by ring

end Free

end FreeActionsGeometricDimension.FixedPrice
