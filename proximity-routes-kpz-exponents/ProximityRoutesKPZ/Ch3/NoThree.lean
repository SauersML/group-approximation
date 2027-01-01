/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Winding

/-!
# No three disjoint ways between two places

The planar fact behind Lemma 1.1 of chapter 3: three walks from `c` to `c'` which meet only there,
each of which can be left for infinity without meeting the other two, do not exist. The written
proof draws `K_(3,3)`. Here the turnings of the three closed walks are compared at `c`.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric Filter
open scoped Real Topology

namespace ProximityRoutesKPZ
namespace Ch3

open Winding

lemma turn_append (x a : ℂ) (m : List ℂ) :
    ∀ l : List ℂ, turn x (l ++ a :: m) = turn x (l ++ [a]) + turn x (a :: m)
  | [] => by simp [turn]
  | [b] => by simp [turn]
  | b :: d :: l => by
    have ih := turn_append x a m (d :: l)
    simp only [List.cons_append] at ih ⊢
    simp only [turn]
    rw [ih, add_assoc]

lemma avoids_reverse {x : ℂ} {l : List ℂ} (h : Avoids x l) : Avoids x l.reverse := by
  unfold Avoids at h ⊢
  rw [List.isChain_reverse]
  exact h.imp fun a b hab hx => hab (by rwa [segment_symm])

lemma turn_reverse (x : ℂ) : ∀ l : List ℂ, Avoids x l → turn x l.reverse = - turn x l
  | [], _ => by simp [turn]
  | [_], _ => by simp [turn]
  | a :: b :: l, h => by
    rw [avoids_cons_cons] at h
    have ih := turn_reverse x (b :: l) h.2
    have e1 : (a :: b :: l).reverse = l.reverse ++ b :: [a] := by simp
    have e2 : l.reverse ++ [b] = (b :: l).reverse := by simp
    have hr : Complex.arg ((a - x) / (b - x)) = - Complex.arg ((b - x) / (a - x)) := by
      have hs := ratio_mem_slitPlane h.1
      rw [← inv_div, Complex.arg_inv, if_neg (Complex.mem_slitPlane_iff_arg.1 hs).1]
    rw [e1, turn_append, e2, ih]
    simp only [turn, add_zero]
    rw [hr]
    ring

/-- Two walks with the same ends turn equally around points which are connected to infinity
off both of them. -/
lemma turn_eq_of_escape {c c' : ℂ} {l₁ l₂ : List ℂ} (h1 : l₁.head? = some c)
    (h2 : l₂.head? = some c) (h1' : l₁.getLast? = some c') (h2' : l₂.getLast? = some c')
    {S : Set ℂ} (hS : IsPreconnected S) (hfar : ∀ R : ℝ, ∃ y ∈ S, R < dist y c)
    (hav : ∀ x ∈ S, Avoids x l₁ ∧ Avoids x l₂ ∧ c ≠ x) {x : ℂ} (hx : x ∈ S) :
    turn x l₁ = turn x l₂ := by
  obtain ⟨m, hm⟩ : ∃ m, l₁ = m ++ [c'] := by
    have := List.getLast?_eq_some_iff.1 h1'
    exact this
  obtain ⟨n, hn⟩ : ∃ n, l₂.reverse = c' :: n := by
    have : l₂.reverse.head? = some c' := by rw [List.head?_reverse]; exact h2'
    cases h : l₂.reverse with
    | nil => rw [h] at this; simp at this
    | cons a n =>
      rw [h, List.head?_cons, Option.some.injEq] at this
      exact ⟨n, by rw [this]⟩
  set Γ := m ++ c' :: n with hΓ
  have hturn : ∀ y ∈ S, turn y Γ = turn y l₁ - turn y l₂ := by
    intro y hy
    rw [hΓ, turn_append, ← hm, ← hn, turn_reverse y l₂ (hav y hy).2.1, sub_eq_add_neg]
  have hhead : Γ.head? = some c := by
    rw [hm] at h1
    rw [hΓ]
    cases m with
    | nil => simpa using h1
    | cons a m => simpa using h1
  have hlast : Γ.getLast? = some c := by
    have h3 : (c' :: n).getLast? = some c := by
      rw [← hn, List.getLast?_reverse]
      exact h2
    rw [hΓ, List.getLast?_append, h3]
    rfl
  have havΓ : ∀ y ∈ S, Avoids y Γ ∧ c ≠ y := by
    intro y hy
    refine ⟨?_, (hav y hy).2.2⟩
    have a1 := (hav y hy).1
    have a2 := avoids_reverse (hav y hy).2.1
    rw [hm] at a1
    rw [hn] at a2
    unfold Avoids at a1 a2 ⊢
    rw [hΓ]
    have := List.IsChain.append_overlap a1 (l₃ := n) (by simpa using a2) (by simp)
    simpa using this
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ v ∈ Γ, dist v c ≤ R := by
    have := (List.finite_toSet Γ).isBounded.subset_closedBall c
    obtain ⟨R, hR⟩ := this
    exact ⟨R, fun v hv => mem_closedBall.1 (hR hv)⟩
  obtain ⟨y, hy, hyR⟩ := hfar R
  have h0 : turn y Γ = 0 := turn_eq_zero hyR hR hhead hlast
  have := turn_eq_of_preconnected hS hhead hlast havΓ hx hy
  rw [h0, hturn x hx] at this
  linarith

lemma continuousAt_turn {c : ℂ} :
    ∀ l : List ℂ, Avoids c l → ContinuousAt (fun x => turn x l) c
  | [], _ => continuousAt_const
  | [_], _ => continuousAt_const
  | a :: b :: l, h => by
    rw [avoids_cons_cons] at h
    have ih := continuousAt_turn (b :: l) h.2
    refine ContinuousAt.add ?_ ih
    have ha : a - c ≠ 0 := sub_ne_zero.2 (ne_of_notMem_segment h.1).1
    have q : ContinuousAt (fun x : ℂ => (b - x) / (a - x)) c :=
      (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) ha
    exact Filter.Tendsto.comp (Complex.continuousAt_arg (ratio_mem_slitPlane h.1)) q

lemma neg_div_mem_slitPlane {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h : Complex.arg (u / v) ≠ 0) :
    -u / v ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun e => h ?_, div_ne_zero (neg_ne_zero.2 hu) hv⟩
  have e' := Complex.arg_eq_pi_iff.1 e
  rw [neg_div, Complex.neg_re, Complex.neg_im] at e'
  exact Complex.arg_eq_zero_iff.2 ⟨by linarith [e'.1], neg_eq_zero.1 e'.2⟩

/-- **No three ways.** Walks `c :: r k :: t k` whose first steps leave `c` in three different
directions, such that any two turn equally around points of the first step of the third. -/
lemma no_three {c : ℂ} (r : Fin 3 → ℂ) (t : Fin 3 → List ℂ) (hr : ∀ k, r k ≠ c)
    (hdir : ∀ i j, i ≠ j → Complex.arg ((r i - c) / (r j - c)) ≠ 0)
    (hc : ∀ k, Avoids c (r k :: t k))
    (h : ∀ k i j : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ᶠ e : ℝ in 𝓝[>] 0,
      turn (c + e * (r k - c)) (c :: r i :: t i)
        = turn (c + e * (r k - c)) (c :: r j :: t j)) : False := by
  set u : Fin 3 → ℂ := fun k => r k - c with hu
  have u0 : ∀ k, u k ≠ 0 := fun k => sub_ne_zero.2 (hr k)
  set A : Fin 3 → Fin 3 → ℝ := fun i k => Complex.arg (-u i / u k) with hA
  set g : Fin 3 → ℝ := fun k => turn c (r k :: t k) with hg
  have slit : ∀ i k, i ≠ k → -u i / u k ∈ Complex.slitPlane := fun i k hik =>
    neg_div_mem_slitPlane (u0 i) (u0 k) (hdir i k hik)
  have lim : ∀ i k, i ≠ k → Tendsto (fun e : ℝ => turn (c + e * u k) (c :: r i :: t i))
      (𝓝[>] 0) (𝓝 (A i k + g i)) := by
    intro i k hik
    have x0 : Tendsto (fun e : ℝ => c + e * u k) (𝓝[>] 0) (𝓝 c) := by
      have : Continuous fun e : ℝ => c + (e : ℂ) * u k := by fun_prop
      have := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have split : (fun e : ℝ => turn (c + e * u k) (c :: r i :: t i)) = fun e : ℝ =>
        Complex.arg ((r i - (c + e * u k)) / (c - (c + e * u k)))
          + turn (c + e * u k) (r i :: t i) := rfl
    rw [split]
    refine Tendsto.add ?_ ((continuousAt_turn _ (hc i)).tendsto.comp x0)
    have t1 : Tendsto (fun e : ℝ => Complex.arg ((u i - e * u k) / -u k)) (𝓝[>] 0)
        (𝓝 (A i k)) := by
      have q : Continuous fun e : ℝ => (u i - (e : ℂ) * u k) / -u k := by fun_prop
      have q0 := q.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, sub_zero] at q0
      have e : u i / -u k = -u i / u k := by rw [div_neg, neg_div]
      rw [e] at q0
      exact (Complex.continuousAt_arg (slit i k hik)).tendsto.comp (q0.mono_left
        nhdsWithin_le_nhds)
    refine t1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    have e0 : (0 : ℝ) < e := he
    have ec : (e : ℂ) ≠ 0 := by exact_mod_cast e0.ne'
    have q : (r i - (c + e * u k)) / (c - (c + e * u k))
        = ((e⁻¹ : ℝ) : ℂ) * ((u i - e * u k) / -u k) := by
      have n1 : r i - (c + e * u k) = u i - e * u k := by simp only [hu]; ring
      have n2 : c - (c + e * u k) = (e : ℂ) * -u k := by ring
      rw [n1, n2, Complex.ofReal_inv]
      field_simp
    rw [q, Complex.arg_real_mul _ (inv_pos.2 e0)]
  have eq : ∀ k i j : Fin 3, i ≠ j → i ≠ k → j ≠ k → A i k + g i = A j k + g j := by
    intro k i j hij hik hjk
    exact tendsto_nhds_unique ((lim i k hik).congr' (h k i j hij hik hjk)) (lim j k hjk)
  have anti : ∀ i k, i ≠ k → A k i = - A i k := by
    intro i k hik
    have e : -u k / u i = (-u i / u k)⁻¹ := by
      rw [inv_div, div_neg, neg_div]
    simp only [hA]
    rw [e, Complex.arg_inv, if_neg (Complex.mem_slitPlane_iff_arg.1 (slit i k hik)).1]
  have e2 := eq 2 0 1 (by decide) (by decide) (by decide)
  have e0 := eq 0 1 2 (by decide) (by decide) (by decide)
  have e1 := eq 1 2 0 (by decide) (by decide) (by decide)
  have a01 := anti 0 1 (by decide)
  have a02 := anti 0 2 (by decide)
  have a12 := anti 1 2 (by decide)
  have key : A 0 2 = A 0 1 + A 1 2 := by linarith
  have prod : (-u 0 / u 1) * (-u 1 / u 2) = -(-u 0 / u 2) := by
    have := u0 1
    have := u0 2
    field_simp
  have m := Complex.arg_mul_coe_angle (x := -u 0 / u 1) (y := -u 1 / u 2)
    (div_ne_zero (neg_ne_zero.2 (u0 0)) (u0 1)) (div_ne_zero (neg_ne_zero.2 (u0 1)) (u0 2))
  rw [prod, Complex.arg_neg_coe_angle (div_ne_zero (neg_ne_zero.2 (u0 0)) (u0 2))] at m
  have k' : (A 0 2 : Real.Angle) = (A 0 1 : Real.Angle) + (A 1 2 : Real.Angle) := by
    rw [key, Real.Angle.coe_add]
  simp only [hA] at k'
  rw [← k'] at m
  exact Real.Angle.pi_ne_zero (add_left_cancel (m.trans (add_zero _).symm))

end Ch3
end ProximityRoutesKPZ
