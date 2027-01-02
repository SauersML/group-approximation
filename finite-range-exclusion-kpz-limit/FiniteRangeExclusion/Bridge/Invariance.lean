/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.Line

/-!
# The fair law is stationary

On a ring the uniform law on the closed paths is invariant, because the jumps do not depend on the
place. Passing to the line, the fair law is invariant for every exclusion process of finite range
(`map_state_fairLaw`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset Filter
open FiniteRangeExclusion.Growth FiniteRangeExclusion.Growth.Window
open scoped ENNReal NNReal Topology Nat

namespace FiniteRangeExclusion.Bridge

/-- A weighted sum that the generator annihilates is invariant under the semigroup. -/
theorem sum_semi_eq {Ω I : Type*} [Fintype Ω] [Fintype I] (R : Rings Ω I) (w : Ω → ℝ)
    (H : ∀ f : Ω → ℝ, ∑ x, w x * ∑ i, R.rate i * (f (R.move i x) - f x) = 0)
    (t : ℝ) (f : Ω → ℝ) : ∑ x, w x * R.semi t f x = ∑ x, w x * f x := by
  have once : ∀ g : Ω → ℝ, ∑ x, w x * R.once g x = R.total * ∑ x, w x * g x := by
    intro g
    have h := H g
    have e : ∀ x, w x * ∑ i, R.rate i * (g (R.move i x) - g x) =
        w x * R.once g x - R.total * (w x * g x) := by
      intro x
      rw [R.once_apply]
      simp only [mul_sub]
      rw [sum_sub_distrib, ← sum_mul]
      unfold Rings.total
      ring
    rw [sum_congr rfl fun x _ => e x, sum_sub_distrib, ← mul_sum] at h
    linarith
  have powers : ∀ (n : ℕ) (g : Ω → ℝ),
      ∑ x, w x * (R.once ^ n) g x = R.total ^ n * ∑ x, w x * g x := by
    intro n
    induction n with
    | zero => intro g; simp
    | succ n ih =>
      intro g
      have e : (R.once ^ (n + 1)) g = R.once ((R.once ^ n) g) := by
        rw [pow_succ', Module.End.mul_apply]
      rw [e, once, ih, pow_succ', mul_assoc]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
    refine ⟨∑ x, |f x|, fun x => ?_⟩
    exact single_le_sum (f := fun y => |f y|) (fun _ _ => abs_nonneg _) (mem_univ x)
  have tame : R.Tame f := Rings.tame_of_bounded hM
  have h1 : HasSum (fun n : ℕ => ∑ x, w x * (t ^ n / (n ! : ℝ) * (R.once ^ n) f x))
      (∑ x, w x * (Real.exp (t * R.total) * R.semi t f x)) := by
    refine hasSum_sum fun x _ => HasSum.mul_left _ ?_
    have := (Rings.hasSum_semi_once tame t x).mul_left (Real.exp (t * R.total))
    refine this.congr_fun fun n => ?_
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h2 : HasSum (fun n : ℕ => (t * R.total) ^ n / (n ! : ℝ) * ∑ x, w x * f x)
      (Real.exp (t * R.total) * ∑ x, w x * f x) := by
    refine HasSum.mul_right _ ?_
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (t * R.total)
  have e : (fun n : ℕ => ∑ x, w x * (t ^ n / (n ! : ℝ) * (R.once ^ n) f x)) =
      fun n : ℕ => (t * R.total) ^ n / (n ! : ℝ) * ∑ x, w x * f x := by
    funext n
    have : ∑ x, w x * (t ^ n / (n ! : ℝ) * (R.once ^ n) f x) =
        t ^ n / (n ! : ℝ) * ∑ x, w x * (R.once ^ n) f x := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [this, powers, mul_pow]
    ring
  rw [e] at h1
  have h3 := h1.unique h2
  have e' : ∑ x, w x * (Real.exp (t * R.total) * R.semi t f x) =
      Real.exp (t * R.total) * ∑ x, w x * R.semi t f x := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [e'] at h3
  exact mul_left_cancel₀ (Real.exp_pos _).ne' h3

/-! ## Occupations of the ring -/

variable {N : ℕ}

/-- A particle jumps from `i` to `i + v`, if it can. -/
def swapMove (i v : ZMod N) (τ : ZMod N → Bool) : ZMod N → Bool :=
  if τ i = true ∧ τ (i + v) = false then τ ∘ Equiv.swap i (i + v) else τ

/-- The generator of a jump annihilates every weight that is invariant under exchanges. -/
theorem sum_swapMove [NeZero N] (w : (ZMod N → Bool) → ℝ)
    (hw : ∀ a b τ, w (τ ∘ Equiv.swap a b) = w τ) (i v : ZMod N) (f : (ZMod N → Bool) → ℝ) :
    ∑ τ, w τ * (f (swapMove i v τ) - f τ) =
      ∑ τ, w τ * f τ * ((if τ (i + v) = true then 1 else 0) - (if τ i = true then 1 else 0)) := by
  set σ : Equiv.Perm (ZMod N) := Equiv.swap i (i + v) with hσ
  set E : (ZMod N → Bool) ≃ (ZMod N → Bool) :=
    ⟨fun τ => τ ∘ σ, fun τ => τ ∘ σ,
      fun τ => funext fun x => congrArg τ (Equiv.swap_apply_self _ _ x),
      fun τ => funext fun x => congrArg τ (Equiv.swap_apply_self _ _ x)⟩ with hE
  have swap : ∑ τ, (if τ i = true ∧ τ (i + v) = false then w τ * f (τ ∘ σ) else 0) =
      ∑ τ, (if τ (i + v) = true ∧ τ i = false then w τ * f τ else 0) := by
    rw [← E.sum_comp (fun τ => if τ (i + v) = true ∧ τ i = false then w τ * f τ else 0)]
    refine sum_congr rfl fun τ _ => ?_
    have e1 : (E τ) (i + v) = τ i := congrArg τ (Equiv.swap_apply_right _ _)
    have e2 : (E τ) i = τ (i + v) := congrArg τ (Equiv.swap_apply_left _ _)
    rw [e1, e2, show w (E τ) = w τ from hw _ _ τ]
    rfl
  have e : ∀ τ, w τ * (f (swapMove i v τ) - f τ) =
      (if τ i = true ∧ τ (i + v) = false then w τ * f (τ ∘ σ) else 0) -
        (if τ i = true ∧ τ (i + v) = false then w τ * f τ else 0) := by
    intro τ
    unfold swapMove
    split
    · rw [hσ]; ring
    · ring
  rw [sum_congr rfl fun τ _ => e τ, sum_sub_distrib, swap, ← sum_sub_distrib]
  refine sum_congr rfl fun τ _ => ?_
  cases h1 : τ i <;> cases h2 : τ (i + v) <;> simp

variable {p : ℤ →₀ ℝ≥0} {m n : ℕ} (c : Fin (n + 1) → ℤ × ℤ)

/-- The occupations of a closed path. -/
def occupation (h : RingHeight (2 * m)) : ZMod (2 * m) → Bool :=
  fun i => decide (Loops.Down h.1 i)

theorem occupation_cast (h : RingHeight (2 * m)) (y : ℤ) :
    occupation h (y : ZMod (2 * m)) = (proj h).1 y := rfl

theorem occupation_ringMove [NeZero (2 * m)] (hc : IsLoop c p m) (hr : range p < m)
    (hm : range p + 1 < 2 * m) (k : Fin (n + 1)) (h : RingHeight (2 * m)) :
    occupation (ringMove c m k h) =
      swapMove ((c k).1 : ZMod (2 * m)) ((c k).2 : ZMod (2 * m)) (occupation h) := by
  have hk := (hc.mem (c k)).1 ⟨k, rfl⟩
  have key := proj_jumpPath hr hm hk.1.1 hk.1.2 (natAbs_le_range hk.2) h
  set x := (c k).1
  set v := (c k).2
  funext j
  have hj : j = ((j.val : ℤ) : ZMod (2 * m)) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hcast : ((x + v : ℤ) : ZMod (2 * m)) = (x : ZMod (2 * m)) + (v : ZMod (2 * m)) :=
    Int.cast_add x v
  have e1 : occupation (ringMove c m k h) j = (perMove m x v (proj h)).1 j.val := by
    conv_lhs => rw [hj]
    rw [occupation_cast]
    unfold ringMove
    rw [key]
  have cond : ((proj h).1 x = true ∧ (proj h).1 (x + v) = false) ↔
      (occupation h (x : ZMod (2 * m)) = true ∧
        occupation h ((x : ZMod (2 * m)) + (v : ZMod (2 * m))) = false) := by
    rw [← hcast, occupation_cast, occupation_cast]
  rw [e1]
  unfold perMove swapMove
  by_cases hA : (proj h).1 x = true ∧ (proj h).1 (x + v) = false
  swap
  · rw [if_neg hA, if_neg (fun a => hA (cond.2 a))]
    conv_rhs => rw [hj]
    rfl
  rw [if_pos hA, if_pos (cond.1 hA)]
  have hA' := cond.1 hA
  change (if _ then !(proj h).1 _ else (proj h).1 _) =
    occupation h (Equiv.swap (x : ZMod (2 * m)) ((x : ZMod (2 * m)) + (v : ZMod (2 * m))) j)
  have ej : (proj h).1 (j.val : ℤ) = occupation h j := by
    rw [← occupation_cast, ← hj]
  rw [ej, ← hj, hcast]
  by_cases h1 : j = (x : ZMod (2 * m))
  · rw [if_pos (Or.inl h1), h1, Equiv.swap_apply_left, hA'.1, hA'.2]
    rfl
  by_cases h2 : j = (x : ZMod (2 * m)) + (v : ZMod (2 * m))
  · rw [if_pos (Or.inr h2), h2, Equiv.swap_apply_right, hA'.1, hA'.2]
    rfl
  · rw [if_neg (not_or.2 ⟨h1, h2⟩), Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The rings on the occupations. -/
noncomputable def swapRings (p : ℤ →₀ ℝ≥0) (m : ℕ) (c : Fin (n + 1) → ℤ × ℤ) :
    Rings (ZMod (2 * m) → Bool) (Fin (n + 1)) where
  rate k := (p (c k).2 : ℝ)
  move k := swapMove ((c k).1 : ZMod (2 * m)) ((c k).2 : ZMod (2 * m))

/-- **The uniform law on closed paths is invariant.** -/
theorem ringAverage_semi [NeZero (2 * m)] (hc : IsLoop c p m) (hr : range p < m)
    (hm : range p + 1 < 2 * m) (R : Rings (RingHeight (2 * m)) (Fin (n + 1)))
    (hR : ∀ k, R.rate k = (p (c k).2 : ℝ)) (hR' : ∀ k, R.move k = ringMove c m k)
    (t : ℝ) (obs : (ZMod (2 * m) → Bool) → ℝ) :
    ringAverage (2 * m) (R.semi t (obs ∘ occupation)) = ringAverage (2 * m) (obs ∘ occupation) := by
  classical
  set T := swapRings p m c with hT
  have semi : ∀ h, R.semi t (obs ∘ occupation) h = T.semi t obs (occupation h) := by
    intro h
    unfold Rings.semi
    refine tsum_congr fun l => ?_
    have run : occupation (R.run h l) = T.run (occupation h) l := by
      unfold Rings.run
      induction l generalizing h with
      | nil => rfl
      | cons k l ih =>
        simp only [List.foldl_cons]
        rw [ih, hR', occupation_ringMove c hc hr hm]
        rfl
    have tot : R.total = T.total := sum_congr rfl fun k _ => hR k
    have rates : l.map R.rate = l.map T.rate := List.map_congr_left fun k _ => hR k
    unfold Rings.weight
    rw [tot, rates]
    exact congrArg (_ * ·) (congrArg obs run)
  have fin : {h : RingHeight (2 * m) | h.1 0 = 0}.Finite :=
    (finite_heights (N := 2 * m) 0).subset fun h hh => by
      change |h.1 0| ≤ 0
      rw [show h.1 0 = 0 from hh, abs_zero]
  set w : (ZMod (2 * m) → Bool) → ℝ :=
    fun τ => if (univ.filter fun i => τ i = false).card = m then 1 else 0 with hw
  -- exactly one closed path for each balanced occupation
  have count : ∀ τ, (((fin.toFinset.filter fun h => occupation h = τ).card : ℕ) : ℝ) = w τ := by
    intro τ
    set U : Finset (ZMod (2 * m)) := univ.filter fun i => τ i = false with hU
    have ups_eq : ∀ h : RingHeight (2 * m), occupation h = τ ↔ ups h = U := by
      intro h
      have down : ∀ i, occupation h i = false ↔ i ∈ ups h := by
        intro i
        unfold occupation
        rw [decide_eq_false_iff_not, ← h.2.not_up, not_not]
        simp only [ups, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro rfl
        ext i
        rw [hU, Finset.mem_filter, ← down]
        simp
      · intro e
        funext i
        have : occupation h i = false ↔ τ i = false := by
          rw [down, e, hU, Finset.mem_filter]
          simp
        revert this
        cases occupation h i <;> cases τ i <;> simp
    have card : (fin.toFinset.filter fun h => occupation h = τ).card =
        Nat.card {h : RingHeight (2 * m) // h.1 0 = 0 ∧ ups h ∩ univ = U} := by
      refine (Nat.subtype_card _ fun h => ?_).symm
      rw [Finset.mem_filter, fin.mem_toFinset, mem_setOf_eq, ups_eq, Finset.inter_univ]
    rw [card]
    by_cases hb : U.card = m
    · rw [hw]
      simp only [← hU, if_pos hb]
      have h := card_paths (N := 2 * m) (u := 0) ⟨0, rfl⟩ rfl (subset_univ U) hb.le
      rw [h, card_univ, ZMod.card, hb, Nat.sub_self, Nat.sub_self, Nat.choose_zero_right,
        Nat.cast_one]
    · rw [hw]
      simp only [← hU, if_neg hb]
      have : IsEmpty {h : RingHeight (2 * m) // h.1 0 = 0 ∧ ups h ∩ univ = U} := by
        refine ⟨fun h => hb ?_⟩
        have e := h.2.2
        rw [Finset.inter_univ] at e
        have := card_ups h.1
        rw [e] at this
        omega
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  have sums : ∀ ψ : (ZMod (2 * m) → Bool) → ℝ,
      (∑' h : RingHeight (2 * m), if h.1 0 = 0 then ψ (occupation h) else 0) =
        ∑ τ, w τ * ψ τ := by
    intro ψ
    rw [tsum_eq_sum (s := fin.toFinset)
      (f := fun h : RingHeight (2 * m) => if h.1 0 = 0 then ψ (occupation h) else 0)
      (fun h hh => if_neg fun a => hh (fin.mem_toFinset.2 a))]
    have e0 : ∀ h ∈ fin.toFinset,
        (if h.1 0 = 0 then ψ (occupation h) else 0) = ψ (occupation h) :=
      fun h hh => if_pos (show h.1 0 = 0 from fin.mem_toFinset.1 hh)
    rw [sum_congr rfl e0,
      ← sum_fiberwise_of_maps_to (g := fun h => occupation h) (t := univ) (fun h _ => mem_univ _)]
    refine sum_congr rfl fun τ _ => ?_
    rw [sum_congr rfl fun h hh => congrArg ψ (Finset.mem_filter.1 hh).2, sum_const, nsmul_eq_mul,
      count]
  have hwswap : ∀ a b τ, w (τ ∘ Equiv.swap a b) = w τ := by
    intro a b τ
    have e : (univ.filter fun i => (τ ∘ Equiv.swap a b) i = false).card =
        (univ.filter fun i => τ i = false).card := by
      refine card_nbij' (Equiv.swap a b) (Equiv.swap a b) ?_ ?_ ?_ ?_
      · intro i hi
        simpa using hi
      · intro i hi
        simpa [Equiv.swap_apply_self] using hi
      · intro i _
        exact Equiv.swap_apply_self _ _ i
      · intro i _
        exact Equiv.swap_apply_self _ _ i
    simp only [hw, e]
  have gen : ∀ f : (ZMod (2 * m) → Bool) → ℝ,
      ∑ τ, w τ * ∑ k, T.rate k * (f (T.move k τ) - f τ) = 0 := by
    intro f
    have e1 : ∑ τ, w τ * ∑ k, T.rate k * (f (T.move k τ) - f τ) =
        ∑ k, (p (c k).2 : ℝ) * ∑ τ, w τ * f τ *
          ((if τ (((c k).1 : ZMod (2 * m)) + ((c k).2 : ZMod (2 * m))) = true then 1 else 0) -
            (if τ ((c k).1 : ZMod (2 * m)) = true then 1 else 0)) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sum, ← sum_swapMove w hwswap, mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      change w τ * ((p (c k).2 : ℝ) * _) = (p (c k).2 : ℝ) * (w τ * _)
      change _ = (p (c k).2 : ℝ) * (w τ * (f (swapMove ((c k).1 : ZMod (2 * m))
        ((c k).2 : ZMod (2 * m)) τ) - f τ))
      change w τ * ((p (c k).2 : ℝ) * (f (swapMove ((c k).1 : ZMod (2 * m))
        ((c k).2 : ZMod (2 * m)) τ) - f τ)) = _
      ring
    rw [e1]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun τ _ => ?_
    set F : ZMod (2 * m) × p.support → ℝ := fun z => (p (z.2 : ℤ) : ℝ) * (w τ * f τ *
      ((if τ (z.1 + ((z.2 : ℤ) : ZMod (2 * m))) = true then 1 else 0) -
        (if τ z.1 = true then 1 else 0))) with hF
    set q : ℤ →₀ ℝ := p.mapRange ((↑) : ℝ≥0 → ℝ) NNReal.coe_zero with hq
    have hsupp : q.support = p.support :=
      Finsupp.support_mapRange_of_injective NNReal.coe_zero p NNReal.coe_injective
    set e := loopEquiv c hc q hsupp with he
    have e2 : ∑ k, (p (c k).2 : ℝ) * (w τ * f τ *
        ((if τ (((c k).1 : ZMod (2 * m)) + ((c k).2 : ZMod (2 * m))) = true then 1 else 0) -
          (if τ ((c k).1 : ZMod (2 * m)) = true then 1 else 0))) =
        ∑ z : ZMod (2 * m) × q.support, (p (z.2 : ℤ) : ℝ) * (w τ * f τ *
          ((if τ (z.1 + ((z.2 : ℤ) : ZMod (2 * m))) = true then 1 else 0) -
            (if τ z.1 = true then 1 else 0))) :=
      e.sum_comp (fun z : ZMod (2 * m) × q.support => (p (z.2 : ℤ) : ℝ) * (w τ * f τ *
        ((if τ (z.1 + ((z.2 : ℤ) : ZMod (2 * m))) = true then 1 else 0) -
          (if τ z.1 = true then 1 else 0))))
    rw [e2, Fintype.sum_prod_type, sum_comm]
    refine sum_eq_zero fun v _ => ?_
    simp only [← mul_sum, sum_sub_distrib]
    have shift : ∑ x : ZMod (2 * m), (if τ (x + ((v : ℤ) : ZMod (2 * m))) = true then (1 : ℝ) else 0)
        = ∑ x : ZMod (2 * m), (if τ x = true then 1 else 0) :=
      Equiv.sum_comp (Equiv.addRight ((v : ℤ) : ZMod (2 * m)))
        (fun x => if τ x = true then (1 : ℝ) else 0)
    rw [shift, sub_self, mul_zero, mul_zero]
  unfold ringAverage
  congr 1
  have a := sums (T.semi t obs)
  have b := sums obs
  have l : (∑' h : RingHeight (2 * m), if h.1 0 = 0 then R.semi t (obs ∘ occupation) h else 0) =
      ∑' h : RingHeight (2 * m), if h.1 0 = 0 then T.semi t obs (occupation h) else 0 :=
    tsum_congr fun h => by rw [semi]
  rw [l, a]
  exact (sum_semi_eq T w gen t obs).trans b.symm

/-! ## The line -/

/-- The mean over the clocks of a function of the state of the ring. -/
theorem integral_ringAt [NeZero (2 * m)] (hc : IsLoop c p m) (hp : p.support.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (f : RingHeight (2 * m) → ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hf : ∀ h, 0 ≤ f h ∧ f h ≤ B) (h : RingHeight (2 * m)) :
    ∫ w, f (stateAt (accept c p) (ringMove c m) ((exclusion p).bound * t) h w) ∂(waitLaw n) =
      (rulesOf (accept c p) (ringMove c m) (exclusion p).bound).semi t f h := by
  have bpos := bound_pos hp
  have ha : ∀ k, 0 ≤ accept c p k ∧ accept c p k ≤ 1 := by
    intro k
    refine ⟨div_nonneg (NNReal.coe_nonneg _) bpos.le, (div_le_one bpos).2 ?_⟩
    exact single_le_sum (f := fun v => (p v : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
      ((hc.mem (c k)).1 ⟨k, rfl⟩).2
  have hl : ∀ x ∈ [(t, f)], 0 ≤ x.1 ∧ ∀ y, 0 ≤ x.2 y ∧ x.2 y ≤ B := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨ht, hf⟩
  have i := lintegral_walk (accept c p) (ringMove c m) ha bpos.le hB (g := 1)
    (fun _ => ⟨zero_le_one, hB⟩) _ hl h
  have le := (later_bounds (accept c p) (ringMove c m) (fun k => (ha k).1) bpos.le hB
    (g := 1) (fun _ => ⟨zero_le_one, hB⟩) _ hl h).1
  have e : (rulesOf (accept c p) (ringMove c m) (exclusion p).bound).later [(t, f)] 1 =
      (rulesOf (accept c p) (ringMove c m) (exclusion p).bound).semi t f := by
    change (rulesOf (accept c p) (ringMove c m) (exclusion p).bound).semi t
      (fun x => f x * 1) = _
    simp only [mul_one]
  rw [e] at i le
  have m1 : Measurable fun w : Waits n =>
      f (stateAt (accept c p) (ringMove c m) ((exclusion p).bound * t) h w) := by
    letI : MeasurableSpace (RingHeight (2 * m)) := ⊤
    exact (measurable_from_top (f := f)).comp (measurable_stateAt _ _ _ _)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => (hf _).1) m1.aestronglyMeasurable]
  have e2 : ∫⁻ w, ENNReal.ofReal (f (stateAt (accept c p) (ringMove c m)
        ((exclusion p).bound * t) h w)) ∂(waitLaw n) =
      ∫⁻ w, walk (accept c p) (ringMove c m) (exclusion p).bound 1 [(t, f)] h w ∂(waitLaw n) :=
    lintegral_congr fun w => by simp [walk]
  rw [e2, i, ENNReal.toReal_ofReal le]

/-- The mean of a local function of the state on the line is its mean under the fair law. -/
theorem integral_state_fair (hp : p.support.Nonempty) {t : ℝ} (ht : 0 ≤ t) {W : Finset ℤ}
    {G : Config → ℝ} (hG : ∀ η η' : Config, (∀ y ∈ W, η y = η' y) → G η = G η') {B : ℝ}
    (hB : 1 ≤ B) (hGb : ∀ η, 0 ≤ G η ∧ G η ≤ B) (hGm : Measurable G) :
    ∫ x, G (state (exclusion p) x.2 t x.1).1 ∂(fairLaw.prod (clockLaw ℤ)) =
      ∫ η, G η ∂fairLaw := by
  set L : ℝ := ∑ y ∈ W, |(y : ℝ)| with hL
  have hLW : ∀ y ∈ W, |(y : ℝ)| ≤ L := fun y hy =>
    single_le_sum (f := fun y : ℤ => |(y : ℝ)|) (fun _ _ => abs_nonneg _) hy
  have F : LocalFunctional (fun S => G (S t).1) [t] L B := by
    refine ⟨fun S => (hGb _).1, fun S => (hGb _).2, fun S S' h => ?_, fun S hS => ?_,
      fun s hs => ?_⟩
    · refine hG _ _ fun y hy => ?_
      exact (h t (List.mem_singleton_self t)).1 y (hLW y hy)
    · exact hGm.comp (measurable_fst.comp (hS t))
    · rw [List.mem_singleton] at hs
      rw [hs]; exact ht
  have t1 := tendsto_ring_line hp F
  have t2 := tendsto_ringAverage hG
  refine tendsto_nhds_unique t1 (t2.congr' ?_)
  filter_upwards [eventually_ge_atTop (range p + 1)] with M hM
  haveI : NeZero (2 * (M + 1)) := ⟨by omega⟩
  set c := loopClock hp (Nat.succ_pos M) with hcdef
  have hc : IsLoop c p (M + 1) := isLoop hp (Nat.succ_pos M)
  set obs : (ZMod (2 * (M + 1)) → Bool) → ℝ :=
    fun τ => G (fun y => τ (y : ZMod (2 * (M + 1)))) with hobs
  have e0 : (fun h : RingHeight (2 * (M + 1)) => G (proj h).1) = obs ∘ occupation := rfl
  have e1 : (fun h : RingHeight (2 * (M + 1)) =>
      ∫ ω, G (ringAt p c h ω t).1 ∂(clockLaw ℤ)) =
      (rulesOf (accept c p) (ringMove c (M + 1)) (exclusion p).bound).semi t (obs ∘ occupation) := by
    funext h
    rw [← integral_ringAt c hc hp ht (obs ∘ occupation) hB (fun _ => hGb _) h]
    have mp := measurePreserving_pick c hc.injective
    have m1 : Measurable fun w : Waits ((loopSet p (M + 1)).card - 1) => (obs ∘ occupation)
        (stateAt (accept c p) (ringMove c (M + 1)) ((exclusion p).bound * t) h w) := by
      letI : MeasurableSpace (RingHeight (2 * (M + 1))) := ⊤
      exact (measurable_from_top (f := obs ∘ occupation)).comp (measurable_stateAt _ _ _ _)
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable m1.aestronglyMeasurable]
    rfl
  rw [e1, e0]
  refine (ringAverage_semi c hc (by omega) (by omega) _ (fun k => ?_) (fun k => rfl) t obs).symm
  change (exclusion p).bound * accept c p k = _
  unfold accept
  have := (bound_pos hp).ne'
  field_simp

/-- **The fair law is stationary.** -/
theorem map_state_fairLaw (hp : p.support.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    (fairLaw.prod (clockLaw ℤ)).map (fun x => (state (exclusion p) x.2 t x.1).1) = fairLaw := by
  have m : Measurable fun x : Config × Marks ℤ => (state (exclusion p) x.2 t x.1).1 :=
    measurable_fst.comp (Donsker.measurable_state _ (Donsker.measurable_rate_exclusion p) _)
  have prob : IsProbabilityMeasure ((fairLaw.prod (clockLaw ℤ)).map
      (fun x => (state (exclusion p) x.2 t x.1).1)) :=
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  -- it is enough to compare the cylinders
  have cyl : ∀ (W : Finset ℤ) (a : ℤ → Bool),
      (fairLaw.prod (clockLaw ℤ)).map (fun x => (state (exclusion p) x.2 t x.1).1)
        (Set.pi (W : Set ℤ) fun y => {a y}) = fairLaw (Set.pi (W : Set ℤ) fun y => {a y}) := by
    intro W a
    set S : Set Config := Set.pi (W : Set ℤ) fun y => {a y} with hS
    have Sm : MeasurableSet S :=
      MeasurableSet.pi W.countable_toSet fun _ _ => measurableSet_singleton _
    have loc : ∀ η η' : Config, (∀ y ∈ W, η y = η' y) →
        S.indicator (1 : Config → ℝ) η = S.indicator 1 η' := by
      intro η η' h
      have : η ∈ S ↔ η' ∈ S := by
        simp only [hS, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
        exact forall₂_congr fun y hy => by rw [h y hy]
      by_cases c : η ∈ S
      · rw [indicator_of_mem c, indicator_of_mem (this.1 c)]
        rfl
      · rw [indicator_of_notMem c, indicator_of_notMem (mt this.2 c)]
    have bnd : ∀ η : Config, 0 ≤ S.indicator (1 : Config → ℝ) η ∧ S.indicator (1 : Config → ℝ) η ≤ 1 := by
      intro η
      by_cases c : η ∈ S <;> simp [c]
    have h := integral_state_fair hp ht loc le_rfl bnd (measurable_const.indicator Sm)
    have im := integral_map (μ := fairLaw.prod (clockLaw ℤ)) m.aemeasurable
      (f := S.indicator (1 : Config → ℝ))
      (measurable_const.indicator Sm).aestronglyMeasurable
    rw [← im, integral_indicator_one Sm, integral_indicator_one Sm] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h
  unfold fairLaw at cyl ⊢
  refine Measure.eq_infinitePi _ fun W s hs => ?_
  classical
  -- a box with arbitrary sides is a finite union of boxes with single points
  have split : Set.pi (W : Set ℤ) s =
      ⋃ a ∈ W.pi (fun y => univ.filter fun b => b ∈ s y),
        Set.pi (W : Set ℤ) fun y => {if h : y ∈ W then a y h else false} := by
    ext η
    simp only [Set.mem_pi, Finset.mem_coe, mem_iUnion, Finset.mem_pi, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_singleton_iff, exists_prop]
    constructor
    · intro h
      refine ⟨fun y _ => η y, fun y hy => h y hy, fun y hy => ?_⟩
      rw [dif_pos hy]
    · rintro ⟨a, ha, h⟩ y hy
      rw [h y hy, dif_pos hy]
      exact ha y hy
  have disj : ((W.pi fun y => univ.filter fun b => b ∈ s y : Finset (∀ y ∈ W, Bool)) :
      Set (∀ y ∈ W, Bool)).PairwiseDisjoint
      (fun a => Set.pi (W : Set ℤ) fun y => ({if h : y ∈ W then a y h else false} : Set Bool)) := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun η ha hb => hab ?_
    funext y hy
    have h1 := ha y hy
    have h2 := hb y hy
    simp only [dif_pos hy, Set.mem_singleton_iff] at h1 h2
    exact h1.symm.trans h2
  have meas : ∀ a ∈ W.pi (fun y => univ.filter fun b => b ∈ s y), MeasurableSet
      (Set.pi (W : Set ℤ) fun y => ({if h : y ∈ W then a y h else false} : Set Bool)) :=
    fun a _ => MeasurableSet.pi W.countable_toSet fun _ _ => measurableSet_singleton _
  have eq := fun a : ∀ y ∈ W, Bool => cyl W (fun y => if h : y ∈ W then a y h else false)
  have u := measure_biUnion_finset (μ := Measure.infinitePi fun _ : ℤ => siteLaw 0) disj meas
  rw [← split] at u
  have v := measure_biUnion_finset (μ := (Measure.prod (Measure.infinitePi fun _ : ℤ => siteLaw 0)
    (clockLaw ℤ)).map (fun x => (state (exclusion p) x.2 t x.1).1)) disj meas
  rw [← split] at v
  rw [v, sum_congr rfl fun a _ => eq a, ← u, Measure.infinitePi_pi _ fun y hy => hs y hy]

end FiniteRangeExclusion.Bridge
