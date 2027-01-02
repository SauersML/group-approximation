/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Winding

/-!
# Chapter 3, §2: a path cannot cross a closed curve through one of its segments only

Let a closed walk contain a vertical segment. A connected set which avoids the rest of the walk,
meets the line of the segment only inside the segment, and has points on both sides of the line
cannot have the walk turning zero about both of them. This replaces the count of the crossings
modulo two in Proposition 2.1.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric Filter Complex
open scoped Real Topology

namespace ProximityRoutesKPZ
namespace Ch3

open Winding

lemma isOpen_avoids : ∀ l : List ℂ, IsOpen {x : ℂ | Avoids x l}
  | [] => by
    have e : {x : ℂ | Avoids x []} = univ := eq_univ_of_forall fun _ => List.isChain_nil
    rw [e]
    exact isOpen_univ
  | [a] => by
    have e : {x : ℂ | Avoids x [a]} = univ :=
      eq_univ_of_forall fun _ => List.isChain_singleton _
    rw [e]
    exact isOpen_univ
  | a :: b :: l => by
    have e : {x : ℂ | Avoids x (a :: b :: l)}
        = (segment ℝ a b)ᶜ ∩ {x : ℂ | Avoids x (b :: l)} := by
      ext x
      exact avoids_cons_cons
    rw [e]
    have c : IsCompact (segment ℝ a b) := by
      rw [segment_eq_image']
      exact isCompact_Icc.image (by fun_prop)
    exact c.isClosed.isOpen_compl.inter (isOpen_avoids (b :: l))

/-- The imaginary part of the ratio seen from a point beside a vertical segment. -/
lemma ratio_im (u v z : ℂ) (h : v.re = u.re) :
    ((v - z) / (u - z)).im = (u.re - z.re) * (v.im - u.im) / normSq (u - z) := by
  rw [div_im, sub_re, sub_im, sub_re, sub_im, h]
  ring

lemma ratio_re (u v z : ℂ) (h : v.re = u.re) :
    ((v - z) / (u - z)).re
      = ((u.re - z.re) ^ 2 + (v.im - z.im) * (u.im - z.im)) / normSq (u - z) := by
  rw [div_re, sub_re, sub_im, sub_re, sub_im, h]
  ring

/-- **No crossing through one segment.** -/
theorem no_single_crossing {u v : ℂ} {m : List ℂ} (vert : v.re = u.re) (up : u.im < v.im)
    (close : (v :: m).getLast? = some u) {S : Set ℂ} (hS : IsPreconnected S)
    (rest : ∀ z ∈ S, Avoids z (v :: m))
    (inside : ∀ z ∈ S, z.re = u.re → u.im < z.im ∧ z.im < v.im)
    {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) (left : a.re < u.re) (right : u.re < b.re)
    (ta : turn a (u :: v :: m) = 0) (tb : turn b (u :: v :: m) = 0) : False := by
  set r : ℂ → ℂ := fun z => (v - z) / (u - z) with hr
  set Φ : ℂ → ℝ := fun z => turn z (v :: m) + arg (-r z) with hΦ
  have split : ∀ z, turn z (u :: v :: m) = arg (r z) + turn z (v :: m) := fun z => rfl
  have nu : ∀ z : ℂ, z.re ≠ u.re → u - z ≠ 0 := by
    intro z hz e
    rw [sub_eq_zero] at e
    exact hz (by rw [← e])
  have nsq : ∀ z : ℂ, u - z ≠ 0 → 0 < normSq (u - z) := fun z => normSq_pos.2
  have imL : ∀ z : ℂ, z.re < u.re → 0 < (r z).im := by
    intro z hz
    rw [hr]
    dsimp only
    rw [ratio_im u v z vert]
    exact div_pos (mul_pos (sub_pos.2 hz) (sub_pos.2 up)) (nsq z (nu z hz.ne))
  have imR : ∀ z : ℂ, u.re < z.re → (r z).im < 0 := by
    intro z hz
    rw [hr]
    dsimp only
    rw [ratio_im u v z vert]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.2 hz) (sub_pos.2 up))
      (nsq z (nu z hz.ne'))
  have good : ∀ z ∈ S, u - z ≠ 0 ∧ -r z ∈ slitPlane := by
    intro z hz
    rcases lt_trichotomy z.re u.re with h | h | h
    · refine ⟨nu z h.ne, mem_slitPlane_iff.2 (Or.inr ?_)⟩
      rw [neg_im]
      exact neg_ne_zero.2 (imL z h).ne'
    · obtain ⟨i1, i2⟩ := inside z hz h
      have n : u - z ≠ 0 := by
        intro e
        rw [sub_eq_zero] at e
        rw [← e] at i1
        exact lt_irrefl _ i1
      refine ⟨n, mem_slitPlane_iff.2 (Or.inl ?_)⟩
      rw [neg_re, neg_pos, hr]
      dsimp only
      rw [ratio_re u v z vert, h, sub_self, zero_pow two_ne_zero, zero_add]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (sub_pos.2 i2) (sub_neg.2 i1)) (nsq z n)
    · refine ⟨nu z h.ne', mem_slitPlane_iff.2 (Or.inr ?_)⟩
      rw [neg_im]
      exact neg_ne_zero.2 (imR z h).ne
  have cont : ∀ z ∈ S, ContinuousAt Φ z := by
    intro z hz
    have o := isOpen_avoids (v :: m)
    have t : ContinuousAt (fun x => turn x (v :: m)) z :=
      (continuousOn_turn _ (v :: m) fun x hx => hx).continuousAt (o.mem_nhds (rest z hz))
    have q : ContinuousAt (fun x => -r x) z :=
      ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (good z hz).1).neg
    exact t.add (Tendsto.comp (continuousAt_arg (good z hz).2) q)
  -- off the line the value is an odd multiple of π
  have off : ∀ z : ℂ, z.re ≠ u.re → Avoids z (v :: m) → Real.cos (Φ z) = -1 := by
    intro z hz av
    have seg : z ∉ segment ℝ u v := by
      intro h
      rw [segment_eq_image'] at h
      obtain ⟨t, -, e⟩ := h
      apply hz
      rw [← e]
      change (u + t • (v - u)).re = u.re
      rw [add_re, real_smul, re_ofReal_mul, sub_re, vert, sub_self, mul_zero, add_zero]
    have full : Avoids z (u :: v :: m) := avoids_cons_cons.2 ⟨seg, av⟩
    have last : (u :: v :: m).getLast? = some u := by
      rw [List.getLast?_cons_cons]
      exact close
    have ne : u ≠ z := fun e => hz (by rw [e])
    obtain ⟨n, hn⟩ := turn_closed full rfl last ne
    rw [split] at hn
    have e : Φ z = turn z (v :: m) + arg (-r z) := rfl
    rcases lt_or_gt_of_ne hz with h | h
    · rw [e, arg_neg_eq_arg_sub_pi_of_im_pos (imL z h)]
      have k : turn z (v :: m) + (arg (r z) - π) = n * (2 * π) - π := by linarith
      rw [k, Real.cos_sub_pi, Real.cos_int_mul_two_pi]
    · rw [e, arg_neg_eq_arg_add_pi_of_im_neg (imR z h)]
      have k : turn z (v :: m) + (arg (r z) + π) = n * (2 * π) + π := by linarith
      rw [k, Real.cos_add_pi, Real.cos_int_mul_two_pi]
  have odd : ∀ z ∈ S, Real.cos (Φ z) = -1 := by
    intro z hz
    by_cases h : z.re = u.re
    swap
    · exact off z h (rest z hz)
    set w : ℕ → ℂ := fun n => z - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hw
    have lim : Tendsto w atTop (𝓝 z) := by
      have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have c := (continuous_ofReal.tendsto 0).comp t
      rw [ofReal_zero] at c
      have d := (tendsto_const_nhds (x := z)).sub c
      rw [sub_zero] at d
      exact d
    have av : ∀ᶠ n in atTop, Avoids (w n) (v :: m) :=
      lim.eventually ((isOpen_avoids (v :: m)).mem_nhds (rest z hz))
    have val : ∀ᶠ n in atTop, Real.cos (Φ (w n)) = -1 := by
      filter_upwards [av] with n hn
      refine off _ ?_ hn
      have p : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have e : (w n).re = z.re - 1 / ((n : ℝ) + 1) := by
        rw [hw]
        dsimp only
        rw [sub_re, ofReal_re]
      rw [e, h]
      linarith
    have t1 : Tendsto (fun n => Real.cos (Φ (w n))) atTop (𝓝 (Real.cos (Φ z))) :=
      (Real.continuous_cos.tendsto _).comp ((cont z hz).tendsto.comp lim)
    have t2 : Tendsto (fun n => Real.cos (Φ (w n))) atTop (𝓝 (-1)) :=
      tendsto_const_nhds.congr' (val.mono fun n hn => hn.symm)
    exact tendsto_nhds_unique t1 t2
  have va : Φ a = -π := by
    have k := split a
    rw [ta] at k
    have e : Φ a = turn a (v :: m) + arg (-r a) := rfl
    rw [e, arg_neg_eq_arg_sub_pi_of_im_pos (imL a left)]
    linarith
  have vb : Φ b = π := by
    have k := split b
    rw [tb] at k
    have e : Φ b = turn b (v :: m) + arg (-r b) := rfl
    rw [e, arg_neg_eq_arg_add_pi_of_im_neg (imR b right)]
    linarith
  have mem : (0 : ℝ) ∈ Icc (Φ a) (Φ b) := by
    rw [va, vb]
    exact ⟨neg_nonpos.2 Real.pi_pos.le, Real.pi_pos.le⟩
  obtain ⟨z, hz, e⟩ := hS.intermediate_value ha hb
    (fun x hx => (cont x hx).continuousWithinAt) mem
  have k := odd z hz
  rw [e, Real.cos_zero] at k
  norm_num at k

end Ch3
end ProximityRoutesKPZ
