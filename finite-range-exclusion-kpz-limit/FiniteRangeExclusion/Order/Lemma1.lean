/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Order.Lemma3

/-!
# The error-free inequality ([FR], Section 2, Lemmas 1 and 2, and (2.1))

On a class of patterns (the paths with given ends) and for increasing `F`, `G`,
`|⟨F, V G⟩| ≤ C₁ (- ⟨F, B G⟩)`, where `B = K - 1` is the strong move. There is no error term.
-/

@[expose] public section

namespace FiniteRangeExclusion

open Finset

variable {m : ℕ}

/-- Increasing in the heights, for the same left end. -/
def Increasing (F : Pattern m → ℝ) : Prop :=
  ∀ w w', Below 0 (List.ofFn w) 0 (List.ofFn w') → F w ≤ F w'

/-- One move. -/
def act (o : Move m) (w : Pattern m) : Pattern m := runM [o] w

theorem runM_cons (o : Move m) (l : List (Move m)) (w : Pattern m) :
    runM (o :: l) w = runM l (act o w) := by
  apply List.ofFn_injective
  have h : (o :: l).filterMap Move.toNat =
      [o].filterMap Move.toNat ++ l.filterMap Move.toNat := by
    rw [← List.filterMap_append, List.singleton_append]
  unfold act
  rw [ofFn_runM, ofFn_runM, ofFn_runM, h, runL_append]

theorem act_none (w : Pattern m) : act none w = w := by
  apply List.ofFn_injective
  rw [act, ofFn_runM]
  rfl

theorem ofFn_act (i : Fin m) (b : Bool) (w : Pattern m) :
    List.ofFn (act (some (i, b)) w) = ringL b i.val (List.ofFn w) := by
  rw [act, ofFn_runM]
  rfl

theorem Increasing.act_mono {H : Pattern m → ℝ} (hH : Increasing H) (o : Move m) :
    Increasing fun w => H (act o w) := by
  intro w w' h
  refine hH _ _ ?_
  rw [act, act, ofFn_runM, ofFn_runM]
  exact h.run _

/-- The mean of `G` after `n` random moves. -/
noncomputable def avg (n : ℕ) (G : Pattern m → ℝ) (w : Pattern m) : ℝ :=
  (∑ c : Fin n → Move m, G (runM (List.ofFn c) w)) / (Fintype.card (Move m) : ℝ) ^ n

theorem avg_zero (G : Pattern m → ℝ) (w : Pattern m) : avg 0 G w = G w := by
  have : ∀ c : Fin 0 → Move m, runM (List.ofFn c) w = w := by
    intro c
    apply List.ofFn_injective
    rw [ofFn_runM, List.ofFn_zero]
    rfl
  simp [avg, this]

theorem avg_succ (n : ℕ) (G : Pattern m → ℝ) (w : Pattern m) :
    avg (n + 1) G w = (∑ o : Move m, avg n G (act o w)) / Fintype.card (Move m) := by
  unfold avg
  rw [← sum_div, div_div, pow_succ]
  congr 1
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Move m).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => sum_congr rfl fun c _ => ?_
  congr 1
  rw [← runM_cons]
  congr 1
  simp [Fin.consEquiv, List.ofFn_succ]

theorem Increasing.avg {G : Pattern m → ℝ} (hG : Increasing G) (n : ℕ) :
    Increasing (avg n G) := by
  intro w w' h
  refine div_le_div_of_nonneg_right (sum_le_sum fun c _ => hG _ _ ?_)
    (pow_nonneg card_move_pos.le _)
  rw [ofFn_runM, ofFn_runM]
  exact h.run _

theorem sum_strongKernel_mul (N : ℕ) (w : Pattern m) (G : Pattern m → ℝ) :
    ∑ u, strongKernel N w u * G u = avg N G w := by
  unfold strongKernel strongSet avg
  simp only [mem_singleton, div_mul_eq_mul_div, ← sum_div]
  congr 1
  rw [← sum_fiberwise univ (fun c : Fin N → Move m => runM (List.ofFn c) w)
    (fun c => G (runM (List.ofFn c) w))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_congr rfl (g := fun _ => G u) (fun c hc => by rw [(mem_filter.1 hc).2]), sum_const,
    nsmul_eq_mul]

/-! ## Classes, their top and bottom -/

/-- The patterns with `p` particles: the paths with given ends. -/
def classOf (m p : ℕ) : Finset (Pattern m) :=
  univ.filter fun w => (List.ofFn w).count true = p

theorem act_mem_classOf {p : ℕ} (o : Move m) {w : Pattern m} (h : w ∈ classOf m p) :
    act o w ∈ classOf m p := by
  simp only [classOf, mem_filter, mem_univ, true_and] at h ⊢
  rw [act, ofFn_runM, (runL_perm _ _).count_eq]
  exact h

theorem exists_pattern (l : List Bool) (h : l.length = m + 1) :
    ∃ w : Pattern m, List.ofFn w = l := by
  refine ⟨fun i => l[i.val]'(by rw [h]; exact i.isLt), ?_⟩
  exact List.ext_getElem (by simp [h]) fun i h1 h2 => by rw [List.getElem_ofFn]

/-- `w` with a descent at `i` is flipped there. -/
def Descent (i : Fin m) (w : Pattern m) : Prop := w i.castSucc = true ∧ w i.succ = false

theorem list_descent (i : Fin m) (w : Pattern m) (h : Descent i w) :
    ∃ pre post : List Bool, pre.length = i.val ∧
      List.ofFn w = pre ++ true :: false :: post := by
  have hi : i.val < (List.ofFn w).length := by simp; omega
  have hi1 : i.val + 1 < (List.ofFn w).length := by simp
  refine ⟨(List.ofFn w).take i.val, (List.ofFn w).drop (i.val + 1 + 1), by simp; omega, ?_⟩
  have e1 := split_at (List.ofFn w) i.val hi
  have e2 : (List.ofFn w).drop (i.val + 1) = false :: (List.ofFn w).drop (i.val + 1 + 1) := by
    have : (List.ofFn w)[i.val + 1] = false := by
      rw [List.getElem_ofFn]; exact h.2
    rw [← this]; exact (List.getElem_cons_drop hi1).symm
  have e3 : (List.ofFn w)[i.val] = true := by rw [List.getElem_ofFn]; exact h.1
  rw [e3, e2] at e1
  exact e1

theorem ringL_descent (pre post : List Bool) :
    ringL true pre.length (pre ++ true :: false :: post) = pre ++ false :: true :: post := by
  have := ringL_prefix true 0 pre (true :: false :: post)
  rw [Nat.add_zero] at this
  rw [this]
  simp [ringL]

theorem ofFn_up (i : Fin m) (w : Pattern m) (pre post : List Bool) (hp : pre.length = i.val)
    (hw : List.ofFn w = pre ++ true :: false :: post) :
    List.ofFn (act (some (i, true)) w) = pre ++ false :: true :: post := by
  rw [ofFn_act, hw, ← hp, ringL_descent]

theorem Increasing.le_up {H : Pattern m → ℝ} (hH : Increasing H) (i : Fin m) (w : Pattern m)
    (h : Descent i w) : H w ≤ H (act (some (i, true)) w) := by
  obtain ⟨pre, post, hp, hw⟩ := list_descent i w h
  refine hH _ _ ?_
  rw [ofFn_up i w pre post hp hw, hw]
  exact below_flip 0 pre post

/-- The sum of the increments over one flip is controlled by the largest one, along the way to the
top of the class. -/
theorem osc_le {p : ℕ} {H : Pattern m → ℝ} (D : ℝ) (D0 : 0 ≤ D)
    (hD : ∀ w ∈ classOf m p, ∀ i, Descent i w → H (act (some (i, true)) w) - H w ≤ D)
    (top : Pattern m)
    (htop : ∀ w ∈ classOf m p, (∀ i, ¬ Descent i w) → w = top) (w : Pattern m)
    (hw : w ∈ classOf m p) : H top - H w ≤ (2 : ℝ) ^ (m + 1) * D := by
  classical
  set above : Pattern m → Finset (Pattern m) := fun v =>
    univ.filter fun u => Below 0 (List.ofFn v) 0 (List.ofFn u) with habove
  suffices key : ∀ n, ∀ v ∈ classOf m p, (above v).card = n → H top - H v ≤ n * D by
    refine (key _ w hw rfl).trans (mul_le_mul_of_nonneg_right ?_ D0)
    have : (above w).card ≤ 2 ^ (m + 1) := by
      refine (card_le_univ _).trans ?_
      simp
    exact_mod_cast this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv hn
    by_cases h : ∃ i, Descent i v
    · obtain ⟨i, hi⟩ := h
      set v' := act (some (i, true)) v with hv'
      obtain ⟨pre, post, hp, hvl⟩ := list_descent i v hi
      have hv'l : List.ofFn v' = pre ++ false :: true :: post := ofFn_up i v pre post hp hvl
      have hlt : (above v').card < n := by
        rw [← hn]
        have hb : Below 0 (List.ofFn v) 0 (List.ofFn v') := by
          rw [hvl, hv'l]; exact below_flip 0 pre post
        refine card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
        · simp only [habove, mem_filter, mem_univ, true_and] at hu ⊢
          exact hb.trans hu
        · have hv_mem : v ∈ above v := by
            simp only [habove, mem_filter, mem_univ, true_and]
            exact Below.refl _ _
          have h2 := hsub hv_mem
          simp only [habove, mem_filter, mem_univ, true_and] at h2
          have h3 := h2.le (pre.length + 1)
          have h4 := hb.le (pre.length + 1)
          have e : ht 0 (List.ofFn v') (pre.length + 1) =
              ht 0 (List.ofFn v) (pre.length + 1) + 2 := by
            have h5 := ht_remove 0 pre (false :: post) (pre.length + 1)
            have h6 := ht_remove 0 (pre ++ [false]) post (pre.length + 1)
            simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
              List.length_cons, List.length_nil] at h6
            rw [hvl, hv'l]
            rw [h5] at h6
            split_ifs at h6 <;> omega
          omega
      have h1 := ih _ hlt v' (act_mem_classOf _ hv) rfl
      have h2 := hD v hv i hi
      have h3 : ((above v').card : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      have h4 := mul_le_mul_of_nonneg_right h3 D0
      rw [add_mul, one_mul] at h4
      linarith
    · have := htop v hv (by simpa using h)
      subst this
      rw [sub_self]
      positivity

/-- A class has a highest pattern, the only one without descent, and every other is below it. -/
theorem exists_top {p : ℕ} (h : (classOf m p).Nonempty) :
    ∃ top ∈ classOf m p, (∀ w ∈ classOf m p, Below 0 (List.ofFn w) 0 (List.ofFn top)) ∧
      ∀ w ∈ classOf m p, (∀ i, ¬ Descent i w) → w = top := by
  obtain ⟨w0, hw0⟩ := h
  have hc0 : (List.ofFn w0).count true = p := (mem_filter.1 hw0).2
  have hp : p ≤ m + 1 := by
    rw [← hc0]
    simpa using List.count_le_length (a := true) (l := List.ofFn w0)
  obtain ⟨top, htop⟩ := exists_pattern (m := m)
    (List.replicate (m + 1 - p) false ++ List.replicate p true) (by simp; omega)
  have hfalse : ∀ w ∈ classOf m p, (List.ofFn w).count false = m + 1 - p := by
    intro w hw
    have h1 := List.count_true_add_count_false (List.ofFn w)
    have h2 : (List.ofFn w).count true = p := (mem_filter.1 hw).2
    rw [List.length_ofFn] at h1
    omega
  refine ⟨top, ?_, fun w hw => ?_, fun w hw hd => ?_⟩
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [htop]
    simp [List.count_replicate]
  · rw [htop]
    exact below_top 0 _ (hfalse w hw) (mem_filter.1 hw).2
  · apply List.ofFn_injective
    rw [htop]
    have hs := sorted_of_no_descent (List.ofFn w) fun pre post e => by
      have hl : (List.ofFn w).length = m + 1 := List.length_ofFn
      have hlen : pre.length < m := by
        rw [e] at hl
        simp at hl
        omega
      refine hd ⟨pre.length, hlen⟩ ⟨?_, ?_⟩
      · have : (List.ofFn w)[pre.length]'(by omega) = true := by
          simp only [e]
          rw [List.getElem_append_right le_rfl]
          simp
        rwa [List.getElem_ofFn] at this
      · have : (List.ofFn w)[pre.length + 1]'(by omega) = false := by
          simp only [e]
          rw [List.getElem_append_right (by omega)]
          simp
        rwa [List.getElem_ofFn] at this
    rw [hfalse w hw, (mem_filter.1 hw).2] at hs
    exact hs

/-! ## The Dirichlet form of one step -/

/-- The up move is a bijection from the patterns of a class with a descent at `i` to those with an
ascent, and one step of the random move acts on `⟨F, ·⟩` through these pairs only. -/
theorem sum_ring_pair (p : ℕ) (i : Fin m) (F H : Pattern m → ℝ) :
    ∑ w ∈ classOf m p, F w * (H w - H (act (some (i, true)) w)) +
      ∑ w ∈ classOf m p, F w * (H w - H (act (some (i, false)) w)) =
    ∑ w ∈ (classOf m p).filter (Descent i),
      (F (act (some (i, true)) w) - F w) * (H (act (some (i, true)) w) - H w) := by
  classical
  have off : ∀ (b : Bool) (w : Pattern m), ¬ (w i.castSucc = b ∧ w i.succ = !b) →
      act (some (i, b)) w = w := by
    intro b w h
    apply List.ofFn_injective
    rw [ofFn_act]
    have hi : i.val < (List.ofFn w).length := by simp; omega
    have hi1 : i.val + 1 < (List.ofFn w).length := by simp
    have e1 := split_at (List.ofFn w) i.val hi
    have e2 : (List.ofFn w).drop (i.val + 1) =
        (List.ofFn w)[i.val + 1] :: (List.ofFn w).drop (i.val + 1 + 1) :=
      (List.getElem_cons_drop hi1).symm
    rw [e2] at e1
    have hl : ((List.ofFn w).take i.val).length = i.val := by simp; omega
    have key : ∀ (pre : List Bool) (x y : Bool) (post : List Bool), ¬ (x = b ∧ y = !b) →
        ringL b pre.length (pre ++ x :: y :: post) = pre ++ x :: y :: post := by
      intro pre x y post hxy
      have := ringL_prefix b 0 pre (x :: y :: post)
      rw [Nat.add_zero] at this
      rw [this]
      simp only [ringL, if_neg hxy]
    conv_lhs => rw [e1]
    conv_rhs => rw [e1]
    conv_lhs => arg 2; rw [← hl]
    refine key _ _ _ _ ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact h
  have on_true : ∀ w : Pattern m, Descent i w →
      act (some (i, true)) w i.castSucc = false ∧ act (some (i, true)) w i.succ = true ∧
        act (some (i, false)) (act (some (i, true)) w) = w := by
    intro w h
    obtain ⟨pre, post, hp, hw⟩ := list_descent i w h
    have hu := ofFn_up i w pre post hp hw
    have g0 : ∀ v : Pattern m, List.ofFn v = pre ++ false :: true :: post →
        v i.castSucc = false ∧ v i.succ = true := by
      intro v hv
      constructor
      · have : (List.ofFn v)[i.val]'(by simp; omega) = false := by
          simp only [hv]
          rw [List.getElem_append_right (by omega)]
          simp [hp]
        rwa [List.getElem_ofFn] at this
      · have : (List.ofFn v)[i.val + 1]'(by simp) = true := by
          simp only [hv]
          rw [List.getElem_append_right (by omega)]
          simp [hp]
        rwa [List.getElem_ofFn] at this
    refine ⟨(g0 _ hu).1, (g0 _ hu).2, ?_⟩
    apply List.ofFn_injective
    rw [ofFn_act, hu, hw, ← hp]
    have := ringL_prefix false 0 pre (false :: true :: post)
    rw [Nat.add_zero] at this
    rw [this]
    simp [ringL]
  have on_false : ∀ w : Pattern m, w i.castSucc = false ∧ w i.succ = true →
      Descent i (act (some (i, false)) w) ∧
        act (some (i, true)) (act (some (i, false)) w) = w := by
    intro w h
    have hi : i.val < (List.ofFn w).length := by simp; omega
    have hi1 : i.val + 1 < (List.ofFn w).length := by simp
    have e1 := split_at (List.ofFn w) i.val hi
    have e2 : (List.ofFn w).drop (i.val + 1) =
        true :: (List.ofFn w).drop (i.val + 1 + 1) := by
      have : (List.ofFn w)[i.val + 1] = true := by rw [List.getElem_ofFn]; exact h.2
      rw [← this]; exact (List.getElem_cons_drop hi1).symm
    have e3 : (List.ofFn w)[i.val] = false := by rw [List.getElem_ofFn]; exact h.1
    rw [e3, e2] at e1
    set pre := (List.ofFn w).take i.val with hpre
    set post := (List.ofFn w).drop (i.val + 1 + 1)
    have hp : pre.length = i.val := by rw [hpre]; simp; omega
    have hd : List.ofFn (act (some (i, false)) w) = pre ++ true :: false :: post := by
      rw [ofFn_act, e1, ← hp]
      have := ringL_prefix false 0 pre (false :: true :: post)
      rw [Nat.add_zero] at this
      rw [this]
      simp [ringL]
    constructor
    · constructor
      · have : (List.ofFn (act (some (i, false)) w))[i.val]'(by simp; omega) = true := by
          simp only [hd]
          rw [List.getElem_append_right (by omega)]
          simp [hp]
        rwa [List.getElem_ofFn] at this
      · have : (List.ofFn (act (some (i, false)) w))[i.val + 1]'(by simp) = false := by
          simp only [hd]
          rw [List.getElem_append_right (by omega)]
          simp [hp]
        rwa [List.getElem_ofFn] at this
    · apply List.ofFn_injective
      rw [ofFn_up i _ pre post hp hd, ← e1]
  -- keep the effective terms
  have eff : ∀ (b : Bool),
      ∑ w ∈ classOf m p, F w * (H w - H (act (some (i, b)) w)) =
        ∑ w ∈ (classOf m p).filter (fun w => w i.castSucc = b ∧ w i.succ = !b),
          F w * (H w - H (act (some (i, b)) w)) := by
    intro b
    refine (sum_filter_of_ne fun w _ h => ?_).symm
    by_contra hc
    rw [off b w hc, sub_self, mul_zero] at h
    exact h rfl
  rw [eff true, eff false]
  have swap : ∑ w ∈ (classOf m p).filter (fun w => w i.castSucc = false ∧ w i.succ = !false),
        F w * (H w - H (act (some (i, false)) w)) =
      ∑ w ∈ (classOf m p).filter (Descent i),
        F (act (some (i, true)) w) * (H (act (some (i, true)) w) - H w) := by
    refine sum_bij' (fun w _ => act (some (i, false)) w) (fun w _ => act (some (i, true)) w)
      (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
    · obtain ⟨hc, h⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨act_mem_classOf _ hc, (on_false w h).1⟩
    · obtain ⟨hc, h⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨act_mem_classOf _ hc, (on_true w h).1, (on_true w h).2.1⟩
    · exact (on_false w (mem_filter.1 hw).2).2
    · exact (on_true w (mem_filter.1 hw).2).2.2
    · rw [(on_false w (mem_filter.1 hw).2).2]
  rw [swap]
  have e : (classOf m p).filter (fun w => w i.castSucc = true ∧ w i.succ = !true) =
      (classOf m p).filter (Descent i) := by
    refine filter_congr fun w _ => ?_
    simp [Descent]
  rw [e, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by ring

/-- `⟨F, (1 - M) H⟩` for one random move `M`, as a sum over flips. -/
theorem sum_one_step (p : ℕ) (F H : Pattern m → ℝ) :
    ∑ w ∈ classOf m p, F w * (H w - (∑ o : Move m, H (act o w)) / Fintype.card (Move m)) =
      (∑ i : Fin m, ∑ w ∈ (classOf m p).filter (Descent i),
        (F (act (some (i, true)) w) - F w) * (H (act (some (i, true)) w) - H w)) /
        Fintype.card (Move m) := by
  have h1 : ∀ w : Pattern m, H w - (∑ o : Move m, H (act o w)) / Fintype.card (Move m) =
      (∑ o : Move m, (H w - H (act o w))) / Fintype.card (Move m) := by
    intro w
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ card_move_pos.ne']
  simp only [h1, ← mul_div_assoc, ← sum_div, mul_sum]
  congr 1
  rw [sum_comm, Fintype.sum_option]
  have h0 : ∑ w ∈ classOf m p, F w * (H w - H (act none w)) = 0 := by
    simp [act_none]
  rw [h0, zero_add, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  exact sum_ring_pair p i F H

/-! ## Lemmas 1 and 2, and (2.1) -/

/-- **[FR], (2.1).** The perturbation is bounded by the strong move, with no error term. -/
theorem errorFree_comparison (V : Pattern m → Pattern m → ℝ)
    (sameClass : ∀ u v : Pattern m,
      (univ.filter fun i => u i = true).card ≠ (univ.filter fun i => v i = true).card → V u v = 0)
    (rows : ∀ u, ∑ v, V u v = 0) (columns : ∀ v, ∑ u, V u v = 0) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ F G : Pattern m → ℝ, Increasing F → Increasing G →
      ∀ p, |∑ w ∈ classOf m p, F w * ∑ u, V w u * G u| ≤
        C * -(∑ w ∈ classOf m p, F w * ((∑ u, strongKernel N w u * G u) - G w)) := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_length (m := m) (D := Pattern m × Pattern m × Fin m × Fin m)
    (fun d l => runM l d.1 = d.2.1 ∧
      runM l (act (some (d.2.2.1, true)) d.1) = act (some (d.2.2.2, true)) d.2.1)
    (by
      intro d l k h
      simpa only [runM_pad] using h)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn := hN₀ n (by omega)
  set c : ℝ := (Fintype.card (Move m) : ℝ) with hc
  have cpos : 0 < c := card_move_pos
  set M : ℝ := ∑ u, ∑ v, |V u v| with hM
  have M0 : 0 ≤ M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  set L : ℝ := (2 : ℝ) ^ (m + 1) with hL
  have Lpos : 0 < L := by positivity
  set C : ℝ := M * (L * L) * c ^ (n + 1) with hC
  have C0 : 0 ≤ C := mul_nonneg (mul_nonneg M0 (mul_nonneg Lpos.le Lpos.le)) (pow_nonneg cpos.le _)
  refine ⟨C, C0, fun F G hF hG p => ?_⟩
  set E : ℕ → ℝ := fun j => (∑ i : Fin m, ∑ w ∈ (classOf m p).filter (Descent i),
      (F (act (some (i, true)) w) - F w) *
        (avg j G (act (some (i, true)) w) - avg j G w)) / c with hE
  have term0 : ∀ j, ∀ i : Fin m, ∀ w ∈ (classOf m p).filter (Descent i),
      0 ≤ (F (act (some (i, true)) w) - F w) *
        (avg j G (act (some (i, true)) w) - avg j G w) := by
    intro j i w hw
    have hd := (mem_filter.1 hw).2
    exact mul_nonneg (sub_nonneg.2 (hF.le_up i w hd)) (sub_nonneg.2 ((hG.avg j).le_up i w hd))
  have E0 : ∀ j, 0 ≤ E j := fun j =>
    div_nonneg (sum_nonneg fun i _ => sum_nonneg fun w hw => term0 j i w hw) cpos.le
  have tele : -(∑ w ∈ classOf m p, F w * ((∑ u, strongKernel (n + 1) w u * G u) - G w)) =
      ∑ j ∈ range (n + 1), E j := by
    have step : ∀ j, ∑ w ∈ classOf m p, F w * (avg j G w - avg (j + 1) G w) = E j := by
      intro j
      simp only [avg_succ]
      exact sum_one_step p F (avg j G)
    simp only [← step]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum, sum_range_sub' (fun j => avg j G w), avg_zero, sum_strongKernel_mul]
    ring
  rw [tele]
  have hEn : E n ≤ ∑ j ∈ range (n + 1), E j :=
    single_le_sum (fun j _ => E0 j) (mem_range.2 (by omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hEn C0)
  rcases (classOf m p).eq_empty_or_nonempty with he | hne
  · simp only [he, sum_empty, abs_zero]
    exact mul_nonneg C0 (E0 n)
  obtain ⟨top, htopc, hle_top, htop⟩ := exists_top hne
  -- the lowest pattern of the class
  obtain ⟨bot, hbotc, hbot⟩ : ∃ bot ∈ classOf m p, ∀ w ∈ classOf m p,
      Below 0 (List.ofFn bot) 0 (List.ofFn w) := by
    obtain ⟨w0, hw0⟩ := hne
    have hc0 : (List.ofFn w0).count true = p := (mem_filter.1 hw0).2
    have hp : p ≤ m + 1 := by
      rw [← hc0]
      simpa using List.count_le_length (a := true) (l := List.ofFn w0)
    obtain ⟨bot, hbot⟩ := exists_pattern (m := m)
      (List.replicate p true ++ List.replicate (m + 1 - p) false) (by simp; omega)
    refine ⟨bot, mem_filter.2 ⟨mem_univ _, by rw [hbot]; simp [List.count_replicate]⟩,
      fun w hw => ?_⟩
    have h2 : (List.ofFn w).count true = p := (mem_filter.1 hw).2
    have h1 := List.count_true_add_count_false (List.ofFn w)
    rw [List.length_ofFn] at h1
    have h3 := below_top 0 ((List.ofFn w).map (!·)) (e := p) (t := m + 1 - p)
      (by
        have e := List.count_map_of_injective (List.ofFn w) (!·) Bool.not_injective true
        rw [Bool.not_true] at e
        rw [e, h2])
      (by
        have e := List.count_map_of_injective (List.ofFn w) (!·) Bool.not_injective false
        rw [Bool.not_false] at e
        rw [e]; omega)
    have h4 := h3.mirror
    rw [neg_zero, map_not_not] at h4
    rw [hbot]
    simpa using h4
  set oF := F top - F bot with hoF
  set oG := G top - G bot with hoG
  have oF0 : 0 ≤ oF := sub_nonneg.2 (hF _ _ (hbot top htopc))
  have oG0 : 0 ≤ oG := sub_nonneg.2 (hG _ _ (hbot top htopc))
  -- the largest increments
  have largest : ∀ H : Pattern m → ℝ, Increasing H → H top - H bot ≠ 0 →
      ∃ (i : Fin m) (w : Pattern m), w ∈ (classOf m p).filter (Descent i) ∧
        H top - H bot ≤ L * (H (act (some (i, true)) w) - H w) := by
    intro H hH h0
    set S : Finset (Fin m × Pattern m) :=
      univ.filter fun q => q.2 ∈ (classOf m p).filter (Descent q.1) with hS
    have hSne : S.Nonempty := by
      by_contra hc'
      apply h0
      have : bot = top := by
        refine htop bot hbotc fun i hi => hc' ⟨(i, bot), ?_⟩
        exact mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨hbotc, hi⟩⟩
      rw [this, sub_self]
    obtain ⟨⟨i, w⟩, hq, hmax⟩ := S.exists_max_image
      (fun q => H (act (some (q.1, true)) q.2) - H q.2) hSne
    have hw := (mem_filter.1 hq).2
    refine ⟨i, w, hw, ?_⟩
    refine osc_le _ (sub_nonneg.2 (hH.le_up i w (mem_filter.1 hw).2)) ?_ top htop bot hbotc
    intro v hv j hj
    exact hmax (j, v) (mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨hv, hj⟩⟩)
  -- Lemma 2
  have lemma2 : |∑ w ∈ classOf m p, F w * ∑ u, V w u * G u| ≤ M * (oF * oG) := by
    have hzero : ∀ w ∈ classOf m p, ∀ u ∉ classOf m p, V w u = 0 := by
      intro w hw u hu
      refine sameClass w u fun e => hu ?_
      rw [← count_ofFn, ← count_ofFn] at e
      exact mem_filter.2 ⟨mem_univ _, e ▸ (mem_filter.1 hw).2⟩
    have hzero' : ∀ u ∈ classOf m p, ∀ w ∉ classOf m p, V w u = 0 := by
      intro u hu w hw
      refine sameClass w u fun e => hw ?_
      rw [← count_ofFn, ← count_ofFn] at e
      exact mem_filter.2 ⟨mem_univ _, e.trans (mem_filter.1 hu).2⟩
    have e1 : ∀ w ∈ classOf m p, ∑ u, V w u * G u =
        ∑ u ∈ classOf m p, V w u * (G u - G bot) := by
      intro w hw
      have : ∑ u, V w u * G u = ∑ u, V w u * (G u - G bot) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, rows, zero_mul, sub_zero]
      rw [this]
      exact (sum_subset (subset_univ _) fun u _ hu => by rw [hzero w hw u hu, zero_mul]).symm
    have e2 : ∑ w ∈ classOf m p, F w * ∑ u, V w u * G u =
        ∑ w ∈ classOf m p, (F w - F bot) * ∑ u ∈ classOf m p, V w u * (G u - G bot) := by
      rw [sum_congr rfl fun w hw => by rw [e1 w hw]]
      simp only [sub_mul, sum_sub_distrib]
      have : ∑ w ∈ classOf m p, F bot * ∑ u ∈ classOf m p, V w u * (G u - G bot) = 0 := by
        rw [← mul_sum, sum_comm]
        have : ∀ u ∈ classOf m p, ∑ w ∈ classOf m p, V w u * (G u - G bot) = 0 := by
          intro u hu
          rw [← sum_mul, sum_subset (subset_univ _) fun w _ hw => hzero' u hu w hw, columns,
            zero_mul]
        rw [sum_eq_zero this, mul_zero]
      rw [this, sub_zero]
    rw [e2]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have bound : ∀ w ∈ classOf m p,
        |(F w - F bot) * ∑ u ∈ classOf m p, V w u * (G u - G bot)| ≤
          (∑ u, |V w u|) * (oF * oG) := by
      intro w hw
      have hFw : |F w - F bot| ≤ oF := by
        rw [abs_of_nonneg (sub_nonneg.2 (hF _ _ (hbot w hw)))]
        exact sub_le_sub_right (hF _ _ (hle_top w hw)) _
      have hsum : |∑ u ∈ classOf m p, V w u * (G u - G bot)| ≤ (∑ u, |V w u|) * oG := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [sum_mul]
        refine le_trans (sum_le_sum fun u hu => ?_)
          (sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun u _ _ => mul_nonneg (abs_nonneg _) oG0)
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hG _ _ (hbot u hu)))]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hG _ _ (hle_top u hu)) _)
          (abs_nonneg _)
      rw [abs_mul]
      refine (mul_le_mul hFw hsum (abs_nonneg _) oF0).trans (le_of_eq (by ring))
    refine (sum_le_sum bound).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg oF0 oG0)
  -- Lemma 1
  rcases eq_or_ne oF 0 with hF0 | hF0
  · refine lemma2.trans ?_
    rw [hF0, zero_mul, mul_zero]
    exact mul_nonneg C0 (E0 n)
  rcases eq_or_ne oG 0 with hG0 | hG0
  · refine lemma2.trans ?_
    rw [hG0, mul_zero, mul_zero]
    exact mul_nonneg C0 (E0 n)
  obtain ⟨i, w, hw, hFle⟩ := largest F hF hF0
  obtain ⟨j, v, hv, hGle⟩ := largest G hG hG0
  have hwc := mem_filter.1 hw
  have hvc := mem_filter.1 hv
  obtain ⟨word, h1, h2⟩ : ∃ word : Fin n → Move m, runM (List.ofFn word) w = v ∧
      runM (List.ofFn word) (act (some (i, true)) w) = act (some (j, true)) v := by
    refine hn (w, v, i, j) ?_
    obtain ⟨pre, post, hp, hwl⟩ := list_descent i w hwc.2
    obtain ⟨pre', post', hp', hvl⟩ := list_descent j v hvc.2
    have hperm : (pre ++ post).Perm (pre' ++ post') := by
      have h3 : (List.ofFn w).Perm (List.ofFn v) :=
        perm_of_count (by simp) ((mem_filter.1 hwc.1).2.trans (mem_filter.1 hvc.1).2.symm)
      rw [hwl, hvl] at h3
      have mid : ∀ a b : List Bool,
          (a ++ true :: false :: b).Perm (true :: false :: (a ++ b)) := fun a b =>
        List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
      exact ((mid pre post).symm.trans (h3.trans (mid pre' post'))).cons_inv.cons_inv
    obtain ⟨ws, w1, w2⟩ := exists_word_pair hperm
    obtain ⟨ms, hms⟩ := exists_moves (m := m) ws
    refine ⟨ms, List.ofFn_injective ?_, List.ofFn_injective ?_⟩
    · rw [hms, hwl, w1, hvl]
    · rw [hms, ofFn_up i w pre post hp hwl, w2, ofFn_up j v pre' post' hp' hvl]
  have havg : (G (act (some (j, true)) v) - G v) / c ^ n ≤
      avg n G (act (some (i, true)) w) - avg n G w := by
    unfold avg
    rw [← sub_div, ← sum_sub_distrib]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg cpos.le _)
    rw [← h1, ← h2]
    refine single_le_sum (f := fun d : Fin n → Move m =>
      G (runM (List.ofFn d) (act (some (i, true)) w)) - G (runM (List.ofFn d) w))
      (fun d _ => sub_nonneg.2 ?_) (mem_univ word)
    have := (hG.avg 0).le_up i w hwc.2
    obtain ⟨pre, post, hp, hwl⟩ := list_descent i w hwc.2
    refine hG _ _ ?_
    rw [ofFn_runM, ofFn_runM, ofFn_up i w pre post hp hwl, hwl]
    exact (below_flip 0 pre post).run _
  have hEbig : (F (act (some (i, true)) w) - F w) *
      ((G (act (some (j, true)) v) - G v) / c ^ n) / c ≤ E n := by
    refine div_le_div_of_nonneg_right ?_ cpos.le
    refine le_trans (mul_le_mul_of_nonneg_left havg (sub_nonneg.2 (hF.le_up i w hwc.2))) ?_
    refine le_trans (single_le_sum (fun w' hw' => term0 n i w' hw') hw) ?_
    exact single_le_sum (f := fun i => ∑ w ∈ (classOf m p).filter (Descent i),
      (F (act (some (i, true)) w) - F w) * (avg n G (act (some (i, true)) w) - avg n G w))
      (fun i _ => sum_nonneg fun w' hw' => term0 n i w' hw') (mem_univ i)
  have dF0 : 0 ≤ F (act (some (i, true)) w) - F w := sub_nonneg.2 (hF.le_up i w hwc.2)
  have dG0 : 0 ≤ G (act (some (j, true)) v) - G v := sub_nonneg.2 (hG.le_up j v hvc.2)
  refine lemma2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hEbig C0))
  have cn : (c ^ n) ≠ 0 := pow_ne_zero _ cpos.ne'
  have eC : C * ((F (act (some (i, true)) w) - F w) *
      ((G (act (some (j, true)) v) - G v) / c ^ n) / c) =
      M * ((L * (F (act (some (i, true)) w) - F w)) *
        (L * (G (act (some (j, true)) v) - G v))) := by
    rw [hC, pow_succ]
    field_simp
  rw [eC]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hFle hGle oG0 (mul_nonneg Lpos.le dF0)) M0

end FiniteRangeExclusion
