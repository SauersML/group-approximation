/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Scales

/-!
# Chapter 2, Lemma 5.1 for free routes

A shortest route is seen from its start nearly in the direction of its end.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

variable {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} {μ : ℝ}

/-- The piece of a route between two of its vertices. -/
lemma sub_connects {l : List ℂ} {s t : Set ℂ} (hl : Connects E V s t l) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) :
    Connects E V {l.getD i 0} {l.getD j 0} ((l.take (j + 1)).drop i) := by
  have hi : i < l.length := lt_of_le_of_lt hij hj
  have len : ((l.take (j + 1)).drop i).length = j + 1 - i := by
    rw [List.length_drop, List.length_take]
    omega
  refine ⟨fun v hv => hl.mem v (List.mem_of_mem_take (List.mem_of_mem_drop hv)),
    (hl.chain.take _).drop _, ⟨_, mem_singleton _, ?_⟩, ⟨_, mem_singleton _, ?_⟩⟩
  · rw [List.head?_drop, List.getElem?_take, if_pos (by omega), List.getElem?_eq_getElem hi,
      List.getD_eq_getElem _ _ hi]
  · rw [List.getLast?_drop, if_neg (by rw [List.length_take]; omega), List.getLast?_take,
      if_neg (by omega), Nat.add_sub_cancel, List.getElem?_eq_getElem hj, Option.some_or,
      List.getD_eq_getElem _ _ hj]

/-- A shortest route between two vertices. -/
structure Shortest (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (u v : ℂ) (l : List ℂ) : Prop where
  conn : Connects E V {u} {v} l
  le : ∀ m, Connects E V {u} {v} m → pathLength l ≤ pathLength m

lemma Shortest.reverse (hE : IsNetworkRule E) {u v : ℂ} {l : List ℂ} (h : Shortest E V u v l) :
    Shortest E V v u l.reverse := by
  have rev : ∀ {a b : ℂ} {m : List ℂ}, Connects E V {a} {b} m → Connects E V {b} {a} m.reverse := by
    intro a b m hm
    refine ⟨fun w hw => hm.mem w (List.mem_reverse.1 hw), ?_, ?_, ?_⟩
    · rw [List.isChain_reverse]
      exact hm.chain.imp fun _ _ h => Rate.adj_symm hE h
    · obtain ⟨y, hy, e⟩ := hm.last
      exact ⟨y, hy, by rw [List.head?_reverse, e]⟩
    · obtain ⟨x, hx, e⟩ := hm.head
      exact ⟨x, hx, by rw [List.getLast?_reverse, e]⟩
  refine ⟨rev h.conn, fun m hm => ?_⟩
  have := h.le _ (rev hm)
  rwa [Rate.pathLength_reverse] at this ⊢

/-- The costs along a shortest route add up. -/
lemma Shortest.cst_add {u v : ℂ} {l : List ℂ} (h : Shortest E V u v l) (hμ : 0 ≤ μ) (hu : u ∈ V)
    {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    cst E μ V u (l.getD i 0) + cst E μ V (l.getD i 0) (l.getD j 0)
      ≤ cst E μ V u (l.getD j 0) := by
  have hi : i < l.length := lt_of_le_of_lt hij hj
  have inV : ∀ k < l.length, l.getD k 0 ∈ V := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk]
    exact h.conn.mem _ (List.getElem_mem hk)
  have l0 : l.getD 0 0 = u := by
    obtain ⟨x, hx, e⟩ := h.conn.head
    rw [mem_singleton_iff] at hx
    rw [List.head?_eq_getElem?] at e
    rw [List.getD_eq_getElem?_getD, e, Option.getD_some, hx]
  have take_last : ∀ k < l.length, (l.take (k + 1)).getLast? = some (l.getD k 0) := fun k hk => by
    rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel, List.getElem?_eq_getElem hk,
      Option.some_or, List.getD_eq_getElem _ _ hk]
  have T : ∀ a ∈ V, ∀ b ∈ V, Rate.T E V a b = routeDist E V {a} {b} := fun a ha b hb => by
    unfold Rate.T
    rw [nearest_self ha, nearest_self hb]
  have up : ∀ (a b : ℂ) (m : List ℂ), Connects E V {a} {b} m → routeDist E V {a} {b}
      ≤ pathLength m := fun a b m hm => routeDist_le hm
  -- the three pieces
  have c1 : Connects E V {u} {l.getD i 0} (l.take (i + 1)) := by
    have := sub_connects h.conn (Nat.zero_le i) hi
    rwa [List.drop_zero, l0] at this
  have c2 := sub_connects h.conn hij hj
  have add : pathLength (l.take (i + 1)) + pathLength ((l.take (j + 1)).drop i)
      = pathLength (l.take (j + 1)) := by
    have e1 : (l.take (j + 1)).take (i + 1) = l.take (i + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have len : i < (l.take (j + 1)).length := by
      rw [List.length_take]
      omega
    have e2 : (l.take (j + 1)).drop i = l.getD i 0 :: (l.take (j + 1)).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons len, List.getElem_take, List.getD_eq_getElem _ _ hi]
    have := Rate.pathLength_append (l.take (i + 1)) ((l.take (j + 1)).drop (i + 1)) (l.getD i 0)
      (take_last i hi)
    rw [e2, ← this, ← e1, List.take_append_drop]
  have low : pathLength (l.take (j + 1)) ≤ routeDist E V {u} {l.getD j 0} := by
    have conn : Connects E V {u} {l.getD j 0} (l.take (j + 1)) := by
      have := sub_connects h.conn (Nat.zero_le j) hj
      rwa [List.drop_zero, l0] at this
    refine le_csInf ⟨_, _, conn, rfl⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨y, hy, last⟩ := hm.last
    rw [mem_singleton_iff] at hy
    rw [hy] at last
    have whole : Connects E V {u} {v} (m ++ l.drop (j + 1)) := by
      refine ⟨fun w hw => ?_, ?_, ?_, ?_⟩
      · rcases List.mem_append.1 hw with hw | hw
        · exact hm.mem w hw
        · exact h.conn.mem w (List.mem_of_mem_drop hw)
      · have dr : l.drop j = l.getD j 0 :: l.drop (j + 1) := by
          rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem _ _ hj]
        have cd := h.conn.chain.drop j
        rw [dr] at cd
        refine List.IsChain.append hm.chain cd.tail fun a ha b hb => ?_
        rw [last] at ha
        obtain rfl := Option.mem_some_iff.1 ha
        exact (List.isChain_cons.1 cd).1 b hb
      · obtain ⟨x, hx, e⟩ := hm.head
        exact ⟨x, hx, by rw [List.head?_append, e, Option.some_or]⟩
      · obtain ⟨w, hw, e⟩ := h.conn.last
        refine ⟨w, hw, ?_⟩
        rw [List.getLast?_append, List.getLast?_drop]
        split
        · rename_i hlen
          have e2 : l.getLast? = some (l.getD j 0) := by
            have : j = l.length - 1 := by omega
            rw [List.getLast?_eq_getElem?, ← this, List.getElem?_eq_getElem hj,
              List.getD_eq_getElem _ _ hj]
          rw [Option.none_or, last, ← e2, e]
        · rw [e, Option.some_or]
    have h1 := h.le _ whole
    have e1 := Rate.pathLength_append m (l.drop (j + 1)) (l.getD j 0) last
    have e2 := Rate.pathLength_append (l.take (j + 1)) (l.drop (j + 1)) (l.getD j 0)
      (take_last j hj)
    rw [List.take_append_drop] at e2
    linarith
  unfold cst
  rw [← add_div, T u hu _ (inV i hi), T _ (inV i hi) _ (inV j hj), T u hu _ (inV j hj)]
  refine div_le_div_of_nonneg_right ?_ hμ
  have h1 := up _ _ _ c1
  have h2 := up _ _ _ c2
  linarith

/-- **Lemma 5.1 for free routes**: every far vertex of a shortest route is seen from the start
nearly in the direction of the end. -/
lemma exists_free_dirs (hE : IsNetworkRule E) (hμ : 1 ≤ μ) {C1 : ℝ} (hC1 : 10 ≤ C1) {η : ℝ}
    (hη : 0 < η) : ∃ R1 : ℝ, 1 ≤ R1 ∧ ∀ R0 : ℝ, R1 ≤ R0 → ∀ (V : Set ℂ) (c u v : ℂ)
      (l : List ℂ), u ∈ V → dist u c ≤ R0 → Shortest E V u v l →
        (∀ k : ℕ, R0 ≤ (2 : ℝ) ^ k → ∀ i ∈ sqr (4 ^ k + 4),
          Low E V μ C1 (netpt c i) ((2 : ℝ) ^ k)) →
        R0 ≤ dist v u → ∀ p ∈ l, R0 ≤ dist p u → ‖udir (p - u) - udir (v - u)‖ ≤ η := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have hC11 : 1 ≤ C1 := by linarith
  set Ed : ℝ := √(2 * 6) / (1 - 2 ^ (-(1 / 50) : ℝ)) with hEd
  have hρ1 : (2 : ℝ) ^ (-(1 / 50) : ℝ) < 1 :=
    rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hEd0 : 0 ≤ Ed := div_nonneg (Real.sqrt_nonneg _) (by linarith)
  obtain ⟨ρ1, hρbig⟩ := eventually_atTop.1 (eventually_big hC11)
  have dbig : ∀ᶠ d : ℝ in atTop, 1 ≤ d ∧ ρ1 ≤ d ∧ 6 * d ^ (24 / 25 : ℝ) ≤ d ∧
      8 * (2 * d) ^ (1 / 10 : ℝ) ≤ d / 2 ∧ Ed * d ^ (-(1 / 50) : ℝ) ≤ η := by
    have p : ∀ e : ℝ, 0 < e → ∀ b : ℝ, ∀ᶠ r : ℝ in atTop, b ≤ r ^ e := fun e he b =>
      (tendsto_rpow_atTop he).eventually_ge_atTop b
    have sm : ∀ᶠ d : ℝ in atTop, Ed * d ^ (-(1 / 50) : ℝ) ≤ η := by
      have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 50 by norm_num)).const_mul Ed
      rw [mul_zero] at this
      exact this.eventually_le_const hη
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ρ1,
      p (1 / 25) (by norm_num) 6, p (9 / 10) (by norm_num) 32, sm] with d h1 h0 h2 h3 h4
    have d0 : 0 < d := one_pos.trans_le h1
    refine ⟨h1, h0, ?_, ?_, h4⟩
    · have e : d ^ (1 / 25 : ℝ) * d ^ (24 / 25 : ℝ) = d := by
        rw [← rpow_add d0]; norm_num
      exact (mul_le_mul_of_nonneg_right h2 (rpow_nonneg d0.le _)).trans_eq e
    · have e : d ^ (9 / 10 : ℝ) * d ^ (1 / 10 : ℝ) = d := by
        rw [← rpow_add d0]; norm_num
      have h5 : (2 * d) ^ (1 / 10 : ℝ) ≤ 2 * d ^ (1 / 10 : ℝ) := by
        rw [mul_rpow zero_le_two d0.le]
        refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg d0.le _)
        have := rpow_le_rpow_of_exponent_le one_le_two (show (1 / 10 : ℝ) ≤ 1 by norm_num)
        rwa [rpow_one] at this
      have h6 := mul_le_mul_of_nonneg_right h3 (rpow_nonneg d0.le (1 / 10))
      rw [e] at h6
      linarith
  obtain ⟨d1, hd1⟩ := eventually_atTop.1 dbig
  refine ⟨max d1 100, le_trans (by norm_num) (le_max_right _ _),
    fun R0 hR V c u v l hu huc h hlow hv p hp hpu => ?_⟩
  have R100 : 100 ≤ R0 := (le_max_right _ _).trans hR
  have big : ∀ d : ℝ, R0 ≤ d → 1 ≤ d ∧ ρ1 ≤ d ∧ 6 * d ^ (24 / 25 : ℝ) ≤ d ∧
      8 * (2 * d) ^ (1 / 10 : ℝ) ≤ d / 2 ∧ Ed * d ^ (-(1 / 50) : ℝ) ≤ η :=
    fun d hd => hd1 d (((le_max_left _ _).trans hR).trans hd)
  have len : 0 < l.length := by
    rcases l with _ | ⟨x, t⟩
    · simp at hp
    · simp
  set vp : ℕ → ℂ := fun k => l.getD k 0 with hvp
  have inV : ∀ k < l.length, vp k ∈ V := fun k hk => by
    change l.getD k 0 ∈ V
    rw [List.getD_eq_getElem _ _ hk]
    exact h.conn.mem _ (List.getElem_mem hk)
  have vlast : vp (l.length - 1) = v := by
    obtain ⟨y, hy, e⟩ := h.conn.last
    rw [mem_singleton_iff] at hy
    rw [List.getLast?_eq_getElem?] at e
    change l.getD (l.length - 1) 0 = v
    rw [List.getD_eq_getElem?_getD, e, Option.getD_some, hy]
  -- a scale and a centre for each distance
  have scale : ∀ d : ℝ, R0 ≤ d → ∃ ρ : ℝ, d ≤ ρ ∧ ρ ≤ 2 * d ∧ Big C1 ρ ∧
      ∃ x : ℂ, dist x u ≤ 2 ∧ Low E V μ C1 x ρ := by
    intro d hd
    have d1' := (big d hd).1
    obtain ⟨k, k1, k2⟩ := exists_dyadic d1'
    have hk : R0 ≤ (2 : ℝ) ^ k := hd.trans k1
    have far : ‖u - c‖ + 1 ≤ ((4 ^ k + 4 : ℕ) : ℝ) := by
      rw [← dist_eq_norm]
      push_cast
      have e : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
        rw [← mul_pow]; norm_num
      have : (2 : ℝ) ^ k ≤ 2 ^ k * 2 ^ k :=
        le_mul_of_one_le_left (pow_nonneg zero_le_two _) (one_le_pow₀ one_le_two)
      linarith
    obtain ⟨i, hi, near⟩ := exists_netpt far
    exact ⟨2 ^ k, k1, k2, hρbig _ ((big d hd).2.1.trans k1), netpt c i, near, hlow k hk i hi⟩
  have close : ∀ (d ρ : ℝ) (x q : ℂ), R0 ≤ d → d ≤ ρ → dist x u ≤ 2 → dist q u ≤ 3 * d →
      dist q x ≤ C1 * ρ := by
    intro d ρ x q hd hρ hx hq
    have h1 := dist_triangle q u x
    rw [dist_comm u x] at h1
    have h2 := mul_le_mul hC1 hρ (by linarith) (by linarith)
    linarith
  have main := chain_directions (p := vp) (z := u) (i0 := 0) (i1 := l.length - 1) (D0 := R0)
    (B := 6) (by norm_num) (by linarith) (fun d hd => (big d hd).2.2.1) ?hex ?hstep
  case hex =>
    intro i j _ hij hj d hd _ hi3 hj3
    have hjl : j < l.length := by omega
    have hil : i < l.length := by omega
    obtain ⟨ρ, ρ1', ρ2, -, x, hx, low⟩ := scale d hd
    simp only [← dist_eq_norm] at hi3 hj3 ⊢
    have uc := close d ρ x u hd ρ1' hx (by rw [dist_self]; linarith)
    have ic := close d ρ x (vp i) hd ρ1' hx hi3
    have jc := close d ρ x (vp j) hd ρ1' hx hj3
    have two : ∀ q : ℂ, dist q x ≤ C1 * ρ → dist q x ≤ 2 * C1 * ρ := fun q hq => by
      have : 0 ≤ C1 * ρ := dist_nonneg.trans hq
      linarith [show 2 * C1 * ρ = 2 * (C1 * ρ) by ring]
    have s1 := abs_le.1 (low.shape u hu _ (inV i hil) (two _ uc) (two _ ic))
    have s2 := abs_le.1 (low.shape _ (inV i hil) _ (inV j hjl) (two _ ic) (two _ jc))
    have s3 := abs_le.1 (low.shape u hu _ (inV j hjl) (two _ uc) (two _ jc))
    have add := h.cst_add (μ := μ) hμ0.le hu hij hjl
    have d0 : 0 ≤ d := by linarith
    have err : 3 * ρ ^ (9 / 10 : ℝ) ≤ 6 * d ^ (24 / 25 : ℝ) := by
      have h1 : ρ ^ (9 / 10 : ℝ) ≤ (2 * d) ^ (9 / 10 : ℝ) :=
        rpow_le_rpow (by linarith) ρ2 (by norm_num)
      have h2 : (2 * d) ^ (9 / 10 : ℝ) ≤ 2 * d ^ (9 / 10 : ℝ) := by
        rw [mul_rpow zero_le_two d0]
        refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg d0 _)
        have := rpow_le_rpow_of_exponent_le one_le_two (show (9 / 10 : ℝ) ≤ 1 by norm_num)
        rwa [rpow_one] at this
      have h3 : d ^ (9 / 10 : ℝ) ≤ d ^ (24 / 25 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    rw [dist_comm (vp i) u, dist_comm (vp j) u, dist_comm (vp j) (vp i)]
    change cst E μ V u (vp i) + cst E μ V (vp i) (vp j) ≤ cst E μ V u (vp j) at add
    linarith [s1.1, s2.1, s3.2]
  case hstep =>
    intro i _ hi d hd hi2
    have hil : i + 1 < l.length := by omega
    obtain ⟨ρ, ρ1', ρ2, hb, x, hx, low⟩ := scale d hd
    simp only [← dist_eq_norm] at hi2 ⊢
    have ic := close d ρ x (vp i) hd ρ1' hx (by linarith)
    have adj : E V (vp i) (vp (i + 1)) := by
      have := h.conn.chain.getElem i hil
      change E V (l.getD i 0) (l.getD (i + 1) 0)
      rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hil]
    have on : On E V (vp i) (vp (i + 1)) := ⟨_, _, inV i (by omega), inV (i + 1) hil, adj,
      left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
    have st := low.step hE hb hC11 on ic
    rw [dist_comm]
    have h1 : ρ ^ (1 / 10 : ℝ) ≤ (2 * d) ^ (1 / 10 : ℝ) :=
      rpow_le_rpow (by linarith) ρ2 (by norm_num)
    linarith [(big d hd).2.2.2.1]
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hp
  have ek : vp k = p := by
    change l.getD k 0 = p
    rw [List.getD_eq_getElem _ _ hk, e]
  have dp : ‖vp k - u‖ = dist p u := by rw [ek, dist_eq_norm]
  have res := main k (Nat.zero_le _) (by omega) (by rw [dp]; exact hpu)
  rw [vlast, dp, ek, ← hEd] at res
  exact res.trans (big _ hpu).2.2.2.2

end Ch2
end ProximityRoutesKPZ
