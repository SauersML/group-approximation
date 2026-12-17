/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixingDiameter.Defs

/-!
# The lazy walk on a finite connected graph

General facts about the definitions, for graphs whose vertices all have positive degree.

* `lazyWalk_mulVec`: how the transition matrix acts on functions.
* `sum_stationary`, `sum_stationary_mul_pow`: the stationary distribution is a probability
  distribution, and it is invariant.
* `exists_distance_le`: on a connected graph with at least two vertices the walk converges to its
  stationary distribution. So the distance at the mixing time `t_mix(ε)` is at most `ε`
  (`distance_mixingTime_le`).
* The mean squared distance from the starting point is at most the square of the diameter
  (`meanSquareDistance_le`).
* `abs_le_of_distance_le`: a bound for the distance bounds the difference for each event.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MixingDiameter

open Matrix

universe u

variable {V : Type u}

/-! ### Events -/

open scoped Classical in
/-- The indicator function of the event `A`. -/
def ind (A : Finset V) (y : V) : ℝ := if y ∈ A then 1 else 0

theorem ind_mem (A : Finset V) (y : V) : 0 ≤ ind A y ∧ ind A y ≤ 1 := by
  unfold ind
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

variable [Fintype V]

/-! ### The transition matrix -/

open scoped Classical in
theorem lazyWalk_mulVec (G : SimpleGraph V) (F : V → ℝ) (x : V) :
    (lazyWalk G *ᵥ F) x = 1 / 2 * F x + 1 / 2 * ∑ y, simpleWalk G x y * F y := by
  unfold lazyWalk
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  change 1 / 2 * (F x + ∑ y, simpleWalk G x y * F y) = _
  ring

open scoped Classical in
/-- The simple random walk takes the mean over the neighbours. -/
theorem sum_simpleWalk_mul (G : SimpleGraph V) (F : V → ℝ) (x : V) :
    ∑ y, simpleWalk G x y * F y = 1 / (G.degree x : ℝ) * ∑ y ∈ G.neighborFinset x, F y := by
  have h : ∀ y, simpleWalk G x y * F y =
      if y ∈ G.neighborFinset x then 1 / (G.degree x : ℝ) * F y else 0 := fun y => by
    unfold simpleWalk
    by_cases hy : G.Adj x y
    · rw [ite_eq_left hy, ite_eq_left (by simpa using hy)]
    · rw [ite_eq_right hy, ite_eq_right (by simpa using hy), zero_mul]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

theorem simpleWalk_nonneg (G : SimpleGraph V) (x y : V) : 0 ≤ simpleWalk G x y := by
  unfold simpleWalk
  split_ifs
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

open scoped Classical in
theorem lazyWalk_apply (G : SimpleGraph V) (x y : V) :
    lazyWalk G x y = 1 / 2 * ((if x = y then 1 else 0) + simpleWalk G x y) := by
  change 1 / 2 * ((1 : Matrix V V ℝ) x y + simpleWalk G x y) = _
  rw [Matrix.one_apply]

theorem lazyWalk_nonneg (G : SimpleGraph V) (x y : V) : 0 ≤ lazyWalk G x y := by
  have h := simpleWalk_nonneg G x y
  rw [lazyWalk_apply]
  split_ifs <;> linarith

theorem lazyWalk_self_pos (G : SimpleGraph V) (x : V) : 0 < lazyWalk G x x := by
  have h := simpleWalk_nonneg G x x
  rw [lazyWalk_apply, ite_eq_left rfl]
  linarith

open scoped Classical in
theorem lazyWalk_adj_pos {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : 0 < lazyWalk G x y := by
  have h1 : 0 < simpleWalk G x y := by
    unfold simpleWalk
    rw [ite_eq_left h]
    exact one_div_pos.mpr (Nat.cast_pos.mpr h.degree_pos_left)
  rw [lazyWalk_apply, ite_eq_right h.ne]
  linarith

open scoped Classical in
theorem pow_succ_mulVec (G : SimpleGraph V) (t : ℕ) (F : V → ℝ) :
    lazyWalk G ^ (t + 1) *ᵥ F = lazyWalk G *ᵥ (lazyWalk G ^ t *ᵥ F) := by
  rw [pow_succ', ← Matrix.mulVec_mulVec]

open scoped Classical in
theorem lazyWalk_pow_nonneg (G : SimpleGraph V) (t : ℕ) (x y : V) :
    0 ≤ (lazyWalk G ^ t) x y := by
  induction t generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (lazyWalk_nonneg G x z) (ih z)

open scoped Classical in
theorem lazyWalk_pow_succ_pos {G : SimpleGraph V} {t : ℕ} {x z y : V} (h1 : 0 < lazyWalk G x z)
    (h2 : 0 < (lazyWalk G ^ t) z y) : 0 < (lazyWalk G ^ (t + 1)) x y := by
  rw [pow_succ', Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun w _ => mul_nonneg (lazyWalk_nonneg G x w) (lazyWalk_pow_nonneg G t w y))
    ⟨z, Finset.mem_univ z, mul_pos h1 h2⟩

open scoped Classical in
/-- If there is a path of length at most `n`, then the walk can make it in exactly `n` steps,
because it is lazy. -/
theorem lazyWalk_pow_pos {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    ∀ n, p.length ≤ n → 0 < (lazyWalk G ^ n) x y := by
  induction p with
  | nil =>
    intro n hn
    clear hn
    induction n with
    | zero =>
      rw [pow_zero, Matrix.one_apply_eq]
      exact zero_lt_one
    | succ n ih => exact lazyWalk_pow_succ_pos (lazyWalk_self_pos G _) ih
  | cons h p ih =>
    intro n hn
    rw [SimpleGraph.Walk.length_cons] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact lazyWalk_pow_succ_pos (lazyWalk_adj_pos h) (ih m (by omega))

theorem sum_mul_ind (f : V → ℝ) (A : Finset V) : ∑ y, f y * ind A y = ∑ y ∈ A, f y := by
  classical
  unfold ind
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem mulVec_ind (R : Matrix V V ℝ) (A : Finset V) (x : V) :
    (R *ᵥ ind A) x = ∑ y ∈ A, R x y :=
  sum_mul_ind (R x) A

/-! ### The stationary distribution -/

theorem stationary_nonneg (G : SimpleGraph V) (x : V) : 0 ≤ stationary G x := by
  unfold stationary
  positivity

open scoped Classical in
theorem sum_degree (G : SimpleGraph V) :
    ∑ x, (G.degree x : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

open scoped Classical in
theorem sum_stationary [Nonempty V] {G : SimpleGraph V} (hG : ∀ x, 0 < G.degree x) :
    ∑ x, stationary G x = 1 := by
  have h : (∑ x, (G.degree x : ℝ)) ≠ 0 :=
    (Finset.sum_pos (fun x _ => Nat.cast_pos.mpr (hG x)) Finset.univ_nonempty).ne'
  unfold stationary
  rw [← Finset.sum_div, ← sum_degree G, div_self h]

open scoped Classical in
theorem sum_degree_mul_mulVec {G : SimpleGraph V} (hG : ∀ x, 0 < G.degree x) (F : V → ℝ) :
    ∑ x, (G.degree x : ℝ) * (lazyWalk G *ᵥ F) x = ∑ x, (G.degree x : ℝ) * F x := by
  have h1 : ∀ x, (G.degree x : ℝ) * (lazyWalk G *ᵥ F) x =
      1 / 2 * ((G.degree x : ℝ) * F x) + 1 / 2 * ∑ y ∈ G.neighborFinset x, F y := fun x => by
    have hd : (G.degree x : ℝ) * (1 / (G.degree x : ℝ)) = 1 :=
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (hG x).ne')
    rw [lazyWalk_mulVec, sum_simpleWalk_mul]
    linear_combination (1 / 2 * ∑ y ∈ G.neighborFinset x, F y) * hd
  have h2 : ∑ x, ∑ y ∈ G.neighborFinset x, F y = ∑ y, (G.degree y : ℝ) * F y := by
    calc ∑ x, ∑ y ∈ G.neighborFinset x, F y = ∑ y, ∑ x ∈ G.neighborFinset y, F y := by
          refine Finset.sum_comm' fun x y => ?_
          simp only [Finset.mem_univ, true_and, and_true, SimpleGraph.mem_neighborFinset]
          exact G.adj_comm x y
      _ = ∑ y, (G.degree y : ℝ) * F y := Finset.sum_congr rfl fun y _ => by
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, h2]
  ring

open scoped Classical in
theorem sum_stationary_mul_mulVec {G : SimpleGraph V} (hG : ∀ x, 0 < G.degree x) (F : V → ℝ) :
    ∑ x, stationary G x * (lazyWalk G *ᵥ F) x = ∑ x, stationary G x * F x := by
  have h : ∀ H : V → ℝ, ∑ x, stationary G x * H x =
      (∑ x, (G.degree x : ℝ) * H x) / (2 * (G.edgeFinset.card : ℝ)) := fun H => by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold stationary
    ring
  rw [h, h, sum_degree_mul_mulVec hG]

open scoped Classical in
/-- **The stationary distribution is invariant.** -/
theorem sum_stationary_mul_pow {G : SimpleGraph V} (hG : ∀ x, 0 < G.degree x) (F : V → ℝ) (t : ℕ) :
    ∑ x, stationary G x * (lazyWalk G ^ t *ᵥ F) x = ∑ x, stationary G x * F x := by
  induction t with
  | zero => rw [pow_zero, Matrix.one_mulVec]
  | succ t ih => rw [pow_succ_mulVec, sum_stationary_mul_mulVec hG, ih]

open scoped Classical in
/-- On a graph in which all vertices have the same degree, the stationary distribution is the
uniform distribution. -/
theorem stationary_eq [Nonempty V] {G : SimpleGraph V} {Δ : ℕ} (hΔ : 0 < Δ)
    (hG : ∀ x, G.degree x = Δ) (x : V) : stationary G x = 1 / (Fintype.card V : ℝ) := by
  have h1 : ∑ y, stationary G y = 1 := sum_stationary fun y => hΔ.trans_eq (hG y).symm
  have h2 : ∀ y, stationary G y = stationary G x := fun y => by
    unfold stationary
    rw [hG x, hG y]
  rw [Finset.sum_congr rfl fun y _ => h2 y, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h1
  exact eq_one_div_of_mul_eq_one_right h1

/-! ### Convergence -/

open scoped Classical in
theorem sum_lazyWalk_pow {G : SimpleGraph V} (hG : ∀ x, 0 < G.degree x) (t : ℕ) (x : V) :
    ∑ y, (lazyWalk G ^ t) x y = 1 := by
  have h : ∀ t : ℕ, (lazyWalk G ^ t *ᵥ fun _ => (1 : ℝ)) = fun _ => (1 : ℝ) := fun t => by
    induction t with
    | zero => rw [pow_zero, Matrix.one_mulVec]
    | succ t ih =>
      funext x
      change (lazyWalk G ^ (t + 1) *ᵥ fun _ => (1 : ℝ)) x = 1
      have hd : (G.degree x : ℝ) * (1 / (G.degree x : ℝ)) = 1 :=
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (hG x).ne')
      rw [pow_succ_mulVec, ih, lazyWalk_mulVec, sum_simpleWalk_mul, Finset.sum_const,
        SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      linear_combination (1 / 2 : ℝ) * hd
  have h1 : ∑ y, (lazyWalk G ^ t) x y * 1 = 1 := congrFun (h t) x
  simpa only [mul_one] using h1

/-- A matrix whose entries are at least `δ` makes the range of a function smaller. -/
theorem contraction {R : Matrix V V ℝ} {δ : ℝ} (hR : ∀ x, ∑ y, R x y = 1)
    (hδ : ∀ x y, δ ≤ R x y) {F : V → ℝ} {a b : ℝ} (hF : ∀ y, a ≤ F y ∧ F y ≤ b) (x : V) :
    δ * ∑ y, F y + (1 - Fintype.card V * δ) * a ≤ (R *ᵥ F) x ∧
      (R *ᵥ F) x ≤ δ * ∑ y, F y + (1 - Fintype.card V * δ) * b := by
  have h0 : (R *ᵥ F) x = ∑ y, R x y * F y := rfl
  have h1 : (R *ᵥ F) x = δ * ∑ y, F y + ∑ y, (R x y - δ) * F y := by
    rw [h0, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∀ c : ℝ, (1 - Fintype.card V * δ) * c = ∑ y, (R x y - δ) * c := fun c => by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hR, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have h3 : ∑ y, (R x y - δ) * a ≤ ∑ y, (R x y - δ) * F y :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hF y).1 (sub_nonneg.mpr (hδ x y))
  have h4 : ∑ y, (R x y - δ) * F y ≤ ∑ y, (R x y - δ) * b :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hF y).2 (sub_nonneg.mpr (hδ x y))
  rw [h1, h2, h2]
  constructor <;> linarith

open scoped Classical in
theorem exists_interval {R : Matrix V V ℝ} {δ : ℝ} (hR : ∀ x, ∑ y, R x y = 1)
    (hδ : ∀ x y, δ ≤ R x y) {F : V → ℝ} (hF : ∀ y, 0 ≤ F y ∧ F y ≤ 1) (k : ℕ) :
    ∃ a : ℝ, ∀ x, a ≤ (R ^ k *ᵥ F) x ∧ (R ^ k *ᵥ F) x ≤ a + (1 - Fintype.card V * δ) ^ k := by
  induction k with
  | zero =>
    refine ⟨0, fun x => ?_⟩
    simp only [pow_zero, Matrix.one_mulVec, zero_add]
    exact hF x
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨δ * ∑ y, (R ^ k *ᵥ F) y + (1 - Fintype.card V * δ) * a, fun x => ?_⟩
    have h := contraction hR hδ ha x
    simp only [pow_succ', ← Matrix.mulVec_mulVec]
    exact ⟨h.1, h.2.trans (le_of_eq (by ring))⟩

open scoped Classical in
theorem degree_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (x : V) :
    0 < G.degree x :=
  hG.preconnected.degree_pos_of_nontrivial x

open scoped Classical in
/-- **Convergence to the stationary distribution.** On a connected graph with at least two vertices
there is for every `ε > 0` a time at which the distance from stationarity is at most `ε`. -/
theorem exists_distance_le [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {ε : ℝ}
    (hε : 0 < ε) : ∃ t, distance G t ≤ ε := by
  have hd : ∀ x, 0 < G.degree x := degree_pos hG
  have h1 : ∀ x y, 0 < (lazyWalk G ^ G.diam) x y := fun x y => by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
    exact lazyWalk_pow_pos p _ (hp.trans_le
      (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hG)))
  obtain ⟨z, hz⟩ := Finite.exists_min fun z : V × V => (lazyWalk G ^ G.diam) z.1 z.2
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (lazyWalk G ^ G.diam) z.1 z.2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := (h1 z.1 z.2).trans_eq hδ.symm
  have hδ1 : ∀ x y, δ ≤ (lazyWalk G ^ G.diam) x y := fun x y => hδ.trans_le (hz (x, y))
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h3 : 1 - Fintype.card V * δ < 1 := by
    have h := mul_pos hn hδ0
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε h3
  refine ⟨G.diam * k, ?_⟩
  unfold distance totalVariation
  refine ciSup_le fun x => ciSup_le fun A => ?_
  change |∑ y ∈ A, (lazyWalk G ^ (G.diam * k)) x y - ∑ y ∈ A, stationary G y| ≤ ε
  obtain ⟨a, ha⟩ := exists_interval (sum_lazyWalk_pow hd G.diam) hδ1 (ind_mem A) k
  simp only [← pow_mul] at ha
  have e1 : ∑ y ∈ A, stationary G y =
      ∑ y, stationary G y * (lazyWalk G ^ (G.diam * k) *ᵥ ind A) y := by
    rw [sum_stationary_mul_pow hd, sum_mul_ind]
  have e2 : ∀ c : ℝ, c = ∑ y, stationary G y * c := fun c => by
    rw [← Finset.sum_mul, sum_stationary hd, one_mul]
  have h4 : a ≤ ∑ y, stationary G y * (lazyWalk G ^ (G.diam * k) *ᵥ ind A) y :=
    (e2 a).trans_le (Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (ha y).1 (stationary_nonneg G y))
  have h5 : ∑ y, stationary G y * (lazyWalk G ^ (G.diam * k) *ᵥ ind A) y ≤
      a + (1 - Fintype.card V * δ) ^ k :=
    (Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (ha y).2 (stationary_nonneg G y)).trans_eq (e2 _).symm
  have h6 := ha x
  rw [← mulVec_ind (lazyWalk G ^ (G.diam * k)) A x, e1, abs_le]
  constructor <;> linarith [h6.1, h6.2]

/-- The distance from stationarity at the mixing time `t_mix(ε)` is at most `ε`. -/
theorem distance_mixingTime_le [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {ε : ℝ}
    (hε : 0 < ε) : distance G (mixingTime G ε) ≤ ε := by
  have h : {t : ℕ | distance G t ≤ ε}.Nonempty := exists_distance_le hG hε
  exact Nat.sInf_mem h

open scoped Classical in
/-- The distance from stationarity bounds the difference for each starting point and each event. -/
theorem abs_le_of_distance_le {G : SimpleGraph V} {t : ℕ} {ε : ℝ} (h : distance G t ≤ ε) (x : V)
    (A : Finset V) : |(lazyWalk G ^ t *ᵥ ind A) x - ∑ y ∈ A, stationary G y| ≤ ε := by
  rw [mulVec_ind]
  have h1 : |∑ y ∈ A, (lazyWalk G ^ t) x y - ∑ y ∈ A, stationary G y| ≤
      totalVariation (fun y => (lazyWalk G ^ t) x y) (stationary G) :=
    le_ciSup (Finite.bddAbove_range fun B : Finset V =>
      |∑ y ∈ B, (lazyWalk G ^ t) x y - ∑ y ∈ B, stationary G y|) A
  have h2 : totalVariation (fun y => (lazyWalk G ^ t) x y) (stationary G) ≤ distance G t :=
    le_ciSup (Finite.bddAbove_range fun z : V =>
      totalVariation (fun y => (lazyWalk G ^ t) z y) (stationary G)) x
  exact h1.trans (h2.trans h)

/-- A graph with positive vertex degree has at least two vertices. -/
theorem HasDegree.nontrivial [Nonempty V] {G : SimpleGraph V} {Δ : ℕ} (h : HasDegree G Δ)
    (hΔ : 0 < Δ) : Nontrivial V := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have h1 := hΔ.trans_eq (h x).symm
  rw [SimpleGraph.degree_pos_iff_exists_adj] at h1
  obtain ⟨y, hy⟩ := h1
  exact ⟨⟨x, y, hy.ne⟩⟩

open scoped Classical in
/-- The mean squared distance is at most the square of the diameter. -/
theorem meanSquareDistance_le [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (t : ℕ)
    (x : V) : meanSquareDistance G t x ≤ (G.diam : ℝ) ^ 2 := by
  have h1 : ∀ y, (G.dist x y : ℝ) ^ 2 ≤ (G.diam : ℝ) ^ 2 := fun y =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
      (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hG))) 2
  have h2 : meanSquareDistance G t x ≤ ∑ y, (lazyWalk G ^ t) x y * (G.diam : ℝ) ^ 2 := by
    unfold meanSquareDistance
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (h1 y) (lazyWalk_pow_nonneg G t x y)
  rwa [← Finset.sum_mul, sum_lazyWalk_pow (degree_pos hG) t x, one_mul] at h2

end MixingDiameter
