/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixingDiameter.Rounds

/-!
# Mixing times of Cayley graphs that are larger than the square of the diameter

The event `event q θ` says that the sum of `fa` over all lamps is at least `θ`. In the stationary
distribution the lamps are independent and `fa` has mean zero, so the event is unlikely. But the
walk that starts at the unit needs many trips between opposite places of the ring before the lamps
lose the correlation with their first states, and until then the event is likely.

* `lt_mixingTime`: if `4 * (2 / 3) ^ (k + 1) ≤ δ` and `4 * 4 ^ (k + 2) ≤ δ * q`, then the mixing
  time `t_mix(1 - δ)` of the graph is larger than `q ^ 2 * (k + 1)`. The diameter is between `2 * q`
  and `28 * q`.
* `exists_slow`: with `k` of the order of `log q` this is at least a constant times `D² log D`; here
  `D` is the diameter.
* `not_exists_constant`: so Question 8 has a negative answer.
* `not_exists_linear_bound`: the mean squared distance is at most `D²`, so it has no linear lower
  bound until the mixing time.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MixingDiameter

open scoped Matrix

/-! ### The event -/

section Event

variable {q : ℕ} [NeZero q]

/-- The sum of `fa` over all lamps. -/
def total (g : ZMod (4 * q) → P3) : ℝ := ∑ x, fa (g x)

variable (q) in
open scoped Classical in
/-- The event that the sum of `fa` over all lamps is at least `θ`. -/
def event (θ : ℝ) : Finset (Conf q) := Finset.univ.filter fun c => θ ≤ total c.lamp

theorem ind_event_of_le {θ : ℝ} {c : Conf q} (h : θ ≤ total c.lamp) : ind (event q θ) c = 1 := by
  have h1 : c ∈ event q θ := Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩
  unfold ind
  exact ite_eq_left h1

theorem ind_event_of_not_le {θ : ℝ} {c : Conf q} (h : ¬θ ≤ total c.lamp) :
    ind (event q θ) c = 0 := by
  have h1 : c ∉ event q θ := fun hc => h (Finset.mem_filter.mp hc).2
  unfold ind
  exact ite_eq_right h1

/-- Chebyshev's inequality for the sum of `fa` over all lamps. -/
theorem sum_wt_total_le {μ : ZMod (4 * q) → P3 → ℝ} (hμ : ∀ x, IsLaw (μ x))
    (B : Finset (ZMod (4 * q) → P3)) {η : ℝ} (hη : 0 < η)
    (hB : ∀ g ∈ B, 2 * q * η ≤ |total g - ∑ x, al (μ x)|) :
    ∑ g ∈ B, wt μ g ≤ 1 / (q * η ^ 2) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hr : 0 < 2 * q * η := by positivity
  have h1 := sum_wt_le_of_far hμ (c := fun x s => fa s - al (μ x)) (fun x => (hμ x).centred fa)
    (fun x => (hμ x).centred_sq_le abs_fa_le) B hr fun g hg => by
      have e : ∑ x, (fa (g x) - al (μ x)) = total g - ∑ x, al (μ x) := by
        unfold total
        rw [Finset.sum_sub_distrib]
      exact (hB g hg).trans_eq (congrArg abs e.symm)
  have h2 : ((Fintype.card (ZMod (4 * q)) : ℕ) : ℝ) = 4 * q := by
    rw [ZMod.card, Nat.cast_mul, Nat.cast_ofNat]
  have h3 : (4 * q : ℝ) / (2 * q * η) ^ 2 = 1 / (q * η ^ 2) :=
    (div_eq_div_iff (pow_pos hr 2).ne' (mul_pos hq (pow_pos hη 2)).ne').mpr (by ring)
  rwa [h2, h3] at h1

/-- **The event is likely for the walk**, as long as all lamps are correlated with their first
states. -/
theorem le_lift_event {s : St q} (hs : Good s) {η : ℝ} (hη : 0 < η)
    (h : ∀ x, η ≤ al (s.law x)) :
    1 - 1 / (q * η ^ 2) ≤ lift (ind (event q (2 * q * η))) s := by
  classical
  have hl : ∀ x, IsLaw (s.law x) := fun x => (hs.lamp x).law
  have h1 : ∀ g : ZMod (4 * q) → P3, wt s.law g * ind (event q (2 * q * η)) ⟨g, s.place⟩ =
      wt s.law g - if ¬2 * q * η ≤ total g then wt s.law g else 0 := fun g => by
    by_cases hg : 2 * q * η ≤ total g
    · rw [ind_event_of_le (c := ⟨g, s.place⟩) hg, ite_eq_right (not_not.mpr hg), mul_one, sub_zero]
    · rw [ind_event_of_not_le (c := ⟨g, s.place⟩) hg, ite_eq_left hg, mul_zero, sub_self]
  have h2 : 4 * q * η ≤ ∑ x, al (s.law x) := by
    have h3 := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (ZMod (4 * q)))) => h x
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h3
    push_cast at h3
    exact h3
  have h4 := sum_wt_total_le hl (Finset.univ.filter fun g => ¬2 * q * η ≤ total g) hη
    fun g hg => by
      have h5 := not_le.mp (Finset.mem_filter.mp hg).2
      refine le_abs.mpr (Or.inr ?_)
      linarith
  have h6 : ∑ g : ZMod (4 * q) → P3, (if ¬2 * q * η ≤ total g then wt s.law g else 0) ≤
      1 / (q * η ^ 2) := (Finset.sum_filter _ _).symm.trans_le h4
  unfold lift
  rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_sub_distrib, sum_wt hl]
  linarith

theorem lift_event_nonneg {s : St q} (hs : Good s) (θ : ℝ) : 0 ≤ lift (ind (event q θ)) s :=
  Finset.sum_nonneg fun g _ =>
    mul_nonneg (wt_nonneg (fun x => (hs.lamp x).law) g) (ind_mem _ _).1

end Event

/-! ### The stationary distribution -/

section Stationary

theorem card_P3 : Fintype.card P3 = 6 := by decide +kernel

/-- The uniform distribution on the permutations of three points. -/
def unif : P3 → ℝ := fun _ => 1 / 6

theorem isLaw_unif : IsLaw unif := by
  refine ⟨fun _ => ?_, ?_⟩
  · unfold unif
    norm_num
  · unfold unif
    rw [Finset.sum_const, Finset.card_univ, card_P3, nsmul_eq_mul]
    norm_num

theorem al_unif : al unif = 0 := by
  unfold al unif
  rw [← Finset.mul_sum, sum_fa, mul_zero]

variable {q : ℕ} [NeZero q]

theorem card_conf : (Fintype.card (Conf q) : ℝ) = 6 ^ (4 * q) * ((4 * q : ℕ) : ℝ) := by
  have h : Fintype.card (Conf q) = 6 ^ (4 * q) * (4 * q) := by
    rw [← Fintype.card_congr (Conf.equivProd q), Fintype.card_prod, Fintype.card_fun, ZMod.card,
      card_P3]
  rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- The probability of one place and one family of states of the lamps. -/
theorem mul_one_div_card (g : ZMod (4 * q) → P3) :
    ((4 * q : ℕ) : ℝ) * (1 / (Fintype.card (Conf q) : ℝ)) = wt (fun _ => unif) g := by
  have h1 : wt (fun _ => unif) g = (1 / 6 : ℝ) ^ (4 * q) := by
    change ∏ _x : ZMod (4 * q), (1 / 6 : ℝ) = (1 / 6 : ℝ) ^ (4 * q)
    rw [Finset.prod_const, Finset.card_univ, ZMod.card]
  have h2 : ((4 * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    have := NeZero.pos q
    omega)
  have h3 : (6 : ℝ) ^ (4 * q) ≠ 0 := by positivity
  rw [h1, card_conf, one_div_pow, mul_one_div]
  exact (div_eq_div_iff (mul_ne_zero h3 h2) h3).mpr (by ring)

/-- **The event is unlikely in the stationary distribution.** -/
theorem sum_stationary_event_le {η : ℝ} (hη : 0 < η) :
    ∑ c ∈ event q (2 * q * η), stationary (graph q) c ≤ 1 / (q * η ^ 2) := by
  classical
  have hq : 0 < q := NeZero.pos q
  have hp : ∀ c, stationary (graph q) c = 1 / (Fintype.card (Conf q) : ℝ) :=
    stationary_eq (by norm_num : 0 < 4) fun x =>
      ((isSymm_gens hq).degree_eq x).trans (card_gens hq)
  have h1 : ∀ g : ZMod (4 * q) → P3, ∑ z : ZMod (4 * q),
      1 / (Fintype.card (Conf q) : ℝ) * ind (event q (2 * q * η)) ⟨g, z⟩ =
        if 2 * q * η ≤ total g then wt (fun _ => unif) g else 0 := fun g => by
    by_cases hg : 2 * q * η ≤ total g
    · have h2 : ∀ z : ZMod (4 * q), 1 / (Fintype.card (Conf q) : ℝ) *
          ind (event q (2 * q * η)) ⟨g, z⟩ = 1 / (Fintype.card (Conf q) : ℝ) := fun z => by
        rw [ind_event_of_le (c := ⟨g, z⟩) hg, mul_one]
      rw [ite_eq_left hg, Finset.sum_congr rfl fun z _ => h2 z, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one_div_card g]
    · rw [ite_eq_right hg]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [ind_event_of_not_le (c := ⟨g, z⟩) hg, mul_zero]
  have h3 := sum_wt_total_le (q := q) (fun _ => isLaw_unif)
    (Finset.univ.filter fun g => 2 * q * η ≤ total g) hη fun g hg => by
      have h5 := (Finset.mem_filter.mp hg).2
      rw [al_unif, Finset.sum_const_zero, sub_zero]
      exact h5.trans (le_abs_self _)
  calc ∑ c ∈ event q (2 * q * η), stationary (graph q) c
      = ∑ c ∈ event q (2 * q * η), 1 / (Fintype.card (Conf q) : ℝ) :=
        Finset.sum_congr rfl fun c _ => hp c
    _ = ∑ c : Conf q, 1 / (Fintype.card (Conf q) : ℝ) * ind (event q (2 * q * η)) c :=
        (sum_mul_ind (fun _ => 1 / (Fintype.card (Conf q) : ℝ)) _).symm
    _ = ∑ p : (ZMod (4 * q) → P3) × ZMod (4 * q),
          1 / (Fintype.card (Conf q) : ℝ) * ind (event q (2 * q * η)) ⟨p.1, p.2⟩ :=
        (Equiv.sum_comp (Conf.equivProd q) fun c =>
          1 / (Fintype.card (Conf q) : ℝ) * ind (event q (2 * q * η)) c).symm
    _ = ∑ g : ZMod (4 * q) → P3, ∑ z : ZMod (4 * q),
          1 / (Fintype.card (Conf q) : ℝ) * ind (event q (2 * q * η)) ⟨g, z⟩ :=
        Fintype.sum_prod_type _
    _ = ∑ g : ZMod (4 * q) → P3, if 2 * q * η ≤ total g then wt (fun _ => unif) g else 0 :=
        Finset.sum_congr rfl fun g _ => h1 g
    _ = ∑ g ∈ (Finset.univ.filter fun g => 2 * q * η ≤ total g), wt (fun _ => unif) g :=
        (Finset.sum_filter _ _).symm
    _ ≤ 1 / (q * η ^ 2) := h3

end Stationary

/-! ### The mixing time -/

/-- The growth of `pot` until the time `q ^ 2 * (k + 1)`. -/
theorem growth_le {q k t : ℕ} (hq : 0 < q) (ht : (t : ℝ) ≤ (q : ℝ) ^ 2 * (k + 1)) :
    (1 + 1 / (4 * (q : ℝ) ^ 2)) ^ t ≤ (4 / 3) ^ (k + 1) := by
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hq) 2
  have h1 : 1 + 1 / (4 * (q : ℝ) ^ 2) ≤ Real.exp (1 / (4 * (q : ℝ) ^ 2)) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h2 : (t : ℝ) * (1 / (4 * (q : ℝ) ^ 2)) ≤ ((k + 1 : ℕ) : ℝ) * (1 / 4) := by
    rw [mul_one_div, div_le_iff₀ (mul_pos four_pos hq2)]
    push_cast
    linarith
  have h3 : Real.exp (1 / 4) ≤ 4 / 3 := by
    have e1 := Real.add_one_le_exp (-(1 / 4))
    have e2 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e3 := mul_le_mul_of_nonneg_left e1 (Real.exp_pos (1 / 4)).le
    rw [e2] at e3
    linarith
  calc (1 + 1 / (4 * (q : ℝ) ^ 2)) ^ t ≤ Real.exp (1 / (4 * (q : ℝ) ^ 2)) ^ t :=
        pow_le_pow_left₀ (by positivity) h1 t
    _ = Real.exp ((t : ℝ) * (1 / (4 * (q : ℝ) ^ 2))) := (Real.exp_natCast_mul t _).symm
    _ ≤ Real.exp (((k + 1 : ℕ) : ℝ) * (1 / 4)) := Real.exp_le_exp.mpr h2
    _ = Real.exp (1 / 4) ^ (k + 1) := Real.exp_natCast_mul (k + 1) _
    _ ≤ (4 / 3) ^ (k + 1) := pow_le_pow_left₀ (Real.exp_pos _).le h3 (k + 1)

/-- **The mixing time** `t_mix(1 - δ)` is larger than `q ^ 2 * (k + 1)`, if `k` is large enough for
`δ`, and the ring is long enough for `k` and `δ`. -/
theorem lt_mixingTime {q k : ℕ} [NeZero q] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hk : 4 * (2 / 3) ^ (k + 1) ≤ δ) (hkq : 4 * 4 ^ (k + 2) ≤ δ * (q : ℝ)) :
    (q : ℝ) ^ 2 * (k + 1) < (mixingTime (graph q) (1 - δ) : ℝ) := by
  have hq : 0 < q := NeZero.pos q
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have : Nontrivial (Conf q) := ⟨⟨right q, left q, right_ne_left hq⟩⟩
  by_contra hlt
  obtain ⟨t, ht⟩ : ∃ t, t = mixingTime (graph q) (1 - δ) := ⟨_, rfl⟩
  have ht1 : (t : ℝ) ≤ (q : ℝ) ^ 2 * (k + 1) := by
    rw [← ht] at hlt
    exact not_lt.mp hlt
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1 / 2) ^ (k + 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  -- Chebyshev's inequality gives an error of at most `δ / 4`
  have h1 : 1 / ((q : ℝ) * η ^ 2) ≤ δ / 4 := by
    have e1 : (4 : ℝ) ^ (k + 2) * η ^ 2 = 1 := by
      rw [hη, ← pow_mul, mul_comm (k + 2) 2, pow_mul, ← mul_pow]
      norm_num
    have e2 := mul_le_mul_of_nonneg_right hkq (sq_nonneg η)
    rw [mul_assoc, e1, mul_one] at e2
    rw [div_le_iff₀ (mul_pos hq' (pow_pos hη0 2))]
    linarith
  -- the event is likely in all states with at most `k` trips
  have hM : (0 : ℝ) < 2 ^ (k + 1) * (q : ℝ) ^ 2 := mul_pos (pow_pos two_pos _) (pow_pos hq' 2)
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ C * (2 ^ (k + 1) * (q : ℝ) ^ 2) = 1 :=
    ⟨_, inv_pos.mpr hM, inv_mul_cancel₀ hM.ne'⟩
  have h2 : ∀ s : St q, Good s →
      1 - δ / 4 - C * pot s ≤ lift (ind (event q (2 * q * η))) s := fun s hs => by
    by_cases hs1 : s.trips ≤ k
    · have e4 : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (s.trips + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h3 : ∀ x, η ≤ al (s.law x) := fun x => (hη.trans_le e4).trans (hs.le_al x)
      have h4 := le_lift_event hs hη0 h3
      have h5 := mul_nonneg hC0.le (pot_nonneg s)
      linarith
    · have h3 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ s.trips := pow_le_pow_right₀ one_le_two (by omega)
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (q : ℝ))
      have h5 := mul_le_mul_of_nonneg_left (h4.trans (le_pot s)) hC0.le
      rw [hC] at h5
      have h6 := lift_event_nonneg hs (2 * q * η)
      linarith
  -- more than `k` trips are unlikely
  have h7 := le_avg hq hC0.le h2 t (start q) (good_start hq)
  rw [pot_start] at h7
  have h8 : C * (1 + 1 / (4 * (q : ℝ) ^ 2)) ^ t * (q : ℝ) ^ 2 ≤ δ / 4 := by
    have e3 : ((4 : ℝ) / 3) ^ (k + 1) = 2 ^ (k + 1) * (2 / 3) ^ (k + 1) := by
      rw [← mul_pow]
      norm_num
    have e4 : C * (q : ℝ) ^ 2 * (4 / 3) ^ (k + 1) = (2 / 3) ^ (k + 1) := by
      rw [e3]
      calc C * (q : ℝ) ^ 2 * (2 ^ (k + 1) * (2 / 3) ^ (k + 1))
          = C * (2 ^ (k + 1) * (q : ℝ) ^ 2) * (2 / 3) ^ (k + 1) := by ring
        _ = (2 / 3) ^ (k + 1) := by rw [hC, one_mul]
    have e5 := mul_le_mul_of_nonneg_left (growth_le hq ht1)
      (mul_nonneg hC0.le (sq_nonneg (q : ℝ)))
    rw [e4, mul_right_comm] at e5
    linarith
  -- the event is unlikely in the stationary distribution
  have h9 := sum_stationary_event_le (q := q) hη0
  have h10 := abs_le_of_distance_le (distance_mixingTime_le (connected_and_diam_graph_le hq).1
    (by linarith : 0 < 1 - δ)) 1 (event q (2 * q * η))
  rw [← ht, lift_pow] at h10
  have h11 := (abs_le.mp h10).2
  linarith

/-! ### The three theorems -/

/-- **Slow Cayley graphs of degree `4`**, with arbitrarily large diameter `D`. There is one constant
`c > 0` such that for every threshold `ε` between `0` and `1` the mixing time `t_mix(ε)` can be at
least `c * D² log D`. -/
theorem exists_slow : ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ n : ℕ,
    ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ) (S : Set Γ),
      (SimpleGraph.mulCayley S).Connected ∧ HasDegree (SimpleGraph.mulCayley S) 4 ∧
        n ≤ (SimpleGraph.mulCayley S).diam ∧
          c * ((SimpleGraph.mulCayley S).diam : ℝ) ^ 2 *
            Real.log ((SimpleGraph.mulCayley S).diam : ℝ) ≤
              (mixingTime (SimpleGraph.mulCayley S) ε : ℝ) := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + 3 * Real.log 4 := ⟨_, rfl⟩
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < 784 * L := mul_pos (by norm_num) hL0
  have hc := one_div_pos.mpr hL1
  refine ⟨1 / (784 * L), hc, fun ε h0 h1 n => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, 1 - δ = ε := ⟨1 - ε, sub_sub_cancel 1 ε⟩
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < 1 := by linarith
  -- the numbers `M`, `k` and `q`
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / δ)
  have hM0 : (0 : ℝ) < M := (one_div_pos.mpr hδ0).trans_le hM
  have hMn : 0 < M := Nat.cast_pos.mp hM0
  have hM1 : 1 ≤ δ * M := by
    rw [div_le_iff₀ hδ0] at hM
    rwa [mul_comm]
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < δ / 4)
    (by norm_num : (2 / 3 : ℝ) < 1)
  obtain ⟨j, hj⟩ := exists_nat_ge (Real.log (28 * M))
  obtain ⟨k, hk⟩ : ∃ k, k = n + m + j := ⟨_, rfl⟩
  have hk1 : 4 * (2 / 3 : ℝ) ^ (k + 1) ≤ δ := by
    have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
      (by omega : m ≤ k + 1)
    linarith
  have hk2 : Real.log (28 * M) ≤ k + 1 := by
    have h : (j : ℝ) ≤ k := Nat.cast_le.mpr (by omega)
    linarith
  obtain ⟨q, hq⟩ : ∃ q, q = M * 4 ^ (k + 3) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact Nat.mul_pos hMn (pow_pos (by norm_num) _)
  have : NeZero q := ⟨hq0.ne'⟩
  have hq1 : (q : ℝ) = M * 4 ^ (k + 3) := by
    rw [hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hk3 : 4 * 4 ^ (k + 2) ≤ δ * (q : ℝ) := by
    calc (4 : ℝ) * 4 ^ (k + 2) = 1 * 4 ^ (k + 3) := by ring
      _ ≤ δ * M * 4 ^ (k + 3) := mul_le_mul_of_nonneg_right hM1 (by positivity)
      _ = δ * (q : ℝ) := by rw [hq1, mul_assoc]
  obtain ⟨h2, h3⟩ := connected_and_diam_graph_le hq0
  have h4 := two_mul_le_diam hq0
  have h5 := lt_mixingTime hδ0 hδ1 hk1 hk3
  rw [hδ] at h5
  refine ⟨Conf q, Conf.instGroup, Conf.instFintype, (gens q : Set (Conf q)), h2,
    fun x => ((isSymm_gens hq0).degree_eq x).trans (card_gens hq0), ?_, ?_⟩
  · have h6 : k ≤ 4 ^ (k + 3) :=
      (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right k 3))
    have h7 : 4 ^ (k + 3) ≤ q := by
      rw [hq]
      exact Nat.le_mul_of_pos_left _ hMn
    have h8 : n ≤ k := by omega
    exact (((h8.trans h6).trans h7).trans (by omega : q ≤ 2 * q)).trans h4
  · change 1 / (784 * L) * ((graph q).diam : ℝ) ^ 2 * Real.log ((graph q).diam : ℝ) ≤
      (mixingTime (graph q) ε : ℝ)
    obtain ⟨D, hD⟩ : ∃ D, D = (graph q).diam := ⟨_, rfl⟩
    rw [← hD] at h3 h4 ⊢
    have hD0 : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
    have hD1 : (D : ℝ) ≤ 28 * q := by
      have h6 : (D : ℝ) ≤ ((7 * (4 * q) : ℕ) : ℝ) := Nat.cast_le.mpr h3
      push_cast at h6
      linarith
    have hlog : Real.log D ≤ L * (k + 1) := by
      have e1 : (28 : ℝ) * q = 28 * M * 4 ^ (k + 3) := by rw [hq1, mul_assoc]
      have e2 := Real.log_le_log hD0 hD1
      rw [e1, Real.log_mul (mul_pos (by norm_num) hM0).ne' (pow_pos (by norm_num) _).ne',
        Real.log_pow] at e2
      push_cast at e2
      have e3 := mul_nonneg hlog4.le (Nat.cast_nonneg (α := ℝ) k)
      rw [hL]
      linarith
    have hn : (0 : ℝ) ≤ L * (k + 1) := mul_nonneg hL0.le (Nat.cast_add_one_pos k).le
    have hD2 : (D : ℝ) ^ 2 ≤ (28 * q) ^ 2 := pow_le_pow_left₀ hD0.le hD1 2
    calc 1 / (784 * L) * (D : ℝ) ^ 2 * Real.log D
        ≤ 1 / (784 * L) * (D : ℝ) ^ 2 * (L * (k + 1)) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg hc.le (sq_nonneg _))
      _ ≤ 1 / (784 * L) * (28 * q) ^ 2 * (L * (k + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD2 hc.le) hn
      _ = 1 / (784 * L) * (784 * L) * ((q : ℝ) ^ 2 * (k + 1)) := by ring
      _ = (q : ℝ) ^ 2 * (k + 1) := by rw [div_mul_cancel₀ 1 hL1.ne', one_mul]
      _ ≤ (mixingTime (graph q) ε : ℝ) := h5.le

/-- **There is no constant** as in Question 8: for large diameter `D` the factor `log D` is larger
than every constant. -/
theorem not_exists_constant :
    ¬∃ c : ℝ, ∀ (V : Type) [Fintype V] [Nontrivial V] (G : SimpleGraph V) (Δ : ℕ),
      G.Connected → IsTransitive G → HasDegree G Δ →
        (mixingTime G (1 / 4) : ℝ) ≤ c * Δ * (G.diam : ℝ) ^ 2 := by
  rintro ⟨c, hc⟩
  obtain ⟨b, hb, h⟩ := exists_slow
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (4 * c / b))
  obtain ⟨Γ, iG, iF, S, h1, h2, h3, h4⟩ := h (1 / 4) (by norm_num) (by norm_num) n
  have : Nontrivial Γ := h2.nontrivial (by norm_num)
  have h5 := hc Γ (SimpleGraph.mulCayley S) 4 h1 (isTransitive_mulCayley S) h2
  have hD1 : Real.exp (4 * c / b) < ((SimpleGraph.mulCayley S).diam : ℝ) :=
    hn.trans_le (Nat.cast_le.mpr h3)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((SimpleGraph.mulCayley S).diam : ℝ) := ⟨_, rfl⟩
  rw [← hD] at h4 h5 hD1
  have hD0 : 0 < D := (Real.exp_pos _).trans hD1
  have h6 := (div_lt_iff₀ hb).mp ((Real.lt_log_iff_exp_lt hD0).mpr hD1)
  have h7 := mul_lt_mul_of_pos_right h6 (pow_pos hD0 2)
  rw [Nat.cast_ofNat] at h5
  linarith

/-- **The mean squared distance has no linear lower bound until the mixing time.** The distance is
never larger than the diameter `D`, and the mixing time can be much larger than `D²`. -/
theorem not_exists_linear_bound {κ : ℝ} (hκ : 0 < κ) :
    ¬∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [Nontrivial V] (G : SimpleGraph V) (Δ : ℕ),
      G.Connected → IsTransitive G → HasDegree G Δ → ∀ (x : V) (t : ℕ), Δ ≤ t →
        (t : ℝ) ≤ κ * (mixingTime G (1 / 4) : ℝ) → c * t / Δ ≤ meanSquareDistance G t x := by
  rintro ⟨c, hc0, hc⟩
  obtain ⟨b, hb, h⟩ := exists_slow
  have hκb := mul_pos hκ hb
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 < a ∧ c * a = 4 :=
    ⟨4 / c, div_pos four_pos hc0, mul_div_cancel₀ 4 hc0.ne'⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp ((a + 5) / (κ * b)))
  obtain ⟨Γ, iG, iF, S, h1, h2, h3, h4⟩ := h (1 / 4) (by norm_num) (by norm_num) n
  have : Nontrivial Γ := h2.nontrivial (by norm_num)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((SimpleGraph.mulCayley S).diam : ℝ) := ⟨_, rfl⟩
  have hD1 : Real.exp ((a + 5) / (κ * b)) < D := by
    rw [hD]
    exact hn.trans_le (Nat.cast_le.mpr h3)
  have hD0 : 1 < D :=
    (Real.one_lt_exp_iff.mpr (div_pos (by linarith : 0 < a + 5) hκb)).trans hD1
  have hD2 : 1 < D ^ 2 := one_lt_pow₀ hD0 two_ne_zero
  rw [← hD] at h4
  -- the mixing time is much larger than the square of the diameter
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = κ * (mixingTime (SimpleGraph.mulCayley S) (1 / 4) : ℝ) :=
    ⟨_, rfl⟩
  have h7 : (a + 5) * D ^ 2 ≤ T := by
    have e1 := (div_lt_iff₀ hκb).mp ((Real.lt_log_iff_exp_lt (one_pos.trans hD0)).mpr hD1)
    have e2 := mul_le_mul_of_nonneg_right e1.le (sq_nonneg D)
    have e3 := mul_le_mul_of_nonneg_left h4 hκ.le
    rw [hT]
    linarith
  have haD : 0 < a * D ^ 2 := mul_pos ha0 (one_pos.trans hD2)
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, (t : ℝ) ≤ T ∧ T < t + 1 :=
    ⟨⌊T⌋₊, Nat.floor_le hT0, Nat.lt_floor_add_one T⟩
  have ht3 : 4 ≤ t := by
    have h8 : (4 : ℝ) ≤ t := by linarith
    exact_mod_cast h8
  -- at the time `t` the lower bound is larger than the square of the diameter
  have h9 := (hc Γ (SimpleGraph.mulCayley S) 4 h1 (isTransitive_mulCayley S) h2 1 t ht3
    (ht1.trans_eq hT)).trans (meanSquareDistance_le h1 t 1)
  rw [← hD, Nat.cast_ofNat] at h9
  have h10 : c * ((a + 4) * D ^ 2) < c * t :=
    mul_lt_mul_of_pos_left (by linarith : (a + 4) * D ^ 2 < t) hc0
  have h11 : c * ((a + 4) * D ^ 2) = 4 * D ^ 2 + 4 * (c * D ^ 2) := by
    calc c * ((a + 4) * D ^ 2) = c * a * D ^ 2 + 4 * (c * D ^ 2) := by ring
      _ = 4 * D ^ 2 + 4 * (c * D ^ 2) := by rw [ha]
  have h12 : 0 < c * D ^ 2 := mul_pos hc0 (one_pos.trans hD2)
  linarith

end MixingDiameter
