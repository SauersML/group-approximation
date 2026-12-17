import GroupApproximation.MixingDiameter.Rounds

/-!
# Mixing times of Cayley graphs that are larger than the square of the diameter

The event `event q θ` says that the sum of `fa` over all lamps is at least `θ`. In the stationary
distribution the lamps are independent and `fa` has mean zero, so the event is unlikely. But the
walk that starts at the unit needs many trips between opposite places of the ring before the lamps
lose the correlation with their first states, and until then the event is likely.

* `lt_mixingTime`: if `8 * 4 ^ (k + 2) ≤ q`, then the mixing time of the graph is larger than
  `q ^ 2 * (k + 1)`. The diameter is at most `28 * q`.
* `cayleyGraphsExceed`: for every constant `c` there is a finite Cayley graph of degree `4` whose
  mixing time is larger than `c` times the square of its diameter.
* `not_questionHasPositiveAnswer`: so Question 8 has a negative answer. K. Jin gave this answer
  before, by graphs of growing degree; see `Statement.lean`.
-/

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
  exact if_pos h1

theorem ind_event_of_not_le {θ : ℝ} {c : Conf q} (h : ¬θ ≤ total c.lamp) :
    ind (event q θ) c = 0 := by
  have h1 : c ∉ event q θ := fun hc => h (Finset.mem_filter.mp hc).2
  unfold ind
  exact if_neg h1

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
    · rw [ind_event_of_le (c := ⟨g, s.place⟩) hg, if_neg (not_not.mpr hg), mul_one, sub_zero]
    · rw [ind_event_of_not_le (c := ⟨g, s.place⟩) hg, if_pos hg, mul_zero, sub_self]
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
    stationary_eq (by norm_num : 0 < 4) fun x => degree_graph hq x _
  have h1 : ∀ g : ZMod (4 * q) → P3, ∑ z : ZMod (4 * q),
      1 / (Fintype.card (Conf q) : ℝ) * ind (event q (2 * q * η)) ⟨g, z⟩ =
        if 2 * q * η ≤ total g then wt (fun _ => unif) g else 0 := fun g => by
    by_cases hg : 2 * q * η ≤ total g
    · have h2 : ∀ z : ZMod (4 * q), 1 / (Fintype.card (Conf q) : ℝ) *
          ind (event q (2 * q * η)) ⟨g, z⟩ = 1 / (Fintype.card (Conf q) : ℝ) := fun z => by
        rw [ind_event_of_le (c := ⟨g, z⟩) hg, mul_one]
      rw [if_pos hg, Finset.sum_congr rfl fun z _ => h2 z, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one_div_card g]
    · rw [if_neg hg]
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

/-- **The mixing time** is larger than `q ^ 2 * (k + 1)`, if the ring is long enough. -/
theorem lt_mixingTime {q k : ℕ} [NeZero q] (hk : 8 * 4 ^ (k + 2) ≤ q) :
    q ^ 2 * (k + 1) < mixingTime (graph q) := by
  have hq : 0 < q := NeZero.pos q
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  haveI : Nontrivial (Conf q) := ⟨⟨right q, left q, right_ne_left hq⟩⟩
  by_contra hlt
  obtain ⟨t, ht⟩ : ∃ t, t = mixingTime (graph q) := ⟨_, rfl⟩
  have ht1 : (t : ℝ) ≤ (q : ℝ) ^ 2 * (k + 1) := by
    rw [← ht] at hlt
    exact_mod_cast not_lt.mp hlt
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1 / 2) ^ (k + 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  -- the two error terms are at most `1/8`
  have h1 : 1 / ((q : ℝ) * η ^ 2) ≤ 1 / 8 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have e1 : (4 : ℝ) ^ (k + 2) * η ^ 2 = 1 := by
      rw [hη, ← pow_mul, mul_comm (k + 2) 2, pow_mul, ← mul_pow]
      norm_num
    have e2 : (8 : ℝ) * 4 ^ (k + 2) ≤ q := by exact_mod_cast hk
    have e3 := mul_le_mul_of_nonneg_right e2 (sq_nonneg η)
    rwa [mul_assoc, e1, mul_one] at e3
  -- the event is likely for the walk
  have hM : (0 : ℝ) < (q : ℝ) ^ 2 * (k + 1) := by positivity
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ C * ((q : ℝ) ^ 2 * (k + 1)) = 1 :=
    ⟨_, inv_pos.mpr hM, inv_mul_cancel₀ hM.ne'⟩
  have h2 : ∀ s : St q, Good s →
      7 / 8 - C * pot s ≤ lift (ind (event q (2 * q * η))) s := fun s hs => by
    by_cases hs1 : s.trips ≤ k
    · have e4 : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (s.trips + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h3 : ∀ x, η ≤ al (s.law x) := fun x => (hη.trans_le e4).trans (hs.le_al x)
      have h4 := le_lift_event hs hη0 h3
      have h5 := mul_nonneg hC0.le (pot_nonneg s)
      linarith
    · have h3 : ((k + 1 : ℕ) : ℝ) ≤ s.trips := Nat.cast_le.mpr (by omega)
      push_cast at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (q : ℝ))
      have h5 := mul_le_mul_of_nonneg_left (h4.trans (le_pot s)) hC0.le
      have h6 := lift_event_nonneg hs (2 * q * η)
      linarith
  have h7 := le_avg hq h2 t (start q) (good_start hq)
  have h8 := mul_le_mul_of_nonneg_left ht1 hC0.le
  -- the event is unlikely in the stationary distribution
  have h9 := sum_stationary_event_le (q := q) hη0
  have h10 := abs_le_of_distance_le
    (distance_mixingTime_le (connected_and_diam_graph_le hq).1) 1 (event q (2 * q * η))
  rw [← ht, lift_pow] at h10
  have h11 := (abs_le.mp h10).2
  rw [pot_start, zero_add] at h7
  linarith

/-! ### The answer to the question -/

/-- **Cayley graphs whose mixing time is larger than any multiple of the square of the diameter.**
For every constant `c` there is a finite Cayley graph of degree `4` with this property. -/
theorem cayleyGraphsExceed : CayleyGraphsExceed := by
  intro c
  obtain ⟨k, hk⟩ := exists_nat_ge (784 * c)
  obtain ⟨q, hq⟩ : ∃ q, q = 8 * 4 ^ (k + 2) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    positivity
  haveI : NeZero q := ⟨hq0.ne'⟩
  obtain ⟨h1, h2⟩ := connected_and_diam_graph_le hq0
  refine ⟨Conf q, Conf.instGroup, Conf.instFintype, (gens q : Set (Conf q)), h1,
    fun x => degree_graph hq0 x _, ?_⟩
  change c * ((graph q).diam : ℝ) ^ 2 < (mixingTime (graph q) : ℝ)
  have h3 : ((q ^ 2 * (k + 1) : ℕ) : ℝ) < mixingTime (graph q) :=
    Nat.cast_lt.mpr (lt_mixingTime hq.ge)
  have h4 : ((graph q).diam : ℝ) ≤ ((7 * (4 * q) : ℕ) : ℝ) := Nat.cast_le.mpr h2
  push_cast at h3 h4
  have h5 : ((graph q).diam : ℝ) ^ 2 ≤ (7 * (4 * q)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h4 2
  have h6 : c * ((graph q).diam : ℝ) ^ 2 ≤ k / 784 * ((graph q).diam : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h7 : (k : ℝ) / 784 * ((graph q).diam : ℝ) ^ 2 ≤ k / 784 * (7 * (4 * q)) ^ 2 :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have h8 : (k : ℝ) / 784 * (7 * (4 * q)) ^ 2 = (q : ℝ) ^ 2 * k := by ring
  have h9 := sq_nonneg (q : ℝ)
  exact lt_of_le_of_lt (by linarith) h3

/-- The property does not depend on how the finite sets of neighbours are given. -/
theorem isRegularOfDegree_congr {V : Type*} {G : SimpleGraph V} {d : ℕ} (i j : G.LocallyFinite)
    (h : @SimpleGraph.IsRegularOfDegree V G i d) : @SimpleGraph.IsRegularOfDegree V G j d := by
  rwa [Subsingleton.elim j i]

/-- **Question 8 has a negative answer**: there is no constant `c` such that the mixing time of the
lazy simple random walk is at most `c Δ diam²(G)` for all finite connected transitive graphs `G`
with vertex degree `Δ` and at least two vertices. This answer is due to K. Jin (3 December 2026),
by other graphs; here it follows from the graphs of degree `4`. -/
theorem not_questionHasPositiveAnswer : ¬QuestionHasPositiveAnswer := by
  rintro ⟨c, hc⟩
  obtain ⟨Γ, iG, iF, S, h1, h2, h3⟩ := cayleyGraphsExceed (c * 4)
  haveI : Nontrivial Γ := by
    have h4 := (by norm_num : 0 < 4).trans_eq (h2 1).symm
    rw [SimpleGraph.degree_pos_iff_exists_adj] at h4
    obtain ⟨y, hy⟩ := h4
    exact ⟨1, y, hy.ne⟩
  have h5 := hc Γ (SimpleGraph.mulCayley S) 4 h1 (isTransitive_mulCayley S)
    (isRegularOfDegree_congr _ _ h2)
  rw [Nat.cast_ofNat] at h5
  exact absurd h3 (not_lt.mpr h5)

end MixingDiameter
