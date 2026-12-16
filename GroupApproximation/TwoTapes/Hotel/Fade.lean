import GroupApproximation.TwoTapes.Lamps.Control

/-!
# Averaging finitely many moves of square `1`

Let `R k` be isometries with square `1`, and let `M` be the average of the maps `(1 + R k) / 2`.  A high
power of `M` forgets what the `R k` do.

* `fade`: `M ^ q` stretches `v - R k v` by at most `√(m / (2 q + 1))`, where `m` is the number of the `R k`;
* `sq_le_inner`: `|M ^ q v| ^ 2 ≤ ⟨M ^ q v, v⟩`;
* `pythagoras`: the step of the proof of "Copies are free" in which many small moves are compared with a
  single one.
-/

namespace GroupApproximation.TwoTapes.Hotel

open scoped InnerProductSpace

noncomputable section

variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An isometry with square `1`. -/
structure Flip (R : Module.End ℝ H) : Prop where
  iso : ∀ v, ‖R v‖ = ‖v‖
  sq : ∀ v, R (R v) = v

theorem Flip.symm {R : Module.End ℝ H} (h : Flip R) (u v : H) : ⟪R u, v⟫_ℝ = ⟪u, R v⟫_ℝ := by
  have h1 := (⟨R, h.iso⟩ : H →ₗᵢ[ℝ] H).inner_map_map u (R v)
  change ⟪R u, R (R v)⟫_ℝ = _ at h1
  rwa [h.sq] at h1

theorem Flip.norm_sq {R : Module.End ℝ H} (h : Flip R) (v : H) :
    ‖v - R v‖ ^ 2 = 2 * ⟪v, v - R v⟫_ℝ := by
  rw [norm_sub_sq_real, h.iso, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

/-! ### Powers of a symmetric map between `0` and `1` -/

section Power

variable {P : Module.End ℝ H}

theorem pow_symm (hs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) (q : ℕ) (u v : H) :
    ⟪(P ^ q) u, v⟫_ℝ = ⟪u, (P ^ q) v⟫_ℝ := by
  induction q generalizing u with
  | zero => rw [pow_zero]; rfl
  | succ q ih =>
    rw [pow_succ, Module.End.mul_apply, ih, hs, ← Module.End.mul_apply, ← pow_succ', pow_succ]

/-- The numbers `c n = ⟨P ^ n v, v⟩` decrease, and their steps decrease. -/
theorem pow_steps (hs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) (h0 : ∀ v, 0 ≤ ⟪P v, v⟫_ℝ)
    (h1 : ∀ v, 0 ≤ ⟪v, v - P v⟫_ℝ) (v : H) : ∃ c : ℕ → ℝ,
      (∀ a b n, a + b = n → ⟪(P ^ a) v, (P ^ b) v⟫_ℝ = c n) ∧ Antitone c ∧
        Antitone (fun n => c n - c (n + 1)) ∧ ∀ n, 0 ≤ c (2 * n + 1) := by
  have hP : ∀ n, (P ^ (n + 1)) v = P ((P ^ n) v) := fun n => by rw [pow_succ', Module.End.mul_apply]
  have e : ∀ a b n, a + b = n → ⟪(P ^ a) v, (P ^ b) v⟫_ℝ = ⟪(P ^ n) v, v⟫_ℝ := by
    intro a b n h
    rw [← h, add_comm a b, pow_add, Module.End.mul_apply, pow_symm hs b]
  have hstep : ∀ n, ⟪(P ^ (n + 1)) v, v⟫_ℝ - ⟪(P ^ (n + 1 + 1)) v, v⟫_ℝ
      ≤ ⟪(P ^ n) v, v⟫_ℝ - ⟪(P ^ (n + 1)) v, v⟫_ℝ := by
    intro n
    obtain ⟨i, rfl | rfl⟩ := n.even_or_odd'
    · have h := real_inner_self_nonneg (x := (P ^ i) v - (P ^ (i + 1)) v)
      rw [inner_sub_left, inner_sub_right, inner_sub_right, e i i (2 * i) (by omega),
        e i (i + 1) (2 * i + 1) (by omega), e (i + 1) i (2 * i + 1) (by omega),
        e (i + 1) (i + 1) (2 * i + 1 + 1) (by omega)] at h
      linarith
    · have h := h0 ((P ^ i) v - (P ^ (i + 1)) v)
      rw [map_sub, ← hP i, ← hP (i + 1), inner_sub_left, inner_sub_right, inner_sub_right,
        e (i + 1) i (2 * i + 1) (by omega), e (i + 1) (i + 1) (2 * i + 1 + 1) (by omega),
        e (i + 1 + 1) i (2 * i + 1 + 1) (by omega),
        e (i + 1 + 1) (i + 1) (2 * i + 1 + 1 + 1) (by omega)] at h
      linarith
  have hanti : Antitone fun n => ⟪(P ^ n) v, v⟫_ℝ - ⟪(P ^ (n + 1)) v, v⟫_ℝ :=
    antitone_nat_of_succ_le hstep
  have hpos : ∀ n, 0 ≤ ⟪(P ^ n) v, v⟫_ℝ - ⟪(P ^ (n + 1)) v, v⟫_ℝ := by
    intro n
    have h := h1 ((P ^ n) v)
    rw [← hP n, inner_sub_right, e n n (2 * n) (by omega), e n (n + 1) (2 * n + 1) (by omega)] at h
    exact h.trans (hanti (by omega : n ≤ 2 * n))
  refine ⟨fun n => ⟪(P ^ n) v, v⟫_ℝ, e, antitone_nat_of_succ_le fun n => ?_, hanti, fun n => ?_⟩
  · show ⟪(P ^ (n + 1)) v, v⟫_ℝ ≤ ⟪(P ^ n) v, v⟫_ℝ
    linarith [hpos n]
  · have h := h0 ((P ^ n) v)
    rwa [← hP n, e (n + 1) n (2 * n + 1) (by omega)] at h

theorem sq_le_inner (hs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) (h0 : ∀ v, 0 ≤ ⟪P v, v⟫_ℝ)
    (h1 : ∀ v, 0 ≤ ⟪v, v - P v⟫_ℝ) (q : ℕ) (v : H) : ‖(P ^ q) v‖ ^ 2 ≤ ⟪(P ^ q) v, v⟫_ℝ := by
  obtain ⟨c, hc, ha, -, -⟩ := pow_steps hs h0 h1 v
  have h2 := hc q 0 q (by omega)
  rw [pow_zero, Module.End.one_apply] at h2
  rw [← real_inner_self_eq_norm_sq, hc q q (2 * q) (by omega), h2]
  exact ha (by omega)

theorem pow_gap (hs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) (h0 : ∀ v, 0 ≤ ⟪P v, v⟫_ℝ)
    (h1 : ∀ v, 0 ≤ ⟪v, v - P v⟫_ℝ) (q : ℕ) (v : H) :
    (2 * q + 1) * ⟪(P ^ q) v, (P ^ q) v - P ((P ^ q) v)⟫_ℝ ≤ ‖v‖ ^ 2 := by
  obtain ⟨c, hc, -, hd, hp⟩ := pow_steps hs h0 h1 v
  have h2 := hc 0 0 0 rfl
  rw [pow_zero, Module.End.one_apply, real_inner_self_eq_norm_sq] at h2
  have h3 : P ((P ^ q) v) = (P ^ (q + 1)) v := by rw [pow_succ', Module.End.mul_apply]
  rw [h3, inner_sub_right, hc q q (2 * q) (by omega), hc q (q + 1) (2 * q + 1) (by omega), h2]
  have h4 : ((2 * q + 1 : ℕ) : ℝ) * (c (2 * q) - c (2 * q + 1))
      ≤ ∑ n ∈ Finset.range (2 * q + 1), (c n - c (n + 1)) := by
    calc ((2 * q + 1 : ℕ) : ℝ) * (c (2 * q) - c (2 * q + 1))
        = ∑ _n ∈ Finset.range (2 * q + 1), (c (2 * q) - c (2 * q + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun n hn => hd (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  rw [Finset.sum_range_sub'] at h4
  push_cast at h4
  linarith [hp q]

end Power

/-! ### The average of the halves -/

variable {κ : Type} [Fintype κ]

/-- The average of the maps `(1 + r) / 2`. -/
def halves (R : κ → Module.End ℝ H) : Module.End ℝ H := uavg fun k => (1 / 2 : ℝ) • (1 + R k)

theorem halves_apply (R : κ → Module.End ℝ H) (v : H) :
    halves R v = uavg fun k => (1 / 2 : ℝ) • (v + R k v) := by
  rw [halves, uavg_apply]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply]

variable {R : κ → Module.End ℝ H}

theorem halves_symm (hR : ∀ k, Flip (R k)) (u v : H) : ⟪halves R u, v⟫_ℝ = ⟪u, halves R v⟫_ℝ := by
  rw [halves_apply, halves_apply, uavg, uavg, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, (hR k).symm]

theorem halves_nonneg (hR : ∀ k, Flip (R k)) (v : H) : 0 ≤ ⟪halves R v, v⟫_ℝ := by
  rw [halves_apply, uavg, real_inner_smul_left, sum_inner]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq]
  have h1 := (abs_le.1 (abs_real_inner_le_norm (R k v) v)).1
  rw [(hR k).iso] at h1
  nlinarith

variable [Nonempty κ]

theorem sub_halves (v : H) : v - halves R v = uavg fun k => (1 / 2 : ℝ) • (v - R k v) := by
  calc v - halves R v = (uavg fun _ : κ => v) - uavg fun k => (1 / 2 : ℝ) • (v + R k v) := by
        rw [uavg_const, halves_apply]
    _ = _ := by
        rw [uavg_sub]
        congr 1
        funext k
        module

theorem inner_sub_halves (hR : ∀ k, Flip (R k)) (v : H) :
    ⟪v, v - halves R v⟫_ℝ = (Fintype.card κ : ℝ)⁻¹ * ∑ k, 1 / 4 * ‖v - R k v‖ ^ 2 := by
  rw [sub_halves, uavg, real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right, (hR k).norm_sq]
  ring

theorem halves_le_one (hR : ∀ k, Flip (R k)) (v : H) : 0 ≤ ⟪v, v - halves R v⟫_ℝ := by
  rw [inner_sub_halves hR]
  positivity

/-- One of the moves alone is controlled by the average. -/
theorem halves_gap (hR : ∀ k, Flip (R k)) (k : κ) (v : H) :
    ‖v - R k v‖ ^ 2 ≤ 4 * Fintype.card κ * ⟪v, v - halves R v⟫_ℝ := by
  have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have h1 : 4 * (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)⁻¹ * ∑ k, 1 / 4 * ‖v - R k v‖ ^ 2)
      = ∑ k, ‖v - R k v‖ ^ 2 := by
    rw [← Finset.mul_sum]
    have h2 : ∀ S : ℝ, 4 * (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)⁻¹ * (1 / 4 * S))
        = Fintype.card κ * (Fintype.card κ : ℝ)⁻¹ * S := fun S => by ring
    rw [h2, mul_inv_cancel₀ hc.ne', one_mul]
  rw [inner_sub_halves hR, h1]
  exact Finset.single_le_sum (f := fun k => ‖v - R k v‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

/-- **A high power of the average forgets each of the moves.** -/
theorem fade (hR : ∀ k, Flip (R k)) (q : ℕ) (k : κ) (v : H) :
    ‖(halves R ^ q) (v - R k v)‖ ≤ √(Fintype.card κ / (2 * q + 1)) * ‖v - R k v‖ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Fintype.card κ / (2 * q + 1) := ⟨_, rfl⟩
  have hq : (0 : ℝ) < 2 * q + 1 := by positivity
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have h1 : ∀ u, ‖(halves R ^ q) u - R k ((halves R ^ q) u)‖ ^ 2 ≤ 4 * t * ‖u‖ ^ 2 := by
    intro u
    have h2 := halves_gap hR k ((halves R ^ q) u)
    have h3 := pow_gap (halves_symm hR) (halves_nonneg hR) (halves_le_one hR) q u
    have h4 : ⟪(halves R ^ q) u, (halves R ^ q) u - halves R ((halves R ^ q) u)⟫_ℝ ≤ ‖u‖ ^ 2 / (2 * q + 1) :=
      (le_div_iff₀' hq).2 h3
    calc _ ≤ _ := h2
      _ ≤ 4 * Fintype.card κ * (‖u‖ ^ 2 / (2 * q + 1)) := by gcongr
      _ = 4 * t * ‖u‖ ^ 2 := by rw [ht]; ring
  have h2 : ∀ u, ‖(halves R ^ q) (u - R k u)‖ ^ 2 ≤ 4 * t * ‖u‖ ^ 2 := by
    intro u
    obtain ⟨y, hy⟩ : ∃ y, y = (halves R ^ q) (u - R k u) := ⟨_, rfl⟩
    rw [← hy]
    have h3 : ‖y‖ ^ 2 = ⟪u, (halves R ^ q) y - R k ((halves R ^ q) y)⟫_ℝ := by
      rw [inner_sub_right, ← (hR k).symm, ← inner_sub_left, ← pow_symm (halves_symm hR), ← hy,
        real_inner_self_eq_norm_sq]
    have h4 : ‖y‖ ^ 2 ≤ ‖u‖ * ‖(halves R ^ q) y - R k ((halves R ^ q) y)‖ := by
      rw [h3]; exact real_inner_le_norm _ _
    have h5 : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ 4 * t * ‖u‖ ^ 2 * ‖y‖ ^ 2 := by
      calc ‖y‖ ^ 2 * ‖y‖ ^ 2 = (‖y‖ ^ 2) ^ 2 := by ring
        _ ≤ (‖u‖ * ‖(halves R ^ q) y - R k ((halves R ^ q) y)‖) ^ 2 := by gcongr
        _ = ‖u‖ ^ 2 * ‖(halves R ^ q) y - R k ((halves R ^ q) y)‖ ^ 2 := by ring
        _ ≤ ‖u‖ ^ 2 * (4 * t * ‖y‖ ^ 2) := by gcongr; exact h1 y
        _ = _ := by ring
    rcases (sq_nonneg ‖y‖).eq_or_lt with h6 | h6
    · rw [← h6]; positivity
    · exact le_of_mul_le_mul_right h5 h6
  have h3 : (1 / 2 : ℝ) • (v - R k v) - R k ((1 / 2 : ℝ) • (v - R k v)) = v - R k v := by
    rw [map_smul, map_sub, (hR k).sq]
    module
  have h4 := h2 ((1 / 2 : ℝ) • (v - R k v))
  rw [h3, norm_smul, mul_pow] at h4
  have h5 : ‖(1 / 2 : ℝ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [h5] at h4
  rw [← ht]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt ht0]
  linarith

/-! ### Pythagoras -/

/-- **Many rooms are no louder than one move.**  `A i` runs a program in room `i`, `B` in all rooms at once,
`R i` in all rooms but room `i`; `L i` nearly forgets the other rooms.  Then the disturbances
`L i Z - A i (L i Z)` are nearly perpendicular, and their squares add up to at most that of `Z - B Z`. -/
theorem pythagoras {I : Type} [Fintype I] [DecidableEq I] {A R L : I → Module.End ℝ H} {B : Module.End ℝ H}
    (hA : ∀ i, Flip (A i)) (hR : ∀ i v, A i (R i v) = B v)
    (hs : ∀ i u v, ⟪L i u, v⟫_ℝ = ⟪u, L i v⟫_ℝ) (hp : ∀ i u, ‖L i u‖ ^ 2 ≤ ⟪L i u, u⟫_ℝ)
    (hc : ∀ i v, L i (A i v) = A i (L i v)) {κ c : ℝ} (hκ : 0 ≤ κ)
    (h1 : ∀ i k, i ≠ k → ∀ v, ‖L k (v - A i v)‖ ≤ κ * ‖v - A i v‖)
    (h2 : ∀ i v, ‖L i (v - R i v)‖ ≤ κ * ‖v - R i v‖)
    {Z : H} (hZ : ∀ i, ‖Z - A i Z‖ ≤ c) (hZ' : ∀ i, ‖Z - R i Z‖ ≤ c) :
    ∑ i, ‖L i Z - A i (L i Z)‖ ^ 2
      ≤ ‖Z - B Z‖ ^ 2 + (Fintype.card I ^ 2 + 2 * Fintype.card I) * (κ * c ^ 2) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Fintype.card_eq_zero]
    positivity
  obtain ⟨i₀⟩ := hI
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hZ i₀)
  have hcontr : ∀ i v, ‖L i v‖ ≤ ‖v‖ := by
    intro i v
    have h3 := (hp i v).trans (real_inner_le_norm _ _)
    rcases (norm_nonneg (L i v)).eq_or_lt with h4 | h4
    · rw [← h4]; exact norm_nonneg v
    · exact le_of_mul_le_mul_left (by rw [← sq]; exact h3) h4
  obtain ⟨u, hu⟩ : ∃ u, u = Z - B Z := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : I → H, y = fun i => L i Z - A i (L i Z) := ⟨_, rfl⟩
  have hyi : ∀ i, y i = L i (Z - A i Z) := fun i => by simp only [hy, map_sub, hc]
  have hyc : ∀ i, ‖y i‖ ≤ c := fun i => by rw [hyi]; exact (hcontr i _).trans (hZ i)
  -- the disturbances and the single move
  have h3 : ∀ i, ‖y i‖ ^ 2 - κ * c ^ 2 ≤ ⟪y i, u⟫_ℝ := by
    intro i
    have e1 : u = (Z - A i Z) + A i (Z - R i Z) := by rw [hu, map_sub, hR]; abel
    have e2 : ⟪y i, A i (Z - R i Z)⟫_ℝ = ⟪Z - A i Z, A i (L i (Z - R i Z))⟫_ℝ := by
      rw [hyi, hs, hc]
    have h4 : |⟪Z - A i Z, A i (L i (Z - R i Z))⟫_ℝ| ≤ κ * c ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [(hA i).iso]
      calc ‖Z - A i Z‖ * ‖L i (Z - R i Z)‖ ≤ c * (κ * c) := by
            refine mul_le_mul (hZ i) ((h2 i Z).trans ?_) (norm_nonneg _) hc0
            exact mul_le_mul_of_nonneg_left (hZ' i) hκ
        _ = κ * c ^ 2 := by ring
    have h5 := hp i (Z - A i Z)
    rw [e1, inner_add_right, e2]
    rw [← hyi] at h5
    linarith [(abs_le.1 h4).1]
  -- the disturbances of two rooms
  have h4 : ∀ i k, i ≠ k → ⟪y i, y k⟫_ℝ ≤ κ * c ^ 2 := by
    intro i k hik
    have e1 : ⟪y i, y k⟫_ℝ = ⟪L k (y i), Z - A k Z⟫_ℝ := by rw [hs k, ← hyi k]
    have e2 : y i = L i Z - A i (L i Z) := by simp only [hy]
    have h5 : ‖L k (y i)‖ ≤ κ * c := by
      have h6 := h1 i k hik (L i Z)
      rw [← e2] at h6
      exact h6.trans (mul_le_mul_of_nonneg_left (hyc i) hκ)
    rw [e1]
    refine (real_inner_le_norm _ _).trans ?_
    calc ‖L k (y i)‖ * ‖Z - A k Z‖ ≤ (κ * c) * c := mul_le_mul h5 (hZ k) (norm_nonneg _) (by positivity)
      _ = κ * c ^ 2 := by ring
  have h5 : ∀ i, ∑ k, ⟪y i, y k⟫_ℝ ≤ ‖y i‖ ^ 2 + Fintype.card I * (κ * c ^ 2) := by
    intro i
    have h6 : ∀ k, ⟪y i, y k⟫_ℝ ≤ (if k = i then ‖y i‖ ^ 2 else 0) + κ * c ^ 2 := by
      intro k
      have h7 : 0 ≤ κ * c ^ 2 := by positivity
      by_cases hk : k = i
      · rw [if_pos hk, hk, real_inner_self_eq_norm_sq]; linarith
      · rw [if_neg hk, zero_add]; exact h4 i k (Ne.symm hk)
    refine (Finset.sum_le_sum fun k _ => h6 k).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  -- the square of the difference
  have h6 : ‖u - ∑ i, y i‖ ^ 2 = ‖u‖ ^ 2 - 2 * ∑ i, ⟪y i, u⟫_ℝ + ∑ i, ∑ k, ⟪y i, y k⟫_ℝ := by
    rw [norm_sub_sq_real, inner_sum, ← real_inner_self_eq_norm_sq (∑ i, y i), sum_inner]
    simp only [inner_sum]
    rw [Finset.sum_congr rfl fun i _ => real_inner_comm (y i) u]
  have h7 : ∑ i, (‖y i‖ ^ 2 - κ * c ^ 2) ≤ ∑ i, ⟪y i, u⟫_ℝ := Finset.sum_le_sum fun i _ => h3 i
  have h8 : ∑ i, ∑ k, ⟪y i, y k⟫_ℝ ≤ ∑ i, (‖y i‖ ^ 2 + Fintype.card I * (κ * c ^ 2)) :=
    Finset.sum_le_sum fun i _ => h5 i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h7
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h8
  have h9 := sq_nonneg ‖u - ∑ i, y i‖
  have e3 : ∑ i, ‖L i Z - A i (L i Z)‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by simp only [hy]
  rw [e3, ← hu]
  nlinarith

end

end GroupApproximation.TwoTapes.Hotel
