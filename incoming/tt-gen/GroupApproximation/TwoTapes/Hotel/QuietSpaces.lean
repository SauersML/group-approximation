import GroupApproximation.TwoTapes.Hotel.Forget

/-!
# First proof: counting quiet matrices, as in the text

The four steps of the first proof in version 14 of the text.  A space of `d × d` matrices is *quiet* if
`E(v) ^ 2 ≤ l |v| ^ 2` for all its members `v`; let `U` be a quiet space of the largest dimension `D`.

| in the text | in Lean |
|---|---|
| Step 1: some room `i` hardly disturbs a space `U₁ ⊆ U` with `dim U₁ > 3 / 4 D` | `exists_room` in `Counting` |
| Step 2: `Λ_i v` and `x_k Λ_i w` are almost perpendicular | `inner_switch_le` |
| Step 2: nothing cancels, and the space doubles | `exists_switched`, `op_switched` |
| Step 3: `E_i (u) ^ 2 ≤ 2 E_i (Λ_i v) ^ 2 + 2 E_i (Λ_i w) ^ 2`, up to a small error | `esqOne_switched_le` |
| Step 4: look from room `i` | `op_look` in `CountQuiet` |
| the count: `3 / 2 D` quiet dimensions, but only `D` places | `counting_switched` |
| the first proof works with every `n > 12 K` | `awayOp_of_forget` |

This differs from `Counting` in Step 2.  There the check has to be averaged over once more; here part (i) of "Copies are
free" says that the check of another room hardly moves `Λ_i v`.
-/

open Filter Matrix
open Module (finrank)
open scoped Matrix ComplexOrder InnerProductSpace

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### One model -/

section One

variable {d : ℕ}

/-- **The two parts are almost perpendicular.**  If the move `z` hardly changes `a`, and turns `y b` nearly into
`-y b`, then `a` and `y b` are nearly perpendicular. -/
theorem inner_switch_le (z y : UMat d) {κ α β : ℝ} {a b : Mat d} (ha : mnorm a ≤ α) (hb : mnorm b ≤ β)
    (h1 : mnorm (conjLin z a - a) ≤ κ * α)
    (h2 : mnorm (conjLin z ((y : Mat d) * b) + (y : Mat d) * b) ≤ κ * β) :
    ‖⟪asVec a, asVec ((y : Mat d) * b)⟫_ℂ‖ ≤ κ * (α * β) := by
  refine norm_inner_le_of_turn (inner_conjLin z a ((y : Mat d) * b)) ?_ ?_ ?_ ?_
  · rw [norm_asVec, mnorm_conjLin]
    exact ha
  · rw [norm_asVec, mnorm_unitary_mul]
    exact hb
  · rw [← map_sub, norm_asVec, mnorm_sub_rev]
    exact h1
  · rw [← map_add, norm_asVec]
    exact h2

/-- **Step 2.**  `Λ` is an average that forgets the room of the switch `y` and of its check `z`.  Then the matrices
`Λ v + y Λ w` with `v, w` in `U` form a space of twice the dimension, and nothing cancels. -/
theorem exists_switched {z y : UMat d} {Λ : Mat d →ₗ[ℂ] Mat d} (hΛ : ∀ v, mnorm (Λ v) ≤ mnorm v)
    (hz : ∀ v, mnorm (conjLin z (Λ v) - Λ v) ≤ 1 / 20 * mnorm v)
    (hturn : ∀ v, mnorm (conjLin z ((y : Mat d) * v) + (y : Mat d) * conjLin z v) ≤ 1 / 1000 * mnorm v)
    {U : Submodule ℂ (Mat d)} (hU : ∀ v ∈ U, mnorm (Λ v - v) ≤ 101 / 1000 * mnorm v) :
    ∃ U₂ : Submodule ℂ (Mat d), finrank ℂ U₂ = 2 * finrank ℂ U ∧ ∀ u ∈ U₂, ∃ v ∈ U, ∃ w ∈ U,
      u = Λ v + (y : Mat d) * Λ w ∧ 3 / 4 * (msq v + msq w) ≤ msq u := by
  -- `Λ v` is hardly shorter than `v`
  have h1 : ∀ v ∈ U, 808 / 1000 * msq v ≤ msq (Λ v) := fun v hv => by
    have h2 := mnorm_sub_le v (Λ v) 0
    rw [sub_zero, sub_zero, mnorm_sub_rev] at h2
    have h3 : 899 / 1000 * mnorm v ≤ mnorm (Λ v) := by linarith [hU v hv]
    have h4 : 0 ≤ 899 / 1000 * mnorm v := mul_nonneg (by norm_num) (mnorm_nonneg v)
    have h5 := pow_le_pow_left₀ h4 h3 2
    rw [mul_pow, mnorm_sq, mnorm_sq] at h5
    linarith [msq_nonneg v]
  -- the two parts are almost perpendicular
  have h2 : ∀ v w, ‖⟪asVec (Λ v), asVec ((y : Mat d) * Λ w)⟫_ℂ‖ ≤ 51 / 1000 * (mnorm v * mnorm w) := fun v w => by
    refine inner_switch_le z y (hΛ v) (hΛ w) ((hz v).trans ?_) ?_
    · linarith [mnorm_nonneg v]
    · have e : conjLin z ((y : Mat d) * Λ w) + (y : Mat d) * Λ w
          = (conjLin z ((y : Mat d) * Λ w) + (y : Mat d) * conjLin z (Λ w))
            + (y : Mat d) * (Λ w - conjLin z (Λ w)) := by
        rw [Matrix.mul_sub]
        abel
      have h3 := mnorm_add_le (conjLin z ((y : Mat d) * Λ w) + (y : Mat d) * conjLin z (Λ w))
        ((y : Mat d) * (Λ w - conjLin z (Λ w)))
      rw [mnorm_unitary_mul, mnorm_sub_rev] at h3
      rw [e]
      linarith [hturn (Λ w), hΛ w, hz w]
  -- so they do not cancel
  have h3 : ∀ v ∈ U, ∀ w ∈ U, 3 / 4 * (msq v + msq w) ≤ msq (Λ v + (y : Mat d) * Λ w) := fun v hv w hw => by
    have a1 := (abs_le.1 ((RCLike.abs_re_le_norm _).trans (h2 v w))).1
    have a2 := norm_add_sq (𝕜 := ℂ) (asVec (Λ v)) (asVec ((y : Mat d) * Λ w))
    rw [← map_add, norm_asVec_sq, norm_asVec_sq, norm_asVec_sq, msq_unitary_mul] at a2
    have a3 : 2 * (mnorm v * mnorm w) ≤ msq v + msq w := by
      rw [← mnorm_sq v, ← mnorm_sq w]
      linarith [two_mul_le_add_sq (mnorm v) (mnorm w)]
    rw [a2]
    linarith [h1 v hv, h1 w hw, msq_nonneg v, msq_nonneg w]
  have h0 : ∀ m : Mat d, msq m = 0 → m = 0 := fun m hm =>
    eq_zero_of_mnorm (by rw [mnorm, hm, Real.sqrt_zero])
  obtain ⟨U₂, h4, h5⟩ := Count.exists_double (V := Λ) (X := mulLin (y : Mat d)) (U := U)
    fun v hv w hw h => by
      have h6 := h3 v hv w hw
      have h7 : Λ v + (y : Mat d) * Λ w = 0 := h
      rw [h7, ← mnorm_sq (0 : Mat d), mnorm_zero, zero_pow two_ne_zero] at h6
      have h8 := msq_nonneg v
      have h9 := msq_nonneg w
      exact ⟨h0 v (by linarith), h0 w (by linarith)⟩
  refine ⟨U₂, h4, fun u hu => ?_⟩
  obtain ⟨v, hv, w, hw, e⟩ := h5 u hu
  refine ⟨v, hv, w, hw, e, ?_⟩
  rw [e]
  exact h3 v hv w hw

open scoped Matrix.Norms.L2Operator in
/-- **Step 3.**  If the moves `g t` nearly commute with the switch `y`, then the energy of `a + y b` is at most
`2 E(a) ^ 2 + 2 E(b) ^ 2`, up to a small error. -/
theorem esqOne_switched_le {S : Type} [Fintype S] (g : S → UMat d) (y : UMat d) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h : ∀ t, ‖(g t : Mat d) * (y : Mat d) - (y : Mat d) * (g t : Mat d)‖ ≤ ε) (a b : Mat d) :
    esqOne g (a + (y : Mat d) * b) ≤ 2 * esqOne g a + 2 * esqOne g b + 10 * Fintype.card S * ε * msq b := by
  linarith [esqOne_add_le g a ((y : Mat d) * b), esqOne_mul_le g y hε hε1 h b]

/-- **The count.**  The hypotheses are what holds in every good model, for all quiet matrices and spaces; `x i` is a
switch in another room than `i`.  `hsum` is "Copies are free", summed over the rooms, `hdouble` is Step 2, `hroom` is
Step 3 and `hlook` is Step 4.  They cannot all hold in one model. -/
theorem counting_switched {σ : Type} [Fintype σ] (hd : d ≠ 0) {n : ℕ} (hn : 0 < n) {s : σ → UMat d}
    {r : Fin n → σ → UMat d} {Λ : Fin n → Mat d →ₗ[ℂ] Mat d} {x y : Fin n → UMat d} {l : ℝ} (hl : 0 < l)
    (hsum : ∀ v, esqOne s v ≤ l * msq v → ∑ i, esqOne (r i) (Λ i v) ≤ n * (l / 12) * msq v)
    (hdouble : ∀ (i : Fin n) (U₁ : Submodule ℂ (Mat d)), (∀ v ∈ U₁, esqOne s v ≤ l * msq v) →
      ∃ U₂ : Submodule ℂ (Mat d), finrank ℂ U₂ = 2 * finrank ℂ U₁ ∧
        ∀ u ∈ U₂, ∃ v ∈ U₁, ∃ w ∈ U₁, u = Λ i v + (x i : Mat d) * Λ i w ∧ 3 / 4 * (msq v + msq w) ≤ msq u)
    (hroom : ∀ i v w, esqOne (r i) (Λ i v + (x i : Mat d) * Λ i w)
      ≤ 2 * esqOne (r i) (Λ i v) + 2 * esqOne (r i) (Λ i w) + l / 200 * (msq v + msq w))
    (hlook : ∀ i u, esqOne s (conjLin (y i) u) ≤ esqOne (r i) u + l / 10 * msq u) : False := by
  -- a quiet space of the largest dimension
  have hone := quiet_one s hl.le
  obtain ⟨U, hU, hmax⟩ := exists_max_finrank
    (P := fun U : Submodule ℂ (Mat d) => ∀ v ∈ U, esqOne s v ≤ l * msq v) ⟨_, hone⟩
  have hD : 0 < finrank ℂ U := by
    haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    have h1 := hmax _ hone
    rw [finrank_span_singleton (one_ne_zero : (1 : Mat d) ≠ 0)] at h1
    omega
  -- Steps 1 and 2
  obtain ⟨i, U₁, hle, hdim, hq⟩ := exists_room hD hn r Λ (t := l / 12) (by positivity) le_rfl
    fun v hv => hsum v (hU v hv)
  obtain ⟨U₂, hdim₂, hpair⟩ := hdouble i U₁ fun v hv => hU v (hle hv)
  -- Steps 3 and 4
  have hquiet : ∀ v ∈ U₂.map (conjLin (y i)), esqOne s v ≤ l * msq v := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, w, hw, e, h1⟩ := hpair u hu
    have h2 : esqOne (r i) u ≤ 9 / 10 * l * msq u := by
      have h3 := hroom i v w
      rw [← e] at h3
      linarith [hq v hv, hq w hw, mul_le_mul_of_nonneg_left h1 hl.le,
        mul_nonneg hl.le (add_nonneg (msq_nonneg v) (msq_nonneg w))]
    have h4 : msq (conjLin (y i) u) = msq u := msq_conj (y i) u
    rw [h4]
    linarith [hlook i u]
  -- the new space is too large
  have h5 := hmax _ hquiet
  rw [← (Submodule.equivMapOfInjective (conjLin (y i)) (conjLin_injective (y i)) U₂).finrank_eq] at h5
  omega

end One

/-! ### Good models -/

variable {S G : Type} [Fintype S] [Group G] (D : Hotel S G)

/-- **Step 2 in models.**  There is a level `l > 0` such that, if `c` is close to `-1`, every space of matrices that are
quiet at this level is doubled by the switch of another room `k`.  Here `t₀` is the program that checks the switch. -/
theorem op_switched (hS : Nonempty S) {t₀ : S} (ht : D.s t₀ = D.z) {n q : ℕ} (hf : D.ForgetOne (1 / 20) n q)
    {m : Fin n → Fin n} (hm : ∀ i, m i ≠ i) : ∃ l : ℝ, 0 < l ∧ ∀ᶠ M in lateOp G,
      (∀ i v, mnorm (conjLin (M.2 (D.check (m i))) ((M.2 (D.sw (m i)) : Mat M.1) * v)
        + (M.2 (D.sw (m i)) : Mat M.1) * conjLin (M.2 (D.check (m i))) v) ≤ 1 / 1000 * mnorm v) →
      ∀ (i : Fin n) (U : Submodule ℂ (Mat M.1)), (∀ v ∈ U, esqOne (Lamps.fam M D.s) v ≤ l * msq v) →
        ∃ U₂ : Submodule ℂ (Mat M.1), finrank ℂ U₂ = 2 * finrank ℂ U ∧ ∀ u ∈ U₂, ∃ v ∈ U, ∃ w ∈ U,
          u = avgLin M.2 (D.Lam q i) v + (M.2 (D.sw (m i)) : Mat M.1) * avgLin M.2 (D.Lam q i) w ∧
            3 / 4 * (msq v + msq w) ≤ msq u := by
  obtain ⟨C, hC, h1⟩ := D.op_near_Lam hS n q
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨r, hr0, hrC⟩ : ∃ r : ℝ, 0 < r ∧ r * (C + 1) = 1 / 10 :=
    ⟨1 / 10 / (C + 1), div_pos (by norm_num) hC1, div_mul_cancel₀ _ hC1.ne'⟩
  have h0 : (0 : ℝ) < 1 / 1000 := by norm_num
  refine ⟨r ^ 2, pow_pos hr0 2, ?_⟩
  filter_upwards [h1 (1 / 1000) h0, hf] with M a1 a2 hturn i U hU
  refine exists_switched (z := M.2 (D.check (m i))) (y := M.2 (D.sw (m i))) (Λ := avgLin M.2 (D.Lam q i))
    (fun v => Real.sqrt_le_sqrt (msq_avgLin_le M.2 (D.isAvg_Lam q i hS) v)) (fun v => ?_) (hturn i) fun v hv => ?_
  · have h2 := a2 i (m i) (hm i) t₀ v
    rw [ht] at h2
    exact h2
  · -- `Λ_i` hardly moves `v`, because `v` is quiet
    have hs : √(esqOne (Lamps.fam M D.s) v) ≤ r * mnorm v := by
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg hr0.le (mnorm_nonneg v), ?_⟩
      rw [mul_pow, mnorm_sq]
      exact hU v hv
    have b1 : C * √(esqOne (Lamps.fam M D.s) v) ≤ (C + 1) * (r * mnorm v) :=
      mul_le_mul (by linarith) hs (Real.sqrt_nonneg _) hC1.le
    have b2 : (C + 1) * (r * mnorm v) = 1 / 10 * mnorm v := by rw [← hrC]; ring
    rw [b2] at b1
    linarith [a1 i v]

/-- **The first proof works with every `n > 12 K`.**  Let copies be free for `n` rooms with the number `K`, and let the
averages forget the other rooms up to `1 / 20`: these are the two parts of "Copies are free".  Then in no model that is
good in operator norm the matrix of `c` is near `-1`.  Here `t₀` is the program that checks the switch, and the
condition `2 ≤ n` follows from the other one if `K ≥ 1 / 12`. -/
theorem awayOp_of_forget (hS : Nonempty S) {t₀ : S} (ht : D.s t₀ = D.z) {K : ℝ} (hK : 0 ≤ K) {n q : ℕ}
    (hf : D.ForgetOne (1 / 20) n q) (h : D.FreeOne K n q) (hn : 12 * K < n) (hn2 : 2 ≤ n) : Lamps.AwayOp D.c := by
  -- for every room another one, where the switch is hidden
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn2
  choose m hm using fun i : Fin n => exists_ne i
  -- the level of quietness, and the errors
  obtain ⟨l, hl, h2⟩ := D.op_switched hS ht hf hm
  obtain ⟨κ, hκ, hκ1, hκl⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 10 * Fintype.card S * κ ≤ l / 200 := by
    have hc : (0 : ℝ) < 2000 * Fintype.card S + 1 := by positivity
    have h1 := (le_div_iff₀ hc).1 (min_le_right (1 : ℝ) (l / (2000 * Fintype.card S + 1)))
    have h3 : (0 : ℝ) < min 1 (l / (2000 * Fintype.card S + 1)) := lt_min one_pos (div_pos hl hc)
    exact ⟨_, h3, min_le_left _ _, by linarith⟩
  have hη : 0 < (n - 12 * K) * (l / 12) := mul_pos (by linarith) (by positivity)
  have hl10 : 0 < l / 10 := by positivity
  have hvm : ∀ i, (m i : ℕ) ≠ (i : ℕ) := fun i h => hm i (Fin.ext h)
  have h3 := (eventually_all (ι := Fin n)).2 fun i => D.op_turn (m i) (by norm_num : (0 : ℝ) < 1 / 4000)
  have h4 := (eventually_all (ι := Fin n × S)).2 fun p =>
    lateOp_commute (D.copy_comm_sw (hvm p.1) (D.s_mem p.2)) hκ
  refine awayOp_of_lateOp D.c_sq (fun g => (D.c_comm g).eq) (ε := 1 / 4000) (by norm_num) ?_
  filter_upwards [h _ hη, h2, h3, h4, op_look D n hl10] with M m1 m2 m3 m4 m5 hd hc
  refine counting_switched (s := Lamps.fam M D.s) (r := fun i => Lamps.fam M fun t => D.copy i (D.s t))
    (Λ := fun i => avgLin M.2 (D.Lam q i)) (x := fun i => M.2 (D.sw (m i))) (y := fun i => M.2 (D.σ * D.p i))
    hd (by omega) hl (fun v hv => ?_) (m2 fun i v => (m3 i hc v).trans_eq (by ring)) (fun i v w => ?_) m5
  · refine (m1 v).trans ?_
    have h5 := mul_le_mul_of_nonneg_left hv hK
    linarith
  · refine (esqOne_switched_le _ (M.2 (D.sw (m i))) hκ.le hκ1 (fun t => m4 (i, t)) _ _).trans
      (add_le_add le_rfl ?_)
    have h5 : msq (avgLin M.2 (D.Lam q i) w) ≤ msq v + msq w := by
      linarith [msq_avgLin_le M.2 (D.isAvg_Lam q i hS) w, msq_nonneg v]
    exact mul_le_mul hκl h5 (msq_nonneg _) (by positivity)

end

end GroupApproximation.TwoTapes.Hotel
