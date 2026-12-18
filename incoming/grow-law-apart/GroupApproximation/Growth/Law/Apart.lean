import GroupApproximation.Growth.Law.ApartStatement
import GroupApproximation.Growth.Law.CornerTight
import GroupApproximation.Growth.Law.FixedStart
import GroupApproximation.Growth.Law.RandomStart

/-!
# Two exclusion processes from most corner starts: proof

From every fixed start that converges after rescaling, two exclusion processes with fixed
asymmetries have the same limit (`box_starts`, relative to `ExclusionLimit`).  The starts of a
corner, with the weight that a function `Φ` leaves of them, have bounded mass on the scale `ρ`
(`mass_cut`) and are tight (`startsControlled`).  So the distance of the two processes, summed over
the starts, tends to `0` (`meansOfRandomStarts`).

At a later time `s` the heights are near `s * ρ ^ 3 / 2`.  One lowers the start by an even number
near this height (`after_shift`); this changes the weight by the factor by which the weights have
grown, up to a constant.

The result is relative to `ExclusionLimit`, a theorem of the literature that is not proved here.
-/

set_option autoImplicit false

open Filter Set Topology
open scoped NNReal

namespace GroupApproximation.Growth.Law

/-! ### Smallness along sequences -/

/-- It is enough to look at sequences of scales and boxes, where the boxes may be as large as one
likes. -/
lemma small_of_sequences {d : ℝ → ℕ → ℝ} (N₀ : ℝ → ℕ → ℕ)
    (h : ∀ (ρ : ℕ → ℝ) (N : ℕ → ℕ), (∀ n : ℕ, (n : ℝ) + 1 ≤ ρ n) → (∀ n, N₀ (ρ n) n ≤ N n) →
      Tendsto (fun n ↦ d (ρ n) (N n) / ρ n) atTop (𝓝 0)) : Small d := by
  intro ε hε
  by_contra hcon
  have h1 : ∀ ρ₀ : ℝ, ∃ ρ ≥ ρ₀, ∀ N₁ : ℕ, ∃ N ≥ N₁, ε * ρ < |d ρ N| := by
    intro ρ₀
    by_contra h2
    refine hcon ⟨ρ₀, fun ρ hρ ↦ ?_⟩
    by_contra h3
    refine h2 ⟨ρ, hρ, fun N₁ ↦ ?_⟩
    by_contra h4
    exact h3 ⟨N₁, fun N hN ↦ not_lt.1 fun h5 ↦ h4 ⟨N, hN, h5⟩⟩
  choose ρ hρ h2 using fun n : ℕ ↦ h1 ((n : ℝ) + 1)
  choose N hN h3 using fun n : ℕ ↦ h2 n (N₀ (ρ n) n)
  have h4 := (h ρ N hρ hN).abs
  rw [abs_zero] at h4
  obtain ⟨n, hn⟩ := (h4.eventually_lt_const hε).exists
  have hn' : |d (ρ n) (N n) / ρ n| < ε := hn
  have hρ0 : 0 < ρ n := lt_of_lt_of_le (by positivity) (hρ n)
  rw [abs_div, abs_of_pos hρ0, div_lt_iff₀ hρ0] at hn'
  exact lt_asymm hn' (h3 n)

lemma Small.add {d d' : ℝ → ℕ → ℝ} (h : Small d) (h' : Small d') :
    Small fun ρ N ↦ d ρ N + d' ρ N := by
  intro ε hε
  obtain ⟨ρ₁, h1⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨ρ₂, h2⟩ := h' (ε / 2) (half_pos hε)
  refine ⟨max ρ₁ ρ₂, fun ρ hρ ↦ ?_⟩
  obtain ⟨N₁, h3⟩ := h1 ρ ((le_max_left _ _).trans hρ)
  obtain ⟨N₂, h4⟩ := h2 ρ ((le_max_right _ _).trans hρ)
  refine ⟨max N₁ N₂, fun N hN ↦ (abs_add_le _ _).trans ?_⟩
  have h5 := h3 N ((le_max_left _ _).trans hN)
  have h6 := h4 N ((le_max_right _ _).trans hN)
  linarith

/-! ### The start at a later time -/

/-- Half of the even number by which the start at the time `s * ρ ^ 3` is lowered. -/
noncomputable def drop (ρ s : ℝ) : ℤ :=
  ⌊s * ρ ^ 3 / 4⌋

/-- The time that is left after this. -/
noncomputable def left (ρ s : ℝ) : ℝ :=
  s - 4 * drop ρ s / ρ ^ 3

lemma left_spec {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) : 0 ≤ left ρ s ∧ left ρ s * ρ ^ 3 ≤ 4 ∧
    4 * (drop ρ s : ℝ) / ρ ^ 3 * ρ ^ 3 = 4 * drop ρ s ∧
      s * ρ ^ 3 = left ρ s * ρ ^ 3 + 4 * drop ρ s := by
  have hρ3 : 0 < ρ ^ 3 := pow_pos hρ 3
  have h1 : (drop ρ s : ℝ) ≤ s * ρ ^ 3 / 4 := Int.floor_le _
  have h2 : s * ρ ^ 3 / 4 < drop ρ s + 1 := Int.lt_floor_add_one _
  have e1 : 4 * (drop ρ s : ℝ) / ρ ^ 3 * ρ ^ 3 = 4 * drop ρ s := div_mul_cancel₀ _ hρ3.ne'
  have e2 : left ρ s * ρ ^ 3 = s * ρ ^ 3 - 4 * drop ρ s := by
    rw [left, sub_mul, e1]
  refine ⟨?_, by linarith, e1, by linarith⟩
  refine nonneg_of_mul_nonneg_left (b := ρ ^ 3) ?_ hρ3
  linarith

section Weight

variable {S : Type}

/-- The weight of a start `v` that has been lowered, in units of `ρ`, with the growth of the weights
up to the time `s`, and with the function `Φ` at this time. -/
noncomputable def startWeight (N : ℕ) (a b : ℝ) (y : S → ℝ) (ρ s : ℝ) (Φ : (S → ℝ) → ℝ)
    (v : Front) : ℝ :=
  ρ⁻¹ * Real.exp (cornerRate (a / ρ) (b / ρ) * (s * ρ ^ 3)) *
    (boxWeight N (a / ρ) (b / ρ) (v.shift (drop ρ s)) *
      onFront (place y ρ) ρ s Φ (v.shift (drop ρ s)))

lemma onFront_drop (y : S → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) (Φ : (S → ℝ) → ℝ) (v : Front) :
    onFront (place y ρ) ρ s Φ (v.shift (drop ρ s)) = onFront (place y ρ) ρ (left ρ s) Φ v := by
  have e : s = left ρ s + 4 * drop ρ s / ρ ^ 3 := by
    rw [left, sub_add_cancel]
  have h := onFront_shift (place y ρ) (left_spec hρ s).2.2.1 (left ρ s) Φ v
  rwa [← e] at h

lemma after_drop {N m : ℕ} {a b c k : ℝ} (y : S → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (s τ : ℝ)
    (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ) (v : Front) :
    after N m a b c k y ρ s τ l Ψ (v.shift (drop ρ s)) =
      after N m a b c k y ρ (left ρ s) τ l Ψ v := by
  have e : s = left ρ s + 4 * drop ρ s / ρ ^ 3 := by
    rw [left, sub_add_cancel]
  have h := after_shift (N := N) (m := m) (a := a) (b := b) (c := c) (k := k) y
    (left_spec hρ s).2.2.1 l Ψ (left ρ s) τ v
  rwa [← e] at h

lemma all_at (N m : ℕ) (a b c c' : ℝ) (y : S → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (s τ : ℝ)
    (Φ : (S → ℝ) → ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ) (v : Front) :
    startWeight N a b y ρ s Φ v *
        |after N m (a / ρ) (b / ρ) c 0 y ρ (left ρ s) τ l Ψ v -
          after N m (a / ρ) (b / ρ) c' 0 y ρ (left ρ s) τ l Ψ v| =
      ρ⁻¹ * Real.exp (cornerRate (a / ρ) (b / ρ) * (s * ρ ^ 3)) *
        (boxWeight N (a / ρ) (b / ρ) (v.shift (drop ρ s)) *
          (onFront (place y ρ) ρ s Φ (v.shift (drop ρ s)) *
            |after N m (a / ρ) (b / ρ) c 0 y ρ s τ l Ψ (v.shift (drop ρ s)) -
              after N m (a / ρ) (b / ρ) c' 0 y ρ s τ l Ψ (v.shift (drop ρ s))|)) := by
  rw [after_drop y hρ, after_drop y hρ, startWeight]
  ring

/-- The factor by which the weights grow, up to a constant. -/
lemma startWeight_le (N : ℕ) (a b : ℝ) (y : S → ℝ) {ρ s : ℝ} (hρ : 1 ≤ ρ) (hs : 0 ≤ s)
    {Φ : (S → ℝ) → ℝ} (hΦ : ∀ z, 0 ≤ Φ z) (v : Front) :
    startWeight N a b y ρ s Φ v ≤
      ρ⁻¹ * Real.exp (s * (|a| ^ 3 + |b| ^ 3) / 4 + 2 * |a - b|) *
        (boxWeight N (a / ρ) (b / ρ) v * onFront (place y ρ) ρ (left ρ s) Φ v) := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨h1, h2, -, h4⟩ := left_spec hρ0 s
  have h5 := (abs_le.1 (Corner.growth_le a b s ρ (s * ρ ^ 3) hρ (by positivity) le_rfl)).2
  have h6 : (a - b) / ρ * (left ρ s * ρ ^ 3 / 2) ≤ 2 * |a - b| := by
    have h7 : (a - b) / ρ ≤ |a - b| :=
      (div_le_div_of_nonneg_right (le_abs_self _) hρ0.le).trans (div_le_self (abs_nonneg _) hρ)
    have h8 : 0 ≤ left ρ s * ρ ^ 3 / 2 := by positivity
    calc (a - b) / ρ * (left ρ s * ρ ^ 3 / 2) ≤ |a - b| * (left ρ s * ρ ^ 3 / 2) :=
          mul_le_mul_of_nonneg_right h7 h8
      _ ≤ |a - b| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = 2 * |a - b| := mul_comm _ _
  have e1 : (a - b) / ρ * (s * ρ ^ 3 / 2) = (a - b) / ρ * (left ρ s * ρ ^ 3 / 2) +
      2 * (a / ρ - b / ρ) * drop ρ s := by
    rw [h4]
    ring
  have w0 : 0 ≤ boxWeight N (a / ρ) (b / ρ) v * onFront (place y ρ) ρ (left ρ s) Φ v :=
    mul_nonneg (Corner.boxWeight_nonneg _ _ _ v) (hΦ _)
  rw [startWeight, onFront_drop y hρ0, boxWeight_shift]
  have e2 : ρ⁻¹ * Real.exp (cornerRate (a / ρ) (b / ρ) * (s * ρ ^ 3)) *
      (Real.exp (-(2 * (a / ρ - b / ρ) * drop ρ s)) * boxWeight N (a / ρ) (b / ρ) v *
        onFront (place y ρ) ρ (left ρ s) Φ v) =
      ρ⁻¹ * Real.exp (cornerRate (a / ρ) (b / ρ) * (s * ρ ^ 3) +
        -(2 * (a / ρ - b / ρ) * drop ρ s)) *
          (boxWeight N (a / ρ) (b / ρ) v * onFront (place y ρ) ρ (left ρ s) Φ v) := by
    rw [Real.exp_add]
    ring
  rw [e2]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (inv_nonneg.2 hρ0.le)) w0
  rw [cornerRate]
  linarith

/-- Where the function at the time `s` is not `0`, one of the heights is not far out. -/
lemma exists_reaches [Fintype S] (a b : ℝ) {Φ : (S → ℝ) → ℝ} (hΦ : IsTest Φ) :
    ∃ K : ℝ, ∀ (ρ s : ℝ) (y : S → ℝ) (v : Front), 1 ≤ ρ →
      onFront (place y ρ) ρ (left ρ s) (cutAt a b Φ) v ≠ 0 →
        Reaches a b (K * ρ) (place y ρ) v := by
  obtain ⟨K, h1, h0⟩ := hΦ.ends
  refine ⟨K + 2, fun ρ s y v hρ hne ↦ ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨h2, h3, -, -⟩ := left_spec hρ0 s
  have h4 : 0 ≤ left ρ s * ρ ^ 3 := by positivity
  unfold Reaches
  by_cases hba : b < a
  · rw [if_pos hba]
    rw [cutAt_of_lt hba] at hne
    by_contra hcon
    refine hne (h0 _ fun x ↦ ?_)
    have h5 : (v (place y ρ x) : ℝ) < -((K + 2) * ρ) := not_le.1 fun h6 ↦ hcon ⟨x, h6⟩
    have h6 : ((v (place y ρ x) : ℝ) - left ρ s * ρ ^ 3 / 2) / ρ ≤ -K := by
      rw [div_le_iff₀ hρ0]
      linarith
    exact h6
  · rw [if_neg hba]
    rw [cutAt_of_not_lt hba] at hne
    by_contra hcon
    refine hne (sub_eq_zero.2 (h1 _ fun x ↦ ?_).symm)
    have h5 : (K + 2) * ρ < (v (place y ρ x) : ℝ) := not_le.1 fun h6 ↦ hcon ⟨x, h6⟩
    have h6 : K ≤ ((v (place y ρ x) : ℝ) - left ρ s * ρ ^ 3 / 2) / ρ := by
      rw [le_div_iff₀ hρ0]
      linarith
    exact h6

end Weight

/-! ### One interval of time -/

section Piece

variable {S : Type} [Fintype S]

/-- **One piece of the distance is small.** -/
lemma piece_small (H : ExclusionLimit) (hB : BoxesFollow.{0}) (hE : LineExists) {m : ℕ}
    {a b c c' : ℝ} (hab : a ≠ b) (hc : 0 ≤ c) (hc' : 0 ≤ c') (y : S → ℝ) {Φ : (S → ℝ) → ℝ}
    (hΦ : IsTest Φ) {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, IsSoft p.1 ∧ 0 < p.2)
    {Ψ : (S → ℝ) → ℝ} (hΨ : IsSoft Ψ) {s : ℝ} (hs : 0 ≤ s) {τ : ℝ} (hτ : 0 < τ) :
    Small fun ρ N ↦ Real.exp (cornerRate (a / ρ) (b / ρ) * (s * ρ ^ 3)) *
      ∑' h, boxWeight N (a / ρ) (b / ρ) h * (onFront (place y ρ) ρ s (cutAt a b Φ) h *
        |after N m (a / ρ) (b / ρ) c 0 y ρ s τ l Ψ h -
          after N m (a / ρ) (b / ρ) c' 0 y ρ s τ l Ψ h|) := by
  obtain ⟨L, hLΨ, hLl⟩ := exists_lipschitz hl hΨ
  obtain ⟨C, Q, hC, -, hmass⟩ := mass_cut hab y hΦ hs
  obtain ⟨N₁, hbox⟩ := box_starts H hB hE (m := m) hc hc' y hΨ hl hτ
  obtain ⟨K₀, hK₀⟩ := exists_reaches a b hΦ
  have hsoft := isSoft_cutAt a b hΦ
  refine small_of_sequences
    (fun ρ n ↦ max (N₁ ρ n) ⌈max Q (∑ x, |y x| + 1) * ρ ^ 2⌉₊) fun ρ N hρ hN ↦ ?_
  have ρ1 : ∀ n, 1 ≤ ρ n := fun n ↦ by linarith [hρ n, Nat.cast_nonneg (α := ℝ) n]
  have ρ0 : ∀ n, 0 < ρ n := fun n ↦ one_pos.trans_le (ρ1 n)
  have hρt : Tendsto ρ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by linarith [hρ n]) tendsto_natCast_atTop_atTop
  have hN1 : ∀ n, N₁ (ρ n) n ≤ N n := fun n ↦ (le_max_left _ _).trans (hN n)
  have hN2 : ∀ n, max Q (∑ x, |y x| + 1) * ρ n ^ 2 ≤ N n := fun n ↦
    Nat.ceil_le.1 ((le_max_right _ _).trans (hN n))
  have hNQ : ∀ n, Q * ρ n ^ 2 ≤ N n := fun n ↦
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans (hN2 n)
  have hNy : ∀ n, (∑ x, |y x| + 1) * ρ n ^ 2 ≤ N n := fun n ↦
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)).trans (hN2 n)
  -- the weights and the distance
  obtain ⟨p, hp⟩ : ∃ p : ℕ → Front → ℝ, p = fun n v ↦
      startWeight (N n) a b y (ρ n) s (cutAt a b Φ) v := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Front → ℝ, D = fun n v ↦
      after (N n) m (a / ρ n) (b / ρ n) c 0 y (ρ n) (left (ρ n) s) τ l Ψ v -
        after (N n) m (a / ρ n) (b / ρ n) c' 0 y (ρ n) (left (ρ n) s) τ l Ψ v := ⟨_, rfl⟩
  have p0 : ∀ n v, 0 ≤ p n v := fun n v ↦ by
    rw [hp]
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 (ρ0 n).le) (Real.exp_pos _).le)
      (mul_nonneg (Corner.boxWeight_nonneg _ _ _ _) (hsoft.nonneg _))
  have ps : ∀ n, HasSum (p n) ((ρ n)⁻¹ *
      Real.exp (cornerRate (a / ρ n) (b / ρ n) * (s * ρ n ^ 3)) *
        ∑' h, boxWeight (N n) (a / ρ n) (b / ρ n) h *
          onFront (place y (ρ n)) (ρ n) s (cutAt a b Φ) h) := fun n ↦ by
    rw [hp]
    have h1 := (hmass (ρ n) (N n) (ρ1 n) (hNQ n)).1.hasSum
    have h2 := (Equiv.hasSum_iff (shiftEquiv (drop (ρ n) s))).2 h1
    exact h2.mul_left _
  have pC : ∀ n, ∑' v, p n v ≤ C := fun n ↦ by
    have h1 := (hmass (ρ n) (N n) (ρ1 n) (hNQ n)).2
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (ρ0 n).le)
    rw [(ps n).tsum_eq, mul_assoc]
    refine h2.trans (le_of_eq ?_)
    rw [mul_comm C, inv_mul_cancel_left₀ (ρ0 n).ne']
  -- fixed starts
  have fixed : ∀ K ∈ {K : Set C(ℝ, ℝ) | ∃ (A : ℝ) (δ : ℕ → ℝ), (∀ k, 0 < δ k) ∧
      K = Controlled A δ}, ∀ (φ : ℕ → ℕ) (v : ℕ → Front) (f : C(ℝ, ℝ)), StrictMono φ →
        (∀ i, curve (ρ (φ i)) (v i) ∈ K) →
          Tendsto (fun i ↦ curve (ρ (φ i)) (v i)) atTop (𝓝 f) →
            Tendsto (fun i ↦ D (φ i) (v i)) atTop (𝓝 0) := by
    rintro K ⟨A, δ, hδ, rfl⟩ φ v f hφ hvK hlim
    have hρφ : Tendsto (fun i ↦ ρ (φ i)) atTop atTop := hρt.comp hφ.tendsto_atTop
    have hconv := startsConverge_of_curve (h := v) (fun i ↦ ρ1 (φ i)) hρφ hvK hlim
    have h1 := hbox (fun i ↦ ρ (φ i)) (fun i ↦ N (φ i)) φ (fun i ↦ a / ρ (φ i))
      (fun i ↦ b / ρ (φ i)) v f (fun i ↦ ρ0 (φ i)) hφ.tendsto_atTop (fun i ↦ hN1 (φ i)) hconv
    have h2 : Tendsto (fun i ↦ 4 * (((l.length : ℝ) + 1) * L) * (ρ (φ i))⁻¹) atTop (𝓝 0) := by
      have h3 := (tendsto_inv_atTop_zero.comp hρφ).const_mul (4 * (((l.length : ℝ) + 1) * L))
      rw [mul_zero] at h3
      exact h3
    have h4 := h1.abs.add h2
    rw [abs_zero, add_zero] at h4
    refine squeeze_zero_norm (fun i ↦ ?_) h4
    obtain ⟨g1, g2, -, -⟩ := left_spec (ρ0 (φ i)) s
    have g3 : left (ρ (φ i)) s * ρ (φ i) ^ 2 / 2 ≤ 2 * (ρ (φ i))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (ρ0 (φ i))]
      linarith
    have g4 : ((l.length : ℝ) + 1) * (L * (left (ρ (φ i)) s * ρ (φ i) ^ 2 / 2)) ≤
        ((l.length : ℝ) + 1) * (L * (2 * (ρ (φ i))⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g3 L.coe_nonneg) (by positivity)
    have h5 := abs_le.1 ((after_offset (N := N (φ i)) (m := m) (a := a / ρ (φ i))
      (b := b / ρ (φ i)) hc le_rfl y (ρ0 (φ i)) hΨ hLΨ hl hLl g1 hτ.le (v i)).trans g4)
    have h6 := abs_le.1 ((after_offset (N := N (φ i)) (m := m) (a := a / ρ (φ i))
      (b := b / ρ (φ i)) hc' le_rfl y (ρ0 (φ i)) hΨ hLΨ hl hLl g1 hτ.le (v i)).trans g4)
    rw [after_zero] at h5 h6
    rw [Real.norm_eq_abs, hD]
    dsimp only
    obtain ⟨X, hX⟩ : ∃ X, X = later (N (φ i)) m (a / ρ (φ i)) (b / ρ (φ i)) c 0 y (ρ (φ i)) τ l Ψ
      (v i) := ⟨_, rfl⟩
    obtain ⟨X', hX'⟩ : ∃ X', X' = later (N (φ i)) m (a / ρ (φ i)) (b / ρ (φ i)) c' 0 y (ρ (φ i)) τ
      l Ψ (v i) := ⟨_, rfl⟩
    rw [← hX] at h5
    rw [← hX'] at h6
    rw [← hX, ← hX']
    have h7 := le_abs_self (X - X')
    have h8 := neg_abs_le (X - X')
    exact abs_le.2 ⟨by linarith [h5.1, h6.2], by linarith [h5.2, h6.1]⟩
  -- tightness
  have tight : ∀ ε > 0, ∃ K ∈ {K : Set C(ℝ, ℝ) | ∃ (A : ℝ) (δ : ℕ → ℝ), (∀ k, 0 < δ k) ∧
      K = Controlled A δ}, ∀ᶠ n in atTop,
        ∑' v, {v : Front | curve (ρ n) v ∉ K}.indicator (p n) v ≤ ε := by
    intro ε hε
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp (s * (|a| ^ 3 + |b| ^ 3) / 4 + 2 * |a - b|) :=
      ⟨_, rfl⟩
    have hB0 : 0 < B := by
      rw [hB]
      exact Real.exp_pos _
    obtain ⟨A, δ, hδ, hctl⟩ := startsControlled a b K₀ y hab (ε / B) (by positivity)
    refine ⟨Controlled A δ, ⟨A, δ, hδ, rfl⟩, Eventually.of_forall fun n ↦ ?_⟩
    obtain ⟨s1, s2⟩ := hctl (ρ n) (N n) (ρ1 n) (hNy n)
    have hρi : 0 ≤ (ρ n)⁻¹ := inv_nonneg.2 (ρ0 n).le
    have h1 : ∀ v, {v : Front | curve (ρ n) v ∉ Controlled A δ}.indicator (p n) v ≤
        (ρ n)⁻¹ * B * (Stray a b K₀ A δ y (ρ n)).indicator
          (boxWeight (N n) (a / ρ n) (b / ρ n)) v := by
      intro v
      have i0 : 0 ≤ (Stray a b K₀ A δ y (ρ n)).indicator
          (boxWeight (N n) (a / ρ n) (b / ρ n)) v :=
        indicator_nonneg (fun v _ ↦ Corner.boxWeight_nonneg _ _ _ v) v
      by_cases hv : curve (ρ n) v ∉ Controlled A δ
      · rw [indicator_of_mem (show v ∈ {v : Front | curve (ρ n) v ∉ Controlled A δ} from hv)]
        have h2 := startWeight_le (N n) a b y (ρ1 n) hs hsoft.nonneg v
        rw [← hB] at h2
        have h3 : p n v = startWeight (N n) a b y (ρ n) s (cutAt a b Φ) v := by rw [hp]
        rw [h3]
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hρi hB0.le))
        by_cases h4 : onFront (place y (ρ n)) (ρ n) (left (ρ n) s) (cutAt a b Φ) v = 0
        · rw [h4, mul_zero]
          exact i0
        · have h5 : v ∈ Stray a b K₀ A δ y (ρ n) := ⟨hK₀ (ρ n) s y v (ρ1 n) h4, hv⟩
          rw [indicator_of_mem h5]
          exact mul_le_of_le_one_right (Corner.boxWeight_nonneg _ _ _ v) (hsoft.le_one _)
      · rw [indicator_of_notMem (show v ∉ {v : Front | curve (ρ n) v ∉ Controlled A δ} from hv)]
        exact mul_nonneg (mul_nonneg hρi hB0.le) i0
    have h2 := ((ps n).summable.indicator _).tsum_le_tsum h1 (s1.mul_left ((ρ n)⁻¹ * B))
    rw [tsum_mul_left] at h2
    refine h2.trans ((mul_le_mul_of_nonneg_left s2 (mul_nonneg hρi hB0.le)).trans (le_of_eq ?_))
    have e1 : (ρ n)⁻¹ * B * (ε / B * ρ n) = (ρ n)⁻¹ * ρ n * (B * (ε / B)) := by ring
    rw [e1, inv_mul_cancel₀ (ρ0 n).ne', one_mul, mul_div_cancel₀ _ hB0.ne']
  -- all together
  have M : MeansOfRandomStarts := meansOfRandomStarts
  unfold MeansOfRandomStarts at M
  have key := @M C(ℝ, ℝ) _ _ (fun _ ↦ Front) (fun n v ↦ curve (ρ n) v) D p
    {K : Set C(ℝ, ℝ) | ∃ (A : ℝ) (δ : ℕ → ℝ), (∀ k, 0 < δ k) ∧ K = Controlled A δ} 1 C
    (fun n v ↦ by
      rw [hD]
      exact abs_sub_le_one (after_unit hc le_rfl y (ρ0 n).le hΨ hl _ hτ.le)
        (after_unit hc' le_rfl y (ρ0 n).le hΨ hl _ hτ.le) v)
    p0 (fun n ↦ (ps n).summable) (Eventually.of_forall pC)
    (by
      rintro K ⟨A, δ, hδ, rfl⟩
      exact isCompact_controlled A hδ)
    fixed tight
  have final : ∀ n, ∑' v, p n v * |D n v| =
      Real.exp (cornerRate (a / ρ n) (b / ρ n) * (s * ρ n ^ 3)) *
        (∑' h, boxWeight (N n) (a / ρ n) (b / ρ n) h *
          (onFront (place y (ρ n)) (ρ n) s (cutAt a b Φ) h *
            |after (N n) m (a / ρ n) (b / ρ n) c 0 y (ρ n) s τ l Ψ h -
              after (N n) m (a / ρ n) (b / ρ n) c' 0 y (ρ n) s τ l Ψ h|)) / ρ n := by
    intro n
    have e1 := (shiftEquiv (drop (ρ n) s)).tsum_eq fun h ↦
      boxWeight (N n) (a / ρ n) (b / ρ n) h *
        (onFront (place y (ρ n)) (ρ n) s (cutAt a b Φ) h *
          |after (N n) m (a / ρ n) (b / ρ n) c 0 y (ρ n) s τ l Ψ h -
            after (N n) m (a / ρ n) (b / ρ n) c' 0 y (ρ n) s τ l Ψ h|)
    rw [← e1, mul_div_right_comm, div_eq_inv_mul, ← tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    rw [hp, hD]
    exact all_at (N n) m a b c c' y (ρ0 n) s τ (cutAt a b Φ) l Ψ v
  exact key.congr final

end Piece

/-! ### All intervals -/

/-- See `ApartVanishes`.  Relative to `ExclusionLimit`. -/
theorem apartVanishes (H : ExclusionLimit) (hB : BoxesFollow.{0}) (hE : LineExists) :
    ApartVanishes := by
  intro m a b c c' S _ _ y l Ψ hab hc hc' hl hΨ
  have main : ∀ (l : List (((S → ℝ) → ℝ) × ℝ)), (∀ p ∈ l, IsTest p.1 ∧ 0 < p.2) →
      ∀ s : ℝ, 0 ≤ s → Small fun ρ N ↦
        apart N (a / ρ) (b / ρ) (grow N m (a / ρ) (b / ρ) c 0) (grow N m (a / ρ) (b / ρ) c' 0)
          (atEnd (place y ρ) ρ s (cutList a b l) (cutAt a b Ψ)) (s * ρ ^ 3)
          (onFronts (place y ρ) ρ s (cutList a b l)) := by
    intro l
    induction l with
    | nil =>
      intro _ s _ ε hε
      refine ⟨0, fun ρ hρ ↦ ⟨0, fun N _ ↦ ?_⟩⟩
      change |(0 : ℝ)| ≤ ε * ρ
      rw [abs_zero]
      exact mul_nonneg hε.le hρ
    | cons q l ih =>
      intro hl s hs
      obtain ⟨Φ, τ⟩ := q
      obtain ⟨⟨h1, h2⟩, h3⟩ := List.forall_mem_cons.1 hl
      have hτ : 0 < τ := h2
      have h4 := piece_small H hB hE (m := m) hab hc hc' y h1 (soft_cutList a b h3)
        (isSoft_cutAt a b hΨ) hs hτ
      have h5 := h4.add (ih h3 (s + τ) (by linarith))
      intro ε hε
      obtain ⟨ρ₀, h6⟩ := h5 ε hε
      refine ⟨ρ₀, fun ρ hρ ↦ ?_⟩
      obtain ⟨N₀, h7⟩ := h6 ρ hρ
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have h8 := h7 N hN
      have e : (s + τ) * ρ ^ 3 = s * ρ ^ 3 + τ * ρ ^ 3 := add_mul _ _ _
      simp only [e] at h8
      exact h8
  have h := main l hl 0 le_rfl
  simp only [zero_mul] at h
  exact h

end GroupApproximation.Growth.Law
