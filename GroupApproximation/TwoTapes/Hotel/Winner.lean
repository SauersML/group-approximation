import GroupApproximation.TwoTapes.CovSet
import GroupApproximation.TwoTapes.Hotel.Notice
import GroupApproximation.TwoTapes.Hotel.Painting
import GroupApproximation.TwoTapes.PickSide

/-!
# A list that no quiet list beats

This is Lemma "win" of the text, with the proof of the text.  A list is quiet if it is full and symmetric and has energy at
most `α`.

* `exists_unbeaten`: in a fair game on a compact convex set some player is not beaten by anybody.  Otherwise finitely many
  players `Z_1, …, Z_k` are enough to beat everybody.  Take `X` with the smallest sum of the squares of its losses `μ_j`
  against them.  Then mix a little of `X'` into `X`, where `X'` is the mixture of the `Z_j` with weights
  proportional to `μ_j`.  This makes the sum smaller;
* `exists_quiet_winner`: there is a quiet list `X` with `m_X(σ Z) ≤ 1/2` for all quiet lists `Z`;
* `exists_winner_view`: the view `V(X)` is quiet, so `m_X(σ V(X)) ≤ 1/2`.

The set of quiet lists, up to rotations, is the set `covSet g α` of their covariances.
-/

open Matrix Filter Topology
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Fair games -/

theorem sq_max_le {x y : ℝ} (h : x ≤ y) : max 0 x ^ 2 ≤ y ^ 2 := by
  rcases le_total x 0 with h1 | h1
  · rw [max_eq_left h1, zero_pow two_ne_zero]
    exact sq_nonneg y
  · rw [max_eq_right h1]
    exact pow_le_pow_left₀ h1 h 2

/-- **Some player is beaten by nobody.**  `f X Z > 0` says that `Z` beats `X`. -/
theorem exists_unbeaten {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {K : Set E}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hne : K.Nonempty) {f : E → E → ℝ}
    (fair : ∀ X ∈ K, ∀ Z ∈ K, f Z X = -f X Z) (conc : ∀ X ∈ K, ConcaveOn ℝ K (f X))
    (usc : ∀ X ∈ K, UpperSemicontinuousOn (f X) K) : ∃ X ∈ K, ∀ Z ∈ K, f X Z ≤ 0 := by
  by_contra! hno
  choose! Z hZ hbeat using hno
  -- who beats `X` also beats everybody near `X`
  have lsc : ∀ W ∈ K, LowerSemicontinuousOn (fun X => f X W) K := by
    intro W hW
    rw [lowerSemicontinuousOn_iff]
    intro X hX
    rw [lowerSemicontinuousWithinAt_iff]
    intro y hy
    have h1 : f W X < -y := by linarith [fair W hW X hX]
    have h2 := upperSemicontinuousWithinAt_iff.1 (upperSemicontinuousOn_iff.1 (usc W hW) X hX) (-y) h1
    filter_upwards [h2, self_mem_nhdsWithin] with X' h3 h4
    linarith [fair W hW X' h4]
  -- so finitely many players are enough
  obtain ⟨t, htK, ht⟩ := hcomp.elim_nhdsWithin_subcover (fun X => {X' | 0 < f X' (Z X)}) fun X hX =>
    lowerSemicontinuousWithinAt_iff.1 (lowerSemicontinuousOn_iff.1 (lsc (Z X) (hZ X hX)) X hX) 0 (hbeat X hX)
  have hg : Continuous fun s : ℝ => max 0 s ^ 2 := (continuous_const.max continuous_id).pow 2
  have hmono : Monotone fun s : ℝ => max 0 s ^ 2 := fun r s h =>
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl h) 2
  have hterm : ∀ W ∈ t, LowerSemicontinuousOn (fun X => max 0 (f X (Z W)) ^ 2) K := fun W hW => by
    have h := hg.comp_lowerSemicontinuousOn (lsc (Z W) (hZ W (htK W hW))) hmono
    exact h
  have hsum : LowerSemicontinuousOn (fun X => ∑ W ∈ t, max 0 (f X (Z W)) ^ 2) K :=
    lowerSemicontinuousOn_sum hterm
  -- the player with the smallest sum of squares
  obtain ⟨X, hX, hmin⟩ := hsum.exists_isMinOn hne hcomp
  obtain ⟨μ, hμ⟩ : ∃ μ : E → ℝ, μ = fun W => max 0 (f X (Z W)) := ⟨_, rfl⟩
  have hμ0 : ∀ W, 0 ≤ μ W := fun W => by rw [hμ]; exact le_max_left _ _
  have hμf : ∀ W, f X (Z W) ≤ μ W := fun W => by rw [hμ]; exact le_max_right _ _
  obtain ⟨W₀, hW₀, hpos₀⟩ := Set.mem_iUnion₂.1 (ht hX)
  have hpos : 0 < f X (Z W₀) := hpos₀
  have hμW : 0 < μ W₀ := lt_of_lt_of_le hpos (hμf W₀)
  have hS : 0 < ∑ W ∈ t, μ W := Finset.sum_pos' (fun W _ => hμ0 W) ⟨W₀, hW₀, hμW⟩
  have hL : 0 < ∑ W ∈ t, μ W ^ 2 := Finset.sum_pos' (fun W _ => sq_nonneg _) ⟨W₀, hW₀, pow_pos hμW 2⟩
  obtain ⟨S, hSe⟩ : ∃ S, S = ∑ W ∈ t, μ W := ⟨_, rfl⟩
  obtain ⟨L, hLe⟩ : ∃ L, L = ∑ W ∈ t, μ W ^ 2 := ⟨_, rfl⟩
  rw [← hSe] at hS
  rw [← hLe] at hL
  -- the mixture `X'`
  have hw0 : ∀ W ∈ t, 0 ≤ μ W / S := fun W _ => div_nonneg (hμ0 W) hS.le
  have hw1 : ∑ W ∈ t, μ W / S = 1 := by rw [← Finset.sum_div, ← hSe, div_self hS.ne']
  have hwK : ∀ W ∈ t, Z W ∈ K := fun W hW => hZ W (htK W hW)
  obtain ⟨X', hX'⟩ : ∃ X', X' = ∑ W ∈ t, (μ W / S) • Z W := ⟨_, rfl⟩
  have hX'K : X' ∈ K := by rw [hX']; exact hconv.sum_mem hw0 hw1 hwK
  have hcross : ∑ W ∈ t, μ W * f X' (Z W) ≤ 0 := by
    have h1 := (conc X' hX'K).le_map_sum hw0 hw1 hwK
    rw [← hX'] at h1
    have h2 : f X' X' = 0 := by linarith [fair X' hX'K X' hX'K]
    have h3 : ∑ W ∈ t, (μ W / S) • f X' (Z W) = S⁻¹ * ∑ W ∈ t, μ W * f X' (Z W) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [smul_eq_mul]
      ring
    rw [h2, h3] at h1
    by_contra! h4
    linarith [mul_pos (inv_pos.2 hS) h4]
  -- mix some of `X'` into `X`
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ W ∈ t, f X' (Z W) ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun W _ => sq_nonneg _
  have hLM : 0 < L + M := by linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = L / (L + M) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; exact div_pos hL hLM
  have hτ1 : τ ≤ 1 := by rw [hτ, div_le_one hLM]; linarith
  have hτL : τ * (L + M) = L := by rw [hτ]; exact div_mul_cancel₀ L hLM.ne'
  have h1τ : 0 ≤ 1 - τ := by linarith
  have hY : (1 - τ) • X + τ • X' ∈ K := hconv hX hX'K h1τ hτ0.le (by ring)
  have h1 : ∀ W ∈ t, max 0 (f ((1 - τ) • X + τ • X') (Z W)) ^ 2 ≤ ((1 - τ) * μ W + τ * f X' (Z W)) ^ 2 := by
    intro W hW
    refine sq_max_le ?_
    have h2 := (conc (Z W) (hwK W hW)).2 hX hX'K h1τ hτ0.le (by ring)
    rw [smul_eq_mul, smul_eq_mul, fair X hX _ (hwK W hW), fair X' hX'K _ (hwK W hW),
      fair _ hY _ (hwK W hW)] at h2
    linarith [mul_le_mul_of_nonneg_left (hμf W) h1τ]
  have h2 : ∑ W ∈ t, ((1 - τ) * μ W + τ * f X' (Z W)) ^ 2
      = (1 - τ) ^ 2 * L + 2 * (τ * (1 - τ)) * ∑ W ∈ t, μ W * f X' (Z W) + τ ^ 2 * M := by
    rw [hLe, hM, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun W _ => by ring
  have h3 : ∑ W ∈ t, max 0 (f X (Z W)) ^ 2 ≤ ∑ W ∈ t, max 0 (f ((1 - τ) • X + τ • X') (Z W)) ^ 2 :=
    isMinOn_iff.1 hmin _ hY
  have h4 : ∑ W ∈ t, max 0 (f X (Z W)) ^ 2 = L := by rw [hLe, hμ]
  have h5 := Finset.sum_le_sum h1
  have h6 := mul_nonneg (mul_nonneg hτ0.le h1τ) (neg_nonneg.2 hcross)
  have h7 : (1 - τ) ^ 2 * L + τ ^ 2 * M = L - 2 * (τ * L) + τ * (τ * (L + M)) := by ring
  rw [hτL] at h7
  rw [h4] at h3
  rw [h2] at h5
  linarith [mul_pos hτ0 hL]

/-! ### Quiet lists -/

variable {d : ℕ}

/-- A unitary matrix acts on covariances. -/
theorem cov_lconj {ι : Type*} [Fintype ι] (u : UMat d) (X : ι → Mat d) :
    cov (lconj u X) = cj u * cov X * (cj u)ᴴ := by
  rw [cov_eq, cov_eq, ← cj_col, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The game of the text: `Z` beats `X` if `σ Z` is finer than `X`. -/
def game (u : UMat d) (C D : Matrix (Vx d) (Vx d) ℂ) : ℝ := covScore C (cj u * D * (cj u)ᴴ) - d / 2

/-- The game is fair. -/
theorem game_fair {u : UMat d} (hu : u * u = 1) {C D : Matrix (Vx d) (Vx d) ℂ} (hC : C ∈ fullSet d)
    (hD : D ∈ fullSet d) : game u D C = -game u C D := by
  obtain ⟨μ, _, v, a, hv, hvC, hsv⟩ := covScore_spec hC
  obtain ⟨ν, _, w, b, hw, hwD, hsw⟩ := covScore_spec hD
  have h1 := sc_recip hv (hw.lconj u)
  have h2 := sc_lconj hw (hv.lconj u) u
  have h3 : lconj u (lconj u v) = v := by rw [← lconj_mul, hu, lconj_one]
  rw [h3] at h2
  rw [game, game, hsv, hsw, ← hvC, ← hwD, ← cov_lconj, ← cov_lconj]
  linarith

/-- One rule must serve all. -/
theorem game_concave (u : UMat d) {C : Matrix (Vx d) (Vx d) ℂ} (hC : C ∈ fullSet d)
    {K : Set (Matrix (Vx d) (Vx d) ℂ)} (hK : Convex ℝ K) (hKf : K ⊆ fullSet d) : ConcaveOn ℝ K (game u C) := by
  obtain ⟨μ, _, v, a, hv, -, hsv⟩ := covScore_spec hC
  refine ⟨hK, fun D hD D' hD' s t hs ht hst => ?_⟩
  have e : cj u * (s • D + t • D') * (cj u)ᴴ = s • (cj u * D * (cj u)ᴴ) + t • (cj u * D' * (cj u)ᴴ) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
  have h1 := (score_concave (R := fun i => Rm (v i)) hv.pos).2 ((hKf hD).1.mul_mul_conjTranspose_same (cj u))
    ((hKf hD').1.mul_mul_conjTranspose_same (cj u)) hs ht hst
  rw [← e] at h1
  have h2 : game u C (s • D + t • D') = sc v a (cj u * (s • D + t • D') * (cj u)ᴴ) - d / 2 := by rw [game, hsv]
  have h3 : ∀ Δ, game u C Δ = sc v a (cj u * Δ * (cj u)ᴴ) - d / 2 := fun Δ => by rw [game, hsv]
  rw [h2, h3, h3]
  have ht' : t = 1 - s := by linarith
  subst ht'
  simp only [smul_eq_mul] at h1 ⊢
  have h4 : s * sc v a (cj u * D * (cj u)ᴴ) + (1 - s) * sc v a (cj u * D' * (cj u)ᴴ)
      ≤ sc v a (cj u * (s • D + (1 - s) • D') * (cj u)ᴴ) := h1
  linarith

theorem game_usc (u : UMat d) {C : Matrix (Vx d) (Vx d) ℂ} (hC : C ∈ fullSet d)
    {K : Set (Matrix (Vx d) (Vx d) ℂ)} (hKf : K ⊆ fullSet d) : UpperSemicontinuousOn (game u C) K := by
  obtain ⟨μ, _, v, a, hv, -, hsv⟩ := covScore_spec hC
  have h3 : ∀ Δ, game u C Δ = sc v a (cj u * Δ * (cj u)ᴴ) - d / 2 := fun Δ => by rw [game, hsv]
  rw [upperSemicontinuousOn_iff]
  intro D hD
  rw [upperSemicontinuousWithinAt_iff]
  intro y hy
  rw [h3] at hy
  have h1 : sc v a (cj u * D * (cj u)ᴴ) < y + d / 2 := by linarith
  have h2 := upperSemicontinuousWithinAt_iff.1 (upperSemicontinuousOn_iff.1
    (score_usc (R := fun i => Rm (v i)) hv.pos) (cj u * D * (cj u)ᴴ)
      ((hKf hD).1.mul_mul_conjTranspose_same (cj u))) (y + d / 2) h1
  have hcont : Continuous fun Δ : Matrix (Vx d) (Vx d) ℂ => cj u * Δ * (cj u)ᴴ :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have ht : Tendsto (fun Δ : Matrix (Vx d) (Vx d) ℂ => cj u * Δ * (cj u)ᴴ) (𝓝[K] D)
      (𝓝[{Δ : Matrix (Vx d) (Vx d) ℂ | Δ.PosSemidef}] (cj u * D * (cj u)ᴴ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto D).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun Δ hΔ => (hKf hΔ).1.mul_mul_conjTranspose_same (cj u)⟩
  refine (ht.eventually h2).mono fun Δ h4 => ?_
  rw [h3]
  have h5 : sc v a (cj u * Δ * (cj u)ᴴ) < y + d / 2 := h4
  linarith

/-- **The unbeaten list.**  There is a quiet list `x` with `m_x(u D) ≤ 1/2` for all quiet lists `D`. -/
theorem exists_quiet_winner {S : Type} [Fintype S] (g : S → UMat d) {α : ℝ} (hα : 0 ≤ α) {u : UMat d}
    (hu : u * u = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Mat d) (a : ι → ℝ), IsOrth x a ∧ Good g α x ∧
      ∀ {μ : Type} [Fintype μ] (D : μ → Mat d), Good g α D → sc x a (cov (lconj u D)) ≤ d / 2 := by
  have hsub : covSet g α ⊆ fullSet d := fun C hC => hC.1
  obtain ⟨C, hC, hwin⟩ := exists_unbeaten (covSet_convex g α) (covSet_compact g α) (covSet_nonempty g hα)
    (f := game u) (fun C hC D hD => game_fair hu hC.1 hD.1)
    (fun C hC => game_concave u hC.1 (covSet_convex g α) hsub) fun C hC => game_usc u hC.1 hsub
  obtain ⟨ι, _, x, a, hx, hxC, hsx⟩ := covScore_spec hC.1
  refine ⟨ι, inferInstance, x, a, hx, (good_iff hα).2 (by rw [hxC]; exact hC), fun {μ} _ D hD => ?_⟩
  have h1 := hwin (cov D) ((good_iff hα).1 hD)
  rw [game, hsx, ← cov_lconj] at h1
  linarith

namespace HotelRooms

variable {S : Type} [Fintype S] {n N : ℕ} {K C ε : ℝ} (R : HotelRooms S d n N K C ε)

/-- A quiet list that `σ V(X)` does not beat. -/
theorem exists_winner_view {η α : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (hn : 2 ≤ n) (hN : 0 < N)
    (hε : 0 ≤ ε) (hα : 0 ≤ α) (hKn : 100 * K ≤ n * η)
    (hnum : 100 * ε / (n * η) + 2 * (450 + 5 * Fintype.card S) * ε ^ 2 ≤ α ^ 2) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Mat d) (a : ι → ℝ), IsOrth x a ∧ energy R.g x ≤ α ∧
      sc x a (cov (lconj R.u (R.view η x))) ≤ d / 2 := by
  obtain ⟨ι, _, x, a, hx, hG, hwin⟩ := exists_quiet_winner R.g hα R.u_sq
  refine ⟨ι, inferInstance, x, a, hx, hG.2.2, hwin _ ⟨R.lsym_view h0 h1 hx.full hx.symm,
    R.full_view h0 h1 hn hN hx.full hx.symm, ?_⟩⟩
  refine Real.sqrt_le_iff.2 ⟨hα, (R.esq_view_le h0 h1 hn hx.full hx.symm hε).trans ?_⟩
  have h2 : esq R.g x ≤ α ^ 2 := by
    rw [← energy_sq]; exact pow_le_pow_left₀ (energy_nonneg _ _) hG.2.2 2
  have h3 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h4 : 0 < n * η := mul_pos h3 h0
  have h5 : 50 * (K * esq R.g x + ε) / (n * η) = 100 * K / (n * η) * (esq R.g x / 2) + 100 * ε / (n * η) / 2 := by
    ring
  have h6 : 100 * K / (n * η) * (esq R.g x / 2) ≤ 1 * (esq R.g x / 2) :=
    mul_le_mul_of_nonneg_right ((div_le_one h4).2 hKn) (div_nonneg (esq_nonneg _ _) zero_le_two)
  rw [h5]
  linarith

end HotelRooms

end

end GroupApproximation.TwoTapes.Hotel
