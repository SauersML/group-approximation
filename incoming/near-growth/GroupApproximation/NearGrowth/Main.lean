import GroupApproximation.NearGrowth.Growth

/-!
# A near action can grow faster than its group

**Question 8.B.1** of Y. Cornulier, *Near actions*, arXiv:1901.05065v1 (p. 105): "Consider a
finitely generated group Γ and a near G-set X of finite type. Is the growth of the near G-set X
asymptotically bounded above by the growth of Γ?"

The answer is no, for Grigorchuk's group.

* `exists_fast_nearAction`: for each function `h` that tends to infinity, Grigorchuk's group has a
  near action of finite type all of whose growth functions are at least `exp (r / h r)` for large
  `r`.
* `growth_le_exp` (in `Group.lean`): the growth of the group itself is asymptotically bounded above
  by `exp (n ^ (4 / 5))`. Grigorchuk proved that the growth is subexponential; this bound is a weak
  form of a theorem of Bartholdi and of Muchnik and Pak.
* `exists_nearAction_not_le_exp_four_fifths`: Grigorchuk's group has a near action of finite type
  none of whose growth functions is asymptotically bounded above by `exp (n ^ (4 / 5))`.
* `not_nearActionsGrowAtMostLikeGroup`, `not_question8B1`: so the growth of the near action is not
  bounded above by the growth of the group.

What was known: the paper shows that the answer is yes if the group is virtually abelian or has
exponential growth. The graph with four ends that the construction uses is due to Vorobets
(arXiv:1112.4574) and is studied by Bartholdi, Nekrashevych and Zheng (arXiv:2205.01792).

We found no earlier answer to the question. No human expert has reviewed this.
-/

open Filter

namespace NearGrowth

/-! ## The choice of the tile sizes -/

/-- If `h` tends to infinity, there are tile sizes that tend to infinity so slowly that
`4 ^ ν r ≤ h r` for all large `r`. -/
theorem exists_tile_sizes {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) :
    ∃ ν : ℕ → ℕ, (∀ j, 1 ≤ ν j) ∧ Monotone ν ∧ Tendsto ν atTop atTop ∧
      ∀ᶠ r in atTop, (4 : ℝ) ^ ν r ≤ h r := by
  classical
  have hP : ∀ n : ℕ, ∃ i₀, ∀ r, i₀ ≤ r → (4 : ℝ) ^ n ≤ h r := fun n ↦
    eventually_atTop.1 (hh.eventually_ge_atTop ((4 : ℝ) ^ n))
  have key : ∀ n i : ℕ, n ≤ i → (∀ r, i ≤ r → (4 : ℝ) ^ n ≤ h r) →
      n ≤ Nat.findGreatest (fun n ↦ ∀ r, i ≤ r → (4 : ℝ) ^ n ≤ h r) i := fun _ _ h1 h2 ↦
    Nat.le_findGreatest h1 h2
  refine ⟨fun i ↦ max 1 (Nat.findGreatest (fun n ↦ ∀ r, i ≤ r → (4 : ℝ) ^ n ≤ h r) i),
    fun j ↦ le_max_left _ _, fun i j hij ↦ ?_, ?_, ?_⟩
  · exact max_le_max le_rfl
      (Nat.findGreatest_mono (fun n hn r hr ↦ hn r (hij.trans hr)) hij)
  · refine tendsto_atTop.2 fun n ↦ ?_
    obtain ⟨i₀, hi₀⟩ := hP n
    filter_upwards [eventually_ge_atTop i₀, eventually_ge_atTop n] with i h1 h2
    exact (key n i h2 fun r hr ↦ hi₀ r (h1.trans hr)).trans (le_max_right _ _)
  · obtain ⟨i₀, hi₀⟩ := hP 1
    filter_upwards [eventually_ge_atTop i₀, eventually_ge_atTop 1] with i h1 h2
    have h3 : ∀ r, i ≤ r → (4 : ℝ) ^ 1 ≤ h r := fun r hr ↦ hi₀ r (h1.trans hr)
    have h4 := Nat.findGreatest_spec (P := fun n ↦ ∀ r, i ≤ r → (4 : ℝ) ^ n ≤ h r) h2 h3
    have h5 := key 1 i h2 h3
    change (4 : ℝ) ^ max 1 (Nat.findGreatest (fun n ↦ ∀ r, i ≤ r → (4 : ℝ) ^ n ≤ h r) i) ≤ h i
    rw [max_eq_right h5]
    exact h4 i le_rfl

theorem exp_natCast_le (j : ℕ) : Real.exp (j : ℝ) ≤ 3 ^ j := by
  have h : Real.exp (j : ℝ) = Real.exp 1 ^ j := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [h]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_nonneg 1) (by linarith) j

/-! ## The theorem -/

/-- For each function `h` that tends to infinity, Grigorchuk's group has a near action of finite
type all of whose growth functions `f` satisfy `exp (r / h r) ≤ f r` for all large `r`. -/
theorem exists_fast_nearAction (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) :
    ∃ (X : Type) (α : NearAction grigorchukGroup X), IsFiniteType α ∧
      (∃ f, IsGrowthFunction α f) ∧
      ∀ f, IsGrowthFunction α f → ∀ᶠ r : ℕ in atTop, Real.exp ((r : ℝ) / h r) ≤ f r := by
  have hh' : Tendsto (fun r : ℕ ↦ min (h r) (r : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [hh.eventually_ge_atTop M,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop M] with r h1 h2
    exact le_min h1 h2
  obtain ⟨ν, hν, hmono, hlim, hsize⟩ := exists_tile_sizes hh'
  obtain ⟨α, hα, f₀, hf₀, hgrow⟩ := exists_nearAction_growth hν hmono hlim
  refine ⟨Space ν, α, hα, ⟨f₀, hf₀⟩, fun f hf ↦ ?_⟩
  obtain ⟨K, c, hKc⟩ := hf₀.exists_le hf
  filter_upwards [hsize, hlim.eventually_ge_atTop (4 * K), eventually_ge_atTop (2 * c),
    eventually_ge_atTop 2] with r h1 h2 h3 h4
  -- `x = 2 ^ ν r` satisfies `4 K ≤ x` and `x ^ 2 ≤ r`, `x ^ 2 ≤ h r`; we take `j = r / x ^ 2 + 1`.
  obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ ν r := ⟨_, rfl⟩
  have hx4 : (4 : ℝ) ^ ν r = ((x * x : ℕ) : ℝ) := by
    rw [hx, ← mul_pow]
    norm_num
  rw [hx4] at h1
  have hxr : x * x ≤ r := by exact_mod_cast h1.trans (min_le_right _ _)
  have hxh : ((x * x : ℕ) : ℝ) ≤ h r := h1.trans (min_le_left _ _)
  have hx2 : 2 ≤ x := by
    rw [hx]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ ν r := Nat.pow_le_pow_right (by norm_num) (hν r)
  have hKx : 4 * K ≤ x := by
    rw [hx]
    exact h2.trans Nat.lt_two_pow_self.le
  have hxx : 0 < x * x := Nat.mul_pos (by omega) (by omega)
  obtain ⟨q, hq⟩ : ∃ q, q = r / (x * x) := ⟨_, rfl⟩
  have hq1 : q * (x * x) ≤ r := by rw [hq]; exact Nat.div_mul_le_self r _
  have hq2 : r < (q + 1) * (x * x) := by
    have h5 := Nat.div_add_mod r (x * x)
    have h6 := Nat.mod_lt r hxx
    have h7 : (q + 1) * (x * x) = x * x * q + x * x := by ring
    rw [← hq] at h5
    omega
  have hqr : q + 1 ≤ r := by
    have h5 : 4 ≤ x * x := Nat.mul_le_mul hx2 hx2
    have h6 : q * 4 ≤ q * (x * x) := Nat.mul_le_mul_left q h5
    omega
  have hsum : ∑ i ∈ Finset.range (q + 1), 2 ^ ν i ≤ (q + 1) * x := by
    have h5 : ∀ i ∈ Finset.range (q + 1), 2 ^ ν i ≤ x := by
      intro i hi
      rw [hx]
      have h6 : i < q + 1 := Finset.mem_range.1 hi
      exact Nat.pow_le_pow_right (by norm_num) (hmono (by omega))
    have h6 := Finset.sum_le_card_nsmul _ _ _ h5
    rwa [Finset.card_range, smul_eq_mul] at h6
  have hdist : K * (∑ i ∈ Finset.range (q + 1), 2 ^ ν i) + c ≤ r := by
    have h5 : K * (∑ i ∈ Finset.range (q + 1), 2 ^ ν i) ≤ K * ((q + 1) * x) :=
      Nat.mul_le_mul_left K hsum
    have h6 : 4 * K * (q * x) ≤ x * (q * x) := Nat.mul_le_mul_right _ hKx
    have h7 : 4 * K * x ≤ x * x := Nat.mul_le_mul_right _ hKx
    have h8 : x * (q * x) = q * (x * x) := by ring
    have h9 : 4 * (K * ((q + 1) * x)) = 4 * K * (q * x) + 4 * K * x := by ring
    omega
  have hexp : (r : ℝ) / h r ≤ ((q + 1 : ℕ) : ℝ) := by
    have h5 : (0 : ℝ) < ((x * x : ℕ) : ℝ) := Nat.cast_pos.2 hxx
    refine (div_le_div_of_nonneg_left (Nat.cast_nonneg r) h5 hxh).trans ?_
    rw [div_le_iff₀ h5]
    exact_mod_cast hq2.le
  calc Real.exp ((r : ℝ) / h r) ≤ Real.exp ((q + 1 : ℕ) : ℝ) := Real.exp_le_exp.2 hexp
    _ ≤ 3 ^ (q + 1) := exp_natCast_le _
    _ ≤ f₀ (∑ i ∈ Finset.range (q + 1), 2 ^ ν i) := hgrow _
    _ ≤ f (K * (∑ i ∈ Finset.range (q + 1), 2 ^ ν i) + c) := hKc _
    _ ≤ f r := hf.monotone hdist

/-! ## The answer to the question -/

theorem AsympLE.trans {f g e : ℕ → ℝ} (he : Monotone e) (h0 : ∀ n, 0 ≤ e n) (hfg : AsympLE f g)
    (hge : AsympLE g e) : AsympLE f e := by
  obtain ⟨C, hC, h1⟩ := hfg
  obtain ⟨D, hD, h2⟩ := hge
  refine ⟨C * D + C, by omega, fun n ↦ ?_⟩
  have h3 : D * (C * n) ≤ (C * D + C) * n := by
    have h : (C * D + C) * n = D * (C * n) + C * n := by ring
    omega
  have h4 : e (D * (C * n)) ≤ e ((C * D + C) * n) := he h3
  have h5 := h0 ((C * D + C) * n)
  have hC' : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hD' : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h6 : (C : ℝ) * g (C * n) ≤ C * (D * e ((C * D + C) * n) + D) := by
    refine mul_le_mul_of_nonneg_left ((h2 (C * n)).trans ?_) hC'
    have := mul_le_mul_of_nonneg_left h4 hD'
    linarith
  have h7 : 0 ≤ (C : ℝ) * e ((C * D + C) * n) := mul_nonneg hC' h5
  have h8 := h1 n
  push_cast
  linarith

/-- If `exp (r / log r) ≤ f r` for all large `r`, then `f` is not asymptotically bounded above by
`exp (n ^ β)`, for any `β` with `0 < β < 1`. -/
theorem not_asympLE_exp {f : ℕ → ℝ}
    (hf : ∀ᶠ r : ℕ in atTop, Real.exp ((r : ℝ) / Real.log r) ≤ f r) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) : ¬ AsympLE f fun n ↦ Real.exp ((n : ℝ) ^ β) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (1 - β) / 2 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have hγlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop hγ0).def one_pos)
  obtain ⟨r, h1, h2, h3, h4⟩ := (hf.and (hlog.and ((hγlim.eventually_ge_atTop
    (Real.log (2 * C) + (C : ℝ) ^ β + 1)).and (eventually_ge_atTop 2)))).exists
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast h4
  have hr0 : (0 : ℝ) < r := by linarith
  have hlogpos : 0 < Real.log r := Real.log_pos (by linarith)
  have hle : Real.log r ≤ (r : ℝ) ^ γ := by
    have h5 : ‖Real.log (r : ℝ)‖ ≤ 1 * ‖(r : ℝ) ^ γ‖ := h2
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)] at h5
    exact (Real.le_norm_self _).trans h5
  have hy : 1 ≤ (r : ℝ) ^ β := Real.one_le_rpow (by linarith) hβ0.le
  -- the lower bound for the exponent
  have hlow : (r : ℝ) ^ β * (r : ℝ) ^ γ ≤ (r : ℝ) / Real.log r := by
    have h5 : (r : ℝ) = (r : ℝ) ^ β * (r : ℝ) ^ γ * (r : ℝ) ^ γ := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
      have h6 : β + γ + γ = 1 := by rw [hγ]; ring
      rw [h6, Real.rpow_one]
    rw [le_div_iff₀ hlogpos]
    calc (r : ℝ) ^ β * (r : ℝ) ^ γ * Real.log r ≤ (r : ℝ) ^ β * (r : ℝ) ^ γ * (r : ℝ) ^ γ :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = r := h5.symm
  -- the upper bound for the exponent
  have hup : (r : ℝ) / Real.log r ≤ Real.log (2 * C) + (C : ℝ) ^ β * (r : ℝ) ^ β := by
    have h5 : ((C * r : ℕ) : ℝ) ^ β = (C : ℝ) ^ β * (r : ℝ) ^ β := by
      rw [Nat.cast_mul, Real.mul_rpow hC0 hr0.le]
    have h6 : f r ≤ C * Real.exp (((C * r : ℕ) : ℝ) ^ β) + C := h r
    rw [h5] at h6
    have ht : 0 ≤ (C : ℝ) ^ β * (r : ℝ) ^ β :=
      mul_nonneg (Real.rpow_nonneg hC0 _) (Real.rpow_nonneg hr0.le _)
    generalize (C : ℝ) ^ β * (r : ℝ) ^ β = t at h6 ht ⊢
    have h7 : (C : ℝ) ≤ C * Real.exp t := le_mul_of_one_le_right hC0 (Real.one_le_exp ht)
    have h8 : Real.exp ((r : ℝ) / Real.log r) ≤ 2 * C * Real.exp t := by linarith
    have h9 := Real.log_le_log (Real.exp_pos _) h8
    have h10 : (0 : ℝ) < 2 * C := by linarith
    rwa [Real.log_exp, Real.log_mul h10.ne' (Real.exp_pos t).ne', Real.log_exp] at h9
  have h5 : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have h6 : (r : ℝ) ^ β * (Real.log (2 * C) + (C : ℝ) ^ β + 1) ≤ (r : ℝ) ^ β * (r : ℝ) ^ γ :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have h7 : Real.log (2 * C) ≤ (r : ℝ) ^ β * Real.log (2 * C) := le_mul_of_one_le_left h5 hy
  have h8 : (r : ℝ) ^ β * (Real.log (2 * C) + (C : ℝ) ^ β + 1) =
      (r : ℝ) ^ β * Real.log (2 * C) + (C : ℝ) ^ β * (r : ℝ) ^ β + (r : ℝ) ^ β := by ring
  linarith

/-- Grigorchuk's group has a near action of finite type none of whose growth functions is
asymptotically bounded above by `exp (n ^ (4 / 5))`. -/
theorem exists_nearAction_not_le_exp_four_fifths :
    ∃ (X : Type) (α : NearAction grigorchukGroup X), IsFiniteType α ∧
      (∃ f, IsGrowthFunction α f) ∧ ∀ f, IsGrowthFunction α f →
        ¬ AsympLE f fun n ↦ Real.exp ((n : ℝ) ^ (4 / 5 : ℝ)) := by
  obtain ⟨X, α, hα, hex, h⟩ := exists_fast_nearAction (fun r ↦ Real.log r)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact ⟨X, α, hα, hex, fun f hf ↦ not_asympLE_exp (h f hf) (by norm_num) (by norm_num)⟩

/-- Grigorchuk's group has a near action of finite type none of whose growth functions is
asymptotically bounded above by the growth of the group. -/
theorem exists_nearAction_faster_than_group :
    ∃ (X : Type) (α : NearAction grigorchukGroup X), IsFiniteType α ∧
      (∃ f, IsGrowthFunction α f) ∧ ∀ f g, IsGrowthFunction α f →
        IsGroupGrowthFunction grigorchukGroup g → ¬ AsympLE f g := by
  obtain ⟨X, α, hα, hex, h⟩ := exists_nearAction_not_le_exp_four_fifths
  refine ⟨X, α, hα, hex, fun f g hf hg hfg ↦ h f hf ?_⟩
  refine AsympLE.trans (fun m n hmn ↦ ?_) (fun n ↦ Real.exp_nonneg _) hfg (growth_le_exp hg)
  exact Real.exp_le_exp.2
    (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.2 hmn) (by norm_num))

/-- For Grigorchuk's group the growth of near actions of finite type is not always asymptotically
bounded above by the growth of the group. -/
theorem not_nearActionsGrowAtMostLikeGroup : ¬ NearActionsGrowAtMostLikeGroup grigorchukGroup := by
  intro h
  obtain ⟨X, α, hα, ⟨f, hf⟩, h'⟩ := exists_nearAction_faster_than_group
  have hg : IsGroupGrowthFunction grigorchukGroup
      fun n ↦ ((wordBall (Set.range gen) n).ncard : ℝ) :=
    ⟨Set.range gen, Set.finite_range _, closure_range_gen, rfl⟩
  exact h' f _ hf hg (h X α hα f _ hf hg)

/-- The answer to Question 8.B.1 is no. -/
theorem not_question8B1 : ¬ Question8B1 := fun h ↦
  not_nearActionsGrowAtMostLikeGroup (h grigorchukGroup)

end NearGrowth
