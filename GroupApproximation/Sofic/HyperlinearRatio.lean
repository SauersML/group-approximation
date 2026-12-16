import GroupApproximation.Sofic.HyperlinearWeakBridge

/-!
# The ratio criterion for hyperlinearity

A group is hyperlinear as soon as every finite set has unitary models whose squared defect is
an arbitrarily small fraction of the separation `1 - |τ(u_g u_h^*)|²`, which may tend to zero.
-/

namespace GroupApproximation

open Matrix

/-- Amplifying `k` times multiplies the squared defect by at most `2k`. -/
theorem hsDistSq_amplified_le (Y : FiniteModel) {A B : Matrix Y Y ℂ}
    (hA : A ∈ Matrix.unitaryGroup Y ℂ) (hB : B ∈ Matrix.unitaryGroup Y ℂ)
    (hY : 0 < Fintype.card Y) (k : ℕ) {e : ℝ} (he : hsDistSq Y A B ≤ e)
    (he2 : e ≤ 2) :
    hsDistSq (tensorModel (doubleModel Y) k)
      (tensorPow (conjDouble A) k) (tensorPow (conjDouble B) k)
      ≤ 2 * ((k : ℝ) * e) := by
  rw [hsDistSq_conjDoubleTensorPow Y hA hB hY k]
  rw [hsDistSq_of_unitary Y hA hB hY] at he
  set z : ℂ := normTrace Y (A * Bᴴ)
  have hre : 1 - e / 2 ≤ z.re := by linarith
  have hre0 : (0 : ℝ) ≤ 1 - e / 2 := by linarith
  have hnsq : (1 - e / 2) ^ 2 ≤ Complex.normSq z := by
    have h1 : (1 - e / 2) ^ 2 ≤ z.re ^ 2 := pow_le_pow_left₀ hre0 hre 2
    have h2 : z.re ^ 2 ≤ Complex.normSq z := by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg z.im]
    exact h1.trans h2
  have hpow : ((1 - e / 2) ^ 2) ^ k ≤ (Complex.normSq z) ^ k :=
    pow_le_pow_left₀ (sq_nonneg _) hnsq k
  have hbern : 1 - (k : ℝ) * e ≤ ((1 - e / 2) ^ 2) ^ k := by
    have hb := one_add_mul_le_pow (a := -(e / 2)) (by linarith) (2 * k)
    rw [pow_mul] at hb
    have hbase : ((1 : ℝ) + -(e / 2)) = 1 - e / 2 := by ring
    have hcast : (1 : ℝ) + ((2 * k : ℕ) : ℝ) * -(e / 2) = 1 - (k : ℝ) * e := by
      push_cast
      ring
    rw [hbase, hcast] at hb
    exact hb
  linarith

/-- If `δ ≤ 1` and `1 ≤ k δ` then `(1 - δ)^k ≤ 1/2`. -/
theorem one_sub_pow_le_half {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {k : ℕ}
    (hk : 1 ≤ (k : ℝ) * δ) : (1 - δ) ^ k ≤ 1 / 2 := by
  have ha : 0 ≤ (1 - δ) ^ k := pow_nonneg (by linarith) k
  have hb : 2 ≤ (1 + δ) ^ k := by
    have h := one_add_mul_le_pow (a := δ) (by linarith) k
    linarith
  have hab : (1 - δ) ^ k * (1 + δ) ^ k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith))
      (by nlinarith [mul_nonneg h0 h0])
  have h2 : (1 - δ) ^ k * 2 ≤ (1 - δ) ^ k * (1 + δ) ^ k :=
    mul_le_mul_of_nonneg_left hb ha
  linarith

/-- **The ratio criterion.**  Models whose squared multiplicative defect is at
most `ε δ`, with separation `δ` allowed to depend on `ε`, are enough. -/
theorem isHyperlinear_of_ratio {G : Type*} [Group G]
    (hmod : ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (Y : FiniteModel) (u : G → Matrix Y Y ℂ) (δ : ℝ),
        0 < Fintype.card Y ∧ 0 < δ ∧ δ ≤ 1 ∧
        (∀ g, u g ∈ Matrix.unitaryGroup Y ℂ) ∧
        (∀ g ∈ F, ∀ h ∈ F, hsDistSq Y (u (g * h)) (u g * u h) ≤ ε * δ) ∧
        (∀ g ∈ F, ∀ h ∈ F, g ≠ h →
          Complex.normSq (normTrace Y (u g * (u h)ᴴ)) ≤ 1 - δ)) :
    IsHyperlinear G := by
  apply isHyperlinear_of_isHyperlinearWeak (delta := 1) one_pos
  intro F ε hε
  have hε₀ : 0 < min (ε / 4) 1 := lt_min (by linarith) one_pos
  obtain ⟨Y, u, δ, hY, hδ, hδ1, hu, hmul, hsep⟩ := hmod F (min (ε / 4) 1) hε₀
  set ε₀ : ℝ := min (ε / 4) 1
  have hε₀1 : ε₀ ≤ 1 := min_le_right _ _
  have hε₀ε : ε₀ ≤ ε / 4 := min_le_left _ _
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 1 ≤ (k : ℝ) * δ ∧ (k : ℝ) * δ ≤ 2 := by
    refine ⟨⌈1 / δ⌉₊, ?_, ?_⟩
    · have h := Nat.le_ceil (1 / δ)
      rwa [div_le_iff₀ hδ] at h
    · have h := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / δ)).le
      have h2 := mul_le_mul_of_nonneg_right h hδ.le
      have h3 : (1 / δ + 1) * δ = 1 + δ := by
        rw [add_mul, one_div, inv_mul_cancel₀ hδ.ne', one_mul]
      linarith
  have he2 : ε₀ * δ ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hε₀1 hδ.le
    linarith
  refine ⟨{
    carrier := tensorModel (doubleModel Y) k
    nonempty := ?_
    map := fun g ↦ tensorPow (conjDouble (u g)) k
    isUnitary := fun g ↦
      tensorPow_mem_unitaryGroup (conjDouble_mem_unitaryGroup (hu g)) k
    multiplicative := ?_
    separated := ?_ }⟩
  · rw [card_tensorModel, card_doubleModel]
    exact pow_pos (Nat.mul_pos hY hY) k
  · intro g hg h hh
    have hcomb : tensorPow (conjDouble (u g)) k * tensorPow (conjDouble (u h)) k
        = tensorPow (conjDouble (u g * u h)) k := by
      rw [← tensorPow_mul, ← conjDouble_mul]
    rw [hcomb]
    refine (hsDistSq_amplified_le Y (hu (g * h)) (Submonoid.mul_mem _ (hu g) (hu h))
      hY k (hmul g hg h hh) he2).trans ?_
    have h1 : (k : ℝ) * (ε₀ * δ) = ε₀ * ((k : ℝ) * δ) := by ring
    have h2 : ε₀ * ((k : ℝ) * δ) ≤ ε₀ * 2 := mul_le_mul_of_nonneg_left hk2 hε₀.le
    rw [h1]
    linarith
  · intro g hg h hh hne
    rw [hsDistSq_conjDoubleTensorPow Y (hu g) (hu h) hY k]
    have h1 : (Complex.normSq (normTrace Y (u g * (u h)ᴴ))) ^ k ≤ (1 - δ) ^ k :=
      pow_le_pow_left₀ (Complex.normSq_nonneg _) (hsep g hg h hh hne) k
    have h2 := one_sub_pow_le_half hδ.le hδ1 hk1
    linarith

end GroupApproximation
