import GroupApproximation.PerfectOrGuessing.Compress
import GroupApproximation.PerfectOrGuessing.Families
import GroupApproximation.TwoTapes.Recover

/-!
# If `rho c` is close to the identity, then `c` moves nothing

Let `V` be a contraction whose sum of squares is at most `D`.  If `rho c` is close to the projection `P`, then the
matrices `S c` and `S 1` nearly agree on `U* V` (`Level.moved_le`).  So a lower bound for the difference on `U* V` gives
a lower bound for the distance from `rho c` to `P`.  With the files `Families` and `Compress` this gives a criterion for
hyperlinearity in terms of the matrices `u i`, `s a i` and `V i` alone: `isHyperlinear_of_families`.
-/

namespace GroupApproximation.PerfectOrGuessing

open Matrix TwoTapes Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

section Inner

variable {k m h : Type*} [Fintype k] [Fintype m] [Fintype h]

theorem fsq_mul_eq_ip (Z : Matrix k m ℂ) (y : Matrix m h ℂ) : fsq (Z * y) = ip (y * yᴴ) (Zᴴ * Z) := by
  rw [fsq_eq_ip, ip_mul_left, ip_mul_right, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem ip_small {A B : Matrix k m ℂ} {D η : ℝ} (hD : 0 ≤ D) (hη : 0 ≤ η) (hA : fsq A ≤ D) (hB : fsq B ≤ η * D) :
    ip A B ≤ √η * D := by
  calc ip A B ≤ √(fsq A) * √(fsq B) := ip_le A B
    _ ≤ √D * √(η * D) :=
      mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = √η * (√D * √D) := by
      rw [Real.sqrt_mul hη]
      ring
    _ = √η * D := by rw [Real.mul_self_sqrt hD]

end Inner

variable {G : Type*} [Group G]

section OneLevel

variable {E : Finset G} {ν : Type} [Fintype ν] [DecidableEq ν] {D ε θ₀ : ℝ} {U : Matrix ν ν ℂ} {S : G → Matrix ν ν ℂ}
  {μ : ν → ℝ} {θ : ℝ}

/-- Below the level `u` is small. -/
theorem Level.norm_low (A : Level E D ε θ₀ U S μ θ) (hθ : 0 < θ₀) :
    ‖(1 - above μ θ) * Uᴴ‖ ^ 2 ≤ 2 * θ₀ := by
  have hps : (above μ θ)ᴴ = above μ θ := above_star μ θ
  have hθ0 : 0 ≤ θ := hθ.le.trans A.low
  have h1 : (1 - above μ θ) * Uᴴ = (U * (1 - above μ θ))ᴴ := by
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hps]
  have h2 : (U * (1 - above μ θ))ᴴ * (U * (1 - above μ θ)) = diagonal fun j => if θ < μ j then 0 else (μ j : ℂ) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, A.gram, conjTranspose_sub, conjTranspose_one, hps,
      above, ← diagonal_one, diagonal_sub, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases h : θ < μ j <;> simp [h]
  rw [h1, l2_opNorm_conjTranspose, sq, ← l2_opNorm_conjTranspose_mul_self, h2, l2_opNorm_diagonal]
  refine le_trans ((pi_norm_le_iff_of_nonneg hθ0).2 fun j => ?_) A.high
  show ‖if θ < μ j then (0 : ℂ) else (μ j : ℂ)‖ ≤ θ
  by_cases h : θ < μ j
  · rw [if_pos h, norm_zero]
    exact hθ0
  · rw [if_neg h, Complex.norm_real, Real.norm_of_nonneg (A.nonneg j)]
    exact not_lt.1 h

/-- **If `rho c` is close to the projection, then `S c` and `S 1` nearly agree on `U* V`.** -/
theorem Level.moved_le (A : Level E D ε θ₀ U S μ θ) (h1 : (1 : G) ∈ E) {c : G} (hc : c ∈ E) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hθ : 0 < θ₀) (hU : ‖U‖ ≤ 1) {V : Matrix ν ν ℂ} (hV : ‖V‖ ≤ 1) (hVD : fsq V ≤ D) {κ : ℝ} (hκ : 0 ≤ κ)
    (hρ : fsq (rho (above μ θ) S c - above μ θ) ≤ κ * D) :
    fsq ((S c - S 1) * (Uᴴ * V)) ≤ (16 * θ₀ + 4 * √κ + 12 * √ε) * D := by
  have hps : (above μ θ)ᴴ = above μ θ := above_star μ θ
  have hU' : ‖Uᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  obtain ⟨y, hy⟩ : ∃ y, y = Uᴴ * V := ⟨_, rfl⟩
  have hyn : ‖y‖ ≤ 1 := by
    rw [hy]
    exact (norm_mul_le _ _).trans (mul_le_one₀ hU' (norm_nonneg _) hV)
  have hyD : fsq y ≤ D := by
    have h2 := fsq_norm_mul_le hU' V
    rw [one_pow, one_mul, ← hy] at h2
    exact h2.trans hVD
  have hself : ∀ z : Matrix ν ν ℂ, ‖z‖ ≤ 1 → fsq z ≤ D → fsq (z * zᴴ) ≤ D := by
    intro z hz hzD
    have h2 := fsq_norm_mul_le hz zᴴ
    rw [one_pow, one_mul, fsq_conjTranspose] at h2
    exact h2.trans hzD
  -- the part above the level
  have hup : fsq ((S c - S 1) * above μ θ * y) ≤ (2 * √ε + 2 * √κ) * D := by
    have hrs : (rho (above μ θ) S c)ᴴ = above μ θ * ((S 1)ᴴ * S c) * above μ θ := by
      rw [rho, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, hps]
      simp only [Matrix.mul_assoc]
    have h2 : ((S c - S 1) * above μ θ)ᴴ * ((S c - S 1) * above μ θ)
        = (above μ θ * (star (S c) * S c) * above μ θ - above μ θ)
          + (above μ θ * (star (S 1) * S 1) * above μ θ - above μ θ)
          + -(rho (above μ θ) S c - above μ θ) + (-(rho (above μ θ) S c - above μ θ))ᴴ := by
      rw [conjTranspose_neg, conjTranspose_sub, hrs, hps, conjTranspose_mul, conjTranspose_sub, hps, rho,
        star_eq_conjTranspose, star_eq_conjTranspose]
      noncomm_ring
    have hK := hself y hyn hyD
    have b1 := ip_small hD hε hK (A.inner c hc)
    have b2 := ip_small hD hε hK (A.inner 1 h1)
    have b3 := ip_small hD hκ hK ((fsq_neg (rho (above μ θ) S c - above μ θ)).trans_le hρ)
    have b4 := ip_small hD hκ hK
      (((fsq_conjTranspose (-(rho (above μ θ) S c - above μ θ))).trans (fsq_neg _)).trans_le hρ)
    rw [fsq_mul_eq_ip, h2, ip_add_right, ip_add_right, ip_add_right]
    linarith
  -- the part below the level
  have hlow : ∀ a ∈ E, fsq (S a * (1 - above μ θ) * Uᴴ * V) ≤ (√ε + 2 * θ₀) * D := by
    intro a ha
    have hqs : (1 - above μ θ)ᴴ = 1 - above μ θ := by rw [conjTranspose_sub, conjTranspose_one, hps]
    have h2 : (S a * (1 - above μ θ) * Uᴴ)ᴴ * (S a * (1 - above μ θ) * Uᴴ)
        = (U * (1 - above μ θ) * (star (S a) * S a) * (1 - above μ θ) * star U - U * (1 - above μ θ) * star U)
          + U * (1 - above μ θ) * Uᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hqs, star_eq_conjTranspose,
        star_eq_conjTranspose, sub_add_cancel]
      simp only [Matrix.mul_assoc]
    have h3 : ((1 - above μ θ) * Uᴴ)ᴴ * ((1 - above μ θ) * Uᴴ) = U * (1 - above μ θ) * Uᴴ := by
      have h4 : (1 - above μ θ) * (1 - above μ θ) = 1 - above μ θ := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, above_mul_self, sub_self, sub_zero]
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hqs]
      calc U * (1 - above μ θ) * ((1 - above μ θ) * Uᴴ) = U * ((1 - above μ θ) * (1 - above μ θ)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (1 - above μ θ) * Uᴴ := by rw [h4]
    have b1 := ip_small hD hε (hself V hV hVD) (A.outer a ha)
    have b2 : ip (V * Vᴴ) (U * (1 - above μ θ) * Uᴴ) ≤ 2 * θ₀ * D := by
      rw [← h3, ← fsq_mul_eq_ip]
      exact (frobSq_mul_le_left ((1 - above μ θ) * Uᴴ) V).trans
        (mul_le_mul (A.norm_low hθ) hVD (fsq_nonneg V) (by positivity))
    rw [fsq_mul_eq_ip, h2, ip_add_right]
    linarith
  have h2 : (S c - S 1) * (Uᴴ * V) = (S c - S 1) * above μ θ * y
      + (S c * (1 - above μ θ) * Uᴴ * V - S 1 * (1 - above μ θ) * Uᴴ * V) := by
    rw [hy]
    noncomm_ring
  have c1 := fsq_add_le ((S c - S 1) * above μ θ * y) (S c * (1 - above μ θ) * Uᴴ * V - S 1 * (1 - above μ θ) * Uᴴ * V)
  have c2 := fsq_sub_le (S c * (1 - above μ θ) * Uᴴ * V) (S 1 * (1 - above μ θ) * Uᴴ * V)
  have c3 := hlow c hc
  have c4 := hlow 1 h1
  rw [h2]
  linarith

end OneLevel

/-- **A criterion for hyperlinearity.**  For every finite set `E` let there be a family as in the file `Families` and
contractions `V i` such that no `c ≠ 1` in `E` is invisible on `(u i)* V i`, with a bound `τ` that does not depend on
`E`.  Then the group is hyperlinear. -/
theorem isHyperlinear_of_families {τ : ℝ} (hτ : 0 < τ)
    (H : ∀ E : Finset G, 1 ∈ E → ∃ (n : ℕ → Type) (_ : ∀ i, Fintype (n i)) (_ : ∀ i, DecidableEq (n i)) (D : ℕ → ℕ)
      (Q : ℝ) (u : ∀ i, Matrix (n i) (n i) ℂ) (s : G → ∀ i, Matrix (n i) (n i) ℂ) (V : ∀ i, Matrix (n i) (n i) ℂ),
      Family E n D Q u s ∧ (∀ i, ‖V i‖ ≤ 1) ∧ (∀ i, fsq (V i) ≤ D i) ∧
        ∀ c ∈ E, c ≠ 1 → ∀ᶠ i in atTop, τ * D i ≤ fsq ((s c i - s 1 i) * ((u i)ᴴ * V i))) : IsHyperlinear G := by
  refine isHyperlinear_of_almost (κ := (τ / 16) ^ 2) (θ₀ := τ / 64) (by positivity) (by positivity) fun E h1 => ?_
  obtain ⟨n, _, _, D, Q, u, s, V, HF, hVn, hVD, hsep⟩ := H E h1
  have hQ : 0 ≤ Q := (norm_nonneg _).trans (HF.norm_s 1 0)
  refine ⟨Q ^ 2, fun ε hε => ?_⟩
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = min ε ((τ / 48) ^ 2) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by
    rw [hε₁]
    exact lt_min hε (by positivity)
  have hε₁ε : ε₁ ≤ ε := hε₁.trans_le (min_le_left _ _)
  have hroot : √ε₁ ≤ τ / 48 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ τ / 48)]
    exact Real.sqrt_le_sqrt (hε₁.trans_le (min_le_right _ _))
  have hsep' : ∀ᶠ i in atTop, ∀ c ∈ E, c ≠ 1 → τ * D i ≤ fsq ((s c i - s 1 i) * ((u i)ᴴ * V i)) := by
    refine (eventually_all_finset E).2 fun c hc => ?_
    by_cases hc1 : c = 1
    · exact Eventually.of_forall fun i h => absurd hc1 h
    · exact (hsep c hc hc1).mono fun i h _ => h
  obtain ⟨i, ⟨W, μ, θ, L⟩, hi⟩ :=
    ((HF.exists_level h1 (by positivity : 0 < τ / 64) hε₁0).and hsep').exists
  have hDpos : (0 : ℝ) < D i := Nat.cast_pos.2 (HF.pos i)
  have hWn : ‖(W : Matrix (n i) (n i) ℂ)‖ ≤ 1 := norm_unitary_le W.2
  have hWW : (W : Matrix (n i) (n i) ℂ) * (W : Matrix (n i) (n i) ℂ)ᴴ = 1 := TwoTapes.Lamps.unit_right W
  have hSn : ∀ a, ‖s a i * (W : Matrix (n i) (n i) ℂ)‖ ≤ Q := fun a =>
    (norm_mul_le _ _).trans ((mul_le_mul (HF.norm_s a i) hWn (norm_nonneg _) hQ).trans_eq (mul_one Q))
  have hUn : ‖u i * (W : Matrix (n i) (n i) ℂ)‖ ≤ 1 :=
    (norm_mul_le _ _).trans (mul_le_one₀ (HF.norm_u i) (norm_nonneg _) hWn)
  refine ⟨n i, inferInstance, inferInstance, D i, μ, θ,
    rho (above μ θ) (fun a => s a i * (W : Matrix (n i) (n i) ℂ)), HF.pos i, L.low, L.nonneg, L.sum_le, fun g => ?_,
    fun g => ?_, fun g hg h hh hgh => ?_, fun g hg => ?_, fun c hc hc1 => ?_⟩
  · rw [rho]
    simp only [← Matrix.mul_assoc, above_mul_self]
    simp only [Matrix.mul_assoc, above_mul_self]
  · have hp := norm_above_le μ θ
    have h2 : ‖star (s g i * (W : Matrix (n i) (n i) ℂ)) * (s 1 i * (W : Matrix (n i) (n i) ℂ))‖ ≤ Q ^ 2 := by
      refine (norm_mul_le _ _).trans ?_
      rw [star_eq_conjTranspose, l2_opNorm_conjTranspose, sq]
      exact mul_le_mul (hSn g) (hSn 1) (norm_nonneg _) hQ
    have hQ2 : 0 ≤ Q ^ 2 := sq_nonneg Q
    rw [rho]
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hp h2 (norm_nonneg _)
      zero_le_one)) hp (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [one_mul, mul_one]
  · exact (L.mul g hg h hh hgh).trans (mul_le_mul_of_nonneg_right hε₁ε hDpos.le)
  · exact (L.unit g hg).trans (mul_le_mul_of_nonneg_right hε₁ε hDpos.le)
  · by_contra hlt
    have h2 : fsq ((s c i * (W : Matrix (n i) (n i) ℂ) - s 1 i * (W : Matrix (n i) (n i) ℂ))
        * ((u i * (W : Matrix (n i) (n i) ℂ))ᴴ * V i))
        ≤ (16 * (τ / 64) + 4 * √((τ / 16) ^ 2) + 12 * √ε₁) * D i :=
      L.moved_le h1 hc hDpos.le hε₁0.le (by positivity) hUn (hVn i) (hVD i)
      (by positivity : 0 ≤ (τ / 16) ^ 2) (not_le.1 hlt).le
    have h3 : (s c i * (W : Matrix (n i) (n i) ℂ) - s 1 i * (W : Matrix (n i) (n i) ℂ))
        * ((u i * (W : Matrix (n i) (n i) ℂ))ᴴ * V i) = (s c i - s 1 i) * ((u i)ᴴ * V i) := by
      rw [conjTranspose_mul, ← Matrix.sub_mul]
      calc (s c i - s 1 i) * (W : Matrix (n i) (n i) ℂ) * ((W : Matrix (n i) (n i) ℂ)ᴴ * (u i)ᴴ * V i)
          = (s c i - s 1 i) * ((W : Matrix (n i) (n i) ℂ) * (W : Matrix (n i) (n i) ℂ)ᴴ) * ((u i)ᴴ * V i) := by
            simp only [Matrix.mul_assoc]
        _ = (s c i - s 1 i) * ((u i)ᴴ * V i) := by rw [hWW, Matrix.mul_one]
    rw [h3, Real.sqrt_sq (by positivity : 0 ≤ τ / 16)] at h2
    have h4 := hi c hc hc1
    have h5 : (16 * (τ / 64) + 4 * (τ / 16) + 12 * √ε₁) * D i ≤ 3 / 4 * τ * D i :=
      mul_le_mul_of_nonneg_right (by linarith) hDpos.le
    have h6 : 0 < τ * D i := mul_pos hτ hDpos
    linarith

end

end GroupApproximation.PerfectOrGuessing
