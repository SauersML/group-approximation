import GroupApproximation.PerfectOrGuessing.Algebra
import GroupApproximation.PerfectOrGuessing.Cut
import GroupApproximation.TwoTapes.Lamps.Round

/-!
# The almost honest representation

For `i = 0, 1, 2, …` let `u i` be a contraction and `s a i` matrices such that the rules of the file `Algebra` hold up
to an error that is small against the number `D i` (squared sums of entries).  Then, for a good cut of the spectrum of
`(u i)* u i`, the matrices `rho P (s · i) g` respect products and are unitary on the range of `P`, up to an error
that is small against `D i`: this is `Family.exists_level`.

* `wNull`: the families that are small against `D`, a two-sided star ideal of the bounded families;
* `Family`: the assumptions;
* `Level`: the conclusion, for one `i`.
-/

namespace GroupApproximation.PerfectOrGuessing

open Matrix TwoTapes Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ### Families that are small against given numbers -/

section WNull

theorem fsq_norm_mul_le {ν : Type*} [Fintype ν] [DecidableEq ν] {C : ℝ} {A : Matrix ν ν ℂ} (hA : ‖A‖ ≤ C)
    (B : Matrix ν ν ℂ) : fsq (A * B) ≤ C ^ 2 * fsq B :=
  (frobSq_mul_le_left A B).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA 2) (fsq_nonneg B))

theorem fsq_mul_norm_le {ν : Type*} [Fintype ν] [DecidableEq ν] {C : ℝ} {B : Matrix ν ν ℂ} (hB : ‖B‖ ≤ C)
    (A : Matrix ν ν ℂ) : fsq (A * B) ≤ C ^ 2 * fsq A :=
  (frobSq_mul_le_right A B).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hB 2) (fsq_nonneg A))

variable {I : Type*} {n : I → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

/-- The bounded families of matrices whose sums of squares are small against the numbers `D i`. -/
def wNull (n : I → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (D : I → ℕ) (l : Filter I) :
    StarIdeal (BoundedFamilies n) where
  toIdeal :=
    { carrier := {x | Tendsto (fun i => fsq (x.1 i) / D i) l (𝓝 0)}
      zero_mem' := by
        show Tendsto (fun i => fsq (0 : Matrix (n i) (n i) ℂ) / D i) l (𝓝 0)
        simp only [fsq_zero, zero_div]
        exact tendsto_const_nhds
      add_mem' := by
        intro x y hx hy
        have h := (Tendsto.const_mul 2 hx).add (Tendsto.const_mul 2 hy)
        rw [mul_zero, add_zero] at h
        refine squeeze_zero (fun i => div_nonneg (fsq_nonneg _) (Nat.cast_nonneg _)) (fun i => ?_) h
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
        exact div_le_div_of_nonneg_right (fsq_add_le (x.1 i) (y.1 i)) (Nat.cast_nonneg _)
      smul_mem' := by
        rintro ⟨c, C, hC⟩ x hx
        have h := Tendsto.const_mul (C ^ 2) hx
        rw [mul_zero] at h
        refine squeeze_zero (fun i => div_nonneg (fsq_nonneg _) (Nat.cast_nonneg _)) (fun i => ?_) h
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (fsq_norm_mul_le (hC i) (x.1 i)) (Nat.cast_nonneg _) }
  isTwoSided := ⟨by
    rintro x ⟨c, C, hC⟩ hx
    have h := Tendsto.const_mul (C ^ 2) (show Tendsto (fun i => fsq (x.1 i) / D i) l (𝓝 0) from hx)
    rw [mul_zero] at h
    refine squeeze_zero (fun i => div_nonneg (fsq_nonneg _) (Nat.cast_nonneg _)) (fun i => ?_) h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (fsq_mul_norm_le (hC i) (x.1 i)) (Nat.cast_nonneg _)⟩
  star_mem := by
    intro x hx
    show Tendsto (fun i => fsq ((star x).1 i) / D i) l (𝓝 0)
    simp only [star_coord, star_eq_conjTranspose, fsq_conjTranspose]
    exact hx

variable {D : I → ℕ} {l : Filter I}

theorem proj_eq_of_tendsto {x y : BoundedFamilies n}
    (h : Tendsto (fun i => fsq (x.1 i - y.1 i) / D i) l (𝓝 0)) : (wNull n D l).proj x = (wNull n D l).proj y :=
  (wNull n D l).proj_eq_iff.2 h

/-- Two families that are equal modulo the ideal are close. -/
theorem eventually_of_proj_eq (hD : ∀ i, 0 < D i) {x y : BoundedFamilies n}
    (h : (wNull n D l).proj x = (wNull n D l).proj y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, fsq (x.1 i - y.1 i) ≤ ε * D i := by
  have h1 : Tendsto (fun i => fsq (x.1 i - y.1 i) / D i) l (𝓝 0) := (wNull n D l).proj_eq_iff.1 h
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with i hi
  exact ((div_lt_iff₀ (Nat.cast_pos.2 (hD i))).1 hi).le

/-- If `T` is close to `-X` and `X` is small, then `T` is small. -/
theorem fsq_le_of_near {ν : Type*} [Fintype ν] {T X : Matrix ν ν ℂ} {a b : ℝ} (hX : fsq X ≤ b)
    (hT : fsq (T - -X) ≤ a) : fsq T ≤ 2 * a + 2 * b := by
  have h := fsq_sub_le (T - -X) X
  have e : T - -X - X = T := by abel
  rw [e] at h
  linarith

theorem rho_proj {G : Type*} [Group G] (J : StarIdeal (BoundedFamilies n)) (P : BoundedFamilies n)
    (S : G → BoundedFamilies n) (g : G) : rho (J.proj P) (fun a => J.proj (S a)) g = J.proj (rho P S g) := by
  simp only [rho, map_mul, StarIdeal.star_proj]

end WNull

/-! ### The spectrum of `u* u` -/

/-- After a unitary change of the basis, `u* u` is diagonal. -/
theorem exists_diag_gram {ν : Type} [Fintype ν] [DecidableEq ν] (u : Matrix ν ν ℂ) (hu : ‖u‖ ≤ 1) :
    ∃ (W : unitaryGroup ν ℂ) (μ : ν → ℝ),
      (u * (W : Matrix ν ν ℂ))ᴴ * (u * (W : Matrix ν ν ℂ)) = (diagonal fun j => (μ j : ℂ)) ∧
        (∀ j, 0 ≤ μ j) ∧ (∀ j, μ j ≤ 1) ∧ ∑ j, μ j = fsq u := by
  obtain ⟨W, μ, hW⟩ := TwoTapes.Lamps.exists_diag (isHermitian_conjTranspose_mul_self u)
  obtain ⟨y, hy⟩ : ∃ y, y = u * (W : Matrix ν ν ℂ) := ⟨_, rfl⟩
  have hyy : yᴴ * y = diagonal fun i => (μ i : ℂ) := by
    rw [hy, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc uᴴ, hW, ← Matrix.mul_assoc,
      TwoTapes.Lamps.unit_left, Matrix.one_mul]
  have hent : ∀ j, μ j = ∑ i, ‖y i j‖ ^ 2 := by
    intro j
    have h1 := congrFun (congrFun hyy j) j
    rw [diagonal_apply_eq, Matrix.mul_apply] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.ofReal_re, Complex.re_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hny : ‖y‖ ≤ 1 := by
    rw [hy]
    exact (norm_mul_le _ _).trans (mul_le_one₀ hu (norm_nonneg _) (norm_unitary_le W.2))
  refine ⟨W, μ, by rw [← hy]; exact hyy, fun j => ?_, fun j => ?_, ?_⟩
  · rw [hent]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have h1 : ‖fun i => (μ i : ℂ)‖ ≤ 1 := by
      rw [← l2_opNorm_diagonal, ← hyy, l2_opNorm_conjTranspose_mul_self]
      exact mul_le_one₀ hny (norm_nonneg _) hny
    have h2 : ‖(μ j : ℂ)‖ ≤ 1 := (norm_le_pi_norm (fun i => (μ i : ℂ)) j).trans h1
    rw [Complex.norm_real] at h2
    exact (le_abs_self _).trans h2
  · rw [← fsq_mul_coiso (TwoTapes.Lamps.unit_right W) u, ← hy, fsq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hent j

/-! ### The assumptions and the conclusion -/

variable {G : Type*} [Group G]

/-- Contractions `u i` and matrices `s a i` for which the rules hold up to errors that are small against `D i`. -/
structure Family (E : Finset G) (n : ℕ → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (D : ℕ → ℕ) (Q : ℝ)
    (u : ∀ i, Matrix (n i) (n i) ℂ) (s : G → ∀ i, Matrix (n i) (n i) ℂ) : Prop where
  pos : ∀ i, 0 < D i
  norm_u : ∀ i, ‖u i‖ ≤ 1
  fsq_u : ∀ i, fsq (u i) ≤ D i
  norm_s : ∀ a i, ‖s a i‖ ≤ Q
  shift : ∀ g h k, h ∈ E → g * h ∈ E → k ∈ E → g * k ∈ E → ∀ i,
    s (g * h) i * u i * (s (g * k) i)ᴴ = s h i * u i * (s k i)ᴴ
  row : ∀ a ∈ E, Tendsto (fun i => fsq ((u i)ᴴ * ((s a i)ᴴ * s a i) * u i - (u i)ᴴ * u i) / D i) atTop (𝓝 0)
  col : ∀ a ∈ E, Tendsto (fun i => fsq (u i * ((s a i)ᴴ * s a i) * (u i)ᴴ - u i * (u i)ᴴ) / D i) atTop (𝓝 0)

/-- For one matrix `U` with `U* U = diag μ` and one level `θ`: the matrices `rho P S g`, with `P` the projection onto
the part where `μ > θ`, are nearly a unitary representation on the range of `P`. -/
structure Level (E : Finset G) {ν : Type} [Fintype ν] [DecidableEq ν] (D ε θ₀ : ℝ) (U : Matrix ν ν ℂ)
    (S : G → Matrix ν ν ℂ) (μ : ν → ℝ) (θ : ℝ) : Prop where
  low : θ₀ ≤ θ
  high : θ ≤ 2 * θ₀
  gram : Uᴴ * U = diagonal fun j => (μ j : ℂ)
  nonneg : ∀ j, 0 ≤ μ j
  sum_le : ∑ j, μ j ≤ D
  mul : ∀ g ∈ E, ∀ h ∈ E, g * h ∈ E →
    fsq (rho (above μ θ) S g * rho (above μ θ) S h - rho (above μ θ) S (g * h)) ≤ ε * D
  unit : ∀ g ∈ E, fsq (star (rho (above μ θ) S g) * rho (above μ θ) S g - above μ θ) ≤ ε * D
  inner : ∀ a ∈ E, fsq (above μ θ * (star (S a) * S a) * above μ θ - above μ θ) ≤ ε * D
  outer : ∀ a ∈ E, fsq (U * (1 - above μ θ) * (star (S a) * S a) * (1 - above μ θ) * star U
    - U * (1 - above μ θ) * star U) ≤ ε * D

variable {E : Finset G} {n : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {D : ℕ → ℕ} {Q : ℝ}
  {u : ∀ i, Matrix (n i) (n i) ℂ} {s : G → ∀ i, Matrix (n i) (n i) ℂ}

/-- **The almost honest representation.** -/
theorem Family.exists_level (H : Family E n D Q u s) (h1 : (1 : G) ∈ E) {θ₀ ε : ℝ} (hθ : 0 < θ₀) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ (W : unitaryGroup (n i) ℂ) (μ : n i → ℝ) (θ : ℝ),
      Level E (D i) ε θ₀ (u i * (W : Matrix (n i) (n i) ℂ)) (fun a => s a i * (W : Matrix (n i) (n i) ℂ)) μ θ := by
  have hQ : 0 ≤ Q := (norm_nonneg _).trans (H.norm_s 1 0)
  -- the length of the interval below the level
  obtain ⟨ε₂, hε₂, hε₂'⟩ : ∃ ε₂ : ℝ, 0 < ε₂ ∧ (Q ^ 2) ^ 2 * (θ₀⁻¹) ^ 2 * ε₂ ≤ ε / 4 := by
    have h2 : 0 < (Q ^ 2) ^ 2 * (θ₀⁻¹) ^ 2 + 1 := by positivity
    refine ⟨ε / 4 / ((Q ^ 2) ^ 2 * (θ₀⁻¹) ^ 2 + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ h2]
    nlinarith
  obtain ⟨L, hL⟩ := exists_nat_gt (4 * θ₀ * (Q ^ 2) ^ 2 / (ε₂ / 2))
  have hL0 : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hL
  have hLpos : 0 < L := Nat.cast_pos.1 hL0
  have hL1 : 4 * θ₀ * (Q ^ 2) ^ 2 ≤ ε₂ / 2 * L := by
    have h2 := (div_lt_iff₀ (half_pos hε₂)).1 hL
    linarith [mul_comm (L : ℝ) (ε₂ / 2)]
  have he0 : 0 < θ₀ / L := div_pos hθ hL0
  -- the bases and the levels
  choose W μ hgram hμ0 hμ1 hμs using fun i => exists_diag_gram (u i) (H.norm_u i)
  have hμD : ∀ i, ∑ j, μ i j ≤ D i := fun i => (hμs i).trans_le (H.fsq_u i)
  choose θ hlow hhigh hfew using fun i => PerfectOrGuessing.exists_level (μ i) (hμ0 i) hθ (hμD i) hLpos
  have hWn : ∀ i, ‖(W i : Matrix (n i) (n i) ℂ)‖ ≤ 1 := fun i => norm_unitary_le (W i).2
  -- the families
  obtain ⟨U, hU⟩ : ∃ U : BoundedFamilies n, ∀ i, U.1 i = u i * (W i : Matrix (n i) (n i) ℂ) :=
    ⟨⟨fun i => u i * (W i : Matrix (n i) (n i) ℂ), 1, fun i =>
      (norm_mul_le _ _).trans (mul_le_one₀ (H.norm_u i) (norm_nonneg _) (hWn i))⟩, fun _ => rfl⟩
  have hSn : ∀ a i, ‖s a i * (W i : Matrix (n i) (n i) ℂ)‖ ≤ Q := fun a i =>
    (norm_mul_le _ _).trans ((mul_le_mul (H.norm_s a i) (hWn i) (norm_nonneg _) hQ).trans_eq (mul_one Q))
  obtain ⟨S, hS⟩ : ∃ S : G → BoundedFamilies n, ∀ a i, (S a).1 i = s a i * (W i : Matrix (n i) (n i) ℂ) :=
    ⟨fun a => ⟨fun i => s a i * (W i : Matrix (n i) (n i) ℂ), Q, hSn a⟩, fun _ _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : G → BoundedFamilies n, ∀ a i, (R a).1 i = s a i :=
    ⟨fun a => ⟨s a, Q, H.norm_s a⟩, fun _ _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : BoundedFamilies n, ∀ i, P.1 i = above (μ i) (θ i) :=
    ⟨⟨fun i => above (μ i) (θ i), 1, fun i => norm_above_le _ _⟩, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : BoundedFamilies n, ∀ i, B.1 i = aboveInv (μ i) (θ i) :=
    ⟨⟨fun i => aboveInv (μ i) (θ i), θ₀⁻¹, fun i => norm_aboveInv_le _ hθ (hlow i)⟩, fun _ => rfl⟩
  have hθi : ∀ i, 0 ≤ θ i := fun i => hθ.le.trans (hlow i)
  have hUU : ∀ i, (star U * U).1 i = diagonal fun j => (μ i j : ℂ) := by
    intro i
    show star (U.1 i) * U.1 i = _
    rw [hU, star_eq_conjTranspose, hgram]
  have hWW : ∀ i, (W i : Matrix (n i) (n i) ℂ) * (W i : Matrix (n i) (n i) ℂ)ᴴ = 1 := fun i =>
    TwoTapes.Lamps.unit_right (W i)
  -- the rules hold modulo small families
  obtain ⟨J, hJ⟩ : ∃ J, J = wNull n D atTop := ⟨_, rfl⟩
  have rules : Rules (E : Set G) (J.proj U) (J.proj B) (J.proj P) (fun a => J.proj (S a)) fun a => J.proj (R a) := by
    subst hJ
    refine ⟨fun g h k hh hgh hk hgk => ?_, fun a ha => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [StarIdeal.star_proj, ← map_mul]
      refine congrArg _ (bounded_ext fun i => ?_)
      show (R (g * h)).1 i * U.1 i * star ((S (g * k)).1 i) = (R h).1 i * U.1 i * star ((S k).1 i)
      have h2 : ∀ a b : G, s a i * (u i * (W i : Matrix (n i) (n i) ℂ)) * (s b i * (W i : Matrix (n i) (n i) ℂ))ᴴ
          = s a i * u i * (s b i)ᴴ := by
        intro a b
        rw [conjTranspose_mul, show s a i * (u i * (W i : Matrix (n i) (n i) ℂ))
            * ((W i : Matrix (n i) (n i) ℂ)ᴴ * (s b i)ᴴ)
          = s a i * u i * ((W i : Matrix (n i) (n i) ℂ) * (W i : Matrix (n i) (n i) ℂ)ᴴ) * (s b i)ᴴ by
            simp only [Matrix.mul_assoc], hWW, Matrix.mul_one]
      rw [hR, hR, hS, hS, hU, star_eq_conjTranspose, star_eq_conjTranspose, h2, h2]
      exact H.shift g h k hh hgh hk hgk i
    · simp only [StarIdeal.star_proj, ← map_mul]
      refine proj_eq_of_tendsto ((H.row a ha).congr fun i => ?_)
      show _ = fsq (star (U.1 i) * (star ((R a).1 i) * (R a).1 i) * U.1 i - star (U.1 i) * U.1 i) / D i
      have hL : ((W i : Matrix (n i) (n i) ℂ)ᴴ)ᴴ * (W i : Matrix (n i) (n i) ℂ)ᴴ = 1 := by
        rw [conjTranspose_conjTranspose, hWW]
      rw [hR, hU, star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_mul,
        show (W i : Matrix (n i) (n i) ℂ)ᴴ * (u i)ᴴ * ((s a i)ᴴ * s a i) * (u i * (W i : Matrix (n i) (n i) ℂ))
            - (W i : Matrix (n i) (n i) ℂ)ᴴ * (u i)ᴴ * (u i * (W i : Matrix (n i) (n i) ℂ))
          = (W i : Matrix (n i) (n i) ℂ)ᴴ * (((u i)ᴴ * ((s a i)ᴴ * s a i) * u i - (u i)ᴴ * u i)
              * (W i : Matrix (n i) (n i) ℂ)) by
          simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub],
        fsq_iso_mul hL, fsq_mul_coiso (hWW i)]
    · simp only [StarIdeal.star_proj, ← map_mul]
      refine proj_eq_of_tendsto ((H.col a ha).congr fun i => ?_)
      show _ = fsq (U.1 i * (star ((S a).1 i) * (S a).1 i) * star (U.1 i) - U.1 i * star (U.1 i)) / D i
      have h2 : u i * (W i : Matrix (n i) (n i) ℂ) * (u i * (W i : Matrix (n i) (n i) ℂ))ᴴ = u i * (u i)ᴴ := by
        rw [conjTranspose_mul, show u i * (W i : Matrix (n i) (n i) ℂ) * ((W i : Matrix (n i) (n i) ℂ)ᴴ * (u i)ᴴ)
          = u i * ((W i : Matrix (n i) (n i) ℂ) * (W i : Matrix (n i) (n i) ℂ)ᴴ) * (u i)ᴴ by
            simp only [Matrix.mul_assoc], hWW, Matrix.mul_one]
      have h3 : u i * (W i : Matrix (n i) (n i) ℂ) * ((s a i * (W i : Matrix (n i) (n i) ℂ))ᴴ
            * (s a i * (W i : Matrix (n i) (n i) ℂ))) * (u i * (W i : Matrix (n i) (n i) ℂ))ᴴ
          = u i * ((s a i)ᴴ * s a i) * (u i)ᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, show u i * (W i : Matrix (n i) (n i) ℂ)
              * ((W i : Matrix (n i) (n i) ℂ)ᴴ * (s a i)ᴴ * (s a i * (W i : Matrix (n i) (n i) ℂ)))
              * ((W i : Matrix (n i) (n i) ℂ)ᴴ * (u i)ᴴ)
          = u i * ((W i : Matrix (n i) (n i) ℂ) * (W i : Matrix (n i) (n i) ℂ)ᴴ) * ((s a i)ᴴ * s a i)
              * ((W i : Matrix (n i) (n i) ℂ) * (W i : Matrix (n i) (n i) ℂ)ᴴ) * (u i)ᴴ by
            simp only [Matrix.mul_assoc], hWW, Matrix.mul_one, Matrix.mul_one]
      rw [hS, hU, star_eq_conjTranspose, star_eq_conjTranspose, h2, h3]
    · simp only [StarIdeal.star_proj, ← map_mul]
      refine congrArg _ (bounded_ext fun i => ?_)
      show (star U * U).1 i * B.1 i = P.1 i
      rw [hUU, hB, hP, diag_mul_aboveInv _ (hθi i)]
    · simp only [StarIdeal.star_proj, ← map_mul]
      refine congrArg _ (bounded_ext fun i => ?_)
      show B.1 i * (star U * U).1 i = P.1 i
      rw [hUU, hB, hP, aboveInv_mul_diag _ (hθi i)]
    · rw [← map_mul]
      refine congrArg _ (bounded_ext fun i => ?_)
      show P.1 i * P.1 i = P.1 i
      rw [hP, above_mul_self]
    · rw [StarIdeal.star_proj]
      refine congrArg _ (bounded_ext fun i => ?_)
      show star (P.1 i) = P.1 i
      rw [hP, above_star]
    · rw [← map_mul]
      refine congrArg _ (bounded_ext fun i => ?_)
      show P.1 i * B.1 i = B.1 i
      rw [hP, hB, above_mul_inv]
  -- the part that crosses the cut is small
  have hXn : ∀ a b i, ‖star ((S a).1 i) * (S b).1 i‖ ≤ Q ^ 2 := by
    intro a b i
    refine (norm_mul_le _ _).trans ?_
    rw [star_eq_conjTranspose, l2_opNorm_conjTranspose, hS, hS, sq]
    exact mul_le_mul (hSn a i) (hSn b i) (norm_nonneg _) hQ
  have hcross : ∀ h ∈ E, ∀ᶠ i in atTop,
      fsq ((1 - P.1 i) * (star (U.1 i) * U.1 i) * (star ((S h).1 i) * (S 1).1 i) * P.1 i) ≤ ε₂ * D i := by
    intro h hh
    have hh' : h * 1 ∈ (E : Set G) := by rw [mul_one]; exact hh
    have h2 := rules.commute_left (g := h) (h := 1) (k := 1) h1 hh' h1 hh'
    rw [mul_one] at h2
    simp only [StarIdeal.star_proj, ← map_mul] at h2
    rw [hJ] at h2
    have h3 : 0 < (θ₀ / L) ^ 2 * (ε₂ / 2) := by positivity
    filter_upwards [eventually_of_proj_eq H.pos h2 h3] with i hi
    have h4 : fsq (U.1 i * ((star (U.1 i) * U.1 i * (star ((S h).1 i) * (S 1).1 i)
        - star ((S h).1 i) * (S 1).1 i * (star (U.1 i) * U.1 i)) * P.1 i)) ≤ (θ₀ / L) ^ 2 * (ε₂ / 2) * D i := by
      refine le_trans (le_of_eq (congrArg fsq ?_)) hi
      show _ = U.1 i * (star (U.1 i) * U.1 i * (star ((S h).1 i) * (S 1).1 i)) * P.1 i
        - U.1 i * (star ((S h).1 i) * (S 1).1 i * (star (U.1 i) * U.1 i)) * P.1 i
      rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
    have hgr : (U.1 i)ᴴ * U.1 i = diagonal fun j => (μ i j : ℂ) := hUU i
    have h5 := gap_bound hgr (hμ0 i) (hμ1 i) (θ := θ i) he0 (star ((S h).1 i) * (S 1).1 i)
    rw [star_eq_conjTranspose (U.1 i), hgr, hP] at h4 ⊢
    refine h5.trans ?_
    have h6 : ((θ₀ / L) ^ 2)⁻¹ * fsq (U.1 i * (((diagonal fun j => (μ i j : ℂ)) * (star ((S h).1 i) * (S 1).1 i)
        - star ((S h).1 i) * (S 1).1 i * diagonal fun j => (μ i j : ℂ)) * above (μ i) (θ i))) ≤ ε₂ / 2 * D i := by
      rw [inv_mul_le_iff₀ (pow_pos he0 2)]
      exact h4.trans_eq (mul_assoc _ _ _)
    have hN := hfew i
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((Finset.univ.filter fun j => θ i - θ₀ / L < μ i j ∧ μ i j ≤ θ i).card : ℝ) :=
      ⟨_, rfl⟩
    have hc0 : 0 ≤ c := by rw [hc]; exact Nat.cast_nonneg _
    rw [← hc] at hN ⊢
    have h7 : (θ i) ^ 2 * (‖star ((S h).1 i) * (S 1).1 i‖ ^ 2 * c) ≤ ε₂ / 2 * D i := by
      have h8 : (θ i) ^ 2 ≤ (2 * θ₀) ^ 2 := pow_le_pow_left₀ (hθi i) (hhigh i) 2
      have h9 : ‖star ((S h).1 i) * (S 1).1 i‖ ^ 2 ≤ (Q ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hXn h 1 i) 2
      calc (θ i) ^ 2 * (‖star ((S h).1 i) * (S 1).1 i‖ ^ 2 * c) ≤ (2 * θ₀) ^ 2 * ((Q ^ 2) ^ 2 * c) :=
            mul_le_mul h8 (mul_le_mul_of_nonneg_right h9 hc0) (by positivity) (by positivity)
        _ = 4 * θ₀ * (Q ^ 2) ^ 2 * (θ₀ * c) := by ring
        _ ≤ ε₂ / 2 * L * (θ₀ * c) := mul_le_mul_of_nonneg_right hL1 (by positivity)
        _ = ε₂ / 2 * (c * (θ₀ * L)) := by ring
        _ ≤ ε₂ / 2 * D i := mul_le_mul_of_nonneg_left hN (by positivity)
    linarith
  -- an error of the form `P X Y B` is small if `Y` is
  have hPX : ∀ a b i (Y : Matrix (n i) (n i) ℂ), fsq Y ≤ ε₂ * D i →
      fsq (P.1 i * (star ((S a).1 i) * (S b).1 i) * Y * B.1 i) ≤ ε / 4 * D i := by
    intro a b i Y hY
    have h2 : ‖P.1 i * (star ((S a).1 i) * (S b).1 i)‖ ≤ Q ^ 2 := by
      refine (norm_mul_le _ _).trans ?_
      rw [hP]
      exact (mul_le_mul (norm_above_le _ _) (hXn a b i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h3 : ‖B.1 i‖ ≤ θ₀⁻¹ := by
      rw [hB]
      exact norm_aboveInv_le _ hθ (hlow i)
    have hDi : (0 : ℝ) ≤ D i := Nat.cast_nonneg _
    calc fsq (P.1 i * (star ((S a).1 i) * (S b).1 i) * Y * B.1 i)
        ≤ (θ₀⁻¹) ^ 2 * fsq (P.1 i * (star ((S a).1 i) * (S b).1 i) * Y) := fsq_mul_norm_le h3 _
      _ ≤ (θ₀⁻¹) ^ 2 * ((Q ^ 2) ^ 2 * (ε₂ * D i)) :=
          mul_le_mul_of_nonneg_left ((fsq_norm_mul_le h2 _).trans (mul_le_mul_of_nonneg_left hY (by positivity)))
            (by positivity)
      _ = (Q ^ 2) ^ 2 * (θ₀⁻¹) ^ 2 * ε₂ * D i := by ring
      _ ≤ ε / 4 * D i := mul_le_mul_of_nonneg_right hε₂' hDi
  -- the four conclusions
  have hmul : ∀ g ∈ E, ∀ h ∈ E, ∀ᶠ i in atTop, g * h ∈ E →
      fsq (rho (P.1 i) (fun a => (S a).1 i) g * rho (P.1 i) (fun a => (S a).1 i) h
        - rho (P.1 i) (fun a => (S a).1 i) (g * h)) ≤ ε * D i := by
    intro g hg h hh
    by_cases hgh : g * h ∈ E
    · have h2 := rules.rho_mul_rho (g := g) (h := h) h1 hh hgh hg
      rw [rho_proj, rho_proj, rho_proj] at h2
      simp only [StarIdeal.star_proj, ← map_mul, ← map_sub, ← map_neg, ← map_one J.proj] at h2
      rw [hJ] at h2
      filter_upwards [eventually_of_proj_eq H.pos h2 (by positivity : 0 < ε / 4), hcross h hh] with i hi hi' _
      have h4 : fsq (rho (P.1 i) (fun a => (S a).1 i) g * rho (P.1 i) (fun a => (S a).1 i) h
          - rho (P.1 i) (fun a => (S a).1 i) (g * h)) ≤ 2 * (ε / 4 * D i) + 2 * (ε / 4 * D i) :=
        fsq_le_of_near (hPX (g * h) h i _ hi') hi
      linarith
    · exact Eventually.of_forall fun i h2 => absurd h2 hgh
  have hunit : ∀ g ∈ E, ∀ᶠ i in atTop, fsq (star (rho (P.1 i) (fun a => (S a).1 i) g)
      * rho (P.1 i) (fun a => (S a).1 i) g - P.1 i) ≤ ε * D i := by
    intro g hg
    have h2 := rules.rho_star_mul_rho (g := g) h1 hg
    rw [rho_proj] at h2
    simp only [StarIdeal.star_proj, ← map_mul, ← map_sub, ← map_neg, ← map_one J.proj] at h2
    rw [hJ] at h2
    filter_upwards [eventually_of_proj_eq H.pos h2 (by positivity : 0 < ε / 4), hcross g hg] with i hi hi'
    have h4 : fsq (star (rho (P.1 i) (fun a => (S a).1 i) g) * rho (P.1 i) (fun a => (S a).1 i) g - P.1 i)
        ≤ 2 * (ε / 4 * D i) + 2 * (ε / 4 * D i) := fsq_le_of_near (hPX 1 g i _ hi') hi
    linarith
  have hinner : ∀ a ∈ E, ∀ᶠ i in atTop,
      fsq (P.1 i * (star ((S a).1 i) * (S a).1 i) * P.1 i - P.1 i) ≤ ε * D i := by
    intro a ha
    have h2 := rules.inner_eq (a := a) ha
    simp only [StarIdeal.star_proj, ← map_mul] at h2
    rw [hJ] at h2
    exact eventually_of_proj_eq H.pos h2 hε
  have houter : ∀ a ∈ E, ∀ᶠ i in atTop, fsq (U.1 i * (1 - P.1 i) * (star ((S a).1 i) * (S a).1 i) * (1 - P.1 i)
      * star (U.1 i) - U.1 i * (1 - P.1 i) * star (U.1 i)) ≤ ε * D i := by
    intro a ha
    have h2 := rules.outer_eq (a := a) ha
    simp only [StarIdeal.star_proj, ← map_one J.proj, ← map_sub, ← map_mul] at h2
    rw [hJ] at h2
    exact eventually_of_proj_eq H.pos h2 hε
  filter_upwards [(eventually_all_finset E).2 fun g hg => (eventually_all_finset E).2 (hmul g hg),
    (eventually_all_finset E).2 hunit, (eventually_all_finset E).2 hinner,
    (eventually_all_finset E).2 houter] with i c1 c2 c3 c4
  simp only [hP, hU, hS] at c1 c2 c3 c4
  exact ⟨W i, μ i, θ i, hlow i, hhigh i, hgram i, hμ0 i, hμD i, c1, c2, c3, c4⟩

end

end GroupApproximation.PerfectOrGuessing
