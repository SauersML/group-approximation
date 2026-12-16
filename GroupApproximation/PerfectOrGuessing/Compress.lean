import GroupApproximation.PerfectOrGuessing.Cut
import GroupApproximation.Sofic.HyperlinearWeakBridge
import GroupApproximation.TwoTapes.Lamps.CornerOp
import GroupApproximation.TwoTapes.Lamps.Reflection
import Mathlib.Tactic.NoncommRing

/-!
# From an almost representation on a part of the space to a model

Let `rho g` be matrices that live on the part of the space where `μ > θ`, nearly multiplicative, nearly unitary on
that part, and not close to the identity of that part for `g ≠ 1`; all errors are measured against a number `D`.
That part has dimension at most `D / θ₀`.  We cut the matrices down to it, round them to unitary matrices and add an
identity block of size `D`.  This gives a model of the group with a fixed separation; and a fixed separation is
enough for hyperlinearity (`isHyperlinear_of_isHyperlinearWeak`).
-/

namespace GroupApproximation.PerfectOrGuessing

open Matrix TwoTapes TwoTapes.Lamps
open scoped Matrix.Norms.L2Operator

noncomputable section

section Inclusion

variable {ν : Type} [Fintype ν] [DecidableEq ν]

/-- The inclusion of the part above the level. -/
def incl (μ : ν → ℝ) (θ : ℝ) : Matrix ν {j // θ < μ j} ℂ := (1 : Matrix ν ν ℂ).submatrix id Subtype.val

theorem incl_star_mul (μ : ν → ℝ) (θ : ℝ) : (incl μ θ)ᴴ * incl μ θ = 1 := by
  have h : (incl μ θ)ᴴ * incl μ θ = ((1 : Matrix ν ν ℂ)ᴴ * (1 : Matrix ν ν ℂ)).submatrix Subtype.val Subtype.val := by
    ext a b
    rfl
  rw [h, conjTranspose_one, Matrix.one_mul, submatrix_one _ Subtype.val_injective]

theorem incl_mul_star (μ : ν → ℝ) (θ : ℝ) : incl μ θ * (incl μ θ)ᴴ = above μ θ := by
  ext i j
  have h1 : (incl μ θ * (incl μ θ)ᴴ) i j
      = ∑ t : {l // θ < μ l}, (1 : Matrix ν ν ℂ) i t.1 * star ((1 : Matrix ν ν ℂ) j t.1) := by
    rw [Matrix.mul_apply]
    rfl
  have h2 : ∑ l ∈ Finset.univ.filter (fun l => θ < μ l), (1 : Matrix ν ν ℂ) i l * star ((1 : Matrix ν ν ℂ) j l)
      = ∑ t : {l // θ < μ l}, (1 : Matrix ν ν ℂ) i t.1 * star ((1 : Matrix ν ν ℂ) j t.1) :=
    Finset.sum_subtype _ (fun l => by simp) fun l => (1 : Matrix ν ν ℂ) i l * star ((1 : Matrix ν ν ℂ) j l)
  have h3 : ∀ l ∈ Finset.univ, l ≠ i →
      (if θ < μ l then (1 : Matrix ν ν ℂ) i l * star ((1 : Matrix ν ν ℂ) j l) else 0) = 0 := by
    intro l _ hl
    rw [one_apply_ne hl.symm, zero_mul, ite_self]
  rw [h1, ← h2, Finset.sum_filter, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) h3, one_apply_eq, one_mul,
    above, diagonal_apply]
  by_cases h : i = j
  · subst h
    simp
  · rw [if_neg h, one_apply_ne (Ne.symm h), star_zero, ite_self]

/-- The part above the level, as a finite set. -/
abbrev aboveModel (μ : ν → ℝ) (θ : ℝ) : FiniteModel := ⟨{j // θ < μ j}, inferInstance, inferInstance⟩

end Inclusion

variable {G : Type*} [Group G]

/-- An almost representation on the part above a level that is not close to the identity for `g ≠ 1`. -/
structure Almost (E : Finset G) {ν : Type} [Fintype ν] [DecidableEq ν] (D : ℕ) (C ε κ θ₀ : ℝ) (μ : ν → ℝ) (θ : ℝ)
    (ρ : G → Matrix ν ν ℂ) : Prop where
  pos : 0 < D
  low : θ₀ ≤ θ
  nonneg : ∀ j, 0 ≤ μ j
  sum_le : ∑ j, μ j ≤ D
  supp : ∀ g, above μ θ * ρ g * above μ θ = ρ g
  norm_le : ∀ g, ‖ρ g‖ ≤ C
  mul : ∀ g ∈ E, ∀ h ∈ E, g * h ∈ E → fsq (ρ g * ρ h - ρ (g * h)) ≤ ε * D
  unit : ∀ g ∈ E, fsq (star (ρ g) * ρ g - above μ θ) ≤ ε * D
  sep : ∀ g ∈ E, g ≠ 1 → κ * D ≤ fsq (ρ g - above μ θ)

/-- The part above the level has dimension at most `D / θ₀`. -/
theorem card_above_le {ν : Type} [Fintype ν] {μ : ν → ℝ} {θ θ₀ D : ℝ} (hlow : θ₀ ≤ θ) (h0 : ∀ j, 0 ≤ μ j)
    (hsum : ∑ j, μ j ≤ D) : (Fintype.card {j // θ < μ j} : ℝ) * θ₀ ≤ D := by
  classical
  have h1 : ∑ j ∈ Finset.univ.filter (fun j => θ < μ j), μ j = ∑ t : {j // θ < μ j}, μ t.1 :=
    Finset.sum_subtype _ (fun j => by simp) μ
  have h2 : ∑ _t : {j // θ < μ j}, θ₀ ≤ ∑ t : {j // θ < μ j}, μ t.1 :=
    Finset.sum_le_sum fun t _ => hlow.trans t.2.le
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h1] at h2
  exact h2.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => h0 j).trans hsum)

/-- **From an almost representation to a model with a fixed separation.** -/
theorem Almost.nonempty_model {E F : Finset G} {ν : Type} [Fintype ν] [DecidableEq ν] {D : ℕ} {C ε κ θ₀ : ℝ}
    {μ : ν → ℝ} {θ : ℝ} {ρ : G → Matrix ν ν ℂ} (A : Almost E D C ε κ θ₀ μ θ ρ) (hF : ∀ g ∈ F, g ∈ E)
    (hmul : ∀ g ∈ F, ∀ h ∈ F, g * h ∈ E) (hdiv : ∀ g ∈ F, ∀ h ∈ F, g⁻¹ * h ∈ E) (hε : 0 < ε) (hκ : 0 < κ)
    (hθ : 0 < θ₀) {ε' : ℝ} (h1 : (28 + 12 * C ^ 2) * ε ≤ ε') (h2 : (30 + 12 * C ^ 2) * ε ≤ κ / 8) :
    Nonempty (WeakHyperlinearModel G F (κ / 8 / (1 + θ₀⁻¹)) ε') := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J, J = incl μ θ := ⟨_, rfl⟩
  have hJJ : Jᴴ * J = 1 := by
    rw [hJ]
    exact incl_star_mul μ θ
  have hJJ' : Jᴴ * (Jᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose, hJJ]
  have hJp : J * Jᴴ = above μ θ := by
    rw [hJ]
    exact incl_mul_star μ θ
  have hD : (0 : ℝ) < D := Nat.cast_pos.2 A.pos
  have hη : 0 < ε * D := mul_pos hε hD
  -- the matrices on the part above the level
  obtain ⟨x, hx⟩ : ∃ x : G → Matrix {j // θ < μ j} {j // θ < μ j} ℂ, ∀ g, x g = Jᴴ * ρ g * J := ⟨_, fun _ => rfl⟩
  have hr1 : ∀ g, ρ g * above μ θ = ρ g := by
    intro g
    rw [← A.supp g]
    simp only [Matrix.mul_assoc, above_mul_self]
  have hr2 : ∀ g, above μ θ * ρ g = ρ g := by
    intro g
    rw [← A.supp g]
    simp only [← Matrix.mul_assoc, above_mul_self]
  have hxx : ∀ g h, x g * x h = Jᴴ * (ρ g * ρ h) * J := by
    intro g h
    rw [hx, hx]
    calc Jᴴ * ρ g * J * (Jᴴ * ρ h * J) = Jᴴ * (ρ g * (J * Jᴴ) * ρ h) * J := by simp only [Matrix.mul_assoc]
      _ = Jᴴ * (ρ g * ρ h) * J := by rw [hJp, hr1]
  have hxs : ∀ g, (x g)ᴴ * x g = Jᴴ * (star (ρ g) * ρ g) * J := by
    intro g
    rw [hx, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, star_eq_conjTranspose]
    calc Jᴴ * ((ρ g)ᴴ * J) * (Jᴴ * ρ g * J) = Jᴴ * ((ρ g)ᴴ * (J * Jᴴ * ρ g)) * J := by simp only [Matrix.mul_assoc]
      _ = Jᴴ * ((ρ g)ᴴ * ρ g) * J := by rw [hJp, hr2]
  have hpJ : Jᴴ * above μ θ * J = 1 := by
    calc Jᴴ * above μ θ * J = Jᴴ * J * (Jᴴ * J) := by
          rw [← hJp]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hJJ, Matrix.one_mul]
  have hle : ∀ M : Matrix ν ν ℂ, fsq (Jᴴ * M * J) ≤ fsq M := fun M =>
    (fsq_mul_iso_le hJJ (Jᴴ * M)).trans (fsq_iso_star_mul_le hJJ M)
  have hsub : ∀ M N : Matrix ν ν ℂ, Jᴴ * M * J - Jᴴ * N * J = Jᴴ * (M - N) * J := by
    intro M N
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have e1 : ∀ g ∈ E, fsq ((x g)ᴴ * x g - 1) ≤ ε * D := by
    intro g hg
    rw [hxs, ← hpJ, hsub]
    exact (hle _).trans (A.unit g hg)
  have e2 : ∀ g ∈ E, ∀ h ∈ E, g * h ∈ E → fsq (x g * x h - x (g * h)) ≤ ε * D := by
    intro g hg h hh hgh
    rw [hxx, hx (g * h), hsub]
    exact (hle _).trans (A.mul g hg h hh hgh)
  have e3 : ∀ c ∈ E, c ≠ 1 → κ * D ≤ fsq (x c - 1) := by
    intro c hc hc1
    have h3 : ρ c - above μ θ = J * (x c - 1) * Jᴴ := by
      have h4 : ρ c = J * (Jᴴ * ρ c * J) * Jᴴ := by
        calc ρ c = above μ θ * ρ c * above μ θ := (A.supp c).symm
          _ = J * (Jᴴ * ρ c * J) * Jᴴ := by
            rw [← hJp]
            simp only [Matrix.mul_assoc]
      rw [hx, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hJp, ← h4]
    have h5 := A.sep c hc hc1
    rw [h3, fsq_mul_coiso hJJ', fsq_iso_mul hJJ] at h5
    exact h5
  have e4 : ∀ (g : G) (M : Matrix {j // θ < μ j} {j // θ < μ j} ℂ), fsq (x g * M) ≤ C ^ 2 * fsq M := by
    intro g M
    have h3 : x g * M = Jᴴ * (ρ g * (J * M)) := by
      rw [hx]
      simp only [Matrix.mul_assoc]
    rw [h3]
    refine (fsq_iso_star_mul_le hJJ _).trans ((fsq_mul_le_norm (ρ g) (J * M)).trans ?_)
    rw [fsq_iso_mul hJJ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (A.norm_le g) 2) (fsq_nonneg M)
  -- rounding
  have hround : ∀ g, ∃ w : Matrix {j // θ < μ j} {j // θ < μ j} ℂ, w ∈ unitaryGroup {j // θ < μ j} ℂ ∧
      (g ∈ E → fsq (w - x g) ≤ 3 * (ε * D)) := by
    intro g
    by_cases hg : g ∈ E
    · obtain ⟨w, hw⟩ := exists_round (x g) hη
      exact ⟨w, w.2, fun _ => by linarith [e1 g hg]⟩
    · exact ⟨1, one_mem _, fun h => absurd h hg⟩
  choose w hwu hw using hround
  have hwl : ∀ g, (w g)ᴴ * w g = 1 := fun g => mem_unitaryGroup_iff'.1 (hwu g)
  have hwr : ∀ g, w g * (w g)ᴴ = 1 := fun g => mem_unitaryGroup_iff.1 (hwu g)
  have f1 : ∀ g ∈ E, ∀ h ∈ E, g * h ∈ E → fsq (w g * w h - w (g * h)) ≤ (28 + 12 * C ^ 2) * (ε * D) := by
    intro g hg h hh hgh
    have h3 : w g * w h - w (g * h) = ((w g - x g) * w h + x g * (w h - x h))
        + ((x g * x h - x (g * h)) - (w (g * h) - x (g * h))) := by noncomm_ring
    have b1 : fsq ((w g - x g) * w h) ≤ 3 * (ε * D) := (fsq_mul_coiso (hwr h) _).trans_le (hw g hg)
    have b2 : fsq (x g * (w h - x h)) ≤ C ^ 2 * (3 * (ε * D)) :=
      (e4 g _).trans (mul_le_mul_of_nonneg_left (hw h hh) (sq_nonneg C))
    have b3 := e2 g hg h hh hgh
    have b4 := hw (g * h) hgh
    have c1 := fsq_add_le ((w g - x g) * w h + x g * (w h - x h))
      ((x g * x h - x (g * h)) - (w (g * h) - x (g * h)))
    have c2 := fsq_add_le ((w g - x g) * w h) (x g * (w h - x h))
    have c3 := fsq_sub_le (x g * x h - x (g * h)) (w (g * h) - x (g * h))
    rw [h3]
    linarith
  have f2 : ∀ g ∈ F, ∀ h ∈ F, g ≠ h → κ / 8 * D ≤ fsq (w g - w h) := by
    intro g hg h hh hgh
    have hc := hdiv g hg h hh
    have hc1 : g⁻¹ * h ≠ 1 := fun h3 => hgh (inv_mul_eq_one.1 h3)
    have hgc : g * (g⁻¹ * h) = h := mul_inv_cancel_left g h
    have k1 := f1 g (hF g hg) (g⁻¹ * h) hc (by rw [hgc]; exact hF h hh)
    rw [hgc] at k1
    have k2 := e3 (g⁻¹ * h) hc hc1
    have k3 := fsq_sub_le (w (g⁻¹ * h) - 1) (w (g⁻¹ * h) - x (g⁻¹ * h))
    rw [show w (g⁻¹ * h) - 1 - (w (g⁻¹ * h) - x (g⁻¹ * h)) = x (g⁻¹ * h) - 1 by abel] at k3
    have k4 : fsq (w (g⁻¹ * h) - 1) = fsq ((w g * w (g⁻¹ * h) - w h) - (w g - w h)) := by
      rw [← fsq_iso_mul (hwl g) (w (g⁻¹ * h) - 1), Matrix.mul_sub, Matrix.mul_one, sub_sub_sub_cancel_right]
    have k5 := fsq_sub_le (w g * w (g⁻¹ * h) - w h) (w g - w h)
    have k6 := hw (g⁻¹ * h) hc
    have k7 := mul_le_mul_of_nonneg_right h2 hD.le
    rw [k4] at k3
    linarith
  -- the model, with an identity block of size `D`
  have hcard : (Fintype.card {j // θ < μ j} : ℝ) ≤ D * θ₀⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hθ]
    exact card_above_le A.low A.nonneg A.sum_le
  have hpos : (0 : ℝ) < (Fintype.card {j // θ < μ j} : ℝ) + D := by
    have h3 : (0 : ℝ) ≤ (Fintype.card {j // θ < μ j} : ℝ) := Nat.cast_nonneg _
    linarith
  have hdist : ∀ M N : Matrix {j // θ < μ j} {j // θ < μ j} ℂ,
      hsDistSq (padModel (aboveModel μ θ) D) (padMatrix (aboveModel μ θ) D M) (padMatrix (aboveModel μ θ) D N)
      = fsq (M - N) / ((Fintype.card {j // θ < μ j} : ℝ) + D) := by
    intro M N
    refine (hsDistSq_padMatrix (aboveModel μ θ) D M N).trans ?_
    have h3 : ∑ i, ∑ j, Complex.normSq (M i j - N i j) = fsq (M - N) := by
      unfold fsq
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.normSq_eq_norm_sq, Matrix.sub_apply]
    exact congrArg (fun z => z / ((Fintype.card {j // θ < μ j} : ℝ) + D)) h3
  refine ⟨{
    carrier := padModel (aboveModel μ θ) D
    nonempty := by
      rw [card_padModel]
      exact Nat.add_pos_right _ A.pos
    map := fun g => padMatrix (aboveModel μ θ) D (w g)
    isUnitary := fun g => padMatrix_mem_unitaryGroup (aboveModel μ θ) D (hwu g)
    multiplicative := ?_
    separated := ?_ }⟩
  · intro g hg h hh
    have h3 := f1 g (hF g hg) h (hF h hh) (hmul g hg h hh)
    show hsDistSq (padModel (aboveModel μ θ) D) (padMatrix (aboveModel μ θ) D (w (g * h)))
      (padMatrix (aboveModel μ θ) D (w g) * padMatrix (aboveModel μ θ) D (w h)) ≤ ε'
    rw [padMatrix_mul]
    refine (hdist (w (g * h)) (w g * w h)).trans_le ?_
    rw [div_le_iff₀ hpos, fsq_sub_comm]
    have h4 : 0 ≤ ε' := le_trans (by positivity) h1
    have h5 := mul_le_mul_of_nonneg_right h1 hD.le
    have h6 : 0 ≤ ε' * (Fintype.card {j // θ < μ j} : ℝ) := mul_nonneg h4 (Nat.cast_nonneg _)
    linarith
  · intro g hg h hh hgh
    refine le_of_le_of_eq ?_ (hdist (w g) (w h)).symm
    rw [le_div_iff₀ hpos]
    have h3 : 0 < 1 + θ₀⁻¹ := by positivity
    calc κ / 8 / (1 + θ₀⁻¹) * ((Fintype.card {j // θ < μ j} : ℝ) + D)
        ≤ κ / 8 / (1 + θ₀⁻¹) * ((1 + θ₀⁻¹) * D) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = κ / 8 * D := by rw [← mul_assoc, div_mul_cancel₀ _ h3.ne']
      _ ≤ fsq (w g - w h) := f2 g hg h hh hgh

/-- If there are such almost representations for every finite set and every error, with one separation `κ` and one
level `θ₀`, then the group is hyperlinear. -/
theorem isHyperlinear_of_almost {κ θ₀ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ₀)
    (H : ∀ E : Finset G, 1 ∈ E → ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν) (D : ℕ)
      (μ : ν → ℝ) (θ : ℝ) (ρ : G → Matrix ν ν ℂ), Almost E D C ε κ θ₀ μ θ ρ) : IsHyperlinear G := by
  classical
  refine isHyperlinear_of_isHyperlinearWeak (delta := κ / 8 / (1 + θ₀⁻¹)) (by positivity) fun F ε' hε' => ?_
  obtain ⟨E, hE⟩ : ∃ E : Finset G, E = insert 1 (F ∪ ((F ×ˢ F).image (fun p => p.1 * p.2)
      ∪ (F ×ˢ F).image fun p => p.1⁻¹ * p.2)) := ⟨_, rfl⟩
  have h1 : (1 : G) ∈ E := by
    rw [hE]
    exact Finset.mem_insert_self _ _
  have hF : ∀ g ∈ F, g ∈ E := fun g hg => by
    rw [hE]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
  have hmul : ∀ g ∈ F, ∀ h ∈ F, g * h ∈ E := fun g hg h hh => by
    rw [hE]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨(g, h), Finset.mem_product.2 ⟨hg, hh⟩, rfl⟩)))
  have hdiv : ∀ g ∈ F, ∀ h ∈ F, g⁻¹ * h ∈ E := fun g hg h hh => by
    rw [hE]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(g, h), Finset.mem_product.2 ⟨hg, hh⟩, rfl⟩)))
  obtain ⟨C, hC⟩ := H E h1
  have hm : 0 < min ε' (κ / 8) := lt_min hε' (by positivity)
  have hc : 0 < 30 + 12 * C ^ 2 := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min ε' (κ / 8) / (30 + 12 * C ^ 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact div_pos hm hc
  have hεm : (30 + 12 * C ^ 2) * ε = min ε' (κ / 8) := by
    rw [hε]
    exact mul_div_cancel₀ _ hc.ne'
  obtain ⟨ν, _, _, D, μ, θ, ρ, A⟩ := hC ε hε0
  refine A.nonempty_model hF hmul hdiv hε0 hκ hθ ?_ (hεm.trans_le (min_le_right _ _))
  have h3 := hεm.trans_le (min_le_left _ _)
  linarith

end

end GroupApproximation.PerfectOrGuessing
