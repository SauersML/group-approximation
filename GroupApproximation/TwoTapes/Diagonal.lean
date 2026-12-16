import GroupApproximation.TwoTapes.Ideal
import GroupApproximation.TwoTapes.Collapse
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.Sum

/-!
# Diagonal calculations

`dg U v W = U diag(v) W*`.  For unitary `U`, `W` such matrices multiply, add and have norms like the
vectors `v`.  Two consequences are used in the count.

* `exists_symmetry`: a Hermitian matrix `h` is close to a symmetry `V` (`V = V*`, `V² = 1`), with
  `V - h = (1 - h²) K` and `‖K‖ ≤ 1`.  Nothing is assumed about the size of `1 - h²`.
* `exists_sum_of_card_le`: if `a` has at most `M` times as many nonzero entries as `μ` has entries
  above `η`, then `dg U a U` is a sum of `M` terms `A (dg Z μ Z) B`, with bounds on `A` and `B` which
  do not depend on the size of the matrices.  This replaces sorting of singular values.
-/

namespace GroupApproximation
namespace TwoTapes

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix `U diag(v) W*`. -/
def dg (U : Matrix n n ℂ) (v : n → ℂ) (W : Matrix n n ℂ) : Matrix n n ℂ :=
  U * diagonal v * star W

theorem dg_mul (U : Matrix n n ℂ) {W : Matrix n n ℂ} (X : Matrix n n ℂ) (v w : n → ℂ)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) : dg U v W * dg W w X = dg U (v * w) X := by
  unfold dg
  calc U * diagonal v * star W * (W * diagonal w * star X)
      = U * diagonal v * (star W * W) * diagonal w * star X := by
        simp only [Matrix.mul_assoc]
    _ = U * (diagonal v * diagonal w) * star X := by
        rw [mem_unitaryGroup_iff'.mp hW, Matrix.mul_one, Matrix.mul_assoc U]
    _ = U * diagonal (v * w) * star X := by
        rw [diagonal_mul_diagonal]; rfl

theorem dg_sub (U W : Matrix n n ℂ) (v w : n → ℂ) : dg U v W - dg U w W = dg U (v - w) W := by
  unfold dg
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]; rfl

theorem dg_sum {ι : Type*} (s : Finset ι) (U W : Matrix n n ℂ) (f : ι → n → ℂ) :
    ∑ j ∈ s, dg U (f j) W = dg U (∑ j ∈ s, f j) W := by
  unfold dg
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 2
  exact (map_sum (diagonalAddMonoidHom n ℂ) f s).symm

theorem dg_one {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : dg U 1 U = 1 := by
  show U * diagonal (fun _ ↦ 1) * star U = 1
  rw [diagonal_one, Matrix.mul_one, mem_unitaryGroup_iff.mp hU]

theorem star_dg (U W : Matrix n n ℂ) (v : n → ℂ) : star (dg U v W) = dg W (star v) U := by
  unfold dg
  rw [star_mul, star_mul, star_star, star_eq_conjTranspose (diagonal v), diagonal_conjTranspose,
    Matrix.mul_assoc]

theorem norm_dg {U W : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) (v : n → ℂ) : ‖dg U v W‖ = ‖v‖ := by
  unfold dg
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hW), CStarRing.norm_mem_unitary_mul _ hU,
    l2_opNorm_diagonal]

theorem norm_dg_le {U W : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) {v : n → ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ‖v i‖ ≤ r) :
    ‖dg U v W‖ ≤ r := by
  rw [norm_dg hU hW]
  exact (pi_norm_le_iff_of_nonneg hr).mpr h

/-- Spectral theorem in the notation of this file. -/
theorem eq_dg {x : Matrix n n ℂ} (hx : x.IsHermitian) :
    x = dg hx.eigenvectorUnitary.1 (fun i ↦ (hx.eigenvalues i : ℂ)) hx.eigenvectorUnitary.1 := by
  have h := hx.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- **Rounding.**  A Hermitian matrix differs from a symmetry by a multiple of `1 - h²`. -/
theorem exists_symmetry {h : Matrix n n ℂ} (hh : h.IsHermitian) :
    ∃ V K : Matrix n n ℂ, star V = V ∧ V * V = 1 ∧ ‖K‖ ≤ 1 ∧ V - h = (1 - h * h) * K := by
  obtain ⟨U, hU, x, hd⟩ : ∃ U ∈ Matrix.unitaryGroup n ℂ, ∃ x : n → ℝ,
      h = dg U (fun i ↦ (x i : ℂ)) U := ⟨_, hh.eigenvectorUnitary.2, _, eq_dg hh⟩
  let s : n → ℝ := fun i ↦ if 0 ≤ x i then 1 else -1
  have hs : ∀ i, s i * s i = 1 := by
    intro i; simp only [s]; split_ifs <;> norm_num
  have hsx : ∀ i, 1 ≤ |s i + x i| := by
    intro i
    simp only [s]
    split_ifs with hi
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  have hne : ∀ i, s i + x i ≠ 0 := by
    intro i h0
    have := hsx i
    rw [h0, abs_zero] at this
    linarith
  refine ⟨dg U (fun i ↦ (s i : ℂ)) U, dg U (fun i ↦ (((s i + x i)⁻¹ : ℝ) : ℂ)) U, ?_, ?_, ?_, ?_⟩
  · rw [star_dg]
    congr 1
    ext i
    simp
  · rw [dg_mul _ _ _ _ hU, ← dg_one hU]
    congr 1
    ext i
    show (s i : ℂ) * (s i : ℂ) = 1
    exact_mod_cast hs i
  · refine norm_dg_le hU hU zero_le_one fun i ↦ ?_
    rw [Complex.norm_real, norm_inv, Real.norm_eq_abs]
    exact inv_le_one_of_one_le₀ (hsx i)
  · rw [hd, dg_mul _ _ _ _ hU, ← dg_one hU, dg_sub, dg_sub, dg_mul _ _ _ _ hU]
    congr 1
    ext i
    show (s i : ℂ) - (x i : ℂ) = (1 - (x i : ℂ) * (x i : ℂ)) * (((s i + x i)⁻¹ : ℝ) : ℂ)
    have hreal : s i - x i = (1 - x i * x i) * (s i + x i)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (hne i)]
      linear_combination hs i
    exact_mod_cast hreal

/-- Few targets suffice: `S` with at most `M |T|` elements is cut into `M` pieces, each of which a
permutation of the whole index set carries into `T`. -/
theorem exists_transport {M : ℕ} (S T : Finset n) (h : S.card ≤ M * T.card) :
    ∃ (σ : Fin M → Equiv.Perm n) (c : S → Fin M), ∀ i : S, σ (c i) i ∈ T := by
  have hc : Fintype.card S ≤ Fintype.card (Fin M × T) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have hex : ∀ j : Fin M, ∃ σ : Equiv.Perm n, ∀ i : S, (e i).1 = j → σ i ∈ T := by
    intro j
    let P : Finset n := Finset.univ.filter fun i ↦ ∃ hi : i ∈ S, (e ⟨i, hi⟩).1 = j
    let f : n → n := fun i ↦ if hi : i ∈ S then ((e ⟨i, hi⟩).2 : n) else i
    have hinj : Set.InjOn f P := by
      intro i hi k hk hik
      obtain ⟨hiS, hij⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      obtain ⟨hkS, hkj⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
      simp only [f, dif_pos hiS, dif_pos hkS] at hik
      have h1 : e ⟨i, hiS⟩ = e ⟨k, hkS⟩ := Prod.ext (hij.trans hkj.symm) (Subtype.ext hik)
      exact congrArg Subtype.val (e.injective h1)
    obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (Finset.univ : Finset n))
      (by rw [Finset.card_univ]) (Finset.subset_univ _) hinj
    refine ⟨g.trans (Equiv.subtypeUnivEquiv Finset.mem_univ), fun i hij ↦ ?_⟩
    have h1 := hg i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2, hij⟩)
    show ((g i : (Finset.univ : Finset n)) : n) ∈ T
    rw [h1]
    simp only [f, dif_pos i.2]
    exact (e ⟨i, i.2⟩).2.2
  choose σ hσ using hex
  exact ⟨σ, fun i ↦ (e i).1, fun i ↦ hσ _ i rfl⟩

theorem submatrix_perm_mem {Z : Matrix n n ℂ} (hZ : Z ∈ Matrix.unitaryGroup n ℂ)
    (σ : Equiv.Perm n) : Z.submatrix id σ ∈ Matrix.unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_id_id, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hZ]

theorem dg_permute (Z : Matrix n n ℂ) (v : n → ℂ) (σ : Equiv.Perm n) :
    dg Z v Z = dg (Z.submatrix id σ) (v ∘ σ) (Z.submatrix id σ) := by
  unfold dg
  rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_submatrix,
    ← submatrix_diagonal_equiv, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

/-- **Domination by count.**  Bounded multiples of `y` with many large eigenvalues add up to `x` with
few nonzero ones. -/
theorem exists_sum_of_card_le {M : ℕ} {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r) {U Z : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hZ : Z ∈ Matrix.unitaryGroup n ℂ) (a : n → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ r) (μ : n → ℝ)
    (hcard : (Finset.univ.filter fun i ↦ a i ≠ 0).card ≤
      M * (Finset.univ.filter fun i ↦ η ≤ μ i).card) :
    ∃ A B : Fin M → Matrix n n ℂ, (∀ j, ‖A j‖ ≤ r) ∧ (∀ j, ‖B j‖ ≤ η⁻¹) ∧
      dg U a U = ∑ j, A j * dg Z (fun i ↦ (μ i : ℂ)) Z * B j := by
  obtain ⟨σ, c, hσ⟩ := exists_transport _ _ hcard
  let S : Finset n := Finset.univ.filter fun i ↦ a i ≠ 0
  let w : Fin M → n → ℂ := fun j i ↦ if hi : i ∈ S then if c ⟨i, hi⟩ = j then a i else 0 else 0
  let k : Fin M → n → ℂ := fun j i ↦
    if hi : i ∈ S then if c ⟨i, hi⟩ = j then (((μ (σ j i))⁻¹ : ℝ) : ℂ) else 0 else 0
  have hbig : ∀ i : S, η ≤ μ (σ (c i) i) := fun i ↦ (Finset.mem_filter.mp (hσ i)).2
  have hη' : 0 ≤ η⁻¹ := inv_nonneg.mpr hη.le
  refine ⟨fun j ↦ dg U (w j) (Z.submatrix id (σ j)), fun j ↦ dg (Z.submatrix id (σ j)) (k j) U,
    fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · refine norm_dg_le hU (submatrix_perm_mem hZ _) hr fun i ↦ ?_
    simp only [w]
    split_ifs
    · exact ha i
    · simpa using hr
    · simpa using hr
  · refine norm_dg_le (submatrix_perm_mem hZ _) hU hη' fun i ↦ ?_
    simp only [k]
    split_ifs with hi hj
    · have h1 := hbig ⟨i, hi⟩
      rw [hj] at h1
      rw [Complex.norm_real, norm_inv, Real.norm_eq_abs, abs_of_pos (hη.trans_le h1)]
      exact inv_anti₀ hη h1
    · simpa using hη'
    · simpa using hη'
  · have hterm : ∀ j, dg U (w j) (Z.submatrix id (σ j)) * dg Z (fun i ↦ (μ i : ℂ)) Z *
        dg (Z.submatrix id (σ j)) (k j) U =
        dg U (w j * ((fun i ↦ (μ i : ℂ)) ∘ σ j) * k j) U := by
      intro j
      rw [dg_permute Z _ (σ j), dg_mul _ _ _ _ (submatrix_perm_mem hZ _),
        dg_mul _ _ _ _ (submatrix_perm_mem hZ _)]
    simp only [hterm]
    rw [dg_sum]
    congr 1
    ext i
    rw [Finset.sum_apply]
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single (c ⟨i, hi⟩)]
      · have h1 : μ (σ (c ⟨i, hi⟩) i) ≠ 0 := (hη.trans_le (hbig ⟨i, hi⟩)).ne'
        simp only [Pi.mul_apply, Function.comp_apply, w, k, dif_pos hi, if_true]
        rw [mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h1, Complex.ofReal_one, mul_one]
      · intro j _ hj
        simp only [Pi.mul_apply, w, dif_pos hi, if_neg (Ne.symm hj), zero_mul]
      · intro hno
        exact absurd (Finset.mem_univ _) hno
    · have h0 : a i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [h0]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      simp only [Pi.mul_apply, w, dif_neg hi, zero_mul]

/-- A nonnegative vector bounded by `K` whose sum is at least `δ k`, and which has at most `k` nonzero
entries, has at least `δ k / (2 K)` entries above `δ / 2`. -/
theorem card_le_of_sum_ge {ι : Type*} [Fintype ι] (μ : ι → ℝ) {K δ : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hK : ∀ i, μ i ≤ K) (hcard : (Finset.univ.filter fun i ↦ μ i ≠ 0).card ≤ k)
    (hsum : δ * k ≤ ∑ i, μ i) :
    (k : ℝ) ≤ 2 * K / δ * (Finset.univ.filter fun i ↦ δ / 2 ≤ μ i).card := by
  have h1 : ∀ i, μ i ≤ (if δ / 2 ≤ μ i then K else 0) + (if μ i ≠ 0 then δ / 2 else 0) := by
    intro i
    by_cases h : δ / 2 ≤ μ i
    · rw [if_pos h]
      have h2 : (0 : ℝ) ≤ if μ i ≠ 0 then δ / 2 else 0 := by split_ifs <;> linarith
      linarith [hK i]
    · rw [if_neg h, zero_add]
      split_ifs with h0
      · exact (not_le.mp h).le
      · exact (not_not.mp h0).le
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h2
  have h3 : ((Finset.univ.filter fun i ↦ μ i ≠ 0).card : ℝ) * (δ / 2) ≤ k * (δ / 2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

end

end TwoTapes
end GroupApproximation
