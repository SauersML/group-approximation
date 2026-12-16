import GroupApproximation.TwoTapes.Active

/-!
# From mean square to uniform domination

Let `G` collapse in normalised Hilbert--Schmidt norm, and fix finitely many elements `S s` and a word
for every element.  Then there are a finite test set `F`, a number `M` and a constant `η > 0` such
that for every tuple of symmetries, in every size, each `V s - 1` is a sum of `M` bounded multiples of
one matrix, the sum of the `star D * D` over the multiplication errors `D` on `F`.

This is the content of the singular value count: it bounds, at every threshold at once, how large
`V s - 1` can be in terms of the errors.  No singular values are sorted.
-/

namespace GroupApproximation
namespace TwoTapes

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

section Words

variable {ι : Type*} {G : Type*} [Mul G]

/-- The value of a word on a tuple. -/
def wordVal {M : Type*} [Monoid M] (V : ι → M) (w : List ι) : M := (w.map V).prod

theorem map_wordVal {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) (V : ι → M) (w : List ι) :
    f (wordVal V w) = wordVal (fun s ↦ f (V s)) w := by
  unfold wordVal
  rw [map_list_prod, List.map_map]
  rfl

/-- The multiplication error of the chosen words at the pair `a`, `b`. -/
def defect {R : Type*} [Ring R] (V : ι → R) (word : G → List ι) (a b : G) : R :=
  wordVal V (word (a * b)) - wordVal V (word a) * wordVal V (word b)

theorem map_defect {R R' : Type*} [Ring R] [Ring R'] (f : R →+* R') (V : ι → R)
    (word : G → List ι) (a b : G) :
    f (defect V word a b) = defect (fun s ↦ f (V s)) word a b := by
  have h := fun w ↦ map_wordVal (f : R →* R') V w
  simp only [MonoidHom.coe_coe] at h
  unfold defect
  rw [map_sub, map_mul, h, h, h]

/-- The sum of the squares of the errors on the test set. -/
def testSum {R : Type*} [Ring R] [StarRing R] (V : ι → R) (word : G → List ι) (F : Finset G) : R :=
  ∑ a ∈ F, ∑ b ∈ F, star (defect V word a b) * defect V word a b

end Words

section Uniform

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- A symmetry which is trivial off the active space comes from the active space. -/
theorem corner_compress {J : Matrix n k ℂ} (hJ : Jᴴ * J = 1) {V : Matrix n n ℂ}
    (hsa : star V = V) (hJV : J * Jᴴ * (V - 1) = V - 1) : corner J hJ (Jᴴ * V * J) = V := by
  have hEP : (V - 1) * (J * Jᴴ) = V - 1 := by
    have h := congrArg conjTranspose hJV
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (symmetry_sub_one_isHermitian hsa).eq] at h
  have hPP : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    calc J * Jᴴ * (J * Jᴴ) = J * (Jᴴ * J) * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = J * Jᴴ := by rw [hJ, Matrix.mul_one]
  have hPV : J * Jᴴ * V = V - 1 + J * Jᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one] at hJV
    exact sub_eq_iff_eq_add.mp hJV
  rw [corner_apply]
  calc J * (Jᴴ * V * J) * Jᴴ + (1 - J * Jᴴ) = J * Jᴴ * V * (J * Jᴴ) + (1 - J * Jᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = V := by rw [hPV, Matrix.add_mul, hEP, hPP]; abel

theorem compress_mem {J : Matrix n k ℂ} (hJ : Jᴴ * J = 1) {V : Matrix n n ℂ}
    (hsa : star V = V) (hsq : V * V = 1) (hJV : J * Jᴴ * (V - 1) = V - 1) :
    Jᴴ * V * J ∈ Matrix.unitaryGroup k ℂ := by
  have h1 : star (Jᴴ * V * J) = Jᴴ * V * J := by
    rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← star_eq_conjTranspose V, hsa, Matrix.mul_assoc]
  have h2 : frobSq (Jᴴ * V * J * (Jᴴ * V * J) - 1) = 0 := by
    rw [← frobSq_corner hJ, ← corner_sub J hJ, map_mul, corner_compress hJ hsa hJV, hsq, map_one,
      sub_self]
    simp [frobSq]
  rw [mem_unitaryGroup_iff, h1]
  exact sub_eq_zero.mp (frobSq_eq_zero h2)

theorem wordVal_mem {ι : Type*} {V : ι → Matrix n n ℂ} (hV : ∀ s, V s ∈ Matrix.unitaryGroup n ℂ)
    (w : List ι) : wordVal V w ∈ Matrix.unitaryGroup n ℂ := by
  refine Submonoid.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
  exact hV s

theorem norm_defect_le {ι G : Type*} [Mul G] {V : ι → Matrix n n ℂ}
    (hV : ∀ s, V s ∈ Matrix.unitaryGroup n ℂ) (word : G → List ι) (a b : G) :
    ‖defect V word a b‖ ≤ 2 := by
  have h1 := norm_unitary_le (wordVal_mem hV (word (a * b)))
  have h2 := norm_unitary_le (mul_mem (wordVal_mem hV (word a)) (wordVal_mem hV (word b)))
  exact (norm_sub_le _ _).trans (by linarith)

theorem norm_testSum_le {ι G : Type*} [Mul G] {V : ι → Matrix n n ℂ}
    (hV : ∀ s, V s ∈ Matrix.unitaryGroup n ℂ) (word : G → List ι) (F : Finset G) :
    ‖testSum V word F‖ ≤ F.card * (F.card * 4) := by
  have h1 : ∀ a b, ‖star (defect V word a b) * defect V word a b‖ ≤ 4 := fun a b ↦ by
    refine (norm_mul_le _ _).trans ?_
    rw [star_eq_conjTranspose, l2_opNorm_conjTranspose]
    nlinarith [norm_defect_le hV word a b, norm_nonneg (defect V word a b)]
  have h2 : ∀ a ∈ F, ‖∑ b ∈ F, star (defect V word a b) * defect V word a b‖ ≤ F.card * 4 :=
    fun a _ ↦ (norm_sum_le_of_le F fun b _ ↦ h1 a b).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul])
  exact (norm_sum_le_of_le F h2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

theorem testSum_isHermitian {ι G : Type*} [Mul G] (V : ι → Matrix n n ℂ) (word : G → List ι)
    (F : Finset G) : (testSum V word F).IsHermitian := by
  show (testSum V word F)ᴴ = testSum V word F
  rw [← star_eq_conjTranspose]
  unfold testSum
  simp only [star_sum, star_mul, star_star]

theorem trace_testSum {ι G : Type*} [Mul G] (V : ι → Matrix n n ℂ) (word : G → List ι)
    (F : Finset G) :
    ((∑ a ∈ F, ∑ b ∈ F, frobSq (defect V word a b) : ℝ) : ℂ) = trace (testSum V word F) := by
  unfold testSum
  push_cast
  simp only [trace_sum, frobSq_eq_trace, star_eq_conjTranspose]

end Uniform

/-- **Uniform domination.** -/
theorem exists_uniform {G : Type*} [Group G] (hG : Collapses G) {ι : Type*} [Fintype ι] (S : ι → G)
    (word : G → List ι) (hword : ∀ s, word (S s) = [s]) :
    ∃ (F : Finset G) (M : ℕ) (η : ℝ), 0 < η ∧
      ∀ (n : Type) [Fintype n] [DecidableEq n] (V : ι → Matrix n n ℂ),
        (∀ s, star (V s) = V s) → (∀ s, V s * V s = 1) → ∀ s,
          ∃ A B : Fin M → Matrix n n ℂ, (∀ j, ‖A j‖ ≤ 2) ∧ (∀ j, ‖B j‖ ≤ η⁻¹) ∧
            V s - 1 = ∑ j, A j * testSum V word F * B j := by
  classical
  -- the accuracy at which one of `r` symmetries must move the active space
  have hr : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have hε : (0 : ℝ) < 4 / (Fintype.card ι + 1) := by positivity
  choose F δ hδ hF using fun s ↦ hG.fintype (S s) hε
  obtain ⟨δ₀, hδ₀, hmin⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s, δ₀ ≤ δ s := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun s ↦ (hι.false s).elim⟩
    · obtain ⟨s₀, hs₀⟩ := Finite.exists_min δ
      exact ⟨δ s₀, hδ s₀, hs₀⟩
  let F' : Finset G := Finset.univ.biUnion F
  have hFF' : ∀ s, F s ⊆ F' := fun s ↦ Finset.subset_biUnion_of_mem F (Finset.mem_univ s)
  let K : ℝ := F'.card * (F'.card * 4)
  refine ⟨F', ⌈2 * K / δ₀⌉₊, δ₀ / 2, half_pos hδ₀, fun n _ _ V hsa hsq s ↦ ?_⟩
  obtain ⟨k, _, _, J, hJ, hJV, hk⟩ := exists_active V hsa hsq
  have hVu : ∀ s, V s ∈ Matrix.unitaryGroup n ℂ := fun s ↦ symmetry_mem (hsa s) (hsq s)
  -- the tuple on the active space, and the map it defines on the group
  let V' : ι → Matrix.unitaryGroup k ℂ := fun s ↦ ⟨Jᴴ * V s * J, compress_mem hJ (hsa s) (hsq s) (hJV s)⟩
  let φ : G → Matrix.unitaryGroup k ℂ := fun a ↦ wordVal V' (word a)
  have hθ : ∀ s, corner J hJ (V' s).1 = V s := fun s ↦ corner_compress hJ (hsa s) (hJV s)
  have hφ : ∀ a, corner J hJ (φ a).1 = wordVal V (word a) := by
    intro a
    have h := map_wordVal ((corner J hJ).comp (Matrix.unitaryGroup k ℂ).subtype) V' (word a)
    have h' : (fun s ↦ ((corner J hJ).comp (Matrix.unitaryGroup k ℂ).subtype) (V' s)) = V :=
      funext hθ
    rw [h'] at h
    exact h
  have hdef : ∀ a b, defect V word a b = J * ((φ (a * b)).1 - (φ a).1 * (φ b).1) * Jᴴ := by
    intro a b
    rw [← corner_sub J hJ, map_mul, hφ, hφ, hφ]
    rfl
  have hφS : ∀ s, (φ (S s)).1 = (V' s).1 := by
    intro s
    show (wordVal V' (word (S s))).1 = (V' s).1
    rw [hword s]
    simp [wordVal]
  have hV1 : ∀ s, frobSq ((φ (S s)).1 - 1) = 4 * (V s - 1).rank := by
    intro s
    rw [← frobSq_symmetry_sub_one (hsa s) (hsq s), hφS, ← frobSq_corner hJ, ← corner_sub J hJ, hθ,
      map_one]
  -- the errors are large on the active space
  have hkey : δ₀ * Fintype.card k ≤ ∑ a ∈ F', ∑ b ∈ F', frobSq (defect V word a b) := by
    by_contra hlt
    rw [not_le] at hlt
    have h0 : ∀ a, 0 ≤ ∑ b ∈ F', frobSq (defect V word a b) := fun a ↦
      Finset.sum_nonneg fun _ _ ↦ frobSq_nonneg _
    have hle : ∀ a ∈ F', ∀ b ∈ F', frobSq (defect V word a b) ≤
        ∑ a ∈ F', ∑ b ∈ F', frobSq (defect V word a b) := fun a ha b hb ↦
      (Finset.single_le_sum (f := fun b ↦ frobSq (defect V word a b))
        (fun _ _ ↦ frobSq_nonneg _) hb).trans
      (Finset.single_le_sum (f := fun a ↦ ∑ b ∈ F', frobSq (defect V word a b))
        (fun a _ ↦ h0 a) ha)
    have hkpos : (0 : ℝ) < Fintype.card k := by
      by_contra hno
      have hk0 : (Fintype.card k : ℝ) = 0 := le_antisymm (not_lt.mp hno) (Nat.cast_nonneg _)
      rw [hk0, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr (Finset.sum_nonneg fun a _ ↦ h0 a))
    have hsmall : ∀ s, hsSq ((φ (S s)).1 - 1) < 4 / (Fintype.card ι + 1) := by
      intro s
      refine hF s k φ fun a ha b hb ↦ ?_
      unfold hsSq
      rw [div_le_iff₀ hkpos, ← frobSq_corner hJ, ← hdef]
      refine (hle a (hFF' s ha) b (hFF' s hb)).trans (hlt.le.trans ?_)
      exact mul_le_mul_of_nonneg_right (hmin s) hkpos.le
    have hrank : ∀ s, 4 * ((V s - 1).rank : ℝ) ≤
        4 / (Fintype.card ι + 1) * Fintype.card k := by
      intro s
      have h1 := (hsmall s).le
      unfold hsSq at h1
      rwa [div_le_iff₀ hkpos, hV1] at h1
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hrank s
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hk' : (Fintype.card k : ℝ) ≤ ∑ s, ((V s - 1).rank : ℝ) := by exact_mod_cast hk
    have hratio : (Fintype.card ι : ℝ) * (4 / (Fintype.card ι + 1)) < 4 := by
      rw [← mul_div_assoc, div_lt_iff₀ hr]
      linarith
    have := mul_lt_mul_of_pos_right hratio hkpos
    linarith
  -- pass to eigenvalues of the test sum
  let y : Matrix n n ℂ := testSum V word F'
  have hy : y.IsHermitian := testSum_isHermitian V word F'
  have hyrank : y.rank ≤ Fintype.card k := by
    refine rank_le_of_factor (J := J) ?_
    show J * Jᴴ * testSum V word F' = testSum V word F'
    unfold testSum
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Matrix.mul_assoc]
    congr 1
    rw [hdef, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    calc J * Jᴴ * (J * (J * ((φ (a * b)).1 - (φ a).1 * (φ b).1))ᴴ)
        = J * (Jᴴ * J) * (J * ((φ (a * b)).1 - (φ a).1 * (φ b).1))ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ, Matrix.mul_one]
  have hysum : δ₀ * Fintype.card k ≤ ∑ i, hy.eigenvalues i := by
    refine hkey.trans_eq ?_
    have h1 : ((∑ a ∈ F', ∑ b ∈ F', frobSq (defect V word a b) : ℝ) : ℂ) =
        ((∑ i, hy.eigenvalues i : ℝ) : ℂ) := by
      rw [trace_testSum]
      push_cast
      exact hy.trace_eq_sum_eigenvalues
    exact_mod_cast h1
  have hyK : ∀ i, hy.eigenvalues i ≤ K := by
    intro i
    have h1 := (abs_eigenvalues_le hy i).trans (norm_testSum_le hVu word F')
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have hcount := card_le_of_sum_ge hy.eigenvalues hδ₀ hyK
    ((card_eigenvalues_ne_zero hy).trans_le hyrank) hysum
  -- compare with the eigenvalues of `V s - 1`
  have hE := symmetry_sub_one_isHermitian (hsa s)
  have hErank : (V s - 1).rank ≤ Fintype.card k := rank_le_of_factor (hJV s)
  have hEnorm : ‖V s - 1‖ ≤ 2 := by
    have h1 := norm_unitary_le (hVu s)
    have h2 := norm_one_matrix_le (n := n)
    exact (norm_sub_le _ _).trans (by linarith)
  have hcard : (Finset.univ.filter fun i ↦ ((hE.eigenvalues i : ℝ) : ℂ) ≠ 0).card ≤
      ⌈2 * K / δ₀⌉₊ * (Finset.univ.filter fun i ↦ δ₀ / 2 ≤ hy.eigenvalues i).card := by
    have h1 : (Finset.univ.filter fun i ↦ ((hE.eigenvalues i : ℝ) : ℂ) ≠ 0) =
        Finset.univ.filter fun i ↦ hE.eigenvalues i ≠ 0 := by
      refine Finset.filter_congr fun i _ ↦ ?_
      exact Complex.ofReal_ne_zero
    rw [h1, card_eigenvalues_ne_zero hE]
    refine hErank.trans ?_
    have h2 := hcount.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * K / δ₀))
      (Nat.cast_nonneg _))
    exact_mod_cast h2
  obtain ⟨A, B, hA, hB, hsum⟩ := exists_sum_of_card_le (half_pos hδ₀) zero_le_two
    hE.eigenvectorUnitary.2 hy.eigenvectorUnitary.2 (fun i ↦ ((hE.eigenvalues i : ℝ) : ℂ))
    (fun i ↦ (abs_eigenvalues_le hE i).trans hEnorm) hy.eigenvalues hcard
  refine ⟨A, B, hA, hB, ?_⟩
  rw [← eq_dg hE, ← eq_dg hy] at hsum
  exact hsum

end

end TwoTapes
end GroupApproximation
