import GroupApproximation.Sofic.CoamenableLevels
import GroupApproximation.Sofic.HyperlinearScalar
import GroupApproximation.Sofic.NormTraceGap
import GroupApproximation.Sofic.SoficByAmenablePermanence

/-!
# Co-amenable subgroups carry soficity and hyperlinearity to the whole group

If `H` is a co-amenable subgroup of `G`, not necessarily normal, and `H` is hyperlinear, then
`G` is hyperlinear (`isHyperlinear_of_isCoamenable`).  The same holds for soficity
(`isSofic_of_isCoamenable`).

The model of `G` is induced from a model of `H`.  Take finitely many cosets on which a finite set
acts almost by permutations, and put a copy of the model of `H` over each of them; `g` moves the
coset `x` to `g x` and acts in the fibre by the model of the cocycle `c(g, x) ∈ H`.  The squared
distance of two such block matrices is the average over the cosets of the squared distance of the
blocks where the two coset permutations agree, and of `2` where they do not.  So the defect is
small, and two different elements are separated over every good coset: either they move it to
different places, or their cocycles differ and the model of `H` separates them.
-/

namespace GroupApproximation

open Matrix SoficByAmenablePermanence

/-! ## Block matrices over a permutation -/

section Block

variable {Y Λ : Type} [Fintype Y] [DecidableEq Y] [Fintype Λ] [DecidableEq Λ]

/-- The block matrix with block `U i` in block column `i` and block row `α i`. -/
def blockPerm (U : Λ → Matrix Y Y ℂ) (α : Equiv.Perm Λ) : Matrix (Y × Λ) (Y × Λ) ℂ :=
  fun z w ↦ if z.2 = α w.2 then U w.2 z.1 w.1 else 0

omit [Fintype Y] [DecidableEq Y] [Fintype Λ] in
theorem blockPerm_apply (U : Λ → Matrix Y Y ℂ) (α : Equiv.Perm Λ) (y x : Y) (j i : Λ) :
    blockPerm U α (y, j) (x, i) = if j = α i then U i y x else 0 := rfl

omit [DecidableEq Y] in
/-- Block matrices over permutations multiply like the elements of a wreath product. -/
theorem blockPerm_mul (U V : Λ → Matrix Y Y ℂ) (α β : Equiv.Perm Λ) :
    blockPerm U α * blockPerm V β = blockPerm (fun i ↦ U (β i) * V i) (α * β) := by
  ext ⟨y, j⟩ ⟨x, i⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single (β i)]
  · simp only [blockPerm_apply, if_true, Equiv.Perm.mul_apply]
    by_cases hj : j = α (β i)
    · simp only [if_pos hj, Matrix.mul_apply]
    · simp only [if_neg hj, zero_mul, Finset.sum_const_zero]
  · intro k _ hk
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [blockPerm_apply V, if_neg hk, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A block matrix over a permutation is unitary if its blocks are. -/
theorem blockPerm_mem_unitaryGroup {U : Λ → Matrix Y Y ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup Y ℂ) (α : Equiv.Perm Λ) :
    blockPerm U α ∈ Matrix.unitaryGroup (Y × Λ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨y, j⟩ ⟨x, i⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single (α j)]
  · simp only [Matrix.conjTranspose_apply, blockPerm_apply, if_true]
    by_cases hji : j = i
    · rw [← hji]
      have h := hU j
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
      have h2 := congrFun (congrFun h y) x
      rw [Matrix.mul_apply] at h2
      simp only [Matrix.conjTranspose_apply] at h2
      simp only [if_true]
      rw [h2]
      by_cases hyx : y = x
      · rw [← hyx, Matrix.one_apply_eq, Matrix.one_apply_eq]
      · have h3 : ((y, j) : Y × Λ) ≠ (x, j) := fun h4 ↦ hyx (congrArg Prod.fst h4)
        rw [Matrix.one_apply_ne hyx, Matrix.one_apply_ne h3]
    · have hα : ¬ α j = α i := fun h ↦ hji (α.injective h)
      have h3 : ((y, j) : Y × Λ) ≠ (x, i) := fun h4 ↦ hji (congrArg Prod.snd h4)
      simp only [if_neg hα, mul_zero, Finset.sum_const_zero]
      rw [Matrix.one_apply_ne h3]
  · intro k _ hk
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [Matrix.conjTranspose_apply, blockPerm_apply, if_neg hk, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The contribution of one entry of a block to the distance of two block matrices. -/
theorem sum_normSq_ite_sub_ite (p q : Λ) (a b : ℂ) :
    ∑ j : Λ, Complex.normSq ((if j = p then a else 0) - (if j = q then b else 0))
      = if p = q then Complex.normSq (a - b) else Complex.normSq a + Complex.normSq b := by
  by_cases hpq : p = q
  · rw [if_pos hpq, ← hpq, Finset.sum_eq_single p]
    · rw [if_pos rfl, if_pos rfl]
    · intro j _ hj
      rw [if_neg hj, if_neg hj, sub_zero, Complex.normSq_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hpq]
    have hterm : ∀ j : Λ,
        Complex.normSq ((if j = p then a else 0) - (if j = q then b else 0))
          = (if j = p then Complex.normSq a else 0) + (if j = q then Complex.normSq b else 0) := by
      intro j
      by_cases h1 : j = p
      · have h2 : ¬ j = q := fun h ↦ hpq (h1.symm.trans h)
        rw [if_pos h1, if_pos h1, if_neg h2, if_neg h2, sub_zero, add_zero]
      · rw [if_neg h1, if_neg h1, zero_sub, zero_add, Complex.normSq_neg]
        by_cases h2 : j = q
        · rw [if_pos h2, if_pos h2]
        · rw [if_neg h2, if_neg h2, Complex.normSq_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ p, Finset.sum_ite_eq' Finset.univ q,
      if_pos (Finset.mem_univ p), if_pos (Finset.mem_univ q)]

end Block

/-! ## Distances of block matrices -/

/-- **The distance of block matrices.**  The squared distance is the average over the block
columns of the squared distance of the blocks where the two permutations agree, and of `2` where
they do not. -/
theorem hsDistSq_blockPerm (Y : FiniteModel) (hY : 0 < Fintype.card Y) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] {U V : Λ → Matrix Y Y ℂ} (hU : ∀ i, U i ∈ Matrix.unitaryGroup Y ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup Y ℂ) (α β : Equiv.Perm Λ) :
    hsDistSq (fibreModel Y Λ) (blockPerm U α) (blockPerm V β)
      = (∑ i, if α i = β i then hsDistSq Y (U i) (V i) else 2) / Fintype.card Λ := by
  have hc : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hY.ne'
  have hcol : ∀ i : Λ,
      (∑ x : Y, ∑ z : Y × Λ,
        Complex.normSq (blockPerm U α z (x, i) - blockPerm V β z (x, i)))
      = (Fintype.card Y : ℝ) * (if α i = β i then hsDistSq Y (U i) (V i) else 2) := by
    intro i
    have h1 : ∀ x : Y, (∑ z : Y × Λ,
        Complex.normSq (blockPerm U α z (x, i) - blockPerm V β z (x, i)))
        = ∑ y : Y, if α i = β i then Complex.normSq (U i y x - V i y x)
            else Complex.normSq (U i y x) + Complex.normSq (V i y x) := by
      intro x
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [blockPerm_apply]
      exact sum_normSq_ite_sub_ite (α i) (β i) (U i y x) (V i y x)
    rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_comm]
    by_cases hi : α i = β i
    · simp only [if_pos hi]
      rw [hsDistSq, mul_div_cancel₀ _ hc]
    · simp only [if_neg hi, Finset.sum_add_distrib]
      rw [sum_normSq_of_unitary Y (hU i), sum_normSq_of_unitary Y (hV i)]
      ring
  have hall : (∑ z : Y × Λ, ∑ w : Y × Λ,
      Complex.normSq (blockPerm U α z w - blockPerm V β z w))
      = (Fintype.card Y : ℝ)
        * ∑ i, (if α i = β i then hsDistSq Y (U i) (V i) else 2) := by
    rw [Finset.sum_comm, Fintype.sum_prod_type_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hcol i
  have hcard := cast_card_fibreModel Y Λ
  show (∑ z : Y × Λ, ∑ w : Y × Λ,
      Complex.normSq (blockPerm U α z w - blockPerm V β z w))
      / ((Fintype.card (fibreModel Y Λ) : ℕ) : ℝ) = _
  rw [hall, hcard, mul_div_mul_left _ _ hc]

/-- **The distance of fibred permutations**, the analogue for the Hamming metric. -/
theorem hammingDistance_fibrePerm (Y : FiniteModel) (hY : 0 < Fintype.card Y) {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] (p q : Λ → Equiv.Perm Y) (α β : Equiv.Perm Λ) :
    hammingDistance (fibreModel Y Λ) (fibrePerm p α) (fibrePerm q β)
      = (∑ i, if α i = β i then hammingDistance Y (p i) (q i) else 1) / Fintype.card Λ := by
  have hc : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hY.ne'
  have hall : ((hammingDisagreement (fibrePerm p α) (fibrePerm q β)).card : ℝ)
      = (Fintype.card Y : ℝ)
        * ∑ i, (if α i = β i then hammingDistance Y (p i) (q i) else 1) := by
    rw [card_disagreement_fibrePerm, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : α i = β i
    · rw [if_pos hi, if_pos hi, hammingDistance, mul_div_cancel₀ _ hc]
    · rw [if_neg hi, if_neg hi, mul_one]
  have h0 : hammingDistance (fibreModel Y Λ) (fibrePerm p α) (fibrePerm q β)
      = ((hammingDisagreement (fibrePerm p α) (fibrePerm q β)).card : ℝ)
        / ((Fintype.card (fibreModel Y Λ) : ℕ) : ℝ) := rfl
  rw [h0, hall, cast_card_fibreModel, mul_div_mul_left _ _ hc]

/-! ## The two permanence theorems -/

/-- **Co-amenable subgroups carry hyperlinearity.**  A group with a hyperlinear co-amenable
subgroup is hyperlinear.  The subgroup need not be normal, and nothing is assumed about
countability. -/
theorem isHyperlinear_of_isCoamenable {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsHyperlinear H) (hc : IsCoamenable H) : IsHyperlinear G := by
  classical
  intro F ε hε
  obtain ⟨n, lvl, lp, D, hn, hinj, hD, hact, hact2⟩ :=
    hc.exists_levels F (η := ε / 8) (by linarith)
  let T : Finset H :=
    (F ×ˢ Finset.univ).image fun p : G × Fin n ↦ cosetCocycle H p.1 (lvl p.2)
  have hT : ∀ g ∈ F, ∀ i, cosetCocycle H g (lvl i) ∈ T := fun g hg i ↦
    Finset.mem_image.mpr ⟨(g, i), Finset.mem_product.mpr ⟨hg, Finset.mem_univ i⟩, rfl⟩
  obtain ⟨M⟩ := hH T (ε / 2) (by linarith)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let U : G → Fin n → Matrix M.carrier M.carrier ℂ := fun g i ↦ M.map (cosetCocycle H g (lvl i))
  have hu : ∀ g i, U g i ∈ Matrix.unitaryGroup M.carrier ℂ := fun g i ↦ M.isUnitary _
  refine ⟨{
    carrier := fibreModel M.carrier (Fin n)
    nonempty := ?_
    map := fun g ↦ blockPerm (U g) (lp g)
    isUnitary := fun g ↦ blockPerm_mem_unitaryGroup (hu g) (lp g)
    multiplicative := ?_
    separated := ?_ }⟩
  · rw [card_fibreModel, Fintype.card_fin]
    exact Nat.mul_pos M.nonempty hn
  · intro g hg h hh
    show hsDistSq (fibreModel M.carrier (Fin n)) (blockPerm (U (g * h)) (lp (g * h)))
      (blockPerm (U g) (lp g) * blockPerm (U h) (lp h)) ≤ ε
    rw [blockPerm_mul, hsDistSq_blockPerm M.carrier M.nonempty (hu (g * h))
      (fun i ↦ Submonoid.mul_mem _ (hu g (lp h i)) (hu h i)), Fintype.card_fin,
      div_le_iff₀ hnR]
    refine (sum_le_of_few_bad (a := ε / 2) (K := 4) _ D (by norm_num) hD ?_ ?_).trans ?_
    · intro i hi
      obtain ⟨e1, e2⟩ := hact2 g hg h hh i hi
      have hlev : lp (g * h) i = (lp g * lp h) i := hinj (e1.trans e2.symm)
      rw [if_pos hlev]
      show hsDistSq M.carrier (M.map (cosetCocycle H (g * h) (lvl i)))
        (M.map (cosetCocycle H g (lvl (lp h i))) * M.map (cosetCocycle H h (lvl i))) ≤ ε / 2
      rw [cosetCocycle_mul, ← hact h hh i hi]
      exact M.multiplicative _ (hT g hg (lp h i)) _ (hT h hh i)
    · intro i
      split_ifs
      · have h4 := hsDistSq_le_four_of_unitary M.carrier (hu (g * h) i)
          (Submonoid.mul_mem _ (hu g (lp h i)) (hu h i)) M.nonempty
        linarith
      · linarith
    · have h1 : (ε / 2 + 4 * (ε / 8)) * (n : ℝ) = ε * n := by ring
      exact h1.le
  · intro g hg h hh hne
    show 2 - ε ≤ hsDistSq (fibreModel M.carrier (Fin n)) (blockPerm (U g) (lp g))
      (blockPerm (U h) (lp h))
    rw [hsDistSq_blockPerm M.carrier M.nonempty (hu g) (hu h), Fintype.card_fin,
      le_div_iff₀ hnR]
    refine le_trans ?_
      (le_sum_of_few_bad (a := 2 - ε / 2) (K := 2) _ D (by norm_num) hD ?_ ?_)
    · have h1 : 0 ≤ ε * (n : ℝ) := by positivity
      have h2 : (2 - ε / 2 - 2 * (ε / 8)) * (n : ℝ) = (2 - ε) * n + ε * n / 4 := by ring
      rw [h2]
      linarith
    · intro i hi
      split_ifs with hlev
      · have hmove : g • lvl i = h • lvl i := by
          rw [← hact g hg i hi, ← hact h hh i hi, hlev]
        exact M.separated _ (hT g hg i) _ (hT h hh i)
          fun heq ↦ hne (cosetCocycle_injective H hmove heq)
      · linarith
    · intro i
      split_ifs
      · have h0 : 0 ≤ hsDistSq M.carrier (U g i) (U h i) :=
          hsNormSq_nonneg M.carrier (U g i - U h i)
        linarith
      · linarith

/-- **Co-amenable subgroups carry soficity.**  A group with a sofic co-amenable subgroup is
sofic.  The subgroup need not be normal. -/
theorem isSofic_of_isCoamenable {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsSofic H) (hc : IsCoamenable H) : IsSofic G := by
  classical
  intro F ε hε
  obtain ⟨n, lvl, lp, D, hn, hinj, hD, hact, hact2⟩ :=
    hc.exists_levels F (η := ε / 2) (by linarith)
  let T : Finset H :=
    (F ×ˢ Finset.univ).image fun p : G × Fin n ↦ cosetCocycle H p.1 (lvl p.2)
  have hT : ∀ g ∈ F, ∀ i, cosetCocycle H g (lvl i) ∈ T := fun g hg i ↦
    Finset.mem_image.mpr ⟨(g, i), Finset.mem_product.mpr ⟨hg, Finset.mem_univ i⟩, rfl⟩
  obtain ⟨M⟩ := hH T (ε / 2) (by linarith)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let U : G → Fin n → Equiv.Perm M.carrier := fun g i ↦ M.map (cosetCocycle H g (lvl i))
  refine ⟨{
    carrier := fibreModel M.carrier (Fin n)
    nonempty := ?_
    map := fun g ↦ fibrePerm (U g) (lp g)
    multiplicative := ?_
    separated := ?_ }⟩
  · rw [card_fibreModel, Fintype.card_fin]
    exact Nat.mul_pos M.nonempty hn
  · intro g hg h hh
    show hammingDistance (fibreModel M.carrier (Fin n)) (fibrePerm (U (g * h)) (lp (g * h)))
      (fibrePerm (U g) (lp g) * fibrePerm (U h) (lp h)) ≤ ε
    rw [fibrePerm_mul, hammingDistance_fibrePerm M.carrier M.nonempty, Fintype.card_fin,
      div_le_iff₀ hnR]
    refine (sum_le_of_few_bad (a := ε / 2) (K := 1) _ D (by norm_num) hD ?_ ?_).trans ?_
    · intro i hi
      obtain ⟨e1, e2⟩ := hact2 g hg h hh i hi
      have hlev : lp (g * h) i = (lp g * lp h) i := hinj (e1.trans e2.symm)
      rw [if_pos hlev]
      show hammingDistance M.carrier (M.map (cosetCocycle H (g * h) (lvl i)))
        (M.map (cosetCocycle H g (lvl (lp h i))) * M.map (cosetCocycle H h (lvl i))) ≤ ε / 2
      rw [cosetCocycle_mul, ← hact h hh i hi]
      exact M.multiplicative _ (hT g hg (lp h i)) _ (hT h hh i)
    · intro i
      split_ifs
      · have h4 := hammingDistance_le_one M.carrier (U (g * h) i) (U g (lp h i) * U h i)
        linarith
      · linarith
    · have h1 : (ε / 2 + 1 * (ε / 2)) * (n : ℝ) = ε * n := by ring
      exact h1.le
  · intro g hg h hh hne
    show 1 - ε ≤ hammingDistance (fibreModel M.carrier (Fin n)) (fibrePerm (U g) (lp g))
      (fibrePerm (U h) (lp h))
    rw [hammingDistance_fibrePerm M.carrier M.nonempty, Fintype.card_fin, le_div_iff₀ hnR]
    refine le_trans ?_
      (le_sum_of_few_bad (a := 1 - ε / 2) (K := 1) _ D (by norm_num) hD ?_ ?_)
    · have h2 : (1 - ε / 2 - 1 * (ε / 2)) * (n : ℝ) = (1 - ε) * n := by ring
      exact h2.ge
    · intro i hi
      split_ifs with hlev
      · have hmove : g • lvl i = h • lvl i := by
          rw [← hact g hg i hi, ← hact h hh i hi, hlev]
        exact M.separated _ (hT g hg i) _ (hT h hh i)
          fun heq ↦ hne (cosetCocycle_injective H hmove heq)
      · linarith
    · intro i
      split_ifs
      · have h0 := hammingDistance_nonnegative M.carrier (U g i) (U h i)
        linarith
      · linarith

end GroupApproximation
