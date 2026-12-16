import GroupApproximation.Sofic.Coamenable

/-!
# Finite levels of a co-amenable subgroup

For a co-amenable subgroup `H` of `G` the Følner sets of `G ⧸ H` give finite levels: finitely many
cosets, on which finitely many prescribed elements of `G` act by honest permutations, correctly
outside a small set of bad levels (`IsCoamenable.exists_levels`).

The cocycle `c(g, x) = s(g x)⁻¹ g s(x)` of a section `s` of `G → G ⧸ H` takes values in `H`, is
multiplicative, and separates two elements that move the coset `x` in the same way.
-/

namespace GroupApproximation

/-! ## Finite levels -/

/-- **Finite levels.**  For a co-amenable subgroup `H`, a finite set `F` and `η > 0` there are
finitely many distinct cosets `lvl i` and permutations `lp g` of their indices such that, outside
a set `D` of at most `η n` indices, `lp g` is translation by `g` for every `g ∈ F`, and both
`lp (g * h)` and `lp g ∘ lp h` are translation by `g * h` for all `g, h ∈ F`. -/
theorem IsCoamenable.exists_levels {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsCoamenable H) (F : Finset G) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (lvl : Fin n → G ⧸ H) (lp : G → Equiv.Perm (Fin n)) (D : Finset (Fin n)),
      0 < n ∧ Function.Injective lvl ∧ (D.card : ℝ) ≤ η * n ∧
      (∀ g ∈ F, ∀ i, i ∉ D → lvl (lp g i) = g • lvl i) ∧
      (∀ g ∈ F, ∀ h ∈ F, ∀ i, i ∉ D →
        lvl (lp (g * h) i) = (g * h) • lvl i ∧ lvl (lp g (lp h i)) = (g * h) • lvl i) := by
  classical
  let T : Finset G := F ∪ (F ×ˢ F).image (fun p ↦ p.1 * p.2)
  have hTF : ∀ g ∈ F, g ∈ T := fun g hg ↦ Finset.mem_union_left _ hg
  have hTFF : ∀ g ∈ F, ∀ h ∈ F, g * h ∈ T := fun g hg h hh ↦
    Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, rfl⟩)
  have hT1 : (0 : ℝ) < (T.card : ℝ) + 1 := by positivity
  have hδ : 0 < η / ((T.card : ℝ) + 1) := div_pos hη hT1
  obtain ⟨A, hAne, hsmall⟩ := hH T _ hδ
  obtain ⟨n, ⟨e⟩⟩ : ∃ n : ℕ, Nonempty (↥A ≃ Fin n) :=
    ⟨Fintype.card ↥A, ⟨Fintype.equivFin ↥A⟩⟩
  have hnA : n = A.card := by
    have h1 := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    exact h1.symm
  let lvl : Fin n → G ⧸ H := fun i ↦ ((e.symm i : ↥A) : G ⧸ H)
  have hlvlA : ∀ i, lvl i ∈ A := fun i ↦ (e.symm i).2
  have hlvlInj : Function.Injective lvl := fun i j hij ↦
    e.symm.injective (Subtype.ext hij)
  choose π hπ using fun g : G ↦
    Localization.exists_completion A (MulAction.toPerm g : Equiv.Perm (G ⧸ H))
  let lp : G → Equiv.Perm (Fin n) := fun g ↦ e.symm.trans ((π g).trans e)
  have hagree : ∀ (g : G) (i : Fin n), g • lvl i ∈ A → lvl (lp g i) = g • lvl i := by
    intro g i hi
    show ((e.symm (e (π g (e.symm i))) : ↥A) : G ⧸ H) = g • ((e.symm i : ↥A) : G ⧸ H)
    rw [Equiv.symm_apply_apply]
    exact hπ g (e.symm i) hi
  let D : Finset (Fin n) := Finset.univ.filter fun i ↦ ∃ t ∈ T, t • lvl i ∉ A
  have hnot : ∀ i, i ∉ D → ∀ t ∈ T, t • lvl i ∈ A := by
    intro i hi t ht
    by_contra hc
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, t, ht, hc⟩)
  have hone : ∀ t ∈ T,
      (((Finset.univ.filter fun i ↦ t • lvl i ∉ A) : Finset (Fin n)).card : ℝ)
        ≤ η / ((T.card : ℝ) + 1) * A.card := by
    intro t ht
    refine le_trans (Nat.cast_le.mpr ?_) (hsmall t ht)
    apply Finset.card_le_card_of_injOn lvl
    · intro i hi
      have hi' : t • lvl i ∉ A := by simpa using hi
      exact Finset.mem_coe.mpr (mem_movedOut.mpr ⟨hlvlA i, hi'⟩)
    · intro a _ b _ hab
      exact hlvlInj hab
  have hDcard : (D.card : ℝ) ≤ η * n := by
    have hsub : D ⊆ T.biUnion fun t ↦ Finset.univ.filter fun i ↦ t • lvl i ∉ A := by
      intro i hi
      obtain ⟨-, t, ht, hti⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_biUnion.mpr
        ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hti⟩⟩
    have h1 : (D.card : ℝ)
        ≤ ∑ t ∈ T, (((Finset.univ.filter fun i ↦ t • lvl i ∉ A) : Finset (Fin n)).card : ℝ) := by
      have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast h
    have h2 := h1.trans (Finset.sum_le_sum hone)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (T.card : ℝ) * (η / ((T.card : ℝ) + 1)) ≤ η := by
      rw [← mul_div_assoc, div_le_iff₀ hT1]
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) A.card)
    have hnA' : (n : ℝ) = (A.card : ℝ) := by exact_mod_cast hnA
    rw [hnA']
    linarith
  refine ⟨n, lvl, lp, D, ?_, hlvlInj, hDcard, ?_, ?_⟩
  · rw [hnA]
    exact Finset.card_pos.mpr hAne
  · intro g hg i hi
    exact hagree g i (hnot i hi g (hTF g hg))
  · intro g hg h hh i hi
    refine ⟨hagree (g * h) i (hnot i hi _ (hTFF g hg h hh)), ?_⟩
    have e1 : lvl (lp h i) = h • lvl i := hagree h i (hnot i hi h (hTF h hh))
    have e2 : g • lvl (lp h i) ∈ A := by
      rw [e1, ← mul_smul]
      exact hnot i hi _ (hTFF g hg h hh)
    rw [hagree g (lp h i) e2, e1, ← mul_smul]

/-! ## The cocycle of a coset space -/

section Cocycle

variable {G : Type*} [Group G] (H : Subgroup G)

/-- The cocycle `c(g, x) = s(g x)⁻¹ (g s(x))` of the chosen section of `G → G ⧸ H`. -/
noncomputable def cosetCocycle (g : G) (x : G ⧸ H) : H :=
  ⟨(g • x).out⁻¹ * (g * x.out), by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    have h : (QuotientGroup.mk (g * x.out) : G ⧸ H) = g • (QuotientGroup.mk x.out : G ⧸ H) :=
      rfl
    rw [h, QuotientGroup.out_eq']⟩

/-- The cocycle identity `c(gh, x) = c(g, hx) c(h, x)`. -/
theorem cosetCocycle_mul (g h : G) (x : G ⧸ H) :
    cosetCocycle H (g * h) x = cosetCocycle H g (h • x) * cosetCocycle H h x := by
  apply Subtype.ext
  show ((g * h) • x).out⁻¹ * (g * h * x.out)
    = (g • h • x).out⁻¹ * (g * (h • x).out) * ((h • x).out⁻¹ * (h * x.out))
  rw [mul_smul]
  group

/-- Two different elements that move the coset `x` in the same way have different cocycles. -/
theorem cosetCocycle_injective {g h : G} {x : G ⧸ H} (hgh : g • x = h • x)
    (hc : cosetCocycle H g x = cosetCocycle H h x) : g = h := by
  have h1 : (g • x).out⁻¹ * (g * x.out) = (h • x).out⁻¹ * (h * x.out) :=
    congrArg Subtype.val hc
  rw [hgh] at h1
  exact mul_right_cancel (mul_left_cancel h1)

end Cocycle

/-! ## Averages with few bad terms -/

/-- An average is at most `a + K η` if at most `η n` terms exceed `a`, and those by at most `K`. -/
theorem sum_le_of_few_bad {n : ℕ} (f : Fin n → ℝ) (D : Finset (Fin n)) {a K η : ℝ} (hK : 0 ≤ K)
    (hD : (D.card : ℝ) ≤ η * n) (hgood : ∀ i, i ∉ D → f i ≤ a) (hbad : ∀ i, f i ≤ a + K) :
    ∑ i, f i ≤ (a + K * η) * n := by
  have hterm : ∀ i, f i ≤ a + if i ∈ D then K else 0 := by
    intro i
    by_cases hi : i ∈ D
    · rw [if_pos hi]
      exact hbad i
    · rw [if_neg hi, add_zero]
      exact hgood i hi
  have hsum : ∑ i : Fin n, (a + if i ∈ D then K else 0) = n * a + D.card * K := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have h1 : ∑ i, f i ≤ ∑ i : Fin n, (a + if i ∈ D then K else 0) :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  rw [hsum] at h1
  have h2 := mul_le_mul_of_nonneg_right hD hK
  have h3 : (a + K * η) * n = n * a + η * n * K := by ring
  rw [h3]
  linarith

/-- An average is at least `a - K η` if at most `η n` terms are below `a`, and those by at
most `K`. -/
theorem le_sum_of_few_bad {n : ℕ} (f : Fin n → ℝ) (D : Finset (Fin n)) {a K η : ℝ} (hK : 0 ≤ K)
    (hD : (D.card : ℝ) ≤ η * n) (hgood : ∀ i, i ∉ D → a ≤ f i) (hbad : ∀ i, a - K ≤ f i) :
    (a - K * η) * n ≤ ∑ i, f i := by
  have h : ∑ i, -f i ≤ (-a + K * η) * n :=
    sum_le_of_few_bad (fun i ↦ -f i) D hK hD
      (fun i hi ↦ neg_le_neg (hgood i hi)) (fun i ↦ by
        have hi := hbad i
        show -f i ≤ -a + K
        linarith)
  rw [Finset.sum_neg_distrib] at h
  have h3 : (a - K * η) * n = -((-a + K * η) * n) := by ring
  rw [h3]
  linarith

end GroupApproximation
