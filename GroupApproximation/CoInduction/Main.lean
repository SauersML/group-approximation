import GroupApproximation.Algebra.AmenableInt
import GroupApproximation.CoInduction.Induced
import GroupApproximation.CoInduction.PingPong
import GroupApproximation.CoInduction.PullBack

/-!
# Burton and Kechris, Problem 3.24: the answer is no

The first example: `Δ = SL₃(𝔽₂[t]) × ℤ`, and `Γ` is the first factor. `Δ` acts on `A = 𝔽₂[t]³` by
matrices, `ℤ` acts trivially, and `X` is the compact group of all additive maps `A → ℤ/2` with its
Haar measure. The action of `Δ` on `X` is not weakly contained in the action that is co-induced from
its restriction to `Γ`, for every choice of representatives (`not_containedInCoinduced`).

The proof. Weak containment would give three functions `f₁, f₂, f₃` with the values `1` and `-1` on
the co-induced space that behave like the characters of `e₁, e₂, e₁ + e₂`. The matrices that fix
`e₁` force the coefficients of `f₁` onto the line of `e₁` (`counting`). Since `f₁ f₂ f₃` is almost
`1`, one coefficient of `f₁` is larger than `9/10` (`exists_large`). The generator of `ℤ` hardly
changes `f₁`, so this coefficient belongs to a function with finite support on `ℤ` that is invariant
under translation. So it belongs to `0`, and it is the integral of `f₁`. But this integral is almost
`0`.

Counterexamples pull back along surjective homomorphisms (`IsCounterexample.comap`). So there is
one with `Δ = F × ℤ` and `Γ = F × 1` for every countable group `F` that maps onto `SL₃(𝔽₂[t])`, in
particular for the free group of countable rank.
-/

set_option autoImplicit false

namespace CoInduction

open MeasureTheory Polynomial
open scoped MatrixGroups

noncomputable section

/-! ### The group -/

/-- The group `SL₃(𝔽₂[t]) × ℤ`. -/
abbrev Δ : Type := SL(3, R) × Multiplicative ℤ

/-- The first factor. -/
abbrev Γ : Subgroup Δ := (MonoidHom.snd SL(3, R) (Multiplicative ℤ)).ker

/-- `Δ` acts on `A` through its first factor. -/
instance : DistribMulAction Δ A where
  smul δ v := δ.1.1.mulVec v
  one_smul v := Matrix.one_mulVec v
  mul_smul g h v := (Matrix.mulVec_mulVec v g.1.1 h.1.1).symm
  smul_zero δ := Matrix.mulVec_zero δ.1.1
  smul_add δ v w := Matrix.mulVec_add δ.1.1 v w

theorem smul_eq (δ : Δ) (v : A) (i : Fin 3) :
    (δ • v) i = δ.1.1 i 0 * v 0 + δ.1.1 i 1 * v 1 + δ.1.1 i 2 * v 2 := by
  change ∑ j, δ.1.1 i j * v j = _
  exact Fin.sum_univ_three _

/-- The matrix that adds `p` times the third coordinate to the second one. -/
def shearA (p : R) : Δ :=
  (⟨!![1, 0, 0; 0, 1, p; 0, 0, 1], by simp [Matrix.det_fin_three]⟩, 1)

/-- The matrix that adds `p` times the second coordinate to the third one. -/
def shearB (p : R) : Δ :=
  (⟨!![1, 0, 0; 0, 1, 0; 0, p, 1], by simp [Matrix.det_fin_three]⟩, 1)

/-- The matrix that exchanges the first two coordinates; its determinant is `-1 = 1`. -/
def swap : Δ :=
  (⟨!![0, 1, 0; 1, 0, 0; 0, 0, 1], by simp [Matrix.det_fin_three, CharTwo.neg_eq]⟩, 1)

/-- The matrix that adds the first coordinate to the second one. -/
def shearC : Δ :=
  (⟨!![1, 0, 0; 1, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩, 1)

/-- The generator of `ℤ`. -/
def shift : Δ := (1, Multiplicative.ofAdd 1)

theorem shearA_inv_smul (p : R) (v : A) : (shearA p)⁻¹ • v = ![v 0, v 1 + -p * v 2, v 2] := by
  rw [inv_smul_eq_iff]
  refine ext_three ?_ ?_ ?_
  · rw [smul_eq]
    change v 0 = 1 * v 0 + 0 * (v 1 + -p * v 2) + 0 * v 2
    ring
  · rw [smul_eq]
    change v 1 = 0 * v 0 + 1 * (v 1 + -p * v 2) + p * v 2
    ring
  · rw [smul_eq]
    change v 2 = 0 * v 0 + 0 * (v 1 + -p * v 2) + 1 * v 2
    ring

theorem shearB_inv_smul (p : R) (v : A) : (shearB p)⁻¹ • v = ![v 0, v 1, v 2 + -p * v 1] := by
  rw [inv_smul_eq_iff]
  refine ext_three ?_ ?_ ?_
  · rw [smul_eq]
    change v 0 = 1 * v 0 + 0 * v 1 + 0 * (v 2 + -p * v 1)
    ring
  · rw [smul_eq]
    change v 1 = 0 * v 0 + 1 * v 1 + 0 * (v 2 + -p * v 1)
    ring
  · rw [smul_eq]
    change v 2 = 0 * v 0 + p * v 1 + 1 * (v 2 + -p * v 1)
    ring

theorem swap_inv_smul (v : A) : swap⁻¹ • v = ![v 1, v 0, v 2] := by
  rw [inv_smul_eq_iff]
  refine ext_three ?_ ?_ ?_
  · rw [smul_eq]
    change v 0 = 0 * v 1 + 1 * v 0 + 0 * v 2
    ring
  · rw [smul_eq]
    change v 1 = 1 * v 1 + 0 * v 0 + 0 * v 2
    ring
  · rw [smul_eq]
    change v 2 = 0 * v 1 + 0 * v 0 + 1 * v 2
    ring

theorem shearC_inv_smul (v : A) : shearC⁻¹ • v = ![v 0, v 1 - v 0, v 2] := by
  rw [inv_smul_eq_iff]
  refine ext_three ?_ ?_ ?_
  · rw [smul_eq]
    change v 0 = 1 * v 0 + 0 * (v 1 - v 0) + 0 * v 2
    ring
  · rw [smul_eq]
    change v 1 = 1 * v 0 + 1 * (v 1 - v 0) + 0 * v 2
    ring
  · rw [smul_eq]
    change v 2 = 0 * v 0 + 0 * (v 1 - v 0) + 1 * v 2
    ring

theorem shift_inv_smul (v : A) : shift⁻¹ • v = v := by
  rw [inv_smul_eq_iff]
  exact (Matrix.one_mulVec v).symm

/-! ### Three vectors -/

/-- The first basis vector. -/
def u₁ : A := ![1, 0, 0]

/-- The second basis vector. -/
def u₂ : A := ![0, 1, 0]

/-- The sum of the first two basis vectors. -/
def u₃ : A := ![1, 1, 0]

theorem u₁_add_u₂ : u₁ + u₂ = u₃ :=
  ext_three (add_zero (1 : R)) (zero_add (1 : R)) (add_zero (0 : R))

theorem one_ne : (1 : R) ≠ 0 := one_ne_zero

theorem u₁_ne : u₁ ≠ 0 := fun h => one_ne (congrFun h 0)

theorem u₂_ne : u₂ ≠ 0 := fun h => one_ne (congrFun h 1)

theorem u₃_ne : u₃ ≠ 0 := fun h => one_ne (congrFun h 0)

theorem shearA_u₁ (p : R) : shearA p • u₁ = u₁ := by
  refine (inv_smul_eq_iff.mp ?_).symm
  rw [shearA_inv_smul]
  refine ext_three rfl ?_ rfl
  change (0 : R) + -p * 0 = 0
  ring

theorem shearB_u₁ (p : R) : shearB p • u₁ = u₁ := by
  refine (inv_smul_eq_iff.mp ?_).symm
  rw [shearB_inv_smul]
  refine ext_three rfl rfl ?_
  change (0 : R) + -p * 0 = 0
  ring

theorem swap_u₁ : swap • u₁ = u₂ := by
  refine (inv_smul_eq_iff.mp ?_).symm
  rw [swap_inv_smul]
  exact ext_three rfl rfl rfl

theorem shearC_u₁ : shearC • u₁ = u₃ := by
  refine (inv_smul_eq_iff.mp ?_).symm
  rw [shearC_inv_smul]
  exact ext_three rfl (sub_self (1 : R)) rfl

theorem shift_u₁ : shift • u₁ = u₁ := (inv_smul_eq_iff.mp (shift_inv_smul u₁)).symm

/-! ### The quotient -/

/-- The integer that belongs to a coset. -/
def level (c : Δ ⧸ Γ) : Multiplicative ℤ :=
  QuotientGroup.kerLift (MonoidHom.snd SL(3, R) (Multiplicative ℤ)) c

theorem level_injective : Function.Injective level := QuotientGroup.kerLift_injective _

theorem level_surjective : Function.Surjective level := fun z =>
  ⟨QuotientGroup.mk ((1, z) : Δ), QuotientGroup.kerLift_mk _ _⟩

theorem level_smul (δ : Δ) (c : Δ ⧸ Γ) : level (δ • c) = δ.2 * level c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  have h1 : level (QuotientGroup.mk (δ * g)) = (δ * g).2 := QuotientGroup.kerLift_mk _ _
  have h2 : level (QuotientGroup.mk g) = g.2 := QuotientGroup.kerLift_mk _ _
  rw [h2]
  exact h1

/-- The first factor acts trivially on the cosets. -/
theorem smul_coset {δ : Δ} (hδ : δ.2 = 1) (c : Δ ⧸ Γ) : δ • c = c := by
  refine level_injective ?_
  rw [level_smul, hδ, one_mul]

theorem actsAmenably : ActsAmenably Δ (Δ ⧸ Γ) := by
  obtain ⟨M⟩ := GroupApproximation.Amenability.isAmenable_of_hasInvariantMean
    GroupApproximation.Amenability.hasInvariantMean_int
  have h1 : M.measure (level '' Set.univ) = 1 := by
    rw [Set.image_univ, level_surjective.range_eq]
    exact M.measure_univ
  have h2 : ∀ s t : Set (Δ ⧸ Γ), Disjoint s t →
      M.measure (level '' (s ∪ t)) = M.measure (level '' s) + M.measure (level '' t) := by
    intro s t hst
    rw [Set.image_union]
    exact M.additive _ _ ((Set.disjoint_image_iff level_injective).mpr hst)
  have h3 : ∀ (δ : Δ) (s : Set (Δ ⧸ Γ)),
      M.measure (level '' ((fun c => δ • c) '' s)) = M.measure (level '' s) := by
    intro δ s
    have h : level '' ((fun c => δ • c) '' s) = (fun z => δ.2 * z) '' (level '' s) := by
      rw [Set.image_image, Set.image_image]
      exact Set.image_congr fun c _ => level_smul δ c
    rw [h]
    exact M.invariant δ.2 _
  exact ⟨fun s => M.measure (level '' s), fun s => M.nonneg _, h1, h2, h3⟩

/-! ### Cardinalities -/

instance : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)

instance : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)

instance : Countable R := Cardinal.mk_le_aleph0_iff.mp
  (cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))

instance : Countable SL(3, R) := by
  have h : Function.Injective fun (g : SL(3, R)) (i j : Fin 3) => g.1 i j := fun g h hgh =>
    Subtype.ext (Matrix.ext fun i j => congrFun (congrFun hgh i) j)
  exact h.countable

instance : Infinite A := by
  refine Infinite.of_injective (fun p : R => (![p, 0, 0] : A)) fun p q h => ?_
  exact congrFun h 0

theorem infinite_Γ : Infinite Γ := by
  refine Infinite.of_injective
    (fun p : R => (⟨shearA p, MonoidHom.mem_ker.mpr rfl⟩ : Γ)) fun p q h => ?_
  exact congrArg (fun g : Γ => g.1.1.1 1 2) h

theorem infinite_quotient : Infinite (Δ ⧸ Γ) := Infinite.of_surjective level level_surjective

/-! ### The shift has no finite orbits -/

theorem eq_zero_of_shift {p : Δ ⧸ Γ →₀ A} (hp : (tr shift).symm p = p) : p = 0 := by
  by_contra hne
  obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.mpr hne
  have h1 : ∀ x, p (shift • x) = p x := by
    intro x
    have h2 := tr_symm_apply shift p x
    rw [hp, shift_inv_smul] at h2
    exact h2.symm
  obtain ⟨f, hf0, hf⟩ : ∃ f : ℕ → Δ ⧸ Γ, f 0 = c ∧ ∀ n, f (n + 1) = shift • f n :=
    ⟨fun n => (fun x => shift • x)^[n] c, rfl, fun n => Function.iterate_succ_apply' _ n c⟩
  have hlevel : ∀ n, level (f n) = Multiplicative.ofAdd (n : ℤ) * level c := by
    intro n
    induction n with
    | zero => rw [hf0, Nat.cast_zero, ofAdd_zero, one_mul]
    | succ n ih =>
      have h3 : shift.2 * Multiplicative.ofAdd (n : ℤ)
          = Multiplicative.ofAdd ((n + 1 : ℕ) : ℤ) := by
        change Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (n : ℤ) = _
        rw [← ofAdd_add, Nat.cast_succ, add_comm]
      rw [hf, level_smul, ih, ← mul_assoc, h3]
  have hinj : Function.Injective f := by
    intro n m hnm
    have h2 := congrArg level hnm
    rw [hlevel, hlevel] at h2
    exact Nat.cast_injective (Multiplicative.ofAdd.injective (mul_right_cancel h2))
  have hmem : ∀ n, f n ∈ (p.support : Set (Δ ⧸ Γ)) := by
    intro n
    have h2 : p (f n) = p c := by
      induction n with
      | zero => rw [hf0]
      | succ n ih => rw [hf, h1, ih]
    refine Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr ?_)
    rw [h2]
    exact Finsupp.mem_support_iff.mp hc
  exact Set.infinite_of_injective_forall_mem hinj hmem p.support.finite_toSet

/-! ### The action of the matrices on functions -/

section Coordinates

variable (p : R) (k : Δ ⧸ Γ →₀ A) (c : Δ ⧸ Γ)

theorem shearA_symm :
    (tr (shearA p)).symm k c = ![k c 0, k c 1 + -p * k c 2, k c 2] := by
  rw [tr_symm_apply, smul_coset (δ := shearA p) rfl, shearA_inv_smul]

theorem shearA_symm_one : (tr (shearA p)).symm k c 1 = k c 1 + -p * k c 2 :=
  congrFun (shearA_symm p k c) 1

theorem shearA_symm_two : (tr (shearA p)).symm k c 2 = k c 2 := congrFun (shearA_symm p k c) 2

theorem shearB_symm :
    (tr (shearB p)).symm k c = ![k c 0, k c 1, k c 2 + -p * k c 1] := by
  rw [tr_symm_apply, smul_coset (δ := shearB p) rfl, shearB_inv_smul]

theorem shearB_symm_one : (tr (shearB p)).symm k c 1 = k c 1 := congrFun (shearB_symm p k c) 1

theorem shearB_symm_two : (tr (shearB p)).symm k c 2 = k c 2 + -p * k c 1 :=
  congrFun (shearB_symm p k c) 2

theorem swap_symm : (tr swap).symm k c = ![k c 1, k c 0, k c 2] := by
  rw [tr_symm_apply, smul_coset (δ := swap) rfl, swap_inv_smul]

theorem shearC_symm : (tr shearC).symm k c = ![k c 0, k c 1 - k c 0, k c 2] := by
  rw [tr_symm_apply, smul_coset (δ := shearC) rfl, shearC_inv_smul]

end Coordinates

theorem swap_lines {k : Δ ⧸ Γ →₀ A} (hk : k ∉ valuesIn line₂) :
    (tr swap).symm k ∉ valuesIn line₁ := by
  intro h
  refine hk (mem_valuesIn.mpr fun c => mem_line₂.mpr ?_)
  have h1 := mem_valuesIn.mp h c
  rw [swap_symm] at h1
  have h2 : k c 0 = 0 := (mem_line₁.mp h1).1
  have h3 : k c 2 = 0 := (mem_line₁.mp h1).2
  exact ⟨h2, h3⟩

theorem shearC_lines {k : Δ ⧸ Γ →₀ A} (hk : k ∉ valuesIn line₃) :
    (tr shearC).symm k ∉ valuesIn line₁ := by
  intro h
  refine hk (mem_valuesIn.mpr fun c => mem_line₃.mpr ?_)
  have h1 := mem_valuesIn.mp h c
  rw [shearC_symm] at h1
  have h2 : k c 1 - k c 0 = 0 := (mem_line₁.mp h1).1
  have h3 : k c 2 = 0 := (mem_line₁.mp h1).2
  exact ⟨(sub_eq_zero.mp h2).symm, h3⟩

/-- An almost invariant function has small mass outside the first line. -/
theorem mass_line₁ (c : (Δ ⧸ Γ →₀ A) →₀ ℝ) {η : ℝ}
    (h1 : ∑' k, (c ((tr (shearA X)).symm k) - c k) ^ 2 ≤ η)
    (h2 : ∑' k, (c ((tr (shearA (X ^ 2))).symm k) - c k) ^ 2 ≤ η)
    (h3 : ∑' k, (c ((tr (shearB X)).symm k) - c k) ^ 2 ≤ η)
    (h4 : ∑' k, (c ((tr (shearB (X ^ 2))).symm k) - c k) ^ 2 ≤ η) :
    mass ((valuesIn line₁ : AddSubgroup (Δ ⧸ Γ →₀ A)) : Set (Δ ⧸ Γ →₀ A))ᶜ c ≤ 27 * η := by
  refine counting (D₁ := one) (D₂ := two) c (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
    (fun k hk l hl h => ?_) (fun k hk => ?_) (fun k hk => ?_) (fun k hk l hl h => ?_) h1 h2 h3 h4
  · by_cases h : k ∈ two
    · exact Or.inr h
    · exact Or.inl ⟨hk, h⟩
  · exact shear_one natDegree_t hk (shearA_symm_one X k) (shearA_symm_two X k)
  · exact shear_one natDegree_t2 hk (shearA_symm_one (X ^ 2) k) (shearA_symm_two (X ^ 2) k)
  · have e2 : ∀ c, l c 2 = k c 2 := by
      intro c
      rw [← shearA_symm_two (X ^ 2) l c, ← h, shearA_symm_two]
    refine hl.2 (shear_one natDegree_diff hk (fun c => ?_) e2)
    have e1 : k c 1 + -X * k c 2 = l c 1 + -X ^ 2 * l c 2 := by
      rw [← shearA_symm_one, ← shearA_symm_one, h]
    rw [e2] at e1
    linear_combination -e1
  · exact shear_two natDegree_t hk (shearB_symm_one X k) (shearB_symm_two X k)
  · exact shear_two natDegree_t2 hk (shearB_symm_one (X ^ 2) k) (shearB_symm_two (X ^ 2) k)
  · have e2 : ∀ c, l c 1 = k c 1 := by
      intro c
      rw [← shearB_symm_one (X ^ 2) l c, ← h, shearB_symm_one]
    refine (shear_two natDegree_diff hk e2 fun c => ?_).2 hl
    have e1 : k c 2 + -X * k c 1 = l c 2 + -X ^ 2 * l c 1 := by
      rw [← shearB_symm_two, ← shearB_symm_two, h]
    rw [e2] at e1
    linear_combination -e1

/-! ### The answer -/

theorem valuesIn_eq_zero {L M : AddSubgroup A} (h : ∀ v, v ∈ L → v ∈ M → v = 0)
    (k : Δ ⧸ Γ →₀ A) (h1 : k ∈ valuesIn L) (h2 : k ∈ valuesIn M) : k = 0 :=
  Finsupp.ext fun c => h (k c) (h1 c) (h2 c)

/-- The action of `Δ` on `TwoDual A` is not weakly contained in the action that is co-induced from
its restriction to `Γ`, for every choice of representatives. -/
theorem not_containedInCoinduced {σ : Δ ⧸ Γ → Δ} (hσ : IsSection Γ σ) :
    ¬ContainedInCoinduced (X := TwoDual A) (haar A) hσ := by
  classical
  intro hW
  have hw := isWalsh_psi (A := A) σ
  have hx := isWalsh_chi A
  have n13 : u₁ + u₃ ≠ 0 := fun h => one_ne ((zero_add (1 : R)).symm.trans (congrFun h 1))
  have n23 : u₂ + u₃ ≠ 0 := fun h => one_ne ((zero_add (1 : R)).symm.trans (congrFun h 0))
  have n12 : u₁ + u₂ ≠ 0 := by
    rw [u₁_add_u₂]
    exact u₃_ne
  have m1 : (haar A).real (kernel u₁) = 1 / 2 := real_character hx u₁_ne
  have m2 : (haar A).real (kernel u₂) = 1 / 2 := real_character hx u₂_ne
  have m3 : (haar A).real (kernel u₃) = 1 / 2 := real_character hx u₃_ne
  have hsub : kernel u₁ ∩ kernel u₂ ⊆ kernel u₃ := by
    rw [← u₁_add_u₂]
    exact kernel_inter_subset u₁ u₂
  obtain ⟨c, hsq, hc0, hint, hinv⟩ := exists_coefficients
    (α := fun (δ : Δ) (x : TwoDual A) => δ • x) hw (generateFrom_trig σ)
    (measurePreserving_coinduced hσ) (coinduced_inv hσ) (coinduced_inv' hσ) (coinduced_one hσ)
    (one_smul Δ) tr (psi_coinduced hσ) hW
    ![kernel u₁, kernel u₂, kernel u₃, kernel u₁ ∩ kernel u₂]
    (Fin.forall_fin_succ.mpr ⟨measurableSet_kernel u₁, Fin.forall_fin_succ.mpr
      ⟨measurableSet_kernel u₂, Fin.forall_fin_two.mpr ⟨measurableSet_kernel u₃,
        (measurableSet_kernel u₁).inter (measurableSet_kernel u₂)⟩⟩⟩)
    m1 m2 m3 (real_character_inter hx u₁_ne u₂_ne n12) (real_character_inter hx u₁_ne u₃_ne n13)
    (real_character_inter hx u₂_ne u₃_ne n23) rfl hsub
    {shearA X, shearA (X ^ 2), shearB X, shearB (X ^ 2), swap, shearC, shift}
    (ε := 1 / 10000000) (by norm_num)
  have fixes : ∀ δ : Δ, δ • u₁ = u₁ → (fun x : TwoDual A => δ • x) '' kernel u₁ = kernel u₁ :=
    fun δ hδ => (smul_kernel δ u₁).trans (congrArg kernel hδ)
  have e1 := hinv (shearA X) (by simp) 0 m1 (fixes _ (shearA_u₁ X))
  have e2 := hinv (shearA (X ^ 2)) (by simp) 0 m1 (fixes _ (shearA_u₁ (X ^ 2)))
  have e3 := hinv (shearB X) (by simp) 0 m1 (fixes _ (shearB_u₁ X))
  have e4 := hinv (shearB (X ^ 2)) (by simp) 0 m1 (fixes _ (shearB_u₁ (X ^ 2)))
  have e5 := hinv swap (by simp) 1 m2 ((smul_kernel swap u₁).trans (congrArg kernel swap_u₁))
  have e6 := hinv shearC (by simp) 2 m3
    ((smul_kernel shearC u₁).trans (congrArg kernel shearC_u₁))
  have e7 := hinv shift (by simp) 0 m1 (fixes _ shift_u₁)
  have o1 := mass_line₁ (c 0) e1 e2 e3 e4
  have o2 := mass_compl_le (D := ((valuesIn line₂ : AddSubgroup (Δ ⧸ Γ →₀ A)) : Set (Δ ⧸ Γ →₀ A)))
    (E := ((valuesIn line₁ : AddSubgroup (Δ ⧸ Γ →₀ A)) : Set (Δ ⧸ Γ →₀ A))) (c 0) (c 1)
    (tr swap).symm (fun k hk => swap_lines hk) e5
  have o3 := mass_compl_le (D := ((valuesIn line₃ : AddSubgroup (Δ ⧸ Γ →₀ A)) : Set (Δ ⧸ Γ →₀ A)))
    (E := ((valuesIn line₁ : AddSubgroup (Δ ⧸ Γ →₀ A)) : Set (Δ ⧸ Γ →₀ A))) (c 0) (c 2)
    (tr shearC).symm (fun k hk => shearC_lines hk) e6
  obtain ⟨p, hp⟩ := exists_large hw (valuesIn_eq_zero fun _ => line₁₂)
    (valuesIn_eq_zero fun _ => line₁₃) (valuesIn_eq_zero fun _ => line₂₃) (c 0) (c 1) (c 2) (hsq 0)
    (hsq 1) (hsq 2) (by linarith) (by linarith) (by linarith) (by linarith)
  have hfix := fixed_of_large (c 0) (s := (tr shift).symm) (hw.mass_eq_one (hsq 0))
    (by linarith) hp
  rw [eq_zero_of_shift hfix] at hp
  linarith

/-- The first example. -/
theorem isCounterexample : IsCounterexample Δ Γ :=
  ⟨inferInstance, inferInstance, infinite_Γ, infinite_quotient, actsAmenably, TwoDual A,
    inferInstance, inferInstance, inferInstance, inferInstance, haar A, inferInstance,
    haar_singleton, inferInstance, fun _ hσ => not_containedInCoinduced hσ⟩

/-- There is a counterexample for `F × 1 ≤ F × ℤ` whenever `F` maps onto `SL₃(𝔽₂[t])`. -/
theorem isCounterexample_of_surjective (F : Type) [Group F] [Countable F] (q : F →* SL(3, R))
    (hq : Function.Surjective q) : IsCounterexample (F × Multiplicative ℤ) (firstFactor F) := by
  have h : firstFactor F = Γ.comap (q.prodMap (MonoidHom.id (Multiplicative ℤ))) :=
    Subgroup.ext fun _ => Iff.rfl
  rw [h]
  refine isCounterexample.comap fun g => ?_
  obtain ⟨f, hf⟩ := hq g.1
  exact ⟨(f, g.2), Prod.ext hf rfl⟩

/-- Every countable group is a quotient of the free group of countable rank. -/
theorem exists_surjective_freeGroup (H : Type) [Group H] [Countable H] :
    ∃ q : FreeGroup ℕ →* H, Function.Surjective q := by
  obtain ⟨f, hf⟩ := exists_surjective_nat H
  refine ⟨FreeGroup.lift f, fun h => ?_⟩
  obtain ⟨n, rfl⟩ := hf h
  exact ⟨FreeGroup.of n, FreeGroup.lift_apply_of⟩

theorem countable_freeGroup : Countable (FreeGroup ℕ) :=
  Function.Surjective.countable (f := (FreeGroup.mk : List (ℕ × Bool) → FreeGroup ℕ)) fun g =>
    Quot.exists_rep g

/-- The counterexample with the free group of countable rank. -/
theorem isCounterexample_freeGroup :
    IsCounterexample (FreeGroup ℕ × Multiplicative ℤ) (firstFactor (FreeGroup ℕ)) := by
  obtain ⟨q, hq⟩ := exists_surjective_freeGroup SL(3, R)
  have := countable_freeGroup
  exact isCounterexample_of_surjective _ q hq

/-- **Burton and Kechris, Problem 3.24.** The answer is no. For every countable group `F` that
maps onto `SL₃(𝔽₂[t])` there is a counterexample with `Δ = F × ℤ` and `Γ = F × 1`, a normal
subgroup of infinite index. In particular there is one for the free group of countable rank. -/
theorem problem_3_24 :
    ¬Problem324 ∧
      (∀ (F : Type) [Group F] [Countable F]
        (q : F →* Matrix.SpecialLinearGroup (Fin 3) (Polynomial (ZMod 2))), Function.Surjective q →
          IsCounterexample (F × Multiplicative ℤ) (firstFactor F)) ∧
      IsCounterexample (FreeGroup ℕ × Multiplicative ℤ) (firstFactor (FreeGroup ℕ)) :=
  ⟨isCounterexample.not_problem324, fun F _ _ q hq => isCounterexample_of_surjective F q hq,
    isCounterexample_freeGroup⟩

end

end CoInduction
