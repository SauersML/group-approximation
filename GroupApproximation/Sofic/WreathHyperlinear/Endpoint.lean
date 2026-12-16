import GroupApproximation.Algebra.PermutationalWreath
import GroupApproximation.Sofic.HyperlinearRatio
import GroupApproximation.Sofic.WreathHyperlinear.Build
import GroupApproximation.Sofic.WreathHyperlinear.StrongModel

/-!
# Wreath products of hyperlinear groups are hyperlinear

`isHyperlinear_regularWreath`: if `A` and `H` are hyperlinear then so is the
restricted wreath product `A ≀ H = A^{(H)} ⋊ H`, with no further hypothesis.
`isHyperlinear_regularWreath_iff` adds the converse.

The lamp at a site `x` acts on a projection `p x` of normalized trace
`t = 1/(r+1)`, and as the identity off it.  Two such projections overlap in norm
at most `2t`, so all multiplicative defects are `O(t)`, while different elements
stay `√t / 2` apart, even up to a scalar.  The ratio criterion
`isHyperlinear_of_ratio` only asks that the squared defect, `O(t²)`, be small
against the squared separation, `t/4`.
-/

namespace GroupApproximation

open Matrix WreathHyp

namespace WreathHyp

/-! ## Elements of the regular wreath product -/

section Elements

variable {A H : Type*} [Group A] [Group H]

/-- The lamp configuration of an element. -/
def lampOf (g : Wreath A H H) : H → A := Lamp.toFun g.left

theorem lampOf_mul (g g' : Wreath A H H) (x : H) :
    lampOf (g * g') x = lampOf g x * lampOf g' (g.right⁻¹ * x) := rfl

theorem finite_lampOf (g : Wreath A H H) : {x : H | lampOf g x ≠ 1}.Finite :=
  g.left.2

theorem wreath_ext {g g' : Wreath A H H} (h1 : ∀ x, lampOf g x = lampOf g' x)
    (h2 : g.right = g'.right) : g = g' :=
  SemidirectProduct.ext (Lamp.ext h1) h2

/-- A finite set of sites containing all lamps of `F` and their translates. -/
theorem exists_sites (F : Finset (Wreath A H H)) :
    ∃ E : Finset H, (∀ g ∈ F, ∀ x, lampOf g x ≠ 1 → x ∈ E) ∧
      ∀ g ∈ F, ∀ g' ∈ F, ∀ x, lampOf g' x ≠ 1 → g.right * x ∈ E := by
  classical
  refine ⟨(F.biUnion fun g ↦ (finite_lampOf g).toFinset)
    ∪ F.biUnion fun g ↦ F.biUnion fun g' ↦
      (finite_lampOf g').toFinset.image fun x ↦ g.right * x, ?_, ?_⟩
  · intro g hg x hx
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩)
    exact (finite_lampOf g).mem_toFinset.mpr hx
  · intro g hg g' hg' x hx
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩)
    refine Finset.mem_biUnion.mpr ⟨g', hg', ?_⟩
    exact Finset.mem_image_of_mem (fun x ↦ g.right * x)
      ((finite_lampOf g').mem_toFinset.mpr hx)

/-- A finite set of lamp values containing all those met on `E`. -/
theorem exists_values (F : Finset (Wreath A H H)) (E : Finset H) :
    ∃ K : Finset A, (∀ g ∈ F, ∀ x ∈ E, lampOf g x ∈ K) ∧
      ∀ g ∈ F, ∀ g' ∈ F, ∀ x ∈ E, lampOf g' (g.right⁻¹ * x) ∈ K := by
  classical
  refine ⟨(F.biUnion fun g ↦ E.image (lampOf g))
    ∪ F.biUnion fun g ↦ F.biUnion fun g' ↦
      E.image fun x ↦ lampOf g' (g.right⁻¹ * x), ?_, ?_⟩
  · intro g hg x hx
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩)
    exact Finset.mem_image_of_mem (lampOf g) hx
  · intro g hg g' hg' x hx
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩)
    refine Finset.mem_biUnion.mpr ⟨g', hg', ?_⟩
    exact Finset.mem_image_of_mem (fun x ↦ lampOf g' (g.right⁻¹ * x)) hx

end Elements

/-! ## The constants -/

theorem exists_scale {ε : ℝ} (hε : 0 < ε) (C M : ℝ) :
    ∃ r : ℕ, 4 * C ^ 2 * (1 / ((r : ℝ) + 1)) ≤ ε ∧
      16 * M ^ 2 * (1 / ((r : ℝ) + 1)) ≤ 1 := by
  obtain ⟨r, hr⟩ := exists_nat_ge (4 * C ^ 2 / ε + 16 * M ^ 2)
  have hR : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have h1 : 0 ≤ 4 * C ^ 2 / ε := by positivity
  have h2 : 0 ≤ 16 * M ^ 2 := by positivity
  refine ⟨r, ?_, ?_⟩
  · rw [mul_one_div, div_le_iff₀ hR]
    have h3 : 4 * C ^ 2 / ε ≤ (r : ℝ) + 1 := by linarith
    rw [div_le_iff₀ hε] at h3
    linarith
  · rw [mul_one_div, div_le_iff₀ hR]
    linarith

/-- Two elements of a strong model stay `3/4` apart, up to any scalar. -/
theorem three_quarters_le {Y : FiniteModel} [Nonempty Y] {B B' : Matrix Y Y ℂ}
    (hB : B ∈ Matrix.unitaryGroup Y ℂ) (hB' : B' ∈ Matrix.unitaryGroup Y ℂ)
    (h : Complex.normSq (normTrace Y (B * B'ᴴ)) ≤ 7 / 16) (c : ℂ) :
    3 / 4 ≤ nrm (B - c • B') := by
  apply le_nrm_of_le_hsq (by norm_num)
  have h1 : 1 - Complex.normSq (normTrace Y (B * B'ᴴ)) ≤ hsq (B - c • B') :=
    one_sub_normSq_le hB hB' c
  have h2 : ((3 : ℝ) / 4) ^ 2 = 1 - 7 / 16 := by norm_num
  linarith

/-! ## The models -/

/-- The models required by the ratio criterion. -/
theorem exists_wreath_model {A H : Type*} [Group A] [Group H] (hA : IsHyperlinear A)
    (hH : IsHyperlinear H) (F : Finset (Wreath A H H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : FiniteModel) (Ψ : Wreath A H H → Matrix Y Y ℂ) (δ : ℝ),
      0 < Fintype.card Y ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ g, Ψ g ∈ Matrix.unitaryGroup Y ℂ) ∧
      (∀ g ∈ F, ∀ g' ∈ F, hsDistSq Y (Ψ (g * g')) (Ψ g * Ψ g') ≤ ε * δ) ∧
      (∀ g ∈ F, ∀ g' ∈ F, g ≠ g' →
        Complex.normSq (normTrace Y (Ψ g * (Ψ g')ᴴ)) ≤ 1 - δ) := by
  classical
  -- finite sets of sites, lamp values and base elements
  obtain ⟨E, hE1, hE2⟩ := exists_sites F
  obtain ⟨K, hK1, hK2⟩ := exists_values F E
  let L : Finset H := E ∪ F.image fun g ↦ g.right
  have hLE : ∀ x ∈ E, x ∈ L := fun x hx ↦ Finset.mem_union_left _ hx
  have hLF : ∀ g ∈ F, g.right ∈ L := fun g hg ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun g ↦ g.right) hg)
  -- the scale
  set m : ℝ := (E.card : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let C : ℝ := (6 + 2 * m) * (8 * m ^ 2) + (5 * m + 1)
  let M : ℝ := 16 * m ^ 2 + 8 * m
  have hM : 0 ≤ M := by
    show 0 ≤ 16 * m ^ 2 + 8 * m
    positivity
  obtain ⟨r, hr1, hr2⟩ := exists_scale hε C M
  have hR1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  set t : ℝ := 1 / ((r : ℝ) + 1) with ht
  have ht0 : 0 < t := by
    rw [ht]
    positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by linarith)]
    exact hR1
  have htt : t ^ 2 ≤ t := by nlinarith
  -- strong models of both groups
  have hτ : 0 < min (t ^ 2) (7 / 16) := lt_min (pow_pos ht0 2) (by norm_num)
  obtain ⟨Y, u, hY, hu, _, humul, husep⟩ := exists_strongModel hH L hτ
  obtain ⟨Z, v, hZ, hv, hv1, hvmul, hvsep⟩ := exists_strongModel hA K hτ
  have hτ1 : min (t ^ 2) (7 / 16) ≤ t ^ 2 := min_le_left _ _
  have hτ2 : min (t ^ 2) (7 / 16 : ℝ) ≤ 7 / 16 := min_le_right _ _
  haveI : Nonempty Y := Fintype.card_pos_iff.mp hY
  haveI : Nonempty Z := Fintype.card_pos_iff.mp hZ
  obtain ⟨P₀, hP, hPn, hPo⟩ := exists_thinProj Y r
  let S : LampSystem A H (Space Y Z r) := mkSystem r u v P₀ hu hv hv1 hP
  -- the norm of the thin projection
  set s : ℝ := nrm P₀ with hs
  have hs0 : 0 ≤ s := nrm_nonneg _
  have hss : s ^ 2 = t := by
    rw [hs, nrm_sq]
    exact hPn
  have hs1 : s ≤ 1 := by nlinarith
  have hts : t ≤ s := by nlinarith
  have hMs : M * s ≤ 1 / 4 := by
    by_contra hcon
    have h1 : 1 < 4 * (M * s) := by linarith [not_le.mp hcon]
    have h2 : (4 * (M * s)) ^ 2 = 16 * M ^ 2 * t := by rw [← hss]; ring
    nlinarith
  have hSp : ∀ x, nrm (S.p x) ≤ s := fun x ↦
    ((S.nrm_p x).trans (mkSystem_nrm_P r hu hv hv1 hP)).le
  -- the overlaps
  have hσ0 : 0 ≤ 2 * t := by linarith
  have hσ : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → nrm (S.p x * S.p y) ≤ 2 * t := by
    intro x hx y hy hxy
    refine (mkSystem_overlap r hu hv hv1 hP x y).trans_le ?_
    apply nrm_le_of_hsq_le hσ0
    refine (hPo _ (Submonoid.mul_mem _ (conjTranspose_mem (hu x)) (hu y))).trans ?_
    have h1 : normTrace Y ((u x)ᴴ * u y) = normTrace Y (u y * (u x)ᴴ) := by
      rw [normTrace, normTrace, Matrix.trace_mul_comm]
    have h2 : Complex.normSq (normTrace Y ((u x)ᴴ * u y)) ≤ t ^ 2 := by
      rw [h1]
      exact (husep y (hLE y hy) x (hLE x hx) (Ne.symm hxy)).trans hτ1
    have h3 : 1 / ((r : ℝ) + 1) ^ 2 = t ^ 2 := by rw [ht, div_pow, one_pow]
    rw [h3]
    have h4 : Complex.normSq (normTrace (asModel Y) ((u x)ᴴ * u y)) ≤ t ^ 2 := h2
    nlinarith [sq_nonneg t]
  -- unitaries for the lamp configurations
  have hBex : ∀ f : H → A, ∃ B ∈ Matrix.unitaryGroup (Space Y Z r) ℂ,
      nrm (B - lin S.p E (fun x ↦ S.V (f x))) ≤ 4 * m ^ 2 * (2 * t) := fun f ↦
    exists_unitary_near_lin E S.p_proj (fun x ↦ S.V_mem (f x))
      (fun x y ↦ S.p_V x (f y)) hσ0 hσ
  choose B hBmem hBnear using hBex
  let Ψ : Wreath A H H → Matrix (Space Y Z r) (Space Y Z r) ℂ := fun g ↦
    B (lampOf g) * S.U g.right
  have hΨ : ∀ g, Ψ g ∈ Matrix.unitaryGroup (Space Y Z r) ℂ := fun g ↦
    Submonoid.mul_mem _ (hBmem _) (S.U_mem _)
  have hcard : 0 < Fintype.card (Space Y Z r) := Fintype.card_pos
  refine ⟨asModel (Space Y Z r), Ψ, t / 4, hcard, by linarith, by linarith, hΨ, ?_, ?_⟩
  · -- the multiplicative defect is at most `C t`
    intro g hg g' hg'
    have hdef : nrm (Ψ (g * g') - Ψ g * Ψ g')
        ≤ (6 + 2 * m) * (4 * m ^ 2 * (2 * t)) + (5 * m + 1) * t := by
      refine S.mult_close (f := lampOf g) (f' := lampOf g') (h := g.right)
        (h' := g'.right) (B₁ := B fun x ↦ lampOf g' (g.right⁻¹ * x)) hσ0 hσ le_rfl
        (fun x hx ↦ ⟨hE1 g' hg' x hx, hE2 g hg g' hg' x hx⟩) ?_ ?_ ?_ (hBmem _)
        (hBmem _) (hBnear _) (hBnear _) (hBnear _) (hBnear _)
      · intro x hx
        refine (mkSystem_U_defect r hu hv hv1 hP g.right x).trans_le ?_
        exact (humul _ (hLF g hg) x (hLE x hx)).trans (hτ1.trans htt)
      · refine (mkSystem_U_defect r hu hv hv1 hP g.right g'.right).trans_le ?_
        exact (humul _ (hLF g hg) _ (hLF g' hg')).trans (hτ1.trans htt)
      · intro x hx
        refine (mkSystem_V_defect r hu hv hv1 hP _ _).trans_le ?_
        exact (hvmul _ (hK1 g hg x hx) _ (hK2 g hg g' hg' x hx)).trans (hτ1.trans htt)
    have hCt : (6 + 2 * m) * (4 * m ^ 2 * (2 * t)) + (5 * m + 1) * t = C * t := by
      show _ = ((6 + 2 * m) * (8 * m ^ 2) + (5 * m + 1)) * t
      ring
    rw [hCt] at hdef
    have hsq1 : nrm (Ψ (g * g') - Ψ g * Ψ g') ^ 2 ≤ (C * t) ^ 2 :=
      pow_le_pow_left₀ (nrm_nonneg _) hdef 2
    rw [nrm_sq] at hsq1
    have h1 : (C * t) ^ 2 = 4 * C ^ 2 * t * (t / 4) := by ring
    have h2 : 4 * C ^ 2 * t * (t / 4) ≤ ε * (t / 4) :=
      mul_le_mul_of_nonneg_right hr1 (by linarith)
    exact (hsq_sub_eq (asModel (Space Y Z r)) (Ψ (g * g')) (Ψ g * Ψ g')).symm.le.trans
      (hsq1.trans (h1.le.trans h2))
  · -- different elements are `s / 2` apart, up to the best scalar
    intro g hg g' hg' hne
    set c : ℂ := normTrace (asModel (Space Y Z r)) (Ψ g * (Ψ g')ᴴ) with hcdef
    have hc : ‖c‖ ≤ 1 := norm_normTrace_le_one (hΨ g) (hΨ g')
    have hMt : (16 * m ^ 2 + 8 * m) * t ≤ s / 4 := by
      have h1 : (16 * m ^ 2 + 8 * m) * t = M * s * s := by
        show (16 * m ^ 2 + 8 * m) * t = (16 * m ^ 2 + 8 * m) * s * s
        rw [← hss]
        ring
      have h2 := mul_le_mul_of_nonneg_right hMs hs0
      rw [h1]
      linarith
    have hsep : s / 2 ≤ nrm (Ψ g - c • Ψ g') := by
      by_cases hr : g.right = g'.right
      · -- same base component: some lamp differs
        obtain ⟨x, hx⟩ : ∃ x, lampOf g x ≠ lampOf g' x := by
          by_contra hcon
          exact hne (wreath_ext (fun x ↦ not_not.mp fun h ↦ hcon ⟨x, h⟩) hr)
        have hxE : x ∈ E := by
          by_contra hxE
          have h1 : lampOf g x = 1 := not_not.mp fun h ↦ hxE (hE1 g hg x h)
          have h2 : lampOf g' x = 1 := not_not.mp fun h ↦ hxE (hE1 g' hg' x h)
          exact hx (h1.trans h2.symm)
        have h1 : nrm (S.P * (S.V (lampOf g x) - c • S.V (lampOf g' x)))
            ≤ nrm (B (lampOf g) * S.U g.right - c • (B (lampOf g') * S.U g.right))
              + 2 * (4 * m ^ 2 * (2 * t) + m * (2 * (2 * t))) :=
          S.sep_same hσ0 hσ (hBnear (lampOf g)) (hBnear (lampOf g')) hxE hc g.right
        have h2 : nrm (S.P * (S.V (lampOf g x) - c • S.V (lampOf g' x)))
            = s * nrm (v (lampOf g x) - c • v (lampOf g' x)) :=
          mkSystem_P_sep r hu hv hv1 hP _ _ c
        have h3 : 3 / 4 ≤ nrm (v (lampOf g x) - c • v (lampOf g' x)) :=
          three_quarters_le (hv _) (hv _)
            ((hvsep _ (hK1 g hg x hxE) _ (hK1 g' hg' x hxE) hx).trans hτ2) c
        have h4 : s * (3 / 4) ≤ s * nrm (v (lampOf g x) - c • v (lampOf g' x)) :=
          mul_le_mul_of_nonneg_left h3 hs0
        have h5 : Ψ g - c • Ψ g'
            = B (lampOf g) * S.U g.right - c • (B (lampOf g') * S.U g.right) := by
          show B (lampOf g) * S.U g.right - c • (B (lampOf g') * S.U g'.right) = _
          rw [hr]
        have h6 : 2 * (4 * m ^ 2 * (2 * t) + m * (2 * (2 * t)))
            = (16 * m ^ 2 + 8 * m) * t := by ring
        rw [h5]
        rw [h2, h6] at h1
        linarith
      · -- different base components
        have h1 : nrm (S.U g.right - c • S.U g'.right)
            ≤ nrm (B (lampOf g) * S.U g.right - c • (B (lampOf g') * S.U g'.right))
              + 2 * (4 * m ^ 2 * (2 * t) + m * (2 * s)) :=
          S.sep_diff (hBnear (lampOf g)) (hBnear (lampOf g')) hSp hc g.right g'.right
        have h2 : nrm (S.U g.right - c • S.U g'.right)
            = nrm (u g.right - c • u g'.right) :=
          mkSystem_U_sep r hu hv hv1 hP _ _ c
        have h3 : 3 / 4 ≤ nrm (u g.right - c • u g'.right) :=
          three_quarters_le (hu _) (hu _)
            ((husep _ (hLF g hg) _ (hLF g' hg') hr).trans hτ2) c
        have h4 : 2 * (4 * m ^ 2 * (2 * t) + m * (2 * s)) ≤ M * s := by
          have h5 : 16 * m ^ 2 * t ≤ 16 * m ^ 2 * s :=
            mul_le_mul_of_nonneg_left hts (by positivity)
          have h6 : 0 ≤ m * s := mul_nonneg hm hs0
          have h7 : M * s = 16 * m ^ 2 * s + 8 * (m * s) := by
            show (16 * m ^ 2 + 8 * m) * s = _
            ring
          have h8 : 2 * (4 * m ^ 2 * (2 * t) + m * (2 * s))
              = 16 * m ^ 2 * t + 4 * (m * s) := by ring
          rw [h7, h8]
          linarith
        rw [h2] at h1
        show s / 2 ≤ nrm (B (lampOf g) * S.U g.right - c • (B (lampOf g') * S.U g'.right))
        linarith
    have h1 : (s / 2) ^ 2 ≤ nrm (Ψ g - c • Ψ g') ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsep 2
    have h2 : hsq (Ψ g - c • Ψ g') = 1 - Complex.normSq c :=
      hsq_sub_normTrace_smul (hΨ g) (hΨ g')
    have h3 : (s / 2) ^ 2 = t / 4 := by
      rw [div_pow, hss]
      norm_num
    rw [nrm_sq, h2, h3] at h1
    linarith

end WreathHyp

/-- **Wreath products of hyperlinear groups are hyperlinear.**  Here
`Wreath A H H` is the restricted wreath product `A^{(H)} ⋊ H`, with `H` acting
on the sites `H` by left multiplication. -/
theorem isHyperlinear_regularWreath {A H : Type*} [Group A] [Group H]
    (hA : IsHyperlinear A) (hH : IsHyperlinear H) :
    IsHyperlinear (Wreath A H H) :=
  isHyperlinear_of_ratio fun F _ hε ↦ exists_wreath_model hA hH F hε

/-- The restricted wreath product is hyperlinear exactly when both factors are. -/
theorem isHyperlinear_regularWreath_iff {A H : Type*} [Group A] [Group H] :
    IsHyperlinear (Wreath A H H) ↔ IsHyperlinear A ∧ IsHyperlinear H := by
  classical
  constructor
  · intro h
    constructor
    · refine isHyperlinear_of_injective
        ((SemidirectProduct.inl : Lamp A H →* Wreath A H H).comp
          (Lamp.singleHom (1 : H))) (fun a b hab ↦ ?_) h
      have h0 : Lamp.single (1 : H) a = Lamp.single (1 : H) b :=
        SemidirectProduct.inl_injective hab
      have h1 := congrArg (fun f : Lamp A H ↦ f.toFun 1) h0
      simpa using h1
    · exact isHyperlinear_of_injective
        (SemidirectProduct.inr : H →* Wreath A H H) SemidirectProduct.inr_injective h
  · rintro ⟨hA, hH⟩
    exact isHyperlinear_regularWreath hA hH

end GroupApproximation
