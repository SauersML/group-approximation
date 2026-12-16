import GroupApproximation.LochNess.HalfPlane.Crossing
import GroupApproximation.LochNess.InterlaceSystem
import GroupApproximation.LochNess.LevelsCover

/-!
# The images of a circle as a family of crossing curves

`InterlaceSystem.lean` makes a system with projections out of a `Family` of curves. Here the images
of the `n`-th circle of the surface become such a family, and the twists about the circle are
unbounded on it.

* `circleRep Γ n w`: the generators of the stabilizers of all lines over the curve `w`, that is
  `φ (circleGen n)` and its inverse, where `φ` belongs to a lift of a homeomorphism that carries the
  circle to `w`.
* `circleFamily`: this is a `Family`.
* `unbounded`: the powers of a twist about the circle move every other curve arbitrarily far.
* `exists_index_two_of_comparison`: the mapping class group has a subgroup of index 2.

What the proofs need from the matrices `M` of the group is `IsRep M` and `Comparison M`: a line
crosses an element if and only if the axes of the matrices cross.
-/

noncomputable section

namespace GroupApproximation.LochNess

open Set Filter

/-! ### Lines -/

theorem eq_or_eq_inv_of_zpowers {F : Type*} [Group F] {a b : F} (hb : ∀ n : ℤ, b ^ n = 1 → n = 0)
    (h : Subgroup.zpowers a = Subgroup.zpowers b) : a = b ∨ a = b⁻¹ := by
  have ha : a ∈ Subgroup.zpowers b := by
    rw [← h]
    exact Subgroup.mem_zpowers a
  have hb' : b ∈ Subgroup.zpowers a := by
    rw [h]
    exact Subgroup.mem_zpowers b
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 ha
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hb'
  have h1 : b ^ (m * n - 1) = 1 := by
    rw [zpow_sub, zpow_mul, hm, hn, zpow_one, mul_inv_cancel]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (sub_eq_zero.1 (hb _ h1)) with h3 | h3
  · exact Or.inl (by rw [← hm, h3, zpow_one])
  · exact Or.inr (by rw [← hm, h3, zpow_neg_one])

namespace Line

variable {F P : Type*} [TopologicalSpace P] [Group F] [MulAction F P]

/-- The same line with the opposite direction. -/
def rev (l : Line F P) : Line F P where
  chart := l.chart.trans ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ))
  gen := l.gen⁻¹
  chart_gen x := by
    have h := l.chart_gen (l.gen⁻¹ • x)
    rw [smul_inv_smul] at h
    have h1 : (l.chart x).1 = (l.chart (l.gen⁻¹ • x)).1 + 1 := congrArg Prod.fst h
    have h2' := congrArg Prod.snd h
    have h2 : (l.chart x).2 = (l.chart (l.gen⁻¹ • x)).2 := h2'
    have h3 : -(l.chart (l.gen⁻¹ • x)).1 = -(l.chart x).1 + 1 := by
      rw [h1]
      ring
    exact Prod.ext h3 h2.symm
  disjoint g hg := by
    rw [Subgroup.zpowers_inv] at hg
    exact l.disjoint g hg

theorem below_map {l : Line F P} {k : P ≃ₜ P} {φ : F ≃* F} {h : ∀ g x, k (g • x) = φ g • k x}
    {g : F} : (l.map k φ h).Below (φ g) ↔ l.Below g := by
  have e : ∀ (i : ℕ) (x : P), (l.map k φ h).height (φ g ^ i • k x) = l.height (g ^ i • x) := by
    intro i x
    have e1 : φ g ^ i • k x = k (g ^ i • x) := by rw [h, map_pow]
    change l.height (k.symm (φ g ^ i • k x)) = _
    rw [e1, k.symm_apply_apply]
  constructor
  · intro H x
    filter_upwards [H (k x)] with i hi
    rwa [e] at hi
  · intro H x
    filter_upwards [H (k.symm x)] with i hi
    rwa [← e, k.apply_symm_apply] at hi

theorem crosses_map {l : Line F P} {k : P ≃ₜ P} {φ : F ≃* F} {h : ∀ g x, k (g • x) = φ g • k x}
    {g : F} : (l.map k φ h).Crosses (φ g) ↔ l.Crosses g := by
  unfold Crosses
  rw [← map_inv φ g]
  exact or_congr (and_congr above_map below_map) (and_congr below_map above_map)

/-- A line crosses only elements that have no power in common with it. -/
theorem Crosses.indep {l : Line F P} {g : F} (h : l.Crosses g) : Indep g l.gen := by
  intro i j e
  have hi : i = 0 := by
    by_contra hi
    obtain ⟨x, hx⟩ := l.exists_height 0
    have h1 : g ^ i.natAbs ∈ Subgroup.zpowers l.gen := by
      have h2 : g ^ i ∈ Subgroup.zpowers l.gen := by
        rw [e]
        exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) j
      rcases Int.natAbs_eq i with h3 | h3
      · rwa [h3, zpow_natCast] at h2
      · rw [h3, zpow_neg, zpow_natCast] at h2
        exact (Subgroup.inv_mem_iff _).1 h2
    have h0 : ∀ N : ℕ, ∃ n, N ≤ n ∧ l.height (g ^ n • x) = 0 := fun N =>
      ⟨i.natAbs * N, Nat.le_mul_of_pos_left N (Int.natAbs_pos.2 hi), by
        rw [pow_mul, l.height_of_mem (Subgroup.pow_mem _ h1 N), hx]⟩
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.1 (h x)
      obtain ⟨n, h4, h5⟩ := h0 N
      exact (hN n h4).ne' h5
    · obtain ⟨N, hN⟩ := eventually_atTop.1 (h x)
      obtain ⟨n, h4, h5⟩ := h0 N
      exact (hN n h4).ne h5
  rw [hi, zpow_zero] at e
  exact ⟨hi, l.gen_zpow_eq_one e.symm⟩

end Line

/-- The lift of a twist commutes with the generator of the line. -/
theorem IsTwistLift.map_gen {F P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [Group F]
    [MulAction F P] {p : P → X} (hp : IsQuotientCoveringMap p F) {x : Line F P} {k : P ≃ₜ P}
    {φ : F ≃* F} (hφ : ∀ g y, k (g • y) = φ g • k y) {ε a : ℝ} {θ : ℝ → ℝ} {T : X → X} {j₀ j₁ : ℤ}
    (H : IsTwistLift p x ε a θ T k j₀ j₁) : φ x.gen = x.gen := by
  have := hp.isCancelSMul
  obtain ⟨z, hz⟩ := x.exists_height 0
  have hε : |x.height z| < ε := by
    rw [hz, abs_zero]
    exact H.pos.trans H.lt
  have e : x.height (x.gen • z) = x.height z := x.height_of_mem (Subgroup.mem_zpowers _) z
  have e' : (x.chart (x.gen • z)).1 = (x.chart z).1 + 1 := congrArg Prod.fst (x.chart_gen z)
  have a1 : x.chart (k z) = ((x.chart z).1 + θ (x.height z), x.height z) := by
    rw [H.lift_form z hε, x.chart.apply_symm_apply]
  have a2 : x.chart (k (x.gen • z)) = ((x.chart z).1 + 1 + θ (x.height z), x.height z) := by
    rw [H.lift_form (x.gen • z) (by rw [e]; exact hε), x.chart.apply_symm_apply, e, e']
  refine IsCancelSMul.right_cancel _ _ (k z) ?_
  rw [← hφ]
  apply x.chart.injective
  rw [a2, x.chart_gen, a1]
  exact Prod.ext (add_right_comm _ _ _) rfl

/-! ### Matrices -/

namespace Interlace

theorem between_finite (a b : ℝ) : (between a b).Finite := by
  rcases le_total a b with h | h
  · rw [between_eq h]
    exact Finset.finite_toSet _
  · rw [between_comm, between_eq h]
    exact Finset.finite_toSet _

theorem mul_self_eq (X : Matrix (Fin 2) (Fin 2) ℝ) :
    X * X = X.trace • X - X.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- A power of a matrix is a combination of the matrix and `1`. -/
theorem exists_pow_eq (X : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    ∃ p q : ℝ, X ^ n = p • X + q • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  induction n with
  | zero => exact ⟨0, 1, by rw [pow_zero, zero_smul, one_smul, zero_add]⟩
  | succ n ih =>
    obtain ⟨p, q, h⟩ := ih
    refine ⟨p * X.trace + q, -(p * X.det), ?_⟩
    rw [pow_succ, h, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_self_eq, smul_sub,
      smul_smul, smul_smul, add_smul, neg_smul]
    abel

theorem comDet_pow_left {X : Matrix (Fin 2) (Fin 2) ℝ} (Y : Matrix (Fin 2) (Fin 2) ℝ) {n : ℕ}
    {p q : ℝ} (h : X ^ n = p • X + q • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    comDet (X ^ n) Y = p ^ 2 * comDet X Y := by
  have e : X ^ n * Y - Y * X ^ n = p • (X * Y - Y * X) := by
    rw [h, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm,
      mul_one, smul_sub]
    abel
  unfold comDet
  rw [e, Matrix.det_smul, Fintype.card_fin]

section Rep

variable {F : Type*} [Group F] {M : F → Matrix.SpecialLinearGroup (Fin 2) ℤ}

/-- Two elements whose axes cross have no power in common. -/
theorem Cr.indep (hM : IsRep M) {x y : F} (hx : ∀ n : ℤ, x ^ n = 1 → n = 0)
    (hy : ∀ n : ℤ, y ^ n = 1 → n = 0) (h : Cr M x y) : Indep x y := by
  have key : ∀ (n : ℕ) (j : ℤ), x ^ n = y ^ j → n = 0 := by
    intro n j e
    have h1 := hM.pow x n
    have h7 : (toReal (M x) ^ n).1 = (toReal (M x)).1 ^ n := Matrix.SpecialLinearGroup.coe_pow _ _
    obtain ⟨p, q, hp⟩ := exists_pow_eq (toReal (M x)).1 n
    have h2 : comDet ((toReal (M x)).1 ^ n) (toReal (M y)).1 = 0 := by
      have h3 := hM.zpow y j
      rw [← e] at h3
      have h5 : comDet (toReal (M y) ^ j).1 (toReal (M y)).1 = 0 := by
        have h6 : (toReal (M y) ^ j).1 * (toReal (M y)).1 =
            (toReal (M y)).1 * (toReal (M y) ^ j).1 :=
          congrArg Subtype.val ((Commute.refl (toReal (M y))).zpow_left j).eq
        unfold comDet
        rw [h6, sub_self, Matrix.det_zero]
      rcases h3.trans h1.symm with h4 | h4
      · rw [← h7, h4, h5]
      · rw [← h7, h4, comDet_neg_left, h5]
    rw [comDet_pow_left _ hp] at h2
    have h8 : 0 < comDet (toReal (M x)).1 (toReal (M y)).1 := h
    have h9 : p = 0 := by
      rcases mul_eq_zero.1 h2 with h9 | h9
      · exact (pow_eq_zero_iff two_ne_zero).1 h9
      · exact absurd h9 h8.ne'
    rw [h9, zero_smul, zero_add] at hp
    have h10 : q * q = 1 := by
      have h11 : ((toReal (M x)).1 ^ n).det = 1 := by
        rw [Matrix.det_pow, Matrix.SpecialLinearGroup.det_coe, one_pow]
      rw [hp, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at h11
      rw [← pow_two]
      exact h11
    have h12 : Same 1 (toReal (M x) ^ n) := by
      rcases mul_self_eq_one_iff.1 h10 with hq | hq
      · refine Or.inl (h7.trans (hp.trans ?_))
        rw [hq]
        exact one_smul ℝ _
      · refine Or.inr (h7.trans (hp.trans ?_))
        rw [hq]
        exact neg_one_smul ℝ _
    have h13 : 1 = x ^ n := hM.inj _ _ (hM.one.symm.trans (h12.trans h1))
    have h14 : (n : ℤ) = 0 := hx n (by rw [zpow_natCast, ← h13])
    exact_mod_cast h14
  intro i j e
  have hi : i = 0 := by
    obtain ⟨n, hn | hn⟩ := i.eq_nat_or_neg
    · rw [hn, zpow_natCast] at e
      rw [hn, key n j e, Nat.cast_zero]
    · have e' : x ^ n = y ^ (-j) := by
        rw [zpow_neg, ← e, hn, zpow_neg, zpow_natCast, inv_inv]
      rw [hn, key n (-j) e', Nat.cast_zero, neg_zero]
  rw [hi, zpow_zero] at e
  exact ⟨hi, hy j e.symm⟩

/-- If all translates with `0 < i < m` cross `w`, the twist number is at least `m - 1`. -/
theorem IsRep.le_tw (hM : IsRep M) {x z w : F} (hz : Cr M x z) (hw : Cr M x w) {m : ℕ}
    (h : ∀ i : ℤ, 0 < i → i < m → Cr M (x ^ i * z * (x ^ i)⁻¹) w) : m - 1 ≤ tw M x z w := by
  obtain ⟨C⟩ := coords_of_cross hz
  have e : {i : ℤ | Cr M (x ^ i * z * (x ^ i)⁻¹) w} =
      between (C.A (toReal (M w)) - C.A (toReal (M z)))
        (C.B (toReal (M w)) - C.B (toReal (M z))) := by
    ext i
    exact (hM.cr_translate x z w i).trans (C.cross_iff hz hw i)
  have fin : {i : ℤ | Cr M (x ^ i * z * (x ^ i)⁻¹) w}.Finite := by
    rw [e]
    exact between_finite _ _
  have h1 : (↑(Finset.Ioo (0 : ℤ) m) : Set ℤ) ⊆ {i : ℤ | Cr M (x ^ i * z * (x ^ i)⁻¹) w} := by
    intro i hi
    rw [Finset.coe_Ioo] at hi
    exact h i hi.1 hi.2
  have h2 := Set.ncard_le_ncard h1 fin
  rw [Set.ncard_coe_finset, Int.card_Ioo] at h2
  refine le_trans ?_ h2
  omega

end Rep

end Interlace

/-! ### The curves of level `n` -/

namespace HalfPlane

open PingPong Interlace

/-- A line crosses an element if and only if the axes of the matrices cross. -/
def Comparison (M : surfaceGroup → Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  ∀ (l : Line surfaceGroup Plane) (g : surfaceGroup), Indep g l.gen →
    (l.Crosses g ↔ Cr M l.gen g)

/-- The generators of the stabilizers of all lines over the curve `w`. -/
def circleRep (Γ : Subgroup (Surface ≃ₜ Surface)) (n : ℕ) (w : Classes Γ (circleGen n)) :
    Set surfaceGroup :=
  {x | ∃ (h : fixing Γ basePoint) (k : Plane ≃ₜ Plane) (φ : MulAut surfaceGroup),
    IsLift (toHomeo h) k φ ∧ h • baseClass Γ (circleGen n) = w ∧
      (x = φ (circleGen n) ∨ x = (φ (circleGen n))⁻¹)}

variable {Γ : Subgroup (Surface ≃ₜ Surface)} {n : ℕ}
  {M : surfaceGroup → Matrix.SpecialLinearGroup (Fin 2) ℤ}

theorem exists_smul_baseClass (w : Classes Γ (circleGen n)) :
    ∃ h : fixing Γ basePoint, h • baseClass Γ (circleGen n) = w := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective w
  exact ⟨h, smul_baseClass h⟩

theorem exists_line_of_mem (hn : 1 ≤ n) {w : Classes Γ (circleGen n)} {x : surfaceGroup}
    (hx : x ∈ circleRep Γ n w) : ∃ l : Line surfaceGroup Plane, l.gen = x := by
  obtain ⟨h, k, φ, H, -, hx⟩ := hx
  rcases hx with hx | hx
  · exact ⟨(circleLine n hn).map k φ H.map_smul, hx.symm⟩
  · exact ⟨((circleLine n hn).map k φ H.map_smul).rev, hx.symm⟩

theorem zpow_eq_one_of_mem (hn : 1 ≤ n) {w : Classes Γ (circleGen n)} {x : surfaceGroup}
    (hx : x ∈ circleRep Γ n w) (j : ℤ) (h : x ^ j = 1) : j = 0 := by
  obtain ⟨l, rfl⟩ := exists_line_of_mem hn hx
  exact l.gen_zpow_eq_one h

theorem conj_mem_circleRep {w : Classes Γ (circleGen n)} {x : surfaceGroup} (g : surfaceGroup)
    (hx : x ∈ circleRep Γ n w) : g * x * g⁻¹ ∈ circleRep Γ n w := by
  obtain ⟨h, k, φ, H, hw, hx⟩ := hx
  refine ⟨h, g.1 * k, MulAut.conj g * φ, H.conj g, hw, ?_⟩
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr ?_
    change g * (φ (circleGen n))⁻¹ * g⁻¹ = (g * φ (circleGen n) * g⁻¹)⁻¹
    group

theorem map_conj_eq (φ φ' : MulAut surfaceGroup) (g c : surfaceGroup) :
    φ (g * (φ⁻¹ * φ') c * g⁻¹) = φ g * φ' c * (φ g)⁻¹ := by
  rw [map_mul, map_mul, map_inv, MulAut.mul_apply, MulAut.apply_inv_self]

/-- Two generators over the same curve are conjugate, up to inversion. -/
theorem exists_conj_of_mem (hn : 1 ≤ n) {w : Classes Γ (circleGen n)} {x y : surfaceGroup}
    (hx : x ∈ circleRep Γ n w) (hy : y ∈ circleRep Γ n w) :
    ∃ g : surfaceGroup, y = g * x * g⁻¹ ∨ y = g * x⁻¹ * g⁻¹ := by
  obtain ⟨h, k, φ, H, hw, hx⟩ := hx
  obtain ⟨h', k', φ', H', hw', hy⟩ := hy
  have h1 : h⁻¹ * h' ∈ classGroup Γ (circleGen n) :=
    (smul_baseClass_eq_iff h h').1 (hw.trans hw'.symm)
  obtain ⟨g, hg⟩ := exists_zpowers_eq h1 (H.inv.mul H')
  have h2 := eq_or_eq_inv_of_zpowers (b := circleGen n)
    (fun j hj => (circleLine n hn).gen_zpow_eq_one hj) hg
  have h3 : φ' (circleGen n) = (φ g)⁻¹ * φ (circleGen n) * (φ g)⁻¹⁻¹ ∨
      φ' (circleGen n) = (φ g)⁻¹ * (φ (circleGen n))⁻¹ * (φ g)⁻¹⁻¹ := by
    rcases h2 with h2 | h2
    · have h4 := congrArg φ h2
      rw [map_conj_eq] at h4
      refine Or.inl ?_
      rw [← h4]
      group
    · have h4 := congrArg φ h2
      rw [map_conj_eq, map_inv] at h4
      refine Or.inr ?_
      rw [← h4]
      group
  refine ⟨(φ g)⁻¹, ?_⟩
  generalize (φ g)⁻¹ = a at h3 ⊢
  generalize φ (circleGen n) = c at hx h3
  generalize φ' (circleGen n) = c' at hy h3
  have inv_conj : ∀ b : surfaceGroup, (a * b * a⁻¹)⁻¹ = a * b⁻¹ * a⁻¹ := fun b => by group
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases h3 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr (inv_conj _)
  · exact Or.inl (by rw [inv_conj, inv_inv])
  · exact Or.inr (by rw [inv_inv])
  · exact Or.inl rfl
  · exact Or.inl (inv_conj _)
  · exact Or.inr (by rw [inv_conj])

theorem eq_of_mem_circleRep {w w' : Classes Γ (circleGen n)} {x : surfaceGroup}
    (hx : x ∈ circleRep Γ n w) (hx' : x ∈ circleRep Γ n w') : w = w' := by
  obtain ⟨h, k, φ, H, rfl, hx⟩ := hx
  obtain ⟨h', k', φ', H', rfl, hx'⟩ := hx'
  refine (smul_baseClass_eq_iff h h').2 ⟨k⁻¹ * k', φ⁻¹ * φ', H.inv.mul H', ?_⟩
  have h1 : φ' (circleGen n) = φ (circleGen n) ∨ φ' (circleGen n) = (φ (circleGen n))⁻¹ := by
    rcases hx with hx | hx <;> rcases hx' with hx' | hx'
    · exact Or.inl (hx'.symm.trans hx)
    · exact Or.inr (by rw [← hx, hx', inv_inv])
    · exact Or.inr (hx'.symm.trans hx)
    · exact Or.inl (inv_injective (hx'.symm.trans hx))
  rcases h1 with h1 | h1
  · rw [MulAut.mul_apply, h1, MulAut.inv_apply_self]
  · rw [MulAut.mul_apply, h1, map_inv, MulAut.inv_apply_self, Subgroup.zpowers_inv]

/-- The automorphism of a lift of `g` carries the generators over `w` to those over `g • w`. -/
theorem lift_mem_circleRep {g : fixing Γ basePoint} {k : Plane ≃ₜ Plane} {φ : MulAut surfaceGroup}
    (H : IsLift (toHomeo g) k φ) {w : Classes Γ (circleGen n)} {x : surfaceGroup}
    (hx : x ∈ circleRep Γ n w) : φ x ∈ circleRep Γ n (g • w) := by
  obtain ⟨h, k', φ', H', rfl, hx⟩ := hx
  refine ⟨g * h, k * k', φ * φ', H.mul H', mul_smul g h _, ?_⟩
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (map_inv φ _)

section Comparison

variable (hn : 1 ≤ n) (hM : IsRep M) (hC : Comparison M)
include hn hC

/-- Two different curves of level `n` cross. -/
theorem exists_cr {w w' : Classes Γ (circleGen n)} (hw : w ≠ w') :
    ∃ x ∈ circleRep Γ n w, ∃ y ∈ circleRep Γ n w', Cr M x y := by
  obtain ⟨h, rfl⟩ := exists_smul_baseClass w
  obtain ⟨h', rfl⟩ := exists_smul_baseClass w'
  have h1 : h⁻¹ * h' ∉ classGroup Γ (circleGen n) := fun h2 =>
    hw ((smul_baseClass_eq_iff h h').2 h2)
  obtain ⟨k, φ, H, -⟩ := exists_isLift (toHomeo_fix h)
  obtain ⟨k', φ', H', -⟩ := exists_isLift (toHomeo_fix h')
  obtain ⟨g, hg⟩ := exists_crosses hn h1 (H.inv.mul H')
  have h2 : ((circleLine n hn).map k φ H.map_smul).Crosses
      (φ (g * (φ⁻¹ * φ') (circleGen n) * g⁻¹)) := Line.crosses_map.2 hg
  exact ⟨φ (circleGen n), ⟨h, k, φ, H, rfl, Or.inl rfl⟩, φ (g * (φ⁻¹ * φ') (circleGen n) * g⁻¹),
    ⟨h', _, _, H'.conj (φ g), rfl, Or.inl (map_conj_eq φ φ' g _)⟩, (hC _ _ h2.indep).1 h2⟩

include hM

/-- An automorphism that belongs to a homeomorphism of the plane keeps the crossings. -/
theorem cr_lift {k : Plane ≃ₜ Plane} {φ : MulAut surfaceGroup}
    (hk : ∀ (g : surfaceGroup) z, k (g • z) = φ g • k z) {w w' : Classes Γ (circleGen n)}
    {x y : surfaceGroup} (hx : x ∈ circleRep Γ n w) (hy : y ∈ circleRep Γ n w') :
    Cr M (φ x) (φ y) ↔ Cr M x y := by
  have tx := zpow_eq_one_of_mem hn hx
  have ty := zpow_eq_one_of_mem hn hy
  obtain ⟨l, rfl⟩ := exists_line_of_mem hn hx
  by_cases hi : Indep y l.gen
  · have hi' : Indep (φ y) (φ l.gen) := fun i j e =>
      hi i j (φ.injective (by rw [map_zpow, map_zpow]; exact e))
    exact (hC (l.map k φ hk) (φ y) hi').symm.trans (Line.crosses_map.trans (hC l y hi))
  · have t : ∀ {z : surfaceGroup}, (∀ j : ℤ, z ^ j = 1 → j = 0) → ∀ j : ℤ, φ z ^ j = 1 → j = 0 :=
      fun tz j h => tz j (φ.injective (by rw [map_zpow, h, map_one]))
    refine ⟨fun h => absurd ?_ hi, fun h => absurd (Cr.indep hM tx ty h).symm hi⟩
    intro i j e
    exact (Cr.indep hM (t tx) (t ty) h).symm i j (by rw [← map_zpow, ← map_zpow, e])

/-- The curves are simple. -/
theorem not_cr {w : Classes Γ (circleGen n)} {x y : surfaceGroup} (hx : x ∈ circleRep Γ n w)
    (hy : y ∈ circleRep Γ n w) : ¬ Cr M x y := by
  intro h
  obtain ⟨g, hg⟩ := exists_conj_of_mem hn hx hy
  have hi := Cr.indep hM (zpow_eq_one_of_mem hn hx) (zpow_eq_one_of_mem hn hy) h
  obtain ⟨l, rfl⟩ := exists_line_of_mem hn hx
  have h1 := (hC l y hi.symm).2 h
  rcases hg with hg | hg
  · exact l.not_crosses_conj g 1 (by rwa [zpow_one, ← hg])
  · exact l.not_crosses_conj g (-1) (by rwa [zpow_neg_one, ← hg])

variable (Γ) in
/-- **The images of the `n`-th circle are a family of simple curves of which any two cross.** -/
def circleFamily :
    Family surfaceGroup (fixing Γ basePoint) (Classes Γ (circleGen n)) M where
  rep := circleRep Γ n
  nonempty w := by
    obtain ⟨h, rfl⟩ := exists_smul_baseClass w
    obtain ⟨k, φ, H, -⟩ := exists_isLift (toHomeo_fix h)
    exact ⟨_, h, k, φ, H, rfl, Or.inl rfl⟩
  conj_mem g hx := conj_mem_circleRep g hx
  conj_eq hx hy := exists_conj_of_mem hn hx hy
  eq_of_mem hx hx' := eq_of_mem_circleRep hx hx'
  simple hx hy := not_cr hn hM hC hx hy
  cross hw := exists_cr hn hC hw
  act g := by
    obtain ⟨k, φ, H, -⟩ := exists_isLift (toHomeo_fix g)
    exact ⟨φ, fun _ _ hx => lift_mem_circleRep H hx,
      fun _ _ _ hx _ hy => cr_lift hn hM hC H.map_smul hx hy⟩

/-- **The powers of a twist about the circle move every other curve arbitrarily far.** -/
theorem unbounded :
    Unbounded hn ((circleFamily orientationPreserving hn hM hC).weakSystem hM) := by
  intro t ε c θ k H A hA R
  refine ⟨R + 1, ?_⟩
  have cov := isQuotientCoveringMap_punctured
  have Hm := H.pow (R + 1)
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_of_lifts cov (k := k ^ (R + 1))
    (h := restrictPunctured (toHomeo t) (toHomeo_fix t) ^ (R + 1)) Hm.lift
  have pow : ∀ m : ℕ, toHomeo (t ^ m) = toHomeo t ^ m := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, toHomeo_one]
    | succ m ih => rw [pow_succ, pow_succ, toHomeo_mul, ih]
  have L : IsLift (toHomeo (t ^ (R + 1))) (k ^ (R + 1)) φ := ⟨fun z => by
    rw [pow]
    exact (congrArg Subtype.val (Hm.lift z)).trans
      (coe_restrictPunctured_pow (toHomeo t) (toHomeo_fix t) (R + 1) (puncturedCover z)), hφ⟩
  have hc : φ (circleGen n) = circleGen n := Hm.map_gen cov hφ
  have hx : circleGen n ∈ circleRep orientationPreserving n
      (baseClass orientationPreserving (circleGen n)) :=
    ⟨1, 1, 1, IsLift.one, one_smul _ _, Or.inl rfl⟩
  obtain ⟨z, hz, h1⟩ :=
    (circleFamily orientationPreserving hn hM hC).exists_crossing hM hA hx
  have hz' : z ∈ circleRep orientationPreserving n A := hz
  have hv := lift_mem_circleRep L hz'
  have h2 : Cr M (circleGen n) (φ z) := by
    have h3 := (cr_lift hn hM hC hφ hx hz').2 h1
    rwa [hc] at h3
  have h4 : R + 1 - 1 ≤ tw M (circleGen n) z (φ z) := by
    refine hM.le_tw h1 h2 fun i i0 i1 => ?_
    have h6 := Cr.indep hM (zpow_eq_one_of_mem hn hx) (zpow_eq_one_of_mem hn hz') h1
    obtain ⟨x, rfl⟩ := exists_line_of_mem hn hz'
    have h7 := (hC (circleLine n hn) x.gen h6.symm).2 h1
    have h8 := Hm.crosses_translate cov h7 h6 (fun g hg j hj h9 => by
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h9
      exact hg (circle_malnormal hn hj hi.symm))
      (Or.inl ⟨by rw [mul_zero]; exact i0, by rw [mul_one]; exact i1⟩) (hφ x.gen)
    exact (hC _ _ h8.indep).1 h8
  have h5 := (circleFamily orientationPreserving hn hM hC).le_dist hM hx hz hv h1 h2
  change R < (circleFamily orientationPreserving hn hM hC).dist _ _ _
  omega

end Comparison

/-- **The mapping class group of the surface has a subgroup of index 2**, if there are integral
matrices for the group of the covering whose axes cross exactly when the lines cross. -/
theorem exists_index_two_of_comparison (hM : IsRep M) (hC : Comparison M) :
    ∃ K : Subgroup MappingClassGroup, K.index = 2 :=
  exists_index_two_of_systems
    (fun _ hn => (circleFamily orientationPreserving hn hM hC).weakSystem hM)
    fun _ hn => unbounded hn hM hC

end HalfPlane

end GroupApproximation.LochNess

end
