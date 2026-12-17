/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import HotelGroupNotHyperlinear.Matrices
public import HotelGroupNotHyperlinear.Corner

/-!
# Models of a group by unitary matrices

A *model* of a group `G` is a size `d` with a unitary matrix for each element of `G`.  The filter `late G` describes the models
whose errors are small on average: a property holds eventually if finitely many small errors in products force it.

* `transfer`: an inequality between sums of squares that holds in every action of `G` by isometries of a Hilbert space holds up to
  `ε` for all bounded lists in every good enough model;
* `Lamps.exists_ctl`: what moves a vector little for the generators moves it little for every element of the group they generate;
* `Lamps.AwayFromMinusOne c`: `c` is central, has square `1`, and its matrix stays away from `-1` in every good enough model;
* `Lamps.center_hs`: then the matrices of `c` and `1` are close in every good enough model;
* `Lamps.AwayFromMinusOne.awayOp`: and the same is true for the operator norm.
-/

@[expose] public section

-- Some terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

/-! ## Averages -/

section

namespace HotelGroupNotHyperlinear.Proof

open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

/-- Uniform average of a finite family. -/
def uavg {κ A : Type*} [Fintype κ] [AddCommGroup A] [Module ℝ A] (f : κ → A) : A := (Fintype.card κ : ℝ)⁻¹ • ∑ k, f k

section uavg

variable {κ A A' : Type*} [Fintype κ] [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']

theorem map_uavg {F : Type*} [FunLike F A A'] [LinearMapClass F ℝ A A'] (T : F) (f : κ → A) :
    T (uavg f) = uavg fun k => T (f k) := by simp [uavg]

theorem uavg_apply {H : Type*} [AddCommGroup H] [Module ℝ H] (f : κ → Module.End ℝ H) (v : H) :
    (uavg f) v = uavg fun k => f k v := by simp [uavg, LinearMap.sum_apply]

theorem uavg_const [Nonempty κ] (a : A) : uavg (fun _ : κ => a) = a := by
  rw [uavg, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

theorem uavg_sub (f g : κ → A) : uavg f - uavg g = uavg fun k => f k - g k := by
  simp [uavg, Finset.sum_sub_distrib, smul_sub]

end uavg

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {κ σ ι : Type*} [Fintype κ] [Fintype σ] [Fintype ι]

theorem norm_uavg_le [Nonempty κ] {f : κ → H} {r : ℝ} (h : ∀ k, ‖f k‖ ≤ r) : ‖uavg f‖ ≤ r := by
  have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  rw [uavg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc]
  calc ‖∑ k, f k‖ ≤ ∑ k, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : κ, r := Finset.sum_le_sum fun k _ => h k
    _ = Fintype.card κ * r := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem norm_sq_uavg_le (f : κ → H) : ‖uavg f‖ ^ 2 ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ k, ‖f k‖ ^ 2 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [uavg]
  have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ‖∑ k, f k‖ ^ 2 ≤ Fintype.card κ * ∑ k, ‖f k‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => ‖f k‖))
  rw [uavg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  calc ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ‖∑ k, f k‖ ^ 2 ≤ ((Fintype.card κ : ℝ)⁻¹) ^ 2 * (Fintype.card κ * ∑ k, ‖f k‖ ^ 2) := by
        gcongr
    _ = (Fintype.card κ : ℝ)⁻¹ * ∑ k, ‖f k‖ ^ 2 := by field_simp

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## Good models -/

section

open Filter Matrix

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type} [Group G]

/-- `φ` respects the products of elements of `F` up to `δ`. -/
def AlmostHom (F : Finset G) (δ : ℝ) {d : ℕ} (φ : G → UMat d) : Prop :=
  ∀ g ∈ F, ∀ h ∈ F, mnorm ((φ (g * h) : Mat d) - (φ g : Mat d) * (φ h : Mat d)) ≤ δ

/-- A size and a map to the unitaries of that size. -/
abbrev Model (G : Type) := Σ d : ℕ, G → UMat d

/-- The models that respect the group law well. -/
def late (G : Type) [Group G] : Filter (Model G) := ⨅ i : Finset G × {δ : ℝ // 0 < δ}, 𝓟 {M | AlmostHom i.1 i.2 M.2}

theorem AlmostHom.mono {F F' : Finset G} {δ δ' : ℝ} {d : ℕ} {φ : G → UMat d} (h : AlmostHom F δ φ) (hF : F' ⊆ F)
    (hδ : δ ≤ δ') : AlmostHom F' δ' φ := fun g hg k hk => (h g (hF hg) k (hF hk)).trans hδ

/-- A property holds eventually along `late G` iff finitely many approximate products force it. -/
theorem eventually_late {P : Model G → Prop} :
    (∀ᶠ M in late G, P M) ↔ ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧ ∀ M : Model G, AlmostHom F δ M.2 → P M := by
  classical
  have hdir : Directed (· ≥ ·) fun i : Finset G × {δ : ℝ // 0 < δ} => {M : Model G | AlmostHom i.1 i.2 M.2} := by
    intro i j
    refine ⟨(i.1 ∪ j.1, ⟨min i.2 j.2, lt_min i.2.2 j.2.2⟩), ?_, ?_⟩
    · exact fun M hM => AlmostHom.mono hM Finset.subset_union_left (min_le_left _ _)
    · exact fun M hM => AlmostHom.mono hM Finset.subset_union_right (min_le_right _ _)
  haveI : Nonempty (Finset G × {δ : ℝ // 0 < δ}) := ⟨(∅, ⟨1, one_pos⟩)⟩
  rw [late, (hasBasis_iInf_principal hdir).eventually_iff]
  constructor
  · rintro ⟨⟨F, δ⟩, -, h⟩; exact ⟨F, δ, δ.2, fun M hM => h hM⟩
  · rintro ⟨F, δ, hδ, h⟩; exact ⟨(F, ⟨δ, hδ⟩), trivial, fun M hM => h M hM⟩

/-- Two operations given by single group elements agree up to `ε` on all bounded lists. -/
theorem late_mul (g h : G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, mnorm ((M.2 (g * h) : Mat M.1) - (M.2 g : Mat M.1) * (M.2 h : Mat M.1)) ≤ ε := by
  classical
  exact eventually_late.2 ⟨{g, h}, ε, hε, fun M hM => hM g (by simp) h (by simp)⟩

theorem late_lconj_mul (g h : G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (M.2 (g * h)) Z - lconj (M.2 g) (lconj (M.2 h) Z)) ≤ ε := by
  filter_upwards [late_mul g h (half_pos hε)] with M hM ι _ Z hZ
  rw [← lconj_mul]
  have := lnorm_lconj_sub_le (M.2 (g * h)) (M.2 g * M.2 h) hZ
  rw [show ((M.2 g * M.2 h : UMat M.1) : Mat M.1) = (M.2 g : Mat M.1) * (M.2 h : Mat M.1) from rfl] at this
  linarith

theorem late_lconj_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z → lnorm (lconj (M.2 1) Z - Z) ≤ ε := by
  filter_upwards [late_lconj_mul (1 : G) 1 hε] with M hM ι _ Z hZ
  have := hM ι Z hZ
  rwa [mul_one, ← lconj_sub, lnorm_lconj, lnorm_sub_rev] at this

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The conjugation action of a model on a list, extended linearly to the group algebra. -/
def act (φ : G → UMat d) (Z : ι → Mat d) : MonoidAlgebra ℝ G →ₗ[ℝ] (ι → Mat d) where
  toFun a := a.coeff.sum fun g c => c • lconj (φ g) Z
  map_add' a b := Finsupp.sum_add_index' (h := fun g (c : ℝ) => c • lconj (φ g) Z) (fun g => zero_smul ℝ _)
    fun g x y => add_smul x y _
  map_smul' c a := by
    refine (Finsupp.sum_smul_index' (h := fun g (c : ℝ) => c • lconj (φ g) Z) fun g => zero_smul ℝ _).trans ?_
    rw [RingHom.id_apply, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun g _ => by rw [smul_eq_mul, mul_smul]

theorem act_apply (φ : G → UMat d) (Z : ι → Mat d) (a : MonoidAlgebra ℝ G) :
    act φ Z a = ∑ g ∈ a.coeff.support, a.coeff g • lconj (φ g) Z := rfl

theorem act_single (φ : G → UMat d) (Z : ι → Mat d) (g : G) (c : ℝ) :
    act φ Z (MonoidAlgebra.single g c) = c • lconj (φ g) Z :=
  Finsupp.sum_single_index (h := fun g (c : ℝ) => c • lconj (φ g) Z) (zero_smul ℝ _)

/-- Sum of the absolute values of the coefficients. -/
def wt (a : MonoidAlgebra ℝ G) : ℝ := ∑ g ∈ a.coeff.support, |a.coeff g|

theorem wt_nonneg (a : MonoidAlgebra ℝ G) : 0 ≤ wt a := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem lnorm_act_le (φ : G → UMat d) {Z : ι → Mat d} (hZ : Bdd Z) (a : MonoidAlgebra ℝ G) :
    lnorm (act φ Z a) ≤ wt a := by
  rw [act_apply]
  refine (lnorm_sum_le _).trans (Finset.sum_le_sum fun g _ => ?_)
  rw [lnorm_rsmul, lnorm_lconj]
  exact mul_le_of_le_one_right (abs_nonneg _) hZ.lnorm_le

/-- Left multiplication by a group element is nearly conjugation by its unitary. -/
theorem late_act_mul (g : G) (a : MonoidAlgebra ℝ G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (act M.2 Z (MonoidAlgebra.single g 1 * a) - lconj (M.2 g) (act M.2 Z a)) ≤ ε := by
  induction a using MonoidAlgebra.induction_linear generalizing ε with
  | zero =>
    refine Eventually.of_forall fun M ι _ Z _ => ?_
    rw [mul_zero, map_zero, lconj_zero, sub_zero, lnorm_zero]; exact hε.le
  | add x y hx hy =>
    filter_upwards [hx (half_pos hε), hy (half_pos hε)] with M h1 h2 ι _ Z hZ
    rw [mul_add, map_add, map_add, lconj_add, add_sub_add_comm]
    linarith [lnorm_add_le (act M.2 Z (MonoidAlgebra.single g 1 * x) - lconj (M.2 g) (act M.2 Z x))
      (act M.2 Z (MonoidAlgebra.single g 1 * y) - lconj (M.2 g) (act M.2 Z y)), h1 ι Z hZ, h2 ι Z hZ]
  | single h r =>
    have hr : 0 < |r| + 1 := by positivity
    filter_upwards [late_lconj_mul g h (div_pos hε hr)] with M h1 ι _ Z hZ
    rw [MonoidAlgebra.single_mul_single, one_mul, act_single, act_single, lconj_rsmul, ← smul_sub, lnorm_rsmul]
    calc |r| * lnorm (lconj (M.2 (g * h)) Z - lconj (M.2 g) (lconj (M.2 h) Z)) ≤ |r| * (ε / (|r| + 1)) := by
          gcongr; exact h1 ι Z hZ
      _ ≤ (|r| + 1) * (ε / (|r| + 1)) := by gcongr; linarith
      _ = ε := by field_simp

theorem late_act_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (act M.2 Z (1 : MonoidAlgebra ℝ G) - Z) ≤ ε := by
  filter_upwards [late_lconj_one (G := G) hε] with M h1 ι _ Z hZ
  rw [MonoidAlgebra.one_def, act_single, one_smul]; exact h1 ι Z hZ

/-- Finite averages of products of group elements. -/
inductive IsAvg : MonoidAlgebra ℝ G → Prop
  | single (g : G) : IsAvg (MonoidAlgebra.single g 1)
  | mul {a b : MonoidAlgebra ℝ G} : IsAvg a → IsAvg b → IsAvg (a * b)
  | avg {κ : Type} [Fintype κ] [Nonempty κ] {f : κ → MonoidAlgebra ℝ G} : (∀ k, IsAvg (f k)) →
      IsAvg ((Fintype.card κ : ℝ)⁻¹ • ∑ k, f k)

/-- Coefficients of an average are nonnegative and sum to one. -/
theorem IsAvg.convex {a : MonoidAlgebra ℝ G} (h : IsAvg a) :
    (∀ g, 0 ≤ a.coeff g) ∧ MonoidAlgebra.lift ℝ ℝ G (1 : G →* ℝ) a = 1 := by
  classical
  induction h with
  | single g =>
    refine ⟨fun h => ?_, by simp⟩
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs <;> norm_num
  | mul _ _ ha hb =>
    refine ⟨fun g => ?_, by rw [map_mul, ha.2, hb.2, one_mul]⟩
    rw [MonoidAlgebra.coeff_mul]
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    dsimp only; split_ifs
    · exact mul_nonneg (ha.1 x) (hb.1 y)
    · exact le_rfl
  | @avg κ _ _ f _ hf =>
    refine ⟨fun g => ?_, ?_⟩
    · rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      exact smul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => (hf k).1 g)
    · rw [map_smul, map_sum]
      simp only [(hf _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- Convex combinations of bounded lists of the same shape are bounded. -/
theorem Bdd.convex_sum {γ : Type*} (s : Finset γ) (w : γ → ℝ) (hw : ∀ g ∈ s, 0 ≤ w g) (h1 : ∑ g ∈ s, w g = 1)
    {X : γ → ι → Mat d} (hX : ∀ g, Bdd (X g)) : Bdd (∑ g ∈ s, w g • X g) := by
  -- it suffices to treat the first marginal, since taking adjoints exchanges the two
  have main : ∀ Y : γ → ι → Mat d, (∀ g, (1 - gramR (Y g)).PosSemidef) → (1 - gramR (∑ g ∈ s, w g • Y g)).PosSemidef := by
    intro Y hY
    set m := ∑ g ∈ s, w g • Y g with hm
    have hmi : ∀ i, ∑ g ∈ s, w g • Y g i = m i := fun i => by rw [hm, Finset.sum_apply]; rfl
    have e : 1 - gramR m = ∑ g ∈ s, w g • (1 - gramR (Y g)) + ∑ g ∈ s, w g • gramR (Y g - m) := by
      have e1 : ∀ g, gramR (Y g - m) = gramR (Y g) - ∑ i, (Y g i)ᴴ * m i - ∑ i, (m i)ᴴ * Y g i + gramR m := by
        intro g
        simp only [gramR, Pi.sub_apply, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Finset.sum_sub_distrib]
        abel
      have e2 : ∑ g ∈ s, w g • ∑ i, (Y g i)ᴴ * m i = gramR m := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hmi i]
        simp only [conjTranspose_sum, conjTranspose_smul, star_trivial, Finset.sum_mul, smul_mul_assoc]
      have e3 : ∑ g ∈ s, w g • ∑ i, (m i)ᴴ * Y g i = gramR m := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e5 : ∀ g, w g • ((m i)ᴴ * Y g i) = (m i)ᴴ * (w g • Y g i) := fun g => (mul_smul_comm _ _ _).symm
        simp only [e5]
        rw [← Finset.mul_sum, hmi]
      have e4 : ∀ x : Mat d, ∑ g ∈ s, w g • x = x := fun x => by rw [← Finset.sum_smul, h1, one_smul]
      simp only [e1, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e2, e3, e4]
      abel
    rw [e]
    refine PosSemidef.add (posSemidef_sum _ fun g hg => posSemidef_rsmul (hY g) (hw g hg))
      (posSemidef_sum _ fun g hg => posSemidef_rsmul ?_ (hw g hg))
    exact posSemidef_sum _ fun i _ => posSemidef_conjTranspose_mul_self _
  refine ⟨main X fun g => (hX g).1, ?_⟩
  have h2 := main (fun g => Proof.ladj (X g)) fun g => by rw [gramR_ladj]; exact (hX g).2
  have h3 : ∑ g ∈ s, w g • Proof.ladj (X g) = Proof.ladj (∑ g ∈ s, w g • X g) := by
    ext i : 1; simp [Proof.ladj, conjTranspose_sum, conjTranspose_smul, Finset.sum_apply]
  rwa [h3, gramR_ladj] at h2

theorem IsAvg.bdd {a : MonoidAlgebra ℝ G} (h : IsAvg a) (φ : G → UMat d) {Z : ι → Mat d} (hZ : Bdd Z) :
    Bdd (act φ Z a) := by
  obtain ⟨h1, h2⟩ := h.convex
  rw [act_apply]
  refine Bdd.convex_sum _ _ (fun g _ => h1 g) ?_ fun g => hZ.lconj _
  rw [MonoidAlgebra.lift_apply] at h2
  simpa [Finsupp.sum] using h2

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## Lists one after the other, and averages of averages -/

section

open Filter Matrix

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof

set_option linter.unusedSectionVars false

noncomputable section

theorem lnorm_lcat_le {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (X : κ → ι → Mat d) :
    lnorm (lcat X) ≤ ∑ k, lnorm (X k) := by
  classical
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => lnorm_nonneg _, ?_⟩
  rw [lsq_lcat]
  simp only [← lnorm_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => lnorm_nonneg _

theorem lnorm_lcat_unit {d : ℕ} {ι : Type*} [Fintype ι] (X : ι → Mat d) : lnorm (lcat fun _ : Unit => X) = lnorm X := by
  rw [lnorm, lsq_lcat]; simp [lnorm]

variable {G : Type} [Group G]

theorem IsAvg.uavg {κ : Type} [Fintype κ] [Nonempty κ] {f : κ → MonoidAlgebra ℝ G} (h : ∀ k, IsAvg (f k)) : IsAvg (uavg f) :=
  IsAvg.avg h

theorem IsAvg.pow {a : MonoidAlgebra ℝ G} (h : IsAvg a) (k : ℕ) : IsAvg (a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact IsAvg.single 1
  | succ k ih => rw [pow_succ]; exact ih.mul h

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## Unitary matrices close to the matrix of an element -/

section

open Filter Matrix

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof

set_option linter.unusedSectionVars false

noncomputable section

section norm

variable {d : ℕ}

theorem mnorm_add_le (x y : Mat d) : mnorm (x + y) ≤ mnorm x + mnorm y := by
  have h := lnorm_add_le (fun _ : Unit => x) fun _ => y
  rwa [show ((fun _ : Unit => x) + fun _ => y) = fun _ => x + y from rfl, lnorm_unit, lnorm_unit, lnorm_unit] at h

theorem mnorm_sub_rev (x y : Mat d) : mnorm (x - y) = mnorm (y - x) := by
  have h := lnorm_sub_rev (fun _ : Unit => x) fun _ => y
  rwa [show ((fun _ : Unit => x) - fun _ => y) = fun _ => x - y from rfl,
    show ((fun _ : Unit => y) - fun _ => x) = fun _ => y - x from rfl, lnorm_unit, lnorm_unit] at h

theorem mnorm_sub_le (x y z : Mat d) : mnorm (x - z) ≤ mnorm (x - y) + mnorm (y - z) := by
  simpa using mnorm_add_le (x - y) (y - z)

theorem mnorm_mul_unitary (x : Mat d) (u : UMat d) : mnorm (x * (u : Mat d)) = mnorm x := by
  rw [mnorm, msq_mul_unitary, mnorm]

theorem mnorm_unitary_mul (u : UMat d) (x : Mat d) : mnorm ((u : Mat d) * x) = mnorm x := by
  rw [mnorm, msq_unitary_mul, mnorm]

theorem mnorm_mul_sub_le (u v a b : UMat d) :
    mnorm (((u * v : UMat d) : Mat d) - ((a * b : UMat d) : Mat d)) ≤ mnorm ((u : Mat d) - (a : Mat d)) + mnorm ((v : Mat d) - (b : Mat d)) := by
  have e : ((u * v : UMat d) : Mat d) - ((a * b : UMat d) : Mat d)
      = ((u : Mat d) - (a : Mat d)) * (v : Mat d) + (a : Mat d) * ((v : Mat d) - (b : Mat d)) := by
    change (u : Mat d) * (v : Mat d) - (a : Mat d) * (b : Mat d) = _
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e]
  refine (mnorm_add_le _ _).trans ?_
  rw [mnorm_mul_unitary, mnorm_unitary_mul]

end norm

variable {G : Type} [Group G]

/-- The unitaries `u M` approach the image of `g`. -/
def Near (u : ∀ M : Model G, UMat M.1) (g : G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M in late G, mnorm ((u M : Mat M.1) - (M.2 g : Mat M.1)) ≤ ε

theorem mnorm_zero {d : ℕ} : mnorm (0 : Mat d) = 0 := by
  rw [← lnorm_unit]; exact lnorm_zero

theorem Near.of (g : G) : Near (fun M => M.2 g) g := fun ε hε => Eventually.of_forall fun M => by
  rw [sub_self, mnorm_zero]; exact hε.le

theorem Near.mul {u v : ∀ M : Model G, UMat M.1} {g h : G} (hu : Near u g) (hv : Near v h) :
    Near (fun M => u M * v M) (g * h) := by
  intro ε hε
  have h3 : 0 < ε / 3 := by positivity
  filter_upwards [hu _ h3, hv _ h3, late_mul g h h3] with M h1 h2 h4
  have h5 := mnorm_mul_sub_le (u M) (v M) (M.2 g) (M.2 h)
  rw [mnorm_sub_rev] at h4
  linarith [mnorm_sub_le ((u M * v M : UMat M.1) : Mat M.1) ((M.2 g * M.2 h : UMat M.1) : Mat M.1) (M.2 (g * h) : Mat M.1),
    show mnorm (((M.2 g * M.2 h : UMat M.1) : Mat M.1) - (M.2 (g * h) : Mat M.1)) ≤ ε / 3 from h4]

theorem late_one {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G, mnorm ((M.2 (1 : G) : Mat M.1) - 1) ≤ ε := by
  filter_upwards [late_mul (1 : G) 1 hε] with M h1
  rw [mul_one] at h1
  have e : (M.2 (1 : G) : Mat M.1) - (M.2 (1 : G) : Mat M.1) * (M.2 (1 : G) : Mat M.1)
      = (M.2 (1 : G) : Mat M.1) * (1 - (M.2 (1 : G) : Mat M.1)) := by rw [Matrix.mul_sub, Matrix.mul_one]
  rwa [e, mnorm_unitary_mul, mnorm_sub_rev] at h1

theorem Near.inv {u : ∀ M : Model G, UMat M.1} {g : G} (hu : Near u g) : Near (fun M => (u M)⁻¹) g⁻¹ := by
  intro ε hε
  filter_upwards [(hu.mul (Near.of g⁻¹)) _ (half_pos hε), late_one (G := G) (half_pos hε)] with M h1 h2
  rw [mul_inv_cancel] at h1
  have e : mnorm ((((u M)⁻¹ : UMat M.1) : Mat M.1) - (M.2 g⁻¹ : Mat M.1))
      = mnorm (1 - ((u M * M.2 g⁻¹ : UMat M.1) : Mat M.1)) := by
    rw [← mnorm_unitary_mul (u M), Matrix.mul_sub, coe_inv_eq, coe_mul_conjTranspose]; rfl
  rw [e, mnorm_sub_rev]
  linarith [mnorm_sub_le ((u M * M.2 g⁻¹ : UMat M.1) : Mat M.1) (M.2 (1 : G) : Mat M.1) 1]

/-- Two approximations of the same element act alike on bounded lists. -/
theorem Near.lconj_sub {u v : ∀ M : Model G, UMat M.1} {g : G} (hu : Near u g) (hv : Near v g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z → lnorm (lconj (u M) Z - lconj (v M) Z) ≤ ε := by
  have h4 : 0 < ε / 4 := by positivity
  filter_upwards [hu _ h4, hv _ h4] with M h1 h2 ι _ Z hZ
  rw [mnorm_sub_rev] at h2
  linarith [lnorm_lconj_sub_le (u M) (v M) hZ, mnorm_sub_le (u M : Mat M.1) (M.2 g : Mat M.1) (v M : Mat M.1)]

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## The real group algebra -/

section

namespace HotelGroupNotHyperlinear.Proof

open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type} [Group G]

/-- A group element in the real group algebra. -/
def gl (g : G) : MonoidAlgebra ℝ G := MonoidAlgebra.single g 1

theorem gl_mul (g h : G) : gl g * gl h = gl (g * h) := by
  rw [gl, gl, gl, MonoidAlgebra.single_mul_single, one_mul]

theorem gl_one : gl (1 : G) = 1 := rfl

/-- An action of the real group algebra in which group elements act by isometries. -/
def IsIso {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) : Prop := ∀ g v, ‖Φ (gl g) v‖ = ‖v‖

section iso

variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H}

theorem gl_apply_mul (g h : G) (v : H) : Φ (gl g) (Φ (gl h) v) = Φ (gl (g * h)) v := by
  rw [← Module.End.mul_apply, ← map_mul, gl_mul]

theorem gl_apply_one (v : H) : Φ (gl (1 : G)) v = v := by rw [gl_one, map_one, Module.End.one_apply]

end iso

section proj

variable {Γ : Type} [Group Γ] [Fintype Γ] (θ : Γ →* G)

theorem mul_uavg {κ : Type*} [Fintype κ] (a : MonoidAlgebra ℝ G) (f : κ → MonoidAlgebra ℝ G) :
    a * uavg f = uavg fun k => a * f k := by rw [uavg, uavg, mul_smul_comm, Finset.mul_sum]

theorem uavg_mul {κ : Type*} [Fintype κ] (a : MonoidAlgebra ℝ G) (f : κ → MonoidAlgebra ℝ G) :
    uavg f * a = uavg fun k => f k * a := by rw [uavg, uavg, smul_mul_assoc, Finset.sum_mul]

end proj

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## From actions by isometries to models -/

section

open Filter Matrix Topology

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type} [Group G]

/-- The family of pairings to which the limit is applied. -/
structure FormFamily (G : Type) [Group G] (X : Type) where
  q : X → MonoidAlgebra ℝ G → MonoidAlgebra ℝ G → ℝ
  symm : ∀ x a b, q x a b = q x b a
  add : ∀ x a b c, q x (a + b) c = q x a c + q x b c
  smul : ∀ x (r : ℝ) a c, q x (r • a) c = r * q x a c
  nonneg : ∀ x a, 0 ≤ q x a a
  bound : ∀ a b, ∃ C, ∀ x, |q x a b| ≤ C

/-- Limits of asymptotically invariant positive forms are exact representations. -/
theorem FormFamily.exists_limit {X : Type} (Q : FormFamily G X) (U : Ultrafilter X)
    (hinv : ∀ g a, Tendsto (fun x => √(Q.q x (MonoidAlgebra.single g 1 * a) (MonoidAlgebra.single g 1 * a)) - √(Q.q x a a)) U (𝓝 0)) :
    ∃ (H : Type) (_ : SeminormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (v : H), IsIso Φ ∧
        ∀ a, Tendsto (fun x => Q.q x a a) U (𝓝 (‖Φ a v‖ ^ 2)) := by
  have hlim : ∀ a b, ∃ r, Tendsto (fun x => Q.q x a b) U (𝓝 r) := by
    intro a b
    obtain ⟨C, hC⟩ := Q.bound a b
    obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (U.map fun x => Q.q x a b)
      (le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun x => abs_le.1 (hC x))))
    exact ⟨r, hr⟩
  choose L hL using hlim
  let core : PreInnerProductSpace.Core ℝ (MonoidAlgebra ℝ G) :=
    { inner := L
      conj_inner_symm := fun a b => by
        rw [RCLike.conj_to_real]
        exact tendsto_nhds_unique (hL b a) (by simpa only [Q.symm _ b a] using hL a b)
      re_inner_nonneg := fun a => ge_of_tendsto (hL a a) (Eventually.of_forall fun x => Q.nonneg x a)
      add_left := fun a b c => tendsto_nhds_unique (hL (a + b) c) (by
        simpa only [Q.add] using (hL a c).add (hL b c))
      smul_left := fun a b r => by
        rw [RCLike.conj_to_real]
        exact tendsto_nhds_unique (hL (r • a) b) (by simpa only [Q.smul] using (hL a b).const_mul r) }
  letI i1 : SeminormedAddCommGroup (MonoidAlgebra ℝ G) := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ _ _ _ _ core
  letI i2 : InnerProductSpace ℝ (MonoidAlgebra ℝ G) := InnerProductSpace.ofCore core
  have hnorm : ∀ a : MonoidAlgebra ℝ G, ‖a‖ = √(L a a) := fun a => rfl
  have hLn : ∀ a, 0 ≤ L a a := fun a => core.re_inner_nonneg a
  refine ⟨MonoidAlgebra ℝ G, i1, i2, Algebra.lmul ℝ (MonoidAlgebra ℝ G), 1, ?_, ?_⟩
  · intro g a
    change ‖MonoidAlgebra.single g 1 * a‖ = ‖a‖
    rw [hnorm, hnorm]
    have h1 := ((hL (MonoidAlgebra.single g 1 * a) (MonoidAlgebra.single g 1 * a)).sqrt).sub (hL a a).sqrt
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 (hinv g a))
  · intro a
    change Tendsto _ _ (𝓝 (‖a * 1‖ ^ 2))
    rw [mul_one, hnorm, Real.sq_sqrt (hLn a)]; exact hL a a

/-- **Transfer.** Quadratic inequalities valid in all exact representations hold up to `ε` on bounded lists. -/
theorem transfer {κ μ : Type} [Fintype κ] [Fintype μ] (a : κ → MonoidAlgebra ℝ G) (b : μ → MonoidAlgebra ℝ G) (c : ℝ)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H),
      IsIso Φ → ∀ v, ∑ k, ‖Φ (a k) v‖ ^ 2 ≤ c * ∑ l, ‖Φ (b l) v‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      ∑ k, lsq (act M.2 Z (a k)) ≤ c * ∑ l, lsq (act M.2 Z (b l)) + ε := by
  by_contra hcon
  rw [not_eventually, frequently_iff_neBot] at hcon
  set S : Set (Model G) := {M | ¬ ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      ∑ k, lsq (act M.2 Z (a k)) ≤ c * ∑ l, lsq (act M.2 Z (b l)) + ε} with hS
  have hdata : ∀ M : Model G, ∃ (ι : Type) (_ : Fintype ι) (Z : ι → Mat M.1), Bdd Z ∧
      (M ∈ S → c * ∑ l, lsq (act M.2 Z (b l)) + ε < ∑ k, lsq (act M.2 Z (a k))) := by
    intro M
    by_cases hM : M ∈ S
    · have hM' := hM
      simp only [hS, Set.mem_setOf_eq, not_forall, not_le] at hM'
      obtain ⟨ι, _, Z, hZ, h1⟩ := hM'
      exact ⟨ι, _, Z, hZ, fun _ => h1⟩
    · exact ⟨Unit, inferInstance, 0, Bdd.zero, fun h1 => absurd h1 hM⟩
  choose ι inst Z hZ hbad using hdata
  let Q : FormFamily G (Model G) :=
    { q := fun M x y => lip (act M.2 (Z M) x) (act M.2 (Z M) y)
      symm := fun M x y => lip_comm _ _
      add := fun M x y z => by rw [map_add, lip_add_left]
      smul := fun M r x z => by rw [map_smul, lip_smul_left]
      nonneg := fun M x => by rw [lip_self]; exact lsq_nonneg _
      bound := fun x y => ⟨wt x * wt y, fun M => (abs_lip_le _ _).trans
        (mul_le_mul (lnorm_act_le _ (hZ M) _) (lnorm_act_le _ (hZ M) _) (lnorm_nonneg _) (wt_nonneg _))⟩ }
  have hq : ∀ M x, Q.q M x x = lsq (act M.2 (Z M) x) := fun M x => lip_self _
  have hq' : ∀ M x, √(Q.q M x x) = lnorm (act M.2 (Z M) x) := fun M x => by rw [hq, lnorm]
  haveI := hcon
  let U : Ultrafilter (Model G) := Ultrafilter.of (late G ⊓ 𝓟 S)
  have hU : (U : Filter (Model G)) ≤ late G ⊓ 𝓟 S := Ultrafilter.of_le _
  have hUl : (U : Filter (Model G)) ≤ late G := hU.trans inf_le_left
  have hUS : ∀ᶠ M in (U : Filter (Model G)), M ∈ S := hU (mem_inf_of_right (mem_principal_self S))
  obtain ⟨H, i1, i2, Φ, v, hΦ, hlim⟩ := Q.exists_limit U (by
    intro g x
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hUl (late_act_mul g x (half_pos hη))] with M hM
    have h1 := hM (ι M) (Z M) (hZ M)
    rw [hq', hq', dist_zero_right, Real.norm_eq_abs, abs_lt]
    have h2 := lnorm_le_add (act M.2 (Z M) (MonoidAlgebra.single g 1 * x)) (lconj (M.2 g) (act M.2 (Z M) x))
    have h3 := lnorm_le_add (lconj (M.2 g) (act M.2 (Z M) x)) (act M.2 (Z M) (MonoidAlgebra.single g 1 * x))
    rw [lnorm_sub_rev] at h3
    rw [lnorm_lconj] at h2 h3
    constructor <;> linarith)
  have hA : Tendsto (fun M => ∑ k, lsq (act M.2 (Z M) (a k))) U (𝓝 (∑ k, ‖Φ (a k) v‖ ^ 2)) :=
    tendsto_finsetSum _ fun k _ => by simpa only [hq] using hlim (a k)
  have hB : Tendsto (fun M => c * ∑ l, lsq (act M.2 (Z M) (b l)) + ε) U (𝓝 (c * ∑ l, ‖Φ (b l) v‖ ^ 2 + ε)) :=
    ((tendsto_finsetSum _ fun l _ => by simpa only [hq] using hlim (b l)).const_mul c).add_const ε
  have h1 := le_of_tendsto_of_tendsto hB hA (hUS.mono fun M hM => (hbad M hM).le)
  have h2 := h H Φ hΦ v
  linarith

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## A common bound -/

section

namespace HotelGroupNotHyperlinear.Proof

open scoped InnerProductSpace

open Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

/-- Finitely many constants have a common bound. -/
theorem exists_unif {κ : Type*} [Finite κ] {P : κ → ℝ → Prop} (hP : ∀ k C C', C ≤ C' → P k C → P k C')
    (h : ∀ k, ∃ C, 0 ≤ C ∧ P k C) : ∃ C, 0 ≤ C ∧ ∀ k, P k C := by
  cases nonempty_fintype κ
  choose C hC h using h
  exact ⟨∑ k, C k, Finset.sum_nonneg fun k _ => hC k,
    fun k => hP k _ _ (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ k)) (h k)⟩

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## Controlled elements -/

section

namespace HotelGroupNotHyperlinear.Proof.Lamps

open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type} [Group G] {σ : Type} [Fintype σ]

/-- The squared displacement of a vector by a family. -/
def en (u : σ → G) {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (v : H) : ℝ := ∑ x, ‖Φ (gl (u x)) v - v‖ ^ 2

theorem en_nonneg (u : σ → G) {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (v : H) : 0 ≤ en u Φ v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- In every action by isometries, `a` contracts and moves `v` by at most `C` times the root displacement. -/
def Ctl (u : σ → G) (a : MonoidAlgebra ℝ G) (C : ℝ) : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ →
      ∀ v, ‖Φ a v‖ ≤ ‖v‖ ∧ ‖Φ a v - v‖ ≤ C * √(en u Φ v)

variable {u : σ → G}

theorem Ctl.sq_le {a : MonoidAlgebra ℝ G} {C : ℝ} (h : Ctl u a C)
    {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (hΦ : IsIso Φ) (v : H) :
    ‖Φ a v - v‖ ^ 2 ≤ C ^ 2 * en u Φ v := by
  rw [← Real.sq_sqrt (en_nonneg u Φ v), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h H Φ hΦ v).2 2

theorem Ctl.weaken {a : MonoidAlgebra ℝ G} {C C' : ℝ} (h : Ctl u a C) (hC : C ≤ C') : Ctl u a C' :=
  fun H _ _ Φ hΦ v => ⟨(h H Φ hΦ v).1, (h H Φ hΦ v).2.trans (by gcongr)⟩

theorem ctl_one : Ctl u 1 0 := fun H _ _ Φ _ v => by
  rw [map_one, Module.End.one_apply]; exact ⟨le_rfl, by simp⟩

theorem Ctl.comp {a a' : MonoidAlgebra ℝ G} {C C' : ℝ} (h : Ctl u a C) (h' : Ctl u a' C') :
    Ctl u (a * a') (C + C') := by
  intro H _ _ Φ hΦ v
  rw [map_mul, Module.End.mul_apply]
  refine ⟨((h H Φ hΦ _).1).trans (h' H Φ hΦ v).1, ?_⟩
  have h1 : Φ a (Φ a' v) - v = Φ a (Φ a' v - v) + (Φ a v - v) := by rw [map_sub]; abel
  rw [h1, add_mul, add_comm (C * _)]
  exact (norm_add_le _ _).trans (add_le_add (((h H Φ hΦ _).1).trans (h' H Φ hΦ v).2) (h H Φ hΦ v).2)

theorem ctl_avg {κ : Type*} [Fintype κ] [Nonempty κ] {f : κ → MonoidAlgebra ℝ G} {C : ℝ}
    (h : ∀ k, Ctl u (f k) C) : Ctl u (uavg f) C := by
  intro H _ _ Φ hΦ v
  rw [map_uavg, uavg_apply]
  refine ⟨norm_uavg_le fun k => (h k H Φ hΦ v).1, ?_⟩
  have e : (uavg fun k => Φ (f k) v) - v = uavg fun k => Φ (f k) v - v := by
    rw [← uavg_sub, uavg_const]
  rw [e]; exact norm_uavg_le fun k => (h k H Φ hΦ v).2

theorem Ctl.npow {a : MonoidAlgebra ℝ G} {C : ℝ} (h : Ctl u a C) (k : ℕ) : Ctl u (a ^ k) (k * C) := by
  induction k with
  | zero => simpa using (ctl_one : Ctl u 1 0)
  | succ k ih => rw [pow_succ]; exact (ih.comp h).weaken (by push_cast; linarith)

/-- Every element of the group generated by the family is controlled. -/
theorem exists_ctl {g : G} (hg : g ∈ Subgroup.closure (Set.range u)) : ∃ C, 0 ≤ C ∧ Ctl u (gl g) C := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨x, rfl⟩ := hg
    refine ⟨1, zero_le_one, fun H _ _ Φ hΦ v => ⟨(hΦ _ v).le, ?_⟩⟩
    rw [one_mul]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun x => ‖Φ (gl (u x)) v - v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
  | one => exact ⟨0, le_rfl, by rw [gl_one]; exact ctl_one⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C, hC, h⟩ := hx
    obtain ⟨C', hC', h'⟩ := hy
    exact ⟨C + C', add_nonneg hC hC', by rw [← gl_mul]; exact h.comp h'⟩
  | inv x _ hx =>
    obtain ⟨C, hC, h⟩ := hx
    refine ⟨C, hC, fun H _ _ Φ hΦ v => ⟨(hΦ _ v).le, ?_⟩⟩
    have h1 : ‖Φ (gl x⁻¹) v - v‖ = ‖Φ (gl x) v - v‖ := by
      rw [← hΦ x, map_sub, gl_apply_mul, mul_inv_cancel, gl_apply_one, norm_sub_rev]
    rw [h1]; exact (h H Φ hΦ v).2

end

end HotelGroupNotHyperlinear.Proof.Lamps

end

/-! ## The same for bounded lists in models -/

section

open Filter Matrix

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Lamps

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type} [Group G] {σ : Type} [Fintype σ]

/-- The unitaries of a family in the model `M`. -/
def fam (M : Model G) (u : σ → G) : σ → UMat M.1 := fun x => M.2 (u x)

/-- Formal displacement by a family. -/
def fdisp (u : σ → G) (a : MonoidAlgebra ℝ G) : σ → MonoidAlgebra ℝ G := fun x => gl (u x) * a - a

theorem en_eq (u : σ → G) {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (a : MonoidAlgebra ℝ G) (v : H) :
    ∑ x, ‖Φ (fdisp u a x) v‖ ^ 2 = en u Φ (Φ a v) := by
  simp only [fdisp, en, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply]

/-- Formal and literal energies agree up to `ε`. -/
theorem late_energy_act (u : σ → G) (a : MonoidAlgebra ℝ G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (edisp (fam M u) (act M.2 Z a) - lcat fun x => act M.2 Z (fdisp u a x)) ≤ ε := by
  have hc : (0 : ℝ) < Fintype.card σ + 1 := by positivity
  have h := (eventually_all (ι := σ)).2 fun x => late_act_mul (u x) a (div_pos hε hc)
  filter_upwards [h] with M hM ι _ Z hZ
  have e : edisp (fam M u) (act M.2 Z a) - (lcat fun x => act M.2 Z (fdisp u a x))
      = lcat fun x => lconj (M.2 (u x)) (act M.2 Z a) - act M.2 Z (gl (u x) * a) := by
    ext p : 1; simp only [edisp, lcat, Pi.sub_apply, fdisp, map_sub, fam]; abel
  rw [e]
  refine (lnorm_lcat_le _).trans ?_
  calc _ ≤ ∑ _x : σ, ε / (Fintype.card σ + 1) := Finset.sum_le_sum fun x _ => by
        rw [lnorm_sub_rev]; exact hM x ι Z hZ
    _ = Fintype.card σ * (ε / (Fintype.card σ + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card σ + 1) * (ε / (Fintype.card σ + 1)) := by gcongr; linarith
    _ = ε := by field_simp

theorem late_energy_one (u : σ → G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lcat fun x => act M.2 Z (fdisp u 1 x)) ≤ energy (fam M u) Z + ε := by
  have hc : (0 : ℝ) < 2 * Fintype.card σ + 1 := by positivity
  filter_upwards [late_energy_act u 1 (half_pos hε), late_act_one (G := G) (div_pos (half_pos hε) hc)]
    with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  have h4 := lnorm_le_add (lcat fun x => act M.2 Z (fdisp u 1 x)) (edisp (fam M u) (act M.2 Z 1))
  rw [lnorm_sub_rev, ← energy_eq] at h4
  have h5 := energy_le_add (fam M u) (act M.2 Z 1) Z
  have h6 : 2 * Fintype.card σ * lnorm (act M.2 Z 1 - Z) ≤ ε / 2 := by
    calc _ ≤ 2 * Fintype.card σ * (ε / 2 / (2 * Fintype.card σ + 1)) := by gcongr; exact h2 ι Z hZ
      _ ≤ (2 * Fintype.card σ + 1) * (ε / 2 / (2 * Fintype.card σ + 1)) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  linarith

/-- An estimate by the root displacement in all exact representations passes to bounded lists. -/
theorem late_of_exact {κ : Type} [Fintype κ] (u : σ → G) (a : κ → MonoidAlgebra ℝ G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v, ∑ k, ‖Φ (a k) v‖ ^ 2 ≤ C ^ 2 * en u Φ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lcat fun k => act M.2 Z (a k)) ≤ C * energy (fam M u) Z + ε := by
  have h1 := transfer a (fdisp u 1) (C ^ 2) (fun H _ _ Φ hΦ v => by
    rw [en_eq, map_one, Module.End.one_apply]; exact h H Φ hΦ v) (sq_pos_of_pos (half_pos hε))
  have hc : 0 < C + 1 := by linarith
  filter_upwards [h1, late_energy_one u (div_pos (half_pos hε) hc)] with M hM h2 ι _ Z hZ
  have h3 := hM ι Z hZ
  rw [← lsq_lcat, ← lsq_lcat] at h3
  set x := lnorm (lcat fun l => act M.2 Z (fdisp u 1 l)) with hx
  have hx0 : 0 ≤ x := lnorm_nonneg _
  have h4 : lnorm (lcat fun k => act M.2 Z (a k)) ≤ C * x + ε / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h3.trans ?_⟩
    rw [← lnorm_sq (lcat fun l => act M.2 Z (fdisp u 1 l)), ← hx]
    have : 0 ≤ C * x * ε := by positivity
    nlinarith
  have h5 : C * x ≤ C * energy (fam M u) Z + ε / 2 := by
    calc C * x ≤ C * (energy (fam M u) Z + ε / 2 / (C + 1)) := by gcongr; exact h2 ι Z hZ
      _ = C * energy (fam M u) Z + C * (ε / 2 / (C + 1)) := by ring
      _ ≤ C * energy (fam M u) Z + (C + 1) * (ε / 2 / (C + 1)) := by gcongr; linarith
      _ = _ := by field_simp
  linarith

/-- The displacement of an image under the family `u'`, by the displacement under the family `u`. -/
theorem late_energy_le (u u' : σ → G) (a : MonoidAlgebra ℝ G) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v, en u' Φ (Φ a v) ≤ r ^ 2 * en u Φ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      energy (fam M u') (act M.2 Z a) ≤ r * energy (fam M u) Z + ε := by
  filter_upwards [late_of_exact u (fdisp u' a) hr
    (fun H _ _ Φ hΦ v => by rw [en_eq]; exact h H Φ hΦ v) (half_pos hε),
    late_energy_act u' a (half_pos hε)] with M h1 h2 ι _ Z hZ
  have h3 := lnorm_le_add (edisp (fam M u') (act M.2 Z a)) (lcat fun x => act M.2 Z (fdisp u' a x))
  rw [energy_eq]
  linarith [h1 ι Z hZ, h2 ι Z hZ]

/-- The distance of an image from the translate by `g`. -/
theorem late_near_le (u : σ → G) (a : MonoidAlgebra ℝ G) (g : G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
        ‖Φ a v - Φ (gl g) v‖ ^ 2 ≤ C ^ 2 * en u Φ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (act M.2 Z a - lconj (M.2 g) Z) ≤ C * energy (fam M u) Z + ε := by
  filter_upwards [late_of_exact u (fun _ : Unit => a - gl g) hC
    (fun H _ _ Φ hΦ v => by
      rw [Fintype.sum_unique, map_sub, LinearMap.sub_apply]; exact h H Φ hΦ v) hε] with M h1 ι _ Z hZ
  have h2 := h1 ι Z hZ
  rwa [lnorm_lcat_unit, map_sub, gl, act_single, one_smul] at h2

/-- A controlled group element moves bounded lists by at most a constant times their energy. -/
theorem late_ctl {u : σ → G} {g : G} {C : ℝ} (hC : 0 ≤ C) (h : Ctl u (gl g) C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (M.2 g) Z - Z) ≤ C * energy (fam M u) Z + ε := by
  filter_upwards [late_near_le u (gl g) 1 hC (fun H _ _ Φ hΦ v => by
      rw [gl_apply_one]; exact h.sq_le Φ hΦ v) (half_pos hε), late_lconj_one (G := G) (half_pos hε)]
    with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  rw [gl, act_single, one_smul] at h3
  linarith [lnorm_sub_le (lconj (M.2 g) Z) (lconj (M.2 1) Z) Z, h2 ι Z hZ]

end

end HotelGroupNotHyperlinear.Proof.Lamps

end

/-! ## Averages as linear maps -/

section

open Matrix

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type} [Group G]

theorem rsmul_coe {d : ℕ} (c : ℝ) (x : Mat d) : c • x = (c : ℂ) • x := by ext; simp

/-- An element of the group algebra, as a linear map of matrices. -/
def avgLin {d : ℕ} (φ : G → UMat d) (a : MonoidAlgebra ℝ G) : Mat d →ₗ[ℂ] Mat d :=
  ∑ g ∈ a.coeff.support, ((a.coeff g : ℝ) : ℂ) • conjLin (φ g)

theorem act_eq {d : ℕ} (φ : G → UMat d) {ι : Type} [Fintype ι] (Z : ι → Mat d) (a : MonoidAlgebra ℝ G) :
    act φ Z a = fun j => avgLin φ a (Z j) := by
  funext j
  rw [act_apply, avgLin, Finset.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Pi.smul_apply, LinearMap.smul_apply, rsmul_coe]
  rfl

theorem avgLin_star {d : ℕ} (φ : G → UMat d) (a : MonoidAlgebra ℝ G) (m : Mat d) :
    (avgLin φ a m)ᴴ = avgLin φ a mᴴ := by
  rw [avgLin, LinearMap.sum_apply, LinearMap.sum_apply, conjTranspose_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  show ((φ g : Mat d) * m * (φ g : Mat d)ᴴ)ᴴ = (φ g : Mat d) * mᴴ * (φ g : Mat d)ᴴ
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

end

end HotelGroupNotHyperlinear.Proof.Hotel

end

/-! ## An element that stays away from `-1` -/

section

namespace HotelGroupNotHyperlinear.Proof.Lamps

open Matrix Filter

open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

theorem mnorm_le_of_fsq {k : ℕ} (hk : 0 < k) {x : Mat k} {t : ℝ} (ht : 0 ≤ t) (h : fsq x ≤ t ^ 2 * k) :
    mnorm x ≤ t := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine Real.sqrt_le_iff.2 ⟨ht, ?_⟩
  rw [msq_eq_fsq, div_le_iff₀ hk']
  exact h

variable {G : Type} [Group G] {c : G}

/-- `c` is central, has square `1`, and stays away from `-1` in every good enough model. -/
structure AwayFromMinusOne (c : G) : Prop where
  sq : c * c = 1
  comm : ∀ g, c * g = g * c
  away : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ M in late G, M.1 ≠ 0 → ε < mnorm ((M.2 c : Mat M.1) + 1)

/-- **The part near `-1` is zero** as soon as finitely many errors are small on it. -/
theorem no_cut (A : AwayFromMinusOne c) : ∃ (F : Finset G) (r : ℝ), 0 < r ∧ 1 ∈ F ∧ c ∈ F ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] (φ : G → unitaryGroup n ℂ) {k : ℕ} {J : Matrix n (Fin k) ℂ},
      Cut φ c J → (∀ a ∈ F, ∀ b ∈ F, Small k r (err φ a b)) → k = 0 := by
  classical
  obtain ⟨ε, hε, hev⟩ := A.away
  obtain ⟨F₀, δ, hδ, h⟩ := eventually_late.1 hev
  have hF₀ : ∀ g ∈ F₀, g ∈ insert 1 (insert c (F₀ ∪ Finset.image₂ (· * ·) F₀ F₀)) := fun g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hg))
  refine ⟨insert 1 (insert c (F₀ ∪ Finset.image₂ (· * ·) F₀ F₀)), min (δ ^ 2 / 340) (ε ^ 2 / 50),
    lt_min (by positivity) (by positivity), Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
  intro n _ _ φ k J C hF
  by_contra hk
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  obtain ⟨ψ, hψ⟩ := C.exists_model A.sq A.comm
    (lt_min (by positivity) (by positivity) : 0 < min (δ ^ 2 / 340) (ε ^ 2 / 50)) hk0
  obtain ⟨h1, h2⟩ := hψ _ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hF
  have r1 : min (δ ^ 2 / 340) (ε ^ 2 / 50) * k ≤ δ ^ 2 / 340 * k :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hk'.le
  have r2 : min (δ ^ 2 / 340) (ε ^ 2 / 50) * k ≤ ε ^ 2 / 50 * k :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hk'.le
  have h3 : AlmostHom F₀ δ ψ := fun g hg g' hg' => by
    refine mnorm_le_of_fsq hk0 hδ.le ?_
    have h4 := h1 g (hF₀ g hg) g' (hF₀ g' hg') (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hg hg'))))
    rw [err] at h4
    linarith
  have h4 := h ⟨k, ψ⟩ h3 hk
  exact absurd (mnorm_le_of_fsq hk0 hε.le (by linarith)) (not_le.2 h4)

/-! ### Hilbert--Schmidt norm -/

theorem fsq_iso {n : Type} [Fintype n] [DecidableEq n] {k : ℕ} {J : Matrix n (Fin k) ℂ} (hJ : Jᴴ * J = 1) :
    fsq J = k := by
  rw [← Matrix.mul_one J, fsq_iso_mul hJ, fsq_one]

/-- In normalised Hilbert--Schmidt norm the matrices of `c` and `1` are close. -/
theorem center_hs (A : AwayFromMinusOne c) {ε : ℝ} (hε : 0 < ε) : ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] (φ : G → unitaryGroup n ℂ),
      (∀ a ∈ F, ∀ b ∈ F, fsq (err φ a b) ≤ δ * Fintype.card n) →
        fsq ((φ c : Matrix n n ℂ) - (φ 1 : Matrix n n ℂ)) ≤ ε * Fintype.card n := by
  obtain ⟨F, r, hr, h1F, hcF, h⟩ := no_cut A
  refine ⟨F, min (r * (ε / 32)) (ε / 36), lt_min (by positivity) (by positivity), ?_⟩
  intro n _ _ φ hφ
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card n := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  rw [← hN] at hφ ⊢
  obtain ⟨k, J, C⟩ := exists_cut φ c
  -- the part near `-1` is small
  have hk : (k : ℝ) ≤ ε / 32 * N := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : k = 0 := h φ C fun a ha b hb => small_of_fsq <| by
      calc fsq (err φ a b) ≤ min (r * (ε / 32)) (ε / 36) * N := hφ a ha b hb
        _ ≤ r * (ε / 32) * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hN0
        _ = r * (ε / 32 * N) := by ring
        _ ≤ r * k := mul_le_mul_of_nonneg_left hlt.le hr.le
    rw [h1, Nat.cast_zero] at hlt
    exact absurd hlt (not_lt.2 (by positivity))
  have e1 : fsq (err φ 1 1) ≤ ε / 36 * N :=
    (hφ 1 h1F 1 h1F).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0)
  have e2 : fsq (err φ c c) ≤ ε / 36 * N :=
    (hφ _ hcF _ hcF).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0)
  have h1 := (C.near (1 : Matrix n n ℂ)).trans (fsq_sq_sub_mul φ A.sq 1)
  have h2 := fsq_one_sub_mul φ (1 : Matrix n n ℂ)
  rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_one] at h1
  rw [Matrix.mul_one, Matrix.mul_one] at h2
  have h3 : fsq (J * Jᴴ) = k := by
    rw [fsq_mul_coiso (by rw [conjTranspose_conjTranspose]; exact C.iso), fsq_iso C.iso]
  have h4 := fsq_add_le (1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) (J * Jᴴ + J * Jᴴ)
  rw [fsq_double, h3] at h4
  have h5 : (φ c : Matrix n n ℂ) - (φ 1 : Matrix n n ℂ)
      = -((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) + (J * Jᴴ + J * Jᴴ)) - ((φ 1 : Matrix n n ℂ) - 1) := by
    abel
  rw [h5]
  refine (fsq_sub_le _ _).trans ?_
  rw [fsq_neg]
  linarith

/-! ### Operator norm -/

section Operator

open scoped Matrix.Norms.L2Operator

theorem mnorm_le_norm {d : ℕ} (hd : d ≠ 0) (x : Mat d) : mnorm x ≤ ‖x‖ := by
  refine mnorm_le_of_fsq (Nat.pos_of_ne_zero hd) (norm_nonneg _) ?_
  have h := fsq_mul_le_norm x (1 : Mat d)
  rwa [Matrix.mul_one, fsq_one] at h

/-- The operator norm is larger, so in it `c` stays away from `-1` too. -/
theorem AwayFromMinusOne.awayOp (A : AwayFromMinusOne c) : AwayOp c := by
  refine ⟨A.sq, A.comm, ?_⟩
  obtain ⟨ε, hε, hev⟩ := A.away
  obtain ⟨F, δ, hδ, h⟩ := eventually_late.1 hev
  refine ⟨F, min δ ε, lt_min hδ hε, fun d hd φ hφ hc => ?_⟩
  have h1 : ε < mnorm ((φ c : Mat d) + 1) :=
    h ⟨d, φ⟩ (fun a ha b hb => ((mnorm_le_norm hd _).trans (hφ a ha b hb)).trans (min_le_left _ _)) hd
  exact absurd ((mnorm_le_norm hd _).trans (hc.trans (min_le_right _ _))) (not_le.2 h1)

end Operator

end

end HotelGroupNotHyperlinear.Proof.Lamps

end
