/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import HotelGroupNotHyperlinear.Matrices
public import HotelGroupNotHyperlinear.Corner
public import HotelGroupNotHyperlinear.Models
public import HotelGroupNotHyperlinear.Games
public import HotelGroupNotHyperlinear.Hotel
public import HotelGroupNotHyperlinear.Rules
public import HotelGroupNotHyperlinear.OneRoom

/-!
# One room is silent

`ManyRooms S G n` is what the proof uses about the group.  `SilentRooms S d n η C ε` is what one model of size `d` delivers.
Here we show `Silent.ManyRooms.exists_silentRooms`: for every `η > 0` there is a number `C` such that, for every `ε > 0`, every
good enough model that sends `c` near `-1` has silent rooms with the numbers `η`, `C` and `ε`.

* `Silent.ManyRooms.corridor`: the rooms `i + 1, i + 2, …` are a corridor whose first room is room `i + 1`.  The programs in a
  corridor are products of the generators, and seen from one room further on the corridor looks the same.  So the first room alone
  can be made silent;
* `Silent.ManyRooms.exists_average`: one average makes this room silent, in all actions by isometries;
* `Hotel.exists_herm_near`: a unitary matrix is as close to a Hermitian one as its square is to `1`.  So we may take Hermitian
  unitary matrices for the moves that undo themselves;
* `Silent.late_notice`: if `z x = c x z` and `c` is near `-1`, then `z` turns `x` nearly into `-x`.

The averages and the number `C` are chosen before `ε` and before the model.
-/

@[expose] public section

-- Some terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

/-! ## Estimates for all bounded lists -/

section

open Filter Matrix Topology

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-- Models of a group, and lists on which their errors are small. -/
structure Approx (G : Type) [Group G] where
  F : Filter (Model G)
  P : ∀ (M : Model G) (ι : Type) [Fintype ι], (ι → Mat M.1) → Prop
  zero : ∀ M : Model G, P M Unit 0
  le_one : ∀ (M : Model G) (ι : Type) [Fintype ι] (Z : ι → Mat M.1), P M ι Z → lnorm Z ≤ 1
  mul : ∀ (g h : G) (ε : ℝ), 0 < ε → ∀ᶠ M in F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), P M ι Z →
    lnorm (lconj (M.2 (g * h)) Z - lconj (M.2 g) (lconj (M.2 h) Z)) ≤ ε

/-- The average norm: the errors are small on bounded lists. -/
abbrev boundedLists (G : Type) [Group G] : Approx G where
  F := late G
  P := fun _ _ _ Z => Bdd Z
  zero := fun _ => Bdd.zero
  le_one := fun _ _ _ _ h => Bdd.lnorm_le h
  mul := fun g h _ hε => late_lconj_mul g h hε

theorem lnorm_act_le_wt {G : Type} [Group G] {d : ℕ} (φ : G → UMat d) {ι : Type} [Fintype ι] (Z : ι → Mat d)
    (a : MonoidAlgebra ℝ G) : lnorm (act φ Z a) ≤ wt a * lnorm Z := by
  rw [act_apply, wt, Finset.sum_mul]
  exact (lnorm_sum_le _).trans (Finset.sum_le_sum fun g _ => le_of_eq (by rw [lnorm_rsmul, lnorm_lconj]))

namespace Approx

variable {G : Type} [Group G] (T : Approx G)

theorem one {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
    lnorm (lconj (M.2 1) Z - Z) ≤ ε := by
  filter_upwards [T.mul (1 : G) 1 ε hε] with M hM ι _ Z hZ
  have h1 := hM ι Z hZ
  rwa [mul_one, ← lconj_sub, lnorm_lconj, lnorm_sub_rev] at h1

/-- Left multiplication in the group algebra is nearly conjugation. -/
theorem act_mul (g : G) (a : MonoidAlgebra ℝ G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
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
    filter_upwards [T.mul g h _ (div_pos hε hr)] with M h1 ι _ Z hZ
    rw [MonoidAlgebra.single_mul_single, one_mul, act_single, act_single, lconj_rsmul, ← smul_sub, lnorm_rsmul]
    calc |r| * lnorm (lconj (M.2 (g * h)) Z - lconj (M.2 g) (lconj (M.2 h) Z)) ≤ |r| * (ε / (|r| + 1)) := by
          gcongr; exact h1 ι Z hZ
      _ ≤ (|r| + 1) * (ε / (|r| + 1)) := by gcongr; linarith
      _ = ε := by field_simp

theorem act_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (act M.2 Z (1 : MonoidAlgebra ℝ G) - Z) ≤ ε := by
  filter_upwards [T.one hε] with M h1 ι _ Z hZ
  rw [MonoidAlgebra.one_def, act_single, one_smul]; exact h1 ι Z hZ

/-- **Transfer.**  A limit of the pairings `⟨a Z, b Z⟩` along an ultrafilter is an action by isometries. -/
theorem transfer {κ μ : Type} [Fintype κ] [Fintype μ] (a : κ → MonoidAlgebra ℝ G) (b : μ → MonoidAlgebra ℝ G)
    (c : ℝ) (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v, ∑ k, ‖Φ (a k) v‖ ^ 2 ≤ c * ∑ l, ‖Φ (b l) v‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      ∑ k, lsq (act M.2 Z (a k)) ≤ c * ∑ l, lsq (act M.2 Z (b l)) + ε := by
  by_contra hcon
  rw [not_eventually, frequently_iff_neBot] at hcon
  set S : Set (Model G) := {M | ¬ ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      ∑ k, lsq (act M.2 Z (a k)) ≤ c * ∑ l, lsq (act M.2 Z (b l)) + ε} with hS
  have hdata : ∀ M : Model G, ∃ (ι : Type) (_ : Fintype ι) (Z : ι → Mat M.1), T.P M ι Z ∧
      (M ∈ S → c * ∑ l, lsq (act M.2 Z (b l)) + ε < ∑ k, lsq (act M.2 Z (a k))) := by
    intro M
    by_cases hM : M ∈ S
    · have hM' := hM
      simp only [hS, Set.mem_setOf_eq, not_forall, not_le] at hM'
      obtain ⟨ι, _, Z, hZ, h1⟩ := hM'
      exact ⟨ι, _, Z, hZ, fun _ => h1⟩
    · exact ⟨Unit, inferInstance, 0, T.zero M, fun h1 => absurd h1 hM⟩
  choose ι inst Z hZ hbad using hdata
  have hle : ∀ M x, lnorm (act M.2 (Z M) x) ≤ wt x := fun M x =>
    (lnorm_act_le_wt _ _ _).trans (mul_le_of_le_one_right (wt_nonneg _) (T.le_one M (ι M) (Z M) (hZ M)))
  let Q : FormFamily G (Model G) :=
    { q := fun M x y => lip (act M.2 (Z M) x) (act M.2 (Z M) y)
      symm := fun M x y => lip_comm _ _
      add := fun M x y z => by rw [map_add, lip_add_left]
      smul := fun M r x z => by rw [map_smul, lip_smul_left]
      nonneg := fun M x => by rw [lip_self]; exact lsq_nonneg _
      bound := fun x y => ⟨wt x * wt y, fun M => (abs_lip_le _ _).trans
        (mul_le_mul (hle M x) (hle M y) (lnorm_nonneg _) (wt_nonneg _))⟩ }
  have hq : ∀ M x, Q.q M x x = lsq (act M.2 (Z M) x) := fun M x => lip_self _
  have hq' : ∀ M x, √(Q.q M x x) = lnorm (act M.2 (Z M) x) := fun M x => by rw [hq, lnorm]
  haveI := hcon
  let U : Ultrafilter (Model G) := Ultrafilter.of (T.F ⊓ 𝓟 S)
  have hU : (U : Filter (Model G)) ≤ T.F ⊓ 𝓟 S := Ultrafilter.of_le _
  have hUl : (U : Filter (Model G)) ≤ T.F := hU.trans inf_le_left
  have hUS : ∀ᶠ M in (U : Filter (Model G)), M ∈ S := hU (mem_inf_of_right (mem_principal_self S))
  obtain ⟨H, i1, i2, Φ, v, hΦ, hlim⟩ := Q.exists_limit U (by
    intro g x
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hUl (T.act_mul g x (half_pos hη))] with M hM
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

/-! ### With the energy of the list -/

/-- Formal and literal energies agree up to `ε`. -/
theorem energy_act {σ : Type} [Fintype σ] (u : σ → G) (a : MonoidAlgebra ℝ G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (edisp (Lamps.fam M u) (act M.2 Z a) - lcat fun x => act M.2 Z (Lamps.fdisp u a x)) ≤ ε := by
  have hc : (0 : ℝ) < Fintype.card σ + 1 := by positivity
  have h := (eventually_all (ι := σ)).2 fun x => T.act_mul (u x) a (div_pos hε hc)
  filter_upwards [h] with M hM ι _ Z hZ
  have e : edisp (Lamps.fam M u) (act M.2 Z a) - (lcat fun x => act M.2 Z (Lamps.fdisp u a x))
      = lcat fun x => lconj (M.2 (u x)) (act M.2 Z a) - act M.2 Z (gl (u x) * a) := by
    ext p : 1; simp only [edisp, lcat, Pi.sub_apply, Lamps.fdisp, map_sub, Lamps.fam]; abel
  rw [e]
  refine (lnorm_lcat_le _).trans ?_
  calc _ ≤ ∑ _x : σ, ε / (Fintype.card σ + 1) := Finset.sum_le_sum fun x _ => by
        rw [lnorm_sub_rev]; exact hM x ι Z hZ
    _ = Fintype.card σ * (ε / (Fintype.card σ + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card σ + 1) * (ε / (Fintype.card σ + 1)) := by gcongr; linarith
    _ = ε := by field_simp

theorem energy_one {σ : Type} [Fintype σ] (u : σ → G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (lcat fun x => act M.2 Z (Lamps.fdisp u 1 x)) ≤ energy (Lamps.fam M u) Z + ε := by
  have hc : (0 : ℝ) < 2 * Fintype.card σ + 1 := by positivity
  filter_upwards [T.energy_act u 1 (half_pos hε), T.act_one (div_pos (half_pos hε) hc)] with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  have h4 := lnorm_le_add (lcat fun x => act M.2 Z (Lamps.fdisp u 1 x)) (edisp (Lamps.fam M u) (act M.2 Z 1))
  rw [lnorm_sub_rev, ← energy_eq] at h4
  have h5 := energy_le_add (Lamps.fam M u) (act M.2 Z 1) Z
  have h6 : 2 * Fintype.card σ * lnorm (act M.2 Z 1 - Z) ≤ ε / 2 := by
    calc _ ≤ 2 * Fintype.card σ * (ε / 2 / (2 * Fintype.card σ + 1)) := by gcongr; exact h2 ι Z hZ
      _ ≤ (2 * Fintype.card σ + 1) * (ε / 2 / (2 * Fintype.card σ + 1)) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  linarith

/-- An estimate by the energy in all actions by isometries passes to the models. -/
theorem of_exact {κ σ : Type} [Fintype κ] [Fintype σ] (u : σ → G) (a : κ → MonoidAlgebra ℝ G) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
        ∑ k, ‖Φ (a k) v‖ ^ 2 ≤ C ^ 2 * Lamps.en u Φ v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (lcat fun k => act M.2 Z (a k)) ≤ C * energy (Lamps.fam M u) Z + ε := by
  have h1 := T.transfer a (Lamps.fdisp u 1) (C ^ 2) (fun H _ _ Φ hΦ v => by
    rw [Lamps.en_eq, map_one, Module.End.one_apply]; exact h H Φ hΦ v) (sq_pos_of_pos (half_pos hε))
  have hc : 0 < C + 1 := by linarith
  filter_upwards [h1, T.energy_one u (div_pos (half_pos hε) hc)] with M hM h2 ι _ Z hZ
  have h3 := hM ι Z hZ
  rw [← lsq_lcat, ← lsq_lcat] at h3
  set x := lnorm (lcat fun l => act M.2 Z (Lamps.fdisp u 1 l)) with hx
  have hx0 : 0 ≤ x := lnorm_nonneg _
  have h4 : lnorm (lcat fun k => act M.2 Z (a k)) ≤ C * x + ε / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h3.trans ?_⟩
    rw [← lnorm_sq (lcat fun l => act M.2 Z (Lamps.fdisp u 1 l)), ← hx]
    have : 0 ≤ C * x * ε := by positivity
    nlinarith
  have h5 : C * x ≤ C * energy (Lamps.fam M u) Z + ε / 2 := by
    calc C * x ≤ C * (energy (Lamps.fam M u) Z + ε / 2 / (C + 1)) := by gcongr; exact h2 ι Z hZ
      _ = C * energy (Lamps.fam M u) Z + C * (ε / 2 / (C + 1)) := by ring
      _ ≤ C * energy (Lamps.fam M u) Z + (C + 1) * (ε / 2 / (C + 1)) := by gcongr; linarith
      _ = _ := by field_simp
  linarith

/-- An element of the group algebra that moves vectors little moves lists little. -/
theorem near_le {σ : Type} [Fintype σ] {u : σ → G} {a : MonoidAlgebra ℝ G} {C : ℝ} (hC : 0 ≤ C)
    (h : Lamps.Ctl u a C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in T.F, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), T.P M ι Z →
      lnorm (act M.2 Z a - Z) ≤ C * energy (Lamps.fam M u) Z + ε := by
  filter_upwards [T.of_exact u (fun _ : Unit => a - 1) hC
    (fun H _ _ Φ hΦ v => by
      rw [Fintype.sum_unique, map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply]
      exact h.sq_le Φ hΦ v) (half_pos hε), T.act_one (half_pos hε)] with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  rw [lnorm_lcat_unit, map_sub] at h3
  linarith [lnorm_sub_le (act M.2 Z a) (act M.2 Z 1) Z, h2 ι Z hZ]

end Approx

end

end HotelGroupNotHyperlinear.Proof.Hotel

end

/-! ## Hermitian unitary matrices -/

section

open Filter Matrix

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Involutions -/

/-- A unitary matrix is as close to a Hermitian unitary matrix as its square is to `1`. -/
theorem exists_herm_near {d : ℕ} (U : UMat d) : ∃ V : UMat d, (V : Mat d)ᴴ = (V : Mat d) ∧
    mnorm ((V : Mat d) - (U : Mat d)) ≤ mnorm ((U : Mat d) * (U : Mat d) - 1) := by
  obtain ⟨k, J, hJ, h⟩ := Lamps.exists_reflection U
  obtain ⟨V, hV⟩ : ∃ V : Mat d, V = 1 - J * Jᴴ - J * Jᴴ := ⟨_, rfl⟩
  have hVh : Vᴴ = V := by
    rw [hV]
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have hVV : V * V = 1 := by
    rw [hV]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP]
    abel
  refine ⟨⟨V, ?_⟩, hVh, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hVh, hVV]
  · have h1 := h (1 : Mat d)
    rw [← hV, Matrix.mul_one, Matrix.mul_one] at h1
    refine Real.sqrt_le_sqrt ?_
    rw [msq_eq_fsq, msq_eq_fsq]
    exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg d)

/-- The matrix of `g` in the model, made Hermitian. -/
def hermU {G : Type} (g : G) (M : Model G) : UMat M.1 := (exists_herm_near (M.2 g)).choose

theorem hermU_herm {G : Type} (g : G) (M : Model G) : (hermU g M : Mat M.1)ᴴ = (hermU g M : Mat M.1) :=
  (exists_herm_near (M.2 g)).choose_spec.1

theorem hermU_sq {G : Type} (g : G) (M : Model G) : hermU g M * hermU g M = 1 := by
  refine Subtype.ext ?_
  have h := coe_mul_conjTranspose (hermU g M)
  rw [hermU_herm] at h
  exact h

variable {S G : Type} [Group G]

theorem near_hermU {g : G} (hg : g * g = 1) : Near (hermU g) g := by
  intro ε hε
  filter_upwards [late_mul g g (half_pos hε), late_one (G := G) (half_pos hε)] with M h1 h2
  rw [hg, mnorm_sub_rev] at h1
  have h3 : mnorm ((hermU g M : Mat M.1) - (M.2 g : Mat M.1)) ≤ mnorm ((M.2 g : Mat M.1) * (M.2 g : Mat M.1) - 1) :=
    (exists_herm_near (M.2 g)).choose_spec.2
  linarith [mnorm_sub_le ((M.2 g : Mat M.1) * (M.2 g : Mat M.1)) (M.2 (1 : G) : Mat M.1) 1]

/-- Two approximations of the same element are close to each other. -/
theorem near_close {u v : ∀ M : Model G, UMat M.1} {g : G} (hu : Near u g) (hv : Near v g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, mnorm ((u M : Mat M.1) - (v M : Mat M.1)) ≤ ε := by
  filter_upwards [hu _ (half_pos hε), hv _ (half_pos hε)] with M h1 h2
  rw [mnorm_sub_rev] at h2
  linarith [mnorm_sub_le (u M : Mat M.1) (M.2 g : Mat M.1) (v M : Mat M.1)]

end

end HotelGroupNotHyperlinear.Proof.Hotel

end

/-! ## What hangs in one room -/

section

open Filter Matrix Topology

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Crew

open Hotel Labels

set_option linter.unusedSectionVars false

noncomputable section

variable {S G : Type} [Group G]

/-! ### Copies -/

section Group

variable {s : S → G} {σ : G} {n l : ℕ}

theorem inv_of_sq {g : G} (h : g * g = 1) : g⁻¹ = g := inv_eq_of_mul_eq_one_left h

end Group

/-! ### The same in good models -/

section Models

variable {σ p p' : G}

/-- The move `b`, seen through `σ p`. -/
def seen (σ p b : G) (M : Model G) : UMat M.1 := (hermU σ M * hermU p M)⁻¹ * M.2 b * (hermU σ M * hermU p M)

theorem near_seen (hσ : σ * σ = 1) (hp : p * p = 1) (b : G) : Near (seen σ p b) (Unseen.copyBy σ p b) := by
  have h1 := (near_hermU hσ).mul (near_hermU hp)
  have h2 := (h1.inv.mul (Near.of b)).mul h1
  have e : (σ * p)⁻¹ * b * (σ * p) = Unseen.copyBy σ p b := by
    rw [_root_.mul_inv_rev, inv_of_sq hσ, inv_of_sq hp]
    simp only [Unseen.copyBy, mul_assoc]
  rw [e] at h2
  exact h2

/-- What hangs in the room of `p'` feels a move, seen through `σ p`, as the copy of the move in the room of `p`. -/
theorem late_hang (hσ : σ * σ = 1) (hp : p * p = 1) (hp' : p' * p' = 1) {b : G}
    (h : Commute p' (Unseen.copyBy σ p b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in Proof.late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (seen σ p b M) (lconj (hermU p' M) Z) - lconj (hermU p' M) Z)
        ≤ lnorm (lconj (M.2 (Unseen.copyBy σ p b)) Z - Z) + ε := by
  have h1 := near_hermU hp'
  have h2 := (h1.inv.mul (near_seen hσ hp b)).mul h1
  have e : p'⁻¹ * Unseen.copyBy σ p b * p' = Unseen.copyBy σ p b := by
    rw [mul_assoc, ← h.eq, inv_mul_cancel_left]
  rw [e] at h2
  filter_upwards [h2.lconj_sub (Near.of _) hε] with M h3 ι _ Z hZ
  rw [lnorm_carry]
  have h4 := h3 ι Z hZ
  have h5 := lnorm_sub_le (lconj ((hermU p' M)⁻¹ * seen σ p b M * hermU p' M) Z)
    (lconj (M.2 (Unseen.copyBy σ p b)) Z) Z
  linarith

/-- A move, seen through `σ p`, does not notice what its copy commutes with. -/
theorem late_blind (hσ : σ * σ = 1) (hp : p * p = 1) {b y : G} (hy : y * y = 1)
    (h : Commute (Unseen.copyBy σ p b) y) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in Proof.late G,
      mnorm (((seen σ p b M * hermU y M * (seen σ p b M)⁻¹ : UMat M.1) : Mat M.1) - (hermU y M : Mat M.1)) ≤ ε := by
  have h1 := ((near_seen hσ hp b).mul (near_hermU hy)).mul (near_seen hσ hp b).inv
  have e : Unseen.copyBy σ p b * y * (Unseen.copyBy σ p b)⁻¹ = y := by rw [h.eq, mul_inv_cancel_right]
  rw [e] at h1
  exact near_close h1 (near_hermU hy) hε

/-- An element of `A` that commutes with `p'` moves what hangs in the room of `p'` as little as the list itself. -/
theorem late_still [Fintype S] {s : S → G} (hp' : p' * p' = 1) {y : G} (hy : y * y = 1) (h : Commute p' y) {C : ℝ}
    (hC : 0 ≤ C) (hctl : Lamps.Ctl s (gl y) C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in Proof.late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (hermU y M) (lconj (hermU p' M) Z) - lconj (hermU p' M) Z)
        ≤ C * energy (Lamps.fam M s) Z + ε := by
  have hp := near_hermU hp'
  have h1 := (hp.inv.mul (near_hermU hy)).mul hp
  have e : p'⁻¹ * y * p' = y := by rw [mul_assoc, ← h.eq, inv_mul_cancel_left]
  rw [e] at h1
  filter_upwards [h1.lconj_sub (Near.of y) (half_pos hε), Lamps.late_ctl hC hctl (half_pos hε)] with M h2 h3 ι _ Z hZ
  rw [lnorm_carry]
  linarith [h2 ι Z hZ, h3 ι Z hZ, lnorm_sub_le (lconj ((hermU p' M)⁻¹ * hermU y M * hermU p' M) Z) (lconj (M.2 y) Z) Z]

end Models

end

end HotelGroupNotHyperlinear.Proof.Crew

end

/-! ## The silent rooms -/

section

set_option autoImplicit false

open Filter

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Silent

open Hotel Labels

noncomputable section

/-! ### The lamp in a good model -/

/-- If `A` is near `C X` and `C` is near `-1`, then `A` is near `-X`. -/
theorem mnorm_add_le_of_near {d : ℕ} (A C X : UMat d) {a b : ℝ}
    (h1 : mnorm ((A : Mat d) - ((C * X : UMat d) : Mat d)) ≤ a) (h2 : mnorm ((C : Mat d) + 1) ≤ b) :
    mnorm ((A : Mat d) + (X : Mat d)) ≤ a + b := by
  have e1 : ((C * X : UMat d) : Mat d) = (C : Mat d) * (X : Mat d) := rfl
  have e2 : (A : Mat d) + (X : Mat d)
      = ((A : Mat d) - ((C * X : UMat d) : Mat d)) + ((C : Mat d) + 1) * (X : Mat d) := by
    rw [e1, Matrix.add_mul, Matrix.one_mul]
    abel
  rw [e2]
  refine (mnorm_add_le _ _).trans ?_
  rw [mnorm_mul_unitary]
  exact add_le_add h1 h2

/-- **The check notices the lamp.**  If `z x = c x z`, then `z` turns `x` nearly into `-x`, as soon as `c` is near `-1`. -/
theorem late_notice {G : Type} [Group G] {z x c : G} (hz : z * z = 1) (hx : x * x = 1) (h : z * x = c * (x * z)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ M in Proof.late G, mnorm ((M.2 c : Mat M.1) + 1) ≤ ε / 2 →
      mnorm (((hermU z M * hermU x M * (hermU z M)⁻¹ : UMat M.1) : Mat M.1) + (hermU x M : Mat M.1)) ≤ ε := by
  have h1 := ((near_hermU hz).mul (near_hermU hx)).mul (near_hermU hz).inv
  have h2 := (Near.of c).mul (near_hermU hx)
  have e : z * x * z⁻¹ = c * x := by rw [h, ← mul_assoc, mul_inv_cancel_right]
  rw [e] at h1
  filter_upwards [near_close h1 h2 (half_pos hε)] with M h3 hc
  exact (mnorm_add_le_of_near (hermU z M * hermU x M * (hermU z M)⁻¹) (M.2 c) (hermU x M) h3 hc).trans_eq (add_halves ε)

namespace ManyRooms

variable {S G : Type} [Group G] {n : ℕ} (D : ManyRooms S G n)

/-! ### One average for each room -/

/-- One room further on. -/
theorem corr_next (i : Fin n) (t : S) :
    D.τ * D.corr ((i : ℕ) + 1) t * D.τ⁻¹ = D.corr ((i : ℕ) + 2) t := (D.corr_succ ((i : ℕ) + 1) t).symm

/-- The rooms `i + 1, i + 2, …` are a corridor. -/
def corridor (i : Fin n) : Corridor S G where
  s := D.s
  corr := D.corr ((i : ℕ) + 1)
  τ := D.τ
  corr_mem := D.corr_mem _
  τ_mem := D.τ_mem
  corr_sq := D.corr_sq _
  room_comm := fun t t' => by
    show Commute (D.corr ((i : ℕ) + 1) t * (D.τ * D.corr ((i : ℕ) + 1) t * D.τ⁻¹))
      (D.τ * D.corr ((i : ℕ) + 1) t' * D.τ⁻¹)
    rw [D.corr_next i t, D.corr_next i t', D.corr_mul i t]
    exact D.room_comm i t t'

/-- Its first room is room `i + 1`. -/
theorem corridor_room (i : Fin n) : (D.corridor i).room = fun t => Unseen.copyBy D.σ (D.p i) (D.s t) := by
  funext t
  show D.corr ((i : ℕ) + 1) t * (D.τ * D.corr ((i : ℕ) + 1) t * D.τ⁻¹) = _
  rw [D.corr_next i t, D.corr_mul i t]

variable [Fintype S]

/-- **One average makes room `i + 1` silent**, in all actions by isometries. -/
theorem exists_average (i : Fin n) (hS : Nonempty S) {η : ℝ} (hη : 0 < η) :
    ∃ Λ : MonoidAlgebra ℝ G, IsAvg Λ ∧ (∃ C, 0 ≤ C ∧ Lamps.Ctl D.s Λ C) ∧
      ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
        (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
          Lamps.en (fun t => Unseen.copyBy D.σ (D.p i) (D.s t)) Φ (Φ Λ v) ≤ η ^ 2 * Lamps.en D.s Φ v := by
  have h := (D.corridor i).exists_silent hS (pow_pos hη 2)
  rw [D.corridor_room i] at h
  exact h

end ManyRooms

/-! ### All together -/

/-- **Every good model has the silent rooms**, if it sends `c` near `-1`.  The number `C` does not depend on `ε`. -/
theorem ManyRooms.exists_silentRooms {S G : Type} [Fintype S] [Group G] {n : ℕ} (D : ManyRooms S G n) (hS : Nonempty S)
    {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ M in Proof.late G,
      mnorm ((M.2 D.c : Mat M.1) + 1) ≤ ε / 2 → Nonempty (SilentRooms S M.1 n η C ε) := by
  -- the averages, and one constant for all of them
  choose Λ hΛ hctl hsilent using fun i => D.exists_average i hS hη
  obtain ⟨C₁, hC₁, hnear⟩ := exists_unif (κ := Fin n) (P := fun i C => Lamps.Ctl D.s (Λ i) C)
    (fun _ _ _ hC h => h.weaken hC) hctl
  obtain ⟨C₂, hC₂, hz⟩ := Lamps.exists_ctl D.z_mem
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun ε hε => ?_⟩
  -- what holds in a good model
  have e0 : ∀ᶠ M in Proof.late G, ∀ (i : Fin n) (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm ((fun j => avgLin M.2 (Λ i) (Z j)) - Z) ≤ C₁ * energy (Lamps.fam M D.s) Z + ε := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [(boundedLists G).near_le hC₁ (hnear i) hε] with M h ι _ Z hZ
    have h1 := h ι Z hZ
    rwa [act_eq] at h1
  have e1 : ∀ᶠ M in Proof.late G, ∀ (i : Fin n) (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      energy (Lamps.fam M fun t => Unseen.copyBy D.σ (D.p i) (D.s t)) (fun j => avgLin M.2 (Λ i) (Z j))
        ≤ η * energy (Lamps.fam M D.s) Z + ε := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [Lamps.late_energy_le D.s (fun t => Unseen.copyBy D.σ (D.p i) (D.s t)) (Λ i) hη.le (hsilent i) hε]
      with M h ι _ Z hZ
    have h1 := h ι Z hZ
    rwa [act_eq] at h1
  have e2 : ∀ᶠ M in Proof.late G, ∀ (i j : Fin n) (t : S), j ≠ i → ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (Crew.seen D.σ (D.p i) (D.s t) M) (lconj (hermU (D.p j) M) Z) - lconj (hermU (D.p j) M) Z)
        ≤ lnorm (lconj (M.2 (Unseen.copyBy D.σ (D.p i) (D.s t))) Z - Z) + ε := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun t => ?_
    rcases eq_or_ne j i with hij | hij
    · exact Eventually.of_forall fun M h => absurd hij h
    · filter_upwards [Crew.late_hang D.σ_sq (D.p_sq i) (D.p_sq j) (D.room_comm_p i j hij.symm t).symm hε] with M h _ using h
  have e3 : ∀ᶠ M in Proof.late G, ∀ (i : Fin n) (t : S),
      mnorm (((Crew.seen D.σ (D.p i) (D.s t) M * hermU D.z M * (Crew.seen D.σ (D.p i) (D.s t) M)⁻¹ : UMat M.1) : Mat M.1)
        - (hermU D.z M : Mat M.1)) ≤ ε :=
    eventually_all.2 fun i => eventually_all.2 fun t =>
      Crew.late_blind D.σ_sq (D.p_sq i) D.z_sq (D.room_comm_z i t) hε
  have e4 : ∀ᶠ M in Proof.late G, ∀ (i : Fin n) (t : S),
      mnorm (((Crew.seen D.σ (D.p i) (D.s t) M * hermU D.x M * (Crew.seen D.σ (D.p i) (D.s t) M)⁻¹ : UMat M.1) : Mat M.1)
        - (hermU D.x M : Mat M.1)) ≤ ε :=
    eventually_all.2 fun i => eventually_all.2 fun t =>
      Crew.late_blind D.σ_sq (D.p_sq i) D.x_sq (D.room_comm_x i t) hε
  have e5 : ∀ᶠ M in Proof.late G, ∀ (i : Fin n) (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (hermU D.z M) (lconj (hermU (D.p i) M) Z) - lconj (hermU (D.p i) M) Z)
        ≤ C₂ * energy (Lamps.fam M D.s) Z + ε :=
    eventually_all.2 fun i => Crew.late_still (D.p_sq i) D.z_sq (D.z_comm_p i).symm hC₂ hz hε
  filter_upwards [e0, e1, e2, e3, e4, e5, late_notice D.z_sq D.x_sq D.notice hε] with M h0 h1 h2 h3 h4 h5 h6 hc
  have hle₁ : C₁ ≤ C₁ + C₂ := le_add_of_nonneg_right hC₂
  have hle₂ : C₂ ≤ C₁ + C₂ := le_add_of_nonneg_left hC₁
  exact ⟨{
    g := Lamps.fam M D.s
    u := hermU D.σ M
    r := fun i => hermU (D.p i) M
    c := fun i => Lamps.fam M fun t => Unseen.copyBy D.σ (D.p i) (D.s t)
    w := hermU D.z M
    x := hermU D.x M
    L := fun i => avgLin M.2 (Λ i)
    u_sq := hermU_sq _ M
    r_sq := fun i => hermU_sq _ M
    w_sq := hermU_sq _ M
    x_sq := hermU_sq _ M
    L_star := fun i m => avgLin_star M.2 _ m
    L_bdd := fun i ι _ Z hZ => by
      have h8 := (hΛ i).bdd M.2 hZ
      rwa [act_eq] at h8
    L_honest := fun i ι _ Z v hv hZ => by
      have h8 := honest_act (hΛ i) M.2 hv hZ
      rwa [act_eq] at h8
    near := fun i ι _ Z hZ => (h0 i ι Z hZ).trans
      (add_le_add (mul_le_mul_of_nonneg_right hle₁ (energy_nonneg _ _)) le_rfl)
    silent := fun i ι _ Z hZ => h1 i ι Z hZ
    hang := fun i j hj t ι _ Z hZ => h2 i j t hj ι Z hZ
    blind_w := fun i t => h3 i t
    blind_x := fun i t => h4 i t
    check := fun i ι _ Z hZ => (h5 i ι Z hZ).trans
      (add_le_add (mul_le_mul_of_nonneg_right hle₂ (energy_nonneg _ _)) le_rfl)
    notice := h6 hc }⟩

end

end HotelGroupNotHyperlinear.Proof.Silent

end
