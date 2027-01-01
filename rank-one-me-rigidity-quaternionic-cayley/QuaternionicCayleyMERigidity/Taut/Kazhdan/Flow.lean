/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Kazhdan.Field
public import QuaternionicCayleyMERigidity.Taut.Lattice.Proper
public import QuaternionicCayleyMERigidity.Taut.Model.Action
public import QuaternionicCayleyMERigidity.Taut.Model.Boost
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Module

/-!
# The one-parameter groups of boosts

For a unit vector `u` of `ℍ ^ n` the boosts to the points `tanh t • u` form a one-parameter group.
On columns it is `c ↦ c + sinh t • X c + (cosh t - 1) • X (X c)`, where `X` is the element of the
Lie algebra that belongs to `u`. Every element of the group is a boost of this kind times an element
that fixes the centre.
-/

set_option autoImplicit false

@[expose] public section

open scoped Quaternion ContDiff Matrix

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan

variable {n : ℕ}

/-- The element of the Lie algebra that belongs to a vector of `ℍ ^ n`, as a map of columns. -/
def mvV (u : V ℍ[ℝ] n) : Col n →L[ℝ] Col n := ∑ i, mv i (u i)

theorem mvV_zero (u : V ℍ[ℝ] n) (c : Col n) : mvV u c 0 = hdot u (tl c) := by
  rw [mvV, sum_apply, Finset.sum_apply]
  rfl

theorem mvV_succ (u : V ℍ[ℝ] n) (c : Col n) (m : Fin n) : mvV u c m.succ = u m * c 0 := by
  rw [mvV, sum_apply, Finset.sum_apply]
  simp only [mv_succ]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ m)]

theorem tl_mvV (u : V ℍ[ℝ] n) (c : Col n) : tl (mvV u c) = rmul u (c 0) := by
  ext1 m
  exact mvV_succ u c m

theorem mvV_mvV_zero {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (c : Col n) : mvV u (mvV u c) 0 = c 0 := by
  rw [mvV_zero, tl_mvV, hdot_rmul_right, hdot_self, hu, one_pow, one_smul, one_mul]

theorem mvV_mvV_succ (u : V ℍ[ℝ] n) (c : Col n) (m : Fin n) :
    mvV u (mvV u c) m.succ = u m * hdot u (tl c) := by
  rw [mvV_succ, mvV_zero]

theorem mvV_cube {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (c : Col n) :
    mvV u (mvV u (mvV u c)) = mvV u c := by
  funext m
  refine Fin.cases ?_ (fun m => ?_) m
  · rw [mvV_mvV_zero hu]
  · rw [mvV_succ, mvV_mvV_zero hu, mvV_succ]

/-! ### The flow on columns -/

/-- The flow of the linear vector field of a unit vector. -/
def flow (u : V ℍ[ℝ] n) (t : ℝ) (c : Col n) : Col n :=
  c + Real.sinh t • mvV u c + (Real.cosh t - 1) • mvV u (mvV u c)

theorem flow_zero (u : V ℍ[ℝ] n) (c : Col n) : flow u 0 c = c := by
  simp [flow]

theorem continuous_flow (u : V ℍ[ℝ] n) (t : ℝ) : Continuous (flow u t) := by
  unfold flow
  exact (continuous_id.add ((mvV u).continuous.const_smul (Real.sinh t))).add
    (((mvV u).continuous.comp (mvV u).continuous).const_smul (Real.cosh t - 1))

theorem mvV_flow {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (t : ℝ) (c : Col n) :
    mvV u (flow u t c) = Real.cosh t • mvV u c + Real.sinh t • mvV u (mvV u c) := by
  rw [flow, map_add, map_add, map_smul, map_smul, mvV_cube hu]
  module

theorem flow_flow {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (s t : ℝ) (c : Col n) :
    flow u s (flow u t c) = flow u (s + t) c := by
  have h1 : mvV u (mvV u (flow u t c)) =
      Real.cosh t • mvV u (mvV u c) + Real.sinh t • mvV u c := by
    rw [mvV_flow hu, map_add, map_smul, map_smul, mvV_cube hu]
  rw [flow, h1, mvV_flow hu, flow, flow, Real.sinh_add, Real.cosh_add]
  module

theorem hasDerivAt_flow {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (t : ℝ) (c : Col n) :
    HasDerivAt (fun s => flow u s c) (mvV u (flow u t c)) t := by
  rw [mvV_flow hu]
  have h1 := ((Real.hasDerivAt_sinh t).smul_const (mvV u c)).const_add c
  have h2 := ((Real.hasDerivAt_cosh t).sub_const 1).smul_const (mvV u (mvV u c))
  exact h1.add h2

/-- The derivative of a test function along the flow, run backwards. -/
theorem hasDerivAt_flow_neg {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (φ : Test n) (c : Col n) (t : ℝ) :
    HasDerivAt (fun s => φ.1 (flow u (-s) c)) ((der (mvV u) φ).1 (flow u (-t) c)) t := by
  have h1 : HasDerivAt (fun s => flow u (-s) c) (-mvV u (flow u (-t) c)) t := by
    have h2 := HasDerivAt.scomp (h := fun s : ℝ => -s) t (hasDerivAt_flow hu (-t) c)
      (hasDerivAt_neg t)
    rw [neg_smul, one_smul] at h2
    exact h2
  have h3 := HasFDerivAt.comp_hasDerivAt (f := fun s => flow u (-s) c) t
    (Test.differentiableAt φ (flow u (-t) c)).hasFDerivAt h1
  rw [map_neg] at h3
  exact h3

/-! ### The boosts -/

theorem norm_tanh_smul_lt {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (t : ℝ) : ‖Real.tanh t • u‖ < 1 := by
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_lt]
  exact ⟨Real.neg_one_lt_tanh t, Real.tanh_lt_one t⟩

/-- The boost to the point `tanh t • u`. -/
def rot (u : V ℍ[ℝ] n) (hu : ‖u‖ = 1) (t : ℝ) : hypGroup ℍ[ℝ] n :=
  boost ⟨Real.tanh t • u, mem_ball_zero_iff.2 (norm_tanh_smul_lt hu t)⟩

theorem ch_tanh_smul {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (t : ℝ) :
    ch (Real.tanh t • u) = Real.cosh t := by
  have h1 : 1 - ‖Real.tanh t • u‖ ^ 2 = (Real.cosh t)⁻¹ ^ 2 := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, Real.tanh_eq_sinh_div_cosh]
    have h2 := (Real.cosh_pos t).ne'
    field_simp
    linarith [Real.cosh_sq t]
  rw [ch, h1, Real.sqrt_sq (inv_nonneg.2 (Real.cosh_pos t).le), inv_inv]

theorem rot_mulVec {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (t : ℝ) (c : Col n) :
    (rot u hu t).1.1 *ᵥ c = flow u t c := by
  have hC := Real.cosh_pos t
  have e1 : Real.cosh t * Real.tanh t = Real.sinh t := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have e2 : Real.tanh t * (Real.cosh t ^ 2 / (1 + Real.cosh t)) * Real.tanh t =
      Real.cosh t - 1 := by
    have h1 : (1 + Real.cosh t) ≠ 0 := by linarith
    have h2 : Real.cosh t ^ 2 * Real.tanh t ^ 2 = (Real.cosh t - 1) * (1 + Real.cosh t) := by
      rw [← mul_pow, e1]
      linarith [Real.cosh_sq t]
    calc Real.tanh t * (Real.cosh t ^ 2 / (1 + Real.cosh t)) * Real.tanh t
        = Real.cosh t ^ 2 * Real.tanh t ^ 2 / (1 + Real.cosh t) := by ring
      _ = Real.cosh t - 1 := by rw [h2, mul_div_assoc, div_self h1, mul_one]
  refine (boost_mulVec
    (⟨Real.tanh t • u, mem_ball_zero_iff.2 (norm_tanh_smul_lt hu t)⟩ : Hyp ℍ[ℝ] n) c).trans ?_
  change boostCol (Real.tanh t • u) c = _
  funext m
  refine Fin.cases ?_ (fun m => ?_) m
  · rw [boostCol_zero, ch_tanh_smul hu, hdot_smul_left, flow]
    simp only [Pi.add_apply, Pi.smul_apply, mvV_zero u c, mvV_mvV_zero hu]
    rw [← e1]
    module
  · rw [flow]
    simp only [Pi.add_apply, Pi.smul_apply, mvV_succ u c, mvV_mvV_succ]
    change ((Real.tanh t • u) m : ℍ[ℝ]) * (ch (Real.tanh t • u) • c 0 +
      (ch (Real.tanh t • u) ^ 2 / (1 + ch (Real.tanh t • u))) •
        hdot (Real.tanh t • u) (tl c)) + c m.succ = _
    rw [ch_tanh_smul hu, hdot_smul_left, PiLp.smul_apply, smul_mul_assoc, mul_add, mul_smul_comm,
      mul_smul_comm, mul_smul_comm]
    rw [← e1, ← e2]
    module

theorem ext_mulVec {g h : hypGroup ℍ[ℝ] n} (H : ∀ c : Col n, g.1.1 *ᵥ c = h.1.1 *ᵥ c) : g = h :=
  Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun _ => H _))

theorem mul_mulVec (g h : hypGroup ℍ[ℝ] n) (c : Col n) :
    (g * h).1.1 *ᵥ c = g.1.1 *ᵥ (h.1.1 *ᵥ c) := by
  rw [Matrix.mulVec_mulVec]
  rfl

theorem rot_zero {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) : rot u hu 0 = 1 :=
  ext_mulVec fun c => by
    rw [rot_mulVec, flow_zero]
    exact (Matrix.one_mulVec c).symm

theorem rot_add {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (s t : ℝ) :
    rot u hu (s + t) = rot u hu s * rot u hu t :=
  ext_mulVec fun c => by
    rw [mul_mulVec, rot_mulVec, rot_mulVec, rot_mulVec, flow_flow hu]

theorem rot_neg {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (t : ℝ) : rot u hu (-t) = (rot u hu t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← rot_add, neg_add_cancel, rot_zero]

/-- Every element of the group is a boost along a unit vector times an element that fixes the
centre. -/
theorem exists_rot_mul (hn : 1 ≤ n) (g : hypGroup ℍ[ℝ] n) :
    ∃ (u : V ℍ[ℝ] n) (hu : ‖u‖ = 1) (t : ℝ) (k : hypGroup ℍ[ℝ] n),
      k • (0 : Hyp ℍ[ℝ] n) = 0 ∧ g = rot u hu t * k := by
  obtain ⟨u, hu, r, hr0, hr1, hx⟩ : ∃ (u : V ℍ[ℝ] n) (_ : ‖u‖ = 1) (r : ℝ), 0 ≤ r ∧ r < 1 ∧
      ((g • (0 : Hyp ℍ[ℝ] n) : Hyp ℍ[ℝ] n) : V ℍ[ℝ] n) = r • u := by
    have h1 := (g • (0 : Hyp ℍ[ℝ] n)).norm_lt
    rcases eq_or_ne ((g • (0 : Hyp ℍ[ℝ] n) : Hyp ℍ[ℝ] n) : V ℍ[ℝ] n) 0 with h0 | h0
    · refine ⟨PiLp.single 2 ⟨0, hn⟩ 1, by rw [PiLp.norm_single, norm_one], 0, le_rfl, one_pos, ?_⟩
      rw [h0, zero_smul]
    · have h2 := norm_ne_zero_iff.2 h0
      refine ⟨‖((g • (0 : Hyp ℍ[ℝ] n) : Hyp ℍ[ℝ] n) : V ℍ[ℝ] n)‖⁻¹ •
        ((g • (0 : Hyp ℍ[ℝ] n) : Hyp ℍ[ℝ] n) : V ℍ[ℝ] n), ?_, _, norm_nonneg _, h1, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h2]
      · rw [smul_smul, mul_inv_cancel₀ h2, one_smul]
  have ht : Real.tanh (Real.artanh r) = r := Real.tanh_artanh ⟨by linarith, hr1⟩
  refine ⟨u, hu, Real.artanh r, (rot u hu (Real.artanh r))⁻¹ * g, ?_,
    (mul_inv_cancel_left _ _).symm⟩
  have h2 : rot u hu (Real.artanh r) • (0 : Hyp ℍ[ℝ] n) = g • 0 := by
    refine (boost_smul_zero (⟨Real.tanh (Real.artanh r) • u,
      mem_ball_zero_iff.2 (norm_tanh_smul_lt hu (Real.artanh r))⟩ : Hyp ℍ[ℝ] n)).trans ?_
    apply Subtype.ext
    change Real.tanh (Real.artanh r) • u = _
    rw [ht]
    exact hx.symm
  rw [mul_smul, ← h2, inv_smul_smul]

/-! ### The first column -/

/-- The first column of a matrix of the group. -/
def col (g : hypGroup ℍ[ℝ] n) : Col n := fun i => g.1.1 i 0

theorem col_eq (g : hypGroup ℍ[ℝ] n) : col g = g.1.1 *ᵥ Pi.single 0 1 := by
  funext i
  exact (mulVec_single_apply g.1.1 i 0).symm

theorem col_mul (g h : hypGroup ℍ[ℝ] n) : col (g * h) = g.1.1 *ᵥ col h := by
  rw [col_eq, col_eq, mul_mulVec]

theorem col_rot_mul {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (t : ℝ) (g : hypGroup ℍ[ℝ] n) :
    col (rot u hu t * g) = flow u t (col g) := by
  rw [col_mul, rot_mulVec]

theorem continuous_col : Continuous (col : hypGroup ℍ[ℝ] n → Col n) :=
  continuous_pi fun i => continuous_entry i 0

/-- The first column lies on the hyperboloid. -/
theorem sum_col_sq (g : hypGroup ℍ[ℝ] n) :
    ∑ i : Fin n, ‖col g i.succ‖ ^ 2 = ‖col g 0‖ ^ 2 - 1 := by
  have h1 := sq_mulVec g (Pi.single 0 1)
  rw [← col_eq] at h1
  simp at h1
  linarith

theorem norm_tl_col_le (g : hypGroup ℍ[ℝ] n) : ‖tl (col g)‖ ≤ ‖col g 0‖ := by
  refine le_of_sq_le (norm_nonneg _) ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact (sum_col_sq g).le.trans (by linarith)

/-- A boost changes the size of the first entry by a bounded factor. -/
theorem norm_col_le_of_rot {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) {t : ℝ} (ht : |t| ≤ 1)
    (g : hypGroup ℍ[ℝ] n) : ‖col g 0‖ ≤ 2 * Real.cosh 1 * ‖col (rot u hu (-t) * g) 0‖ := by
  set h := rot u hu (-t) * g with hh
  have h1 : g = rot u hu t * h := by
    rw [hh, rot_neg, mul_inv_cancel_left]
  have h2 : col g 0 = Real.cosh t • col h 0 + Real.sinh t • hdot u (tl (col h)) := by
    rw [h1, col_rot_mul, flow]
    simp only [Pi.add_apply, Pi.smul_apply, mvV_zero u (col h), mvV_mvV_zero hu]
    module
  have h3 : ‖hdot u (tl (col h))‖ ≤ ‖col h 0‖ := by
    refine (norm_hdot_le u _).trans ?_
    rw [hu, one_mul]
    exact norm_tl_col_le h
  have h4 : Real.cosh t ≤ Real.cosh 1 := Real.cosh_le_cosh.2 (by rwa [abs_one])
  have h5 : |Real.sinh t| ≤ Real.cosh t :=
    abs_le_of_sq_le_sq (by linarith [Real.cosh_sq t]) (Real.cosh_pos t).le
  have h6 := norm_nonneg (col h 0)
  have h7 : |Real.sinh t| * ‖hdot u (tl (col h))‖ ≤ Real.cosh 1 * ‖col h 0‖ :=
    mul_le_mul (h5.trans h4) h3 (norm_nonneg _) (Real.cosh_pos 1).le
  have h8 : Real.cosh t * ‖col h 0‖ ≤ Real.cosh 1 * ‖col h 0‖ := mul_le_mul_of_nonneg_right h4 h6
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t)]
  linarith

/-- An element that fixes the centre does not change the size of the first entry. -/
theorem norm_col_of_fix {k : hypGroup ℍ[ℝ] n} (hk : k • (0 : Hyp ℍ[ℝ] n) = 0)
    (g : hypGroup ℍ[ℝ] n) : ‖col (k * g) 0‖ = ‖col g 0‖ := by
  change ‖(k * g).1.1 0 0‖ = ‖g.1.1 0 0‖
  rw [norm_entry_zero_zero, norm_entry_zero_zero, mul_smul]
  have h1 := dist_smul k (0 : Hyp ℍ[ℝ] n) (g • 0)
  rw [hk] at h1
  rw [h1]

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan
