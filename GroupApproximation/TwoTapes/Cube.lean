import GroupApproximation.TwoTapes.Ops
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Int.Order.Units

/-!
# Averages over finite groups of switches

`gl g` is a group element in the real group algebra and `proj θ` the average of a finite group mapped by `θ`.
In every action by isometries `proj θ` is a symmetric idempotent absorbing the elements `θ γ`.
`signs` turns sign patterns into products of copies of one switch, and `kill i` forgets the sign at `i`.
-/

namespace GroupApproximation.TwoTapes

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

theorem IsIso.inner_gl (h : IsIso Φ) (g : G) (u v : H) : ⟪Φ (gl g) u, v⟫_ℝ = ⟪u, Φ (gl g⁻¹) v⟫_ℝ := by
  have h1 := (⟨Φ (gl g), h g⟩ : H →ₗᵢ[ℝ] H).inner_map_map u (Φ (gl g⁻¹) v)
  change ⟪Φ (gl g) u, Φ (gl g) (Φ (gl g⁻¹) v)⟫_ℝ = _ at h1
  rwa [gl_apply_mul, mul_inv_cancel, gl_apply_one] at h1
end iso

/-! ## Averages of finite groups -/

section proj
variable {Γ : Type} [Group Γ] [Fintype Γ] (θ : Γ →* G)

/-- Average of the image of a finite group. -/
def proj : MonoidAlgebra ℝ G := uavg fun γ => gl (θ γ)

theorem mul_uavg {κ : Type*} [Fintype κ] (a : MonoidAlgebra ℝ G) (f : κ → MonoidAlgebra ℝ G) :
    a * uavg f = uavg fun k => a * f k := by rw [uavg, uavg, mul_smul_comm, Finset.mul_sum]
theorem uavg_mul {κ : Type*} [Fintype κ] (a : MonoidAlgebra ℝ G) (f : κ → MonoidAlgebra ℝ G) :
    uavg f * a = uavg fun k => f k * a := by rw [uavg, uavg, smul_mul_assoc, Finset.sum_mul]

theorem gl_mul_proj (γ : Γ) : gl (θ γ) * proj θ = proj θ := by
  rw [proj, mul_uavg]
  simp only [gl_mul, ← map_mul]
  exact uavg_comp_equiv (Equiv.mulLeft γ) fun γ => gl (θ γ)
theorem proj_mul_gl (γ : Γ) : proj θ * gl (θ γ) = proj θ := by
  rw [proj, uavg_mul]
  simp only [gl_mul, ← map_mul]
  exact uavg_comp_equiv (Equiv.mulRight γ) fun γ => gl (θ γ)
theorem proj_mul_proj : proj θ * proj θ = proj θ := by
  conv_lhs => rw [proj, uavg_mul]
  rw [show (fun γ => gl (θ γ) * uavg fun γ => gl (θ γ)) = fun _ => proj θ from funext fun γ => gl_mul_proj θ γ, uavg_const]

theorem commute_proj {g : G} (h : ∀ γ, Commute g (θ γ)) : gl g * proj θ = proj θ * gl g := by
  rw [proj, mul_uavg, uavg_mul]
  simp only [gl_mul, (h _).eq]

theorem isSymmetric_proj {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H} (h : IsIso Φ) : (Φ (proj θ)).IsSymmetric := by
  intro u v
  rw [proj, map_uavg, uavg_apply, uavg_apply]
  rw [← uavg_comp_equiv (Equiv.inv Γ) fun γ => (Φ (gl (θ γ))) v]
  simp only [uavg, inner_smul_left, inner_smul_right, sum_inner, inner_sum, RCLike.conj_to_real, Equiv.inv_apply, map_inv,
    h.inner_gl]
end proj

/-! ## Sign patterns -/

/-- Send `-1` to the switch `s`. -/
def sgn (s : G) (hs : s * s = 1) : ℤˣ →* G where
  toFun u := if u = 1 then 1 else s
  map_one' := if_pos rfl
  map_mul' u v := by
    have h : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;> simp [h, hs]

theorem sgn_neg_one (s : G) (hs : s * s = 1) : sgn s hs (-1) = s := by
  change (if (-1 : ℤˣ) = 1 then (1 : G) else s) = s
  exact if_neg (by decide)

variable {I : Type} [DecidableEq I]

/-- Run `s` at the coordinates with sign `-1`. -/
def signs (s : G) (hs : s * s = 1) : (I → ℤˣ) →* (I → G) where
  toFun γ i := sgn s hs (γ i)
  map_one' := by ext i; simp
  map_mul' γ γ' := by ext i; simp

theorem signs_mulSingle (s : G) (hs : s * s = 1) (i : I) :
    signs s hs (Pi.mulSingle i (-1)) = Pi.mulSingle i s := by
  ext j
  change sgn s hs ((Pi.mulSingle i (-1) : I → ℤˣ) j) = _
  by_cases h : j = i
  · subst h; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, sgn_neg_one]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, map_one]
theorem signs_neg_one (s : G) (hs : s * s = 1) : signs s hs (fun _ : I => -1) = fun _ => s :=
  funext fun _ => sgn_neg_one s hs

/-- Forget the sign at `i`. -/
def kill (i : I) : (I → ℤˣ) →* (I → ℤˣ) where
  toFun γ j := if j = i then 1 else γ j
  map_one' := by ext j; simp
  map_mul' γ γ' := by ext j; by_cases h : j = i <;> simp [h]

theorem kill_mulSingle {i j : I} (h : i ≠ j) : kill j (Pi.mulSingle i (-1)) = Pi.mulSingle i (-1) := by
  funext k
  change (if k = j then (1 : ℤˣ) else (Pi.mulSingle i (-1) : I → ℤˣ) k) = _
  split_ifs with hk
  · subst hk; rw [Pi.mulSingle_eq_of_ne h.symm]
  · rfl
theorem kill_mul_mulSingle (i : I) : kill i (fun _ => -1) * Pi.mulSingle i (-1) = fun _ => -1 := by
  funext k
  change (if k = i then (1 : ℤˣ) else -1) * (Pi.mulSingle i (-1) : I → ℤˣ) k = -1
  split_ifs with hk
  · subst hk; rw [Pi.mulSingle_eq_same, one_mul]
  · rw [Pi.mulSingle_eq_of_ne hk, mul_one]
theorem commute_mulSingle_signs_kill (g s : G) (hs : s * s = 1) (i : I) (γ : I → ℤˣ) :
    Commute (Pi.mulSingle i g : I → G) (signs s hs (kill i γ)) := by
  funext k
  change (Pi.mulSingle i g : I → G) k * sgn s hs (if k = i then 1 else γ k)
    = sgn s hs (if k = i then 1 else γ k) * (Pi.mulSingle i g : I → G) k
  split_ifs with hk
  · rw [map_one, one_mul, mul_one]
  · rw [Pi.mulSingle_eq_of_ne hk, one_mul, mul_one]

end

end GroupApproximation.TwoTapes
