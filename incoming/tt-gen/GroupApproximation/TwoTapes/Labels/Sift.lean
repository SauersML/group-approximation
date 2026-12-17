import GroupApproximation.TwoTapes.Labels.Honest
import Mathlib.Tactic.Module

/-!
# The projections by the checks

A check is a self-adjoint unitary matrix `w`.  It splits every matrix `m` into two perpendicular parts: the part that `w`
leaves alone, and the part that `w` turns into its negative.  `half θ w m` is one of them, the second one if `θ` is `true`.

With several checks `w 0, …, w (N - 1)` and a pattern `b`, `sift w b` is the product of the projections `half (b α) (w α)`.
They need not commute.  `unsift w b` is the product in the reverse order.

* `hit_sift`: `⟨sift m, r⟩ = ⟨m, unsift r⟩`;
* `sum_msq_unsift`: `∑_b |unsift w b r|² = |r|²`, the sum over all patterns.  So `N` checks tell the `2 ^ N` patterns apart;
* `sift_star`, `bdd_sift`: `sift` respects `*`, and it keeps lists bounded;
* `lnorm_sift_sub_le`: if the members answer each check nearly as the pattern says, then `sift` changes the list little;
* `lnorm_sift_comm_le`: a move that nearly commutes with the checks nearly commutes with `sift`.
-/

open Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Labels

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### One check -/

/-- The sign of an answer: `-1` for `true`, and `1` for `false`. -/
def sign (θ : Bool) : ℝ := if θ then -1 else 1

theorem sign_sq (θ : Bool) : sign θ ^ 2 = 1 := by cases θ <;> norm_num [sign]

theorem abs_sign (θ : Bool) : |sign θ| = 1 := by cases θ <;> norm_num [sign]

/-- The part of `m` that the check `w` turns into its negative (`θ = true`) or leaves alone (`θ = false`). -/
def half (θ : Bool) (w : UMat d) : Mat d →ₗ[ℂ] Mat d where
  toFun m := (1 / 2 : ℝ) • (m + sign θ • ((w : Mat d) * m * (w : Mat d)ᴴ))
  map_add' m n := by
    show (1 / 2 : ℝ) • (m + n + sign θ • ((w : Mat d) * (m + n) * (w : Mat d)ᴴ))
      = (1 / 2 : ℝ) • (m + sign θ • ((w : Mat d) * m * (w : Mat d)ᴴ))
        + (1 / 2 : ℝ) • (n + sign θ • ((w : Mat d) * n * (w : Mat d)ᴴ))
    rw [Matrix.mul_add, Matrix.add_mul]
    module
  map_smul' c m := by
    show (1 / 2 : ℝ) • (c • m + sign θ • ((w : Mat d) * (c • m) * (w : Mat d)ᴴ))
      = c • ((1 / 2 : ℝ) • (m + sign θ • ((w : Mat d) * m * (w : Mat d)ᴴ)))
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm (sign θ) c, ← smul_add, smul_comm (1 / 2 : ℝ) c]

theorem half_apply (θ : Bool) (w : UMat d) (m : Mat d) :
    half θ w m = (1 / 2 : ℝ) • (m + sign θ • ((w : Mat d) * m * (w : Mat d)ᴴ)) := rfl

theorem half_list (θ : Bool) (w : UMat d) (Z : ι → Mat d) :
    (fun i => half θ w (Z i)) = (1 / 2 : ℝ) • (Z + sign θ • lconj w Z) := rfl

/-- The two parts are perpendicular, and their squares add up. -/
theorem msq_half (w : UMat d) (r : Mat d) : msq (half true w r) + msq (half false w r) = msq r := by
  obtain ⟨n, hn⟩ : ∃ n, n = (w : Mat d) * r * (w : Mat d)ᴴ := ⟨_, rfl⟩
  have h1 : msq n = msq r := by rw [hn, msq_conj]
  have h2 : msq (r - n) + msq (r + n) = 2 * msq r + 2 * msq n := by
    rw [msq_eq_fsq, msq_eq_fsq, msq_eq_fsq, msq_eq_fsq, fsq_add, fsq_sub]
    ring
  have h3 : half true w r = (1 / 2 : ℝ) • (r - n) := by
    rw [half_apply, ← hn, sign, if_pos rfl, neg_one_smul, sub_eq_add_neg]
  have h4 : half false w r = (1 / 2 : ℝ) • (r + n) := by
    rw [half_apply, ← hn, sign, if_neg Bool.false_ne_true, one_smul]
  rw [h3, h4, msq_real_smul, msq_real_smul]
  linarith

theorem hit_half (θ : Bool) {w : UMat d} (hw : (w : Mat d)ᴴ = (w : Mat d)) (m r : Mat d) :
    hit (half θ w m) r = hit m (half θ w r) := by
  have e1 : trace (((w : Mat d) * m * (w : Mat d)ᴴ)ᴴ * r) = trace (mᴴ * ((w : Mat d) * r * (w : Mat d)ᴴ)) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hw]
    calc trace ((w : Mat d) * (mᴴ * (w : Mat d)) * r) = trace ((w : Mat d) * (mᴴ * (w : Mat d) * r)) := by
          rw [Matrix.mul_assoc]
      _ = trace (mᴴ * (w : Mat d) * r * (w : Mat d)) := trace_mul_comm _ _
      _ = trace (mᴴ * ((w : Mat d) * r * (w : Mat d))) := by simp only [Matrix.mul_assoc]
  have e2 : trace ((half θ w m)ᴴ * r) = trace (mᴴ * half θ w r) := by
    rw [half_apply, half_apply, conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, trace_smul,
      trace_smul, trace_add, trace_add, trace_smul, trace_smul, e1]
  rw [hit, hit, e2]

theorem half_star (θ : Bool) (w : UMat d) (m : Mat d) : (half θ w m)ᴴ = half θ w mᴴ := by
  have e : ((w : Mat d) * m * (w : Mat d)ᴴ)ᴴ = (w : Mat d) * mᴴ * (w : Mat d)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [half_apply, half_apply, conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_smul, star_trivial, e]

theorem lnorm_half_le (θ : Bool) (w : UMat d) (Z : ι → Mat d) : lnorm (fun i => half θ w (Z i)) ≤ lnorm Z := by
  rw [half_list, lnorm_rsmul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h := lnorm_add_le Z (sign θ • lconj w Z)
  rw [lnorm_rsmul, abs_sign, one_mul, lnorm_lconj] at h
  linarith

theorem bdd_half (θ : Bool) (w : UMat d) {Z : ι → Mat d} (hZ : Bdd Z) : Bdd fun i => half θ w (Z i) := by
  have h1 : Bdd (sign θ • lconj w Z) := by
    have h := hZ.lconj w
    exact ⟨by rw [gramR_rsmul, sign_sq, one_smul]; exact h.1, by rw [gramL_rsmul, sign_sq, one_smul]; exact h.2⟩
  have h2 := Bdd.convex_sum (Finset.univ : Finset Bool) (fun _ => (1 / 2 : ℝ)) (fun _ _ => by norm_num)
    (by rw [Fintype.sum_bool]; norm_num) (X := fun b => if b then Z else sign θ • lconj w Z) (fun b => by
      cases b
      · rw [if_neg Bool.false_ne_true]
        exact h1
      · rw [if_pos rfl]
        exact hZ)
  have h3 : (1 / 2 : ℝ) • (Z + sign θ • lconj w Z)
      = ∑ b : Bool, (1 / 2 : ℝ) • (if b then Z else sign θ • lconj w Z) := by
    rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true, ← smul_add]
  rw [half_list, h3]
  exact h2

/-- If the members of `Z` answer the check as `θ` says, up to `ρ`, then `half` changes the list by at most `ρ / 2`. -/
theorem lnorm_half_sub_le {θ : Bool} {w : UMat d} {Z : ι → Mat d} {ρ : ℝ} (h : lnorm (sign θ • lconj w Z - Z) ≤ ρ) :
    lnorm ((fun i => half θ w (Z i)) - Z) ≤ ρ / 2 := by
  have e : (fun i => half θ w (Z i)) - Z = (1 / 2 : ℝ) • (sign θ • lconj w Z - Z) := by
    rw [half_list]
    module
  rw [e, lnorm_rsmul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- A move `v` that nearly commutes with the check nearly commutes with `half`. -/
theorem lnorm_half_comm_le (θ : Bool) (v w : UMat d) {Z : ι → Mat d} (hZ : Bdd Z) :
    lnorm (lconj v (fun i => half θ w (Z i)) - fun i => half θ w (lconj v Z i))
      ≤ mnorm (((v * w * v⁻¹ : UMat d) : Mat d) - (w : Mat d)) := by
  have e1 : lconj v (lconj w Z) = lconj (v * w * v⁻¹) (lconj v Z) := by
    rw [← lconj_mul, ← lconj_mul, inv_mul_cancel_right]
  have e : (lconj v (fun i => half θ w (Z i)) - fun i => half θ w (lconj v Z i))
      = (1 / 2 : ℝ) • (sign θ • (lconj (v * w * v⁻¹) (lconj v Z) - lconj w (lconj v Z))) := by
    rw [half_list θ w Z, half_list θ w (lconj v Z), lconj_rsmul, lconj_add, lconj_rsmul, e1]
    module
  have h := lnorm_lconj_sub_le (v * w * v⁻¹) w (hZ.lconj v)
  rw [e, lnorm_rsmul, lnorm_rsmul, abs_sign, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-! ### Several checks -/

/-- The product of the projections `half (b α) (w α)`, the first check on the left. -/
def sift : {N : ℕ} → (Fin N → UMat d) → (Fin N → Bool) → Mat d →ₗ[ℂ] Mat d
  | 0, _, _ => LinearMap.id
  | _ + 1, w, b => (half (b 0) (w 0)).comp (sift (fun α => w α.succ) fun α => b α.succ)

/-- The same projections in the reverse order. -/
def unsift : {N : ℕ} → (Fin N → UMat d) → (Fin N → Bool) → Mat d →ₗ[ℂ] Mat d
  | 0, _, _ => LinearMap.id
  | _ + 1, w, b => (unsift (fun α => w α.succ) fun α => b α.succ).comp (half (b 0) (w 0))

theorem sift_zero (w : Fin 0 → UMat d) (b : Fin 0 → Bool) (m : Mat d) : sift w b m = m := rfl

theorem sift_succ {N : ℕ} (w : Fin (N + 1) → UMat d) (b : Fin (N + 1) → Bool) (m : Mat d) :
    sift w b m = half (b 0) (w 0) (sift (fun α => w α.succ) (fun α => b α.succ) m) := rfl

theorem unsift_succ {N : ℕ} (w : Fin (N + 1) → UMat d) (b : Fin (N + 1) → Bool) (m : Mat d) :
    unsift w b m = unsift (fun α => w α.succ) (fun α => b α.succ) (half (b 0) (w 0) m) := rfl

theorem hit_sift : ∀ {N : ℕ} {w : Fin N → UMat d} (_ : ∀ α, (w α : Mat d)ᴴ = (w α : Mat d)) (b : Fin N → Bool)
    (m r : Mat d), hit (sift w b m) r = hit m (unsift w b r)
  | 0, _, _, _, _, _ => rfl
  | _ + 1, w, hw, b, m, r => by
    rw [sift_succ, unsift_succ, hit_half _ (hw 0), hit_sift (fun α => hw α.succ)]

/-- **The checks tell the patterns apart.** -/
theorem sum_msq_unsift : ∀ {N : ℕ} (w : Fin N → UMat d) (r : Mat d), ∑ b : Fin N → Bool, msq (unsift w b r) = msq r
  | 0, w, r => by
    rw [Fintype.sum_unique]
    rfl
  | N + 1, w, r => by
    have h1 : ∑ b : Fin (N + 1) → Bool, msq (unsift w b r)
        = ∑ q : Bool × (Fin N → Bool), msq (unsift (fun α => w α.succ) q.2 (half q.1 (w 0) r)) :=
      ((Fin.consEquiv fun _ : Fin (N + 1) => Bool).sum_comp fun b => msq (unsift w b r)).symm
    have h2 : ∑ q : Bool × (Fin N → Bool), msq (unsift (fun α => w α.succ) q.2 (half q.1 (w 0) r))
        = ∑ θ : Bool, ∑ b : Fin N → Bool, msq (unsift (fun α => w α.succ) b (half θ (w 0) r)) :=
      Fintype.sum_prod_type _
    rw [h1, h2, Fintype.sum_bool, sum_msq_unsift, sum_msq_unsift, msq_half]

theorem sift_star : ∀ {N : ℕ} (w : Fin N → UMat d) (b : Fin N → Bool) (m : Mat d), (sift w b m)ᴴ = sift w b mᴴ
  | 0, _, _, _ => rfl
  | _ + 1, w, b, m => by rw [sift_succ, half_star, sift_star, sift_succ]

theorem bdd_sift : ∀ {N : ℕ} (w : Fin N → UMat d) (b : Fin N → Bool) {Z : ι → Mat d} (_ : Bdd Z),
    Bdd fun i => sift w b (Z i)
  | 0, _, _, _, hZ => hZ
  | _ + 1, w, b, _, hZ => bdd_half (b 0) (w 0) (bdd_sift (fun α => w α.succ) (fun α => b α.succ) hZ)

theorem lnorm_sift_le : ∀ {N : ℕ} (w : Fin N → UMat d) (b : Fin N → Bool) (Z : ι → Mat d),
    lnorm (fun i => sift w b (Z i)) ≤ lnorm Z
  | 0, _, _, _ => le_rfl
  | _ + 1, w, b, Z => (lnorm_half_le (b 0) (w 0) fun i => sift (fun α => w α.succ) (fun α => b α.succ) (Z i)).trans
      (lnorm_sift_le _ _ Z)

theorem sift_list_sub {N : ℕ} (w : Fin N → UMat d) (b : Fin N → Bool) (Z Z' : ι → Mat d) :
    ((fun i => sift w b (Z i)) - fun i => sift w b (Z' i)) = fun i => sift w b ((Z - Z') i) :=
  funext fun i => (map_sub (sift w b) (Z i) (Z' i)).symm

theorem half_list_sub (θ : Bool) (w : UMat d) (Z Z' : ι → Mat d) :
    ((fun i => half θ w (Z i)) - fun i => half θ w (Z' i)) = fun i => half θ w ((Z - Z') i) :=
  funext fun i => (map_sub (half θ w) (Z i) (Z' i)).symm

/-- If the members of `Z` answer every check as the pattern says, up to `ρ`, then `sift` changes the list by at most
`N ρ / 2`. -/
theorem lnorm_sift_sub_le : ∀ {N : ℕ} {w : Fin N → UMat d} {b : Fin N → Bool} {Z : ι → Mat d} {ρ : ℝ}
    (_ : ∀ α, lnorm (sign (b α) • lconj (w α) Z - Z) ≤ ρ), lnorm ((fun i => sift w b (Z i)) - Z) ≤ N * (ρ / 2)
  | 0, w, b, Z, ρ, _ => by
    have e : (fun i => sift w b (Z i)) - Z = 0 := sub_self Z
    rw [e, lnorm_zero, Nat.cast_zero, zero_mul]
  | N + 1, w, b, Z, ρ, h => by
    have h1 := lnorm_sift_sub_le (w := fun α => w α.succ) (b := fun α => b α.succ) fun α => h α.succ
    have h2 := lnorm_half_sub_le (h 0)
    have h3 := lnorm_half_le (b 0) (w 0) ((fun i => sift (fun α => w α.succ) (fun α => b α.succ) (Z i)) - Z)
    rw [← half_list_sub] at h3
    have h4 := lnorm_sub_le (fun i => sift w b (Z i)) (fun i => half (b 0) (w 0) (Z i)) Z
    have h5 : lnorm ((fun i => sift w b (Z i)) - fun i => half (b 0) (w 0) (Z i)) ≤ N * (ρ / 2) := h3.trans h1
    rw [Nat.cast_add, Nat.cast_one]
    linarith

/-- A move that nearly commutes with the checks nearly commutes with `sift`. -/
theorem lnorm_sift_comm_le : ∀ {N : ℕ} {w : Fin N → UMat d} (b : Fin N → Bool) {v : UMat d} {Z : ι → Mat d} {ε : ℝ}
    (_ : Bdd Z) (_ : ∀ α, mnorm (((v * w α * v⁻¹ : UMat d) : Mat d) - (w α : Mat d)) ≤ ε),
    lnorm (lconj v (fun i => sift w b (Z i)) - fun i => sift w b (lconj v Z i)) ≤ N * ε
  | 0, w, b, v, Z, ε, _, _ => by
    have e : (lconj v (fun i => sift w b (Z i)) - fun i => sift w b (lconj v Z i)) = 0 := sub_self (lconj v Z)
    rw [e, lnorm_zero, Nat.cast_zero, zero_mul]
  | N + 1, w, b, v, Z, ε, hZ, h => by
    obtain ⟨Y, hY⟩ : ∃ Y : ι → Mat d, Y = fun i => sift (fun α => w α.succ) (fun α => b α.succ) (Z i) := ⟨_, rfl⟩
    have hB : Bdd Y := by rw [hY]; exact bdd_sift _ _ hZ
    have h1 := lnorm_sift_comm_le (w := fun α => w α.succ) (fun α => b α.succ) (v := v) hZ fun α => h α.succ
    rw [← hY] at h1
    have h2 := (lnorm_half_comm_le (b 0) v (w 0) hB).trans (h 0)
    have h3 := lnorm_half_le (b 0) (w 0)
      (lconj v Y - fun i => sift (fun α => w α.succ) (fun α => b α.succ) (lconj v Z i))
    rw [← half_list_sub] at h3
    have h4 := lnorm_sub_le (lconj v fun i => half (b 0) (w 0) (Y i)) (fun i => half (b 0) (w 0) (lconj v Y i))
      fun i => sift w b (lconj v Z i)
    have h5 : lnorm ((fun i => half (b 0) (w 0) (lconj v Y i)) - fun i => sift w b (lconj v Z i)) ≤ N * ε := h3.trans h1
    have e : (lconj v fun i => sift w b (Z i)) = lconj v fun i => half (b 0) (w 0) (Y i) := by
      subst hY
      rfl
    rw [e, Nat.cast_add, Nat.cast_one]
    linarith

end

end GroupApproximation.TwoTapes.Labels
