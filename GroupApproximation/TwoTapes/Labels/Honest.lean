import GroupApproximation.TwoTapes.DropRoom
import GroupApproximation.TwoTapes.Hotel.AvgLin
import GroupApproximation.TwoTapes.Hotel.Hidden
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Honest weights

Every member `u` of a list gets a weight `w(u) ≥ 0`.  The weights are *honest* if `∑ w(u) |⟨u, r⟩|² ≤ |r|²` for all
matrices `r`.  A member with the label `j` will get the weight `2 ^ j`.  So a high label promises that the list is finely
cut: not much of it lies in any one direction `r`.

* `hit u r` is `|⟨u, r⟩|²`, where `⟨u, r⟩` is the average of the diagonal of `u* r`;
* `honest_lconj`, `honest_wcat`, `honest_lavg`, `honest_act`: moves, mixtures and averages keep honest weights;
* `honest_lmul_left`, `honest_lmul_right`: in a product with a bounded list, the weights of one factor stay honest;
* `six_le`: in the products `v₁ v₂ v₃ x v₄ v₅ v₆` we may take the sum of the six weights, for the price of a factor `6`.
-/

open Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Labels

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The square of an inner product -/

/-- `|⟨u, r⟩|²`, where `⟨u, r⟩` is the average of the diagonal entries of `u* r`. -/
def hit (u r : Mat d) : ℝ := ‖trace (uᴴ * r) / (d : ℂ)‖ ^ 2

theorem hit_nonneg (u r : Mat d) : 0 ≤ hit u r := sq_nonneg _

theorem hit_rsmul (c : ℝ) (u r : Mat d) : hit (c • u) r = c ^ 2 * hit u r := by
  rw [hit, hit, conjTranspose_smul, star_trivial, Matrix.smul_mul, trace_smul, smul_div_assoc, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]

theorem hit_mul_right (u v r : Mat d) : hit (u * v) r = hit u (r * vᴴ) := by
  rw [hit, hit, conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

theorem hit_mul_left (u v r : Mat d) : hit (u * v) r = hit v (uᴴ * r) := by
  rw [hit, hit, conjTranspose_mul, Matrix.mul_assoc]

theorem msq_zero : msq (0 : Mat d) = 0 := by simp [msq]

theorem hit_zero_left (r : Mat d) : hit 0 r = 0 := by
  rw [hit, conjTranspose_zero, Matrix.zero_mul, trace_zero, zero_div, norm_zero, zero_pow two_ne_zero]

/-- The inner product as a sum over the coordinates. -/
theorem trace_eq (u r : Mat d) : trace (uᴴ * r) = ∑ p : Fin d × Fin d, star (u p.1 p.2) * r p.1 p.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]

/-- The inequality of Cauchy and Schwarz. -/
theorem hit_le (u r : Mat d) : hit u r ≤ msq u * msq r := by
  have h1 : ‖trace (uᴴ * r)‖ ≤ ∑ p : Fin d × Fin d, ‖u p.1 p.2‖ * ‖r p.1 p.2‖ := by
    rw [trace_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => le_of_eq ?_)
    rw [norm_mul, norm_star]
  have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin d × Fin d => ‖u p.1 p.2‖) fun p => ‖r p.1 p.2‖)
  simp only [Fintype.sum_prod_type] at h2
  have h3 : hit u r = ‖trace (uᴴ * r)‖ ^ 2 / ((d : ℝ) * d) := by
    rw [hit, norm_div, div_pow, Complex.norm_natCast, sq (d : ℝ)]
  rw [h3, msq, msq, div_mul_div_comm]
  exact div_le_div_of_nonneg_right h2 (by positivity)

theorem msq_real_smul (c : ℝ) (x : Mat d) : msq (c • x) = c ^ 2 * msq x := by
  have h := lsq_rsmul c (fun _ : Unit => x)
  rw [lsq, lsq, Fintype.sum_unique, Fintype.sum_unique] at h
  exact h

/-! ### Honest weights -/

/-- The weights `w` are honest for the list `Z`. -/
def Honest (Z : ι → Mat d) (w : ι → ℝ) : Prop := ∀ r : Mat d, ∑ i, w i * hit (Z i) r ≤ msq r

theorem Honest.mono {Z : ι → Mat d} {w w' : ι → ℝ} (h : Honest Z w) (hw : ∀ i, w' i ≤ w i) : Honest Z w' := fun r =>
  (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (hit_nonneg _ _)).trans (h r)

theorem msq_conj' (u : UMat d) (r : Mat d) : msq ((u : Mat d)ᴴ * r * (u : Mat d)) = msq r := by
  have h := msq_conj u⁻¹ r
  rwa [coe_inv_eq, conjTranspose_conjTranspose] at h

theorem honest_lconj {Z : ι → Mat d} {w : ι → ℝ} (h : Honest Z w) (u : UMat d) : Honest (lconj u Z) w := fun r => by
  have e : ∀ i, hit (lconj u Z i) r = hit (Z i) ((u : Mat d)ᴴ * r * (u : Mat d)) := fun i => by
    show hit ((u : Mat d) * Z i * (u : Mat d)ᴴ) r = _
    rw [hit_mul_right, hit_mul_left, conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [e]
  exact (h _).trans_eq (msq_conj' u r)

theorem honest_mulu {Z : ι → Mat d} {w : ι → ℝ} (h : Honest Z w) (u : UMat d) :
    Honest (fun i => Z i * (u : Mat d)) w := fun r => by
  simp only [hit_mul_right]
  refine (h _).trans_eq ?_
  have h1 := msq_mul_unitary r u⁻¹
  rwa [coe_inv_eq] at h1

/-- In a product with a bounded list on the right, the weights of the left factor stay honest. -/
theorem honest_lmul_left {X : ι → Mat d} {Y : κ → Mat d} {w : ι → ℝ} (h : Honest X w) (hY : Bdd Y) :
    Honest (lmul X Y) fun p => w p.1 := fun r => by
  calc ∑ p : ι × κ, w p.1 * hit (lmul X Y p) r = ∑ j, ∑ i, w i * hit (X i) (r * (Y j)ᴴ) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        show w i * hit (X i * Y j) r = _
        rw [hit_mul_right]
    _ ≤ ∑ j, msq (r * (Y j)ᴴ) := Finset.sum_le_sum fun j _ => h _
    _ = lsq fun j => r * ladj Y j := rfl
    _ ≤ msq r := lsq_mul_left_le r hY.ladj.2

/-- In a product with a bounded list on the left, the weights of the right factor stay honest. -/
theorem honest_lmul_right {X : ι → Mat d} {Y : κ → Mat d} {w : κ → ℝ} (h : Honest Y w) (hX : Bdd X) :
    Honest (lmul X Y) fun p => w p.2 := fun r => by
  calc ∑ p : ι × κ, w p.2 * hit (lmul X Y p) r = ∑ i, ∑ j, w j * hit (Y j) ((X i)ᴴ * r) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        show w j * hit (X i * Y j) r = _
        rw [hit_mul_left]
    _ ≤ ∑ i, msq ((X i)ᴴ * r) := Finset.sum_le_sum fun i _ => h _
    _ = lsq fun i => ladj X i * r := rfl
    _ ≤ msq r := lsq_mul_right_le r hX.ladj.1

/-- Mixtures keep honest weights. -/
theorem honest_wcat {X : κ → ι → Mat d} {w : ι → ℝ} (hX : ∀ k, Honest (X k) w) (c : κ → ℝ) (hc : ∑ k, c k ^ 2 ≤ 1) :
    Honest (wcat c X) fun p => w p.2 := fun r => by
  have e : ∀ k i, hit (wcat c X (k, i)) r = c k ^ 2 * hit (X k i) r := fun k i => by
    show hit (c k • X k i) r = _
    rw [hit_rsmul]
  calc ∑ p : κ × ι, w p.2 * hit (wcat c X p) r = ∑ k, c k ^ 2 * ∑ i, w i * hit (X k i) r := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [e]
        ring
    _ ≤ ∑ k, c k ^ 2 * msq r := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hX k r) (sq_nonneg _)
    _ ≤ msq r := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (msq_nonneg r) hc

theorem lavg_eq_wcat (X : κ → ι → Mat d) : lavg X = wcat (fun _ => (√(Fintype.card κ : ℝ))⁻¹) X := rfl

theorem honest_lavg {X : κ → ι → Mat d} {w : ι → ℝ} (hX : ∀ k, Honest (X k) w) : Honest (lavg X) fun p => w p.2 := by
  rw [lavg_eq_wcat]
  refine honest_wcat hX _ ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_sqrt_card_sq]
  exact mul_inv_le_one

/-- The mixture without the room `i`. -/
theorem honest_drop [DecidableEq κ] {X : κ → ι → Mat d} {w : ι → ℝ} (hX : ∀ k, Honest (X k) w) (i : κ) :
    Honest (wcat (dropAmp i) X) fun p => w p.2 := by
  refine honest_wcat hX _ ?_
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, dropAmp_self]
  simp only [dropAmp_ne]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_sqrt_card_sq, zero_pow two_ne_zero, zero_add]
  exact mul_inv_le_one

/-- Averages keep honest weights. -/
theorem honest_convex_sum {γ : Type*} (s : Finset γ) (c : γ → ℝ) (hc : ∀ g ∈ s, 0 ≤ c g) (h1 : ∑ g ∈ s, c g = 1)
    {X : γ → ι → Mat d} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hX : ∀ g, Honest (X g) w) :
    Honest (∑ g ∈ s, c g • X g) w := fun r => by
  have e : ∀ i, hit ((∑ g ∈ s, c g • X g) i) r ≤ ∑ g ∈ s, c g * hit (X g i) r := fun i => by
    have e1 : trace (((∑ g ∈ s, c g • X g) i)ᴴ * r) / (d : ℂ)
        = ∑ g ∈ s, c g • (trace ((X g i)ᴴ * r) / (d : ℂ)) := by
      rw [Finset.sum_apply, conjTranspose_sum, Finset.sum_mul, trace_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Pi.smul_apply, conjTranspose_smul, star_trivial, Matrix.smul_mul, trace_smul, smul_div_assoc]
    have e2 : ‖∑ g ∈ s, c g • (trace ((X g i)ᴴ * r) / (d : ℂ))‖
        ≤ ∑ g ∈ s, c g • ‖trace ((X g i)ᴴ * r) / (d : ℂ)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g hg => le_of_eq ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc g hg), smul_eq_mul]
    have e3 := (convexOn_pow (𝕜 := ℝ) 2).map_sum_le hc h1
      (p := fun g => ‖trace ((X g i)ᴴ * r) / (d : ℂ)‖) fun g _ => Set.mem_Ici.2 (norm_nonneg _)
    rw [hit, e1]
    exact (pow_le_pow_left₀ (norm_nonneg _) e2 2).trans e3
  calc ∑ i, w i * hit ((∑ g ∈ s, c g • X g) i) r ≤ ∑ i, w i * ∑ g ∈ s, c g * hit (X g i) r :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (e i) (hw i)
    _ = ∑ g ∈ s, c g * ∑ i, w i * hit (X g i) r := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ g ∈ s, c g * msq r := Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hX g r) (hc g hg)
    _ = msq r := by rw [← Finset.sum_mul, h1, one_mul]

/-- The averages `Λ_i` keep honest weights. -/
theorem honest_act {G : Type} [Group G] {ι : Type} [Fintype ι] {a : MonoidAlgebra ℝ G} (h : IsAvg a) (φ : G → UMat d)
    {Z : ι → Mat d} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hZ : Honest Z w) : Honest (act φ Z a) w := by
  obtain ⟨h1, h2⟩ := h.convex
  rw [act_apply]
  refine honest_convex_sum _ _ (fun g _ => h1 g) ?_ hw fun g => honest_lconj hZ _
  rw [MonoidAlgebra.lift_apply] at h2
  simpa [Finsupp.sum] using h2

/-! ### Products of six members with a switch in the middle -/

/-- The sum of the weights of the three factors. -/
def three (w : ι → ℝ) (p : (ι × ι) × ι) : ℝ := w p.1.1 + w p.1.2 + w p.2

/-- The sum of the weights of the six factors. -/
def six (w : ι → ℝ) (p : ((ι × ι) × ι) × ((ι × ι) × ι)) : ℝ := three w p.1 + three w p.2

theorem three_le {Y : ι → Mat d} {w : ι → ℝ} (h : Honest Y w) (hY : Bdd Y) (r : Mat d) :
    ∑ p, three w p * hit (cube Y p) r ≤ 3 * msq r := by
  have h1 : ∑ p : (ι × ι) × ι, w p.1.1 * hit (lmul (lmul Y Y) Y p) r ≤ msq r :=
    honest_lmul_left (honest_lmul_left h hY) hY r
  have h2 : ∑ p : (ι × ι) × ι, w p.1.2 * hit (lmul (lmul Y Y) Y p) r ≤ msq r :=
    honest_lmul_left (honest_lmul_right h hY) hY r
  have h3 : ∑ p : (ι × ι) × ι, w p.2 * hit (lmul (lmul Y Y) Y p) r ≤ msq r :=
    honest_lmul_right h (hY.lmul hY) r
  have e : ∑ p, three w p * hit (cube Y p) r = ∑ p : (ι × ι) × ι, w p.1.1 * hit (lmul (lmul Y Y) Y p) r
      + ∑ p : (ι × ι) × ι, w p.1.2 * hit (lmul (lmul Y Y) Y p) r
      + ∑ p : (ι × ι) × ι, w p.2 * hit (lmul (lmul Y Y) Y p) r := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [three, cube]
    ring
  rw [e]
  linarith

theorem six_le {Y : ι → Mat d} {w : ι → ℝ} (h : Honest Y w) (hY : Bdd Y) (x : UMat d) (r : Mat d) :
    ∑ p, six w p * hit (around1 (x : Mat d) Y p) r ≤ 6 * msq r := by
  have h3 : Honest (cube Y) fun p => (3 : ℝ)⁻¹ * three w p := fun r => by
    show ∑ p, (3 : ℝ)⁻¹ * three w p * hit (cube Y p) r ≤ msq r
    have h1 := three_le h hY r
    have e : ∑ p, (3 : ℝ)⁻¹ * three w p * hit (cube Y p) r = (3 : ℝ)⁻¹ * ∑ p, three w p * hit (cube Y p) r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [e]
    linarith
  have h1 : ∑ p : ((ι × ι) × ι) × ((ι × ι) × ι), (3 : ℝ)⁻¹ * three w p.1
      * hit (lmul (fun p => cube Y p * (x : Mat d)) (cube Y) p) r ≤ msq r :=
    honest_lmul_left (honest_mulu h3 x) (bdd_cube hY) r
  have h2 : ∑ p : ((ι × ι) × ι) × ((ι × ι) × ι), (3 : ℝ)⁻¹ * three w p.2
      * hit (lmul (fun p => cube Y p * (x : Mat d)) (cube Y) p) r ≤ msq r :=
    honest_lmul_right h3 (bdd_mulu (bdd_cube hY) x) r
  have e : ∑ p, six w p * hit (around1 (x : Mat d) Y p) r
      = 3 * ∑ p : ((ι × ι) × ι) × ((ι × ι) × ι), (3 : ℝ)⁻¹ * three w p.1
          * hit (lmul (fun p => cube Y p * (x : Mat d)) (cube Y) p) r
        + 3 * ∑ p : ((ι × ι) × ι) × ((ι × ι) × ι), (3 : ℝ)⁻¹ * three w p.2
          * hit (lmul (fun p => cube Y p * (x : Mat d)) (cube Y) p) r := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [six, around1]
    ring
  rw [e]
  linarith

end

end GroupApproximation.TwoTapes.Labels
