import GroupApproximation.PerfectOrGuessing.Coordinates
import GroupApproximation.TwoTapes.Lamps.CornerOp
import Mathlib.Data.Matrix.Block

/-!
# The matrix of an imitation of a power

Let `v` be unitary matrices of size `d`, one for each element of the power `ι → G`, and `elt : κ → G` a finite list of
elements of `G`.  Rows and columns are numbered by the `x : ι → κ`, that is, by tuples from the list, with blocks of
size `d`.

* `uMat`: the block at `(x, z)` is `v (x⁻¹ z)`, divided by the number of tuples;
* `repl k α`: replace the coordinate `k` of the tuple by `α`;
* `vMat`: one column of blocks, `v (x⁻¹)`.

`uMat` does not change if the coordinate `k` of both tuples is moved by one element of `G` (`shift_blk`), and in the
products `uMat* uMat` and `uMat uMat*` a single coordinate is hardly felt, on the average over `k` (`sum_row_le`,
`sum_col_le`).  If `v` is an imitation of the power, then replacing a coordinate by `γ` or by `o` makes a real
difference on `uMat* vMat` (`moved_ge`).
-/

namespace GroupApproximation.PerfectOrGuessing

open Matrix TwoTapes TwoTapes.Lamps
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ### Sums of squares -/

section Sums

variable {m n : Type*} [Fintype m] [Fintype n]

theorem fsq_real_smul (c : ℝ) (A : Matrix m n ℂ) : fsq ((c : ℂ) • A) = c ^ 2 * fsq A := by
  rw [fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem fsq_one (d : ℕ) : fsq (1 : Matrix (Fin d) (Fin d) ℂ) = d := by
  rw [fsq_eq_ip, ip, conjTranspose_one, Matrix.one_mul, trace_one, Fintype.card_fin, Complex.natCast_re]

theorem fsq_of_unitary {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ * A = 1) : fsq A = d := by
  have h := fsq_iso_mul hA (1 : Matrix (Fin d) (Fin d) ℂ)
  rwa [Matrix.mul_one, fsq_one] at h

theorem fsq_sum_le {J : Type*} [Fintype J] (f : J → Matrix m n ℂ) :
    fsq (∑ j, f j) ≤ Fintype.card J * ∑ j, fsq (f j) := by
  have h : ∀ a b, ‖(∑ j, f j) a b‖ ^ 2 ≤ Fintype.card J * ∑ j, ‖f j a b‖ ^ 2 := by
    intro a b
    rw [Matrix.sum_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖f j a b‖)
    rwa [Finset.card_univ] at h1
  have h2 : ∑ a, ∑ b, ∑ j, ‖f j a b‖ ^ 2 = ∑ j, fsq (f j) :=
    (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
  rw [← h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => h a b

/-- A sum of matrices with small inner products. -/
theorem fsq_sum_ite_le {ι : Type*} [Fintype ι] [DecidableEq ι] {D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) (p : ι → Prop)
    [DecidablePred p] {f : ι → Matrix m n ℂ} (h1 : ∀ k, p k → fsq (f k) ≤ D)
    (h2 : ∀ k l, p k → p l → k ≠ l → ip (f k) (f l) ≤ t * D) :
    fsq (∑ k, if p k then f k else 0)
      ≤ ((∑ k, if p k then (1 : ℝ) else 0) + t * (∑ k, if p k then (1 : ℝ) else 0) ^ 2) * D := by
  obtain ⟨g, hg⟩ : ∃ g : ι → Matrix m n ℂ, ∀ k, g k = if p k then f k else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ι → ℝ, ∀ k, e k = if p k then 1 else 0 := ⟨_, fun _ => rfl⟩
  have h3 : ∀ k l, ip (g k) (g l) ≤ ((if k = l then e k else 0) + t * (e k * e l)) * D := by
    intro k l
    rw [hg, hg, he, he]
    by_cases hk : p k
    · by_cases hl : p l
      · rw [if_pos hk, if_pos hl, if_pos hk, if_pos hl, mul_one, mul_one]
        by_cases hkl : k = l
        · rw [if_pos hkl, ← hkl, ← fsq_eq_ip]
          have h4 := mul_nonneg ht hD
          linarith [h1 k hk]
        · rw [if_neg hkl, zero_add]
          exact h2 k l hk hl hkl
      · have h4 : ip (if p k then f k else 0) (if p l then f l else 0) = 0 := by
          rw [if_neg hl]
          simp [ip]
        have hkl : k ≠ l := fun h => hl (h ▸ hk)
        rw [h4, if_neg hkl, if_neg hl, mul_zero, mul_zero, add_zero, zero_mul]
    · have h4 : ip (if p k then f k else 0) (if p l then f l else 0) = 0 := by
        rw [if_neg hk]
        simp [ip]
      rw [h4, if_neg hk, ite_self, zero_mul, mul_zero, add_zero, zero_mul]
  have h5 : fsq (∑ k, g k) = ∑ l, ∑ k, ip (g k) (g l) := by
    rw [fsq_eq_ip, ip_sum_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ip_comm, ip_sum_right]
    exact Finset.sum_congr rfl fun k _ => ip_comm _ _
  have h6 : ∑ l, ∑ k, ((if k = l then e k else 0) + t * (e k * e l)) * D
      = ((∑ k, e k) + t * (∑ k, e k) ^ 2) * D := by
    have h7 : ∀ l, ∑ k, ((if k = l then e k else 0) + t * (e k * e l)) * D = (e l + t * ((∑ k, e k) * e l)) * D := by
      intro l
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ l e, if_pos (Finset.mem_univ l),
        ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun l _ => h7 l, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sq]
  have h8 : ∑ k, (if p k then f k else 0) = ∑ k, g k := Finset.sum_congr rfl fun k _ => (hg k).symm
  have h9 : (∑ k, if p k then (1 : ℝ) else 0) = ∑ k, e k := Finset.sum_congr rfl fun k _ => (he k).symm
  rw [h8, h9, h5, ← h6]
  exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => h3 k l

end Sums

/-! ### Matrices made of blocks -/

section Blk

variable {W : Type} [Fintype W] {d : ℕ}

/-- A matrix made of blocks of size `d`. -/
def blk (F : W → W → Matrix (Fin d) (Fin d) ℂ) : Matrix (W × Fin d) (W × Fin d) ℂ := fun p r => F p.1 r.1 p.2 r.2

/-- A column made of blocks. -/
def colb (Y : W → Matrix (Fin d) Unit ℂ) : Matrix (W × Fin d) Unit ℂ := fun p r => Y p.1 p.2 r

theorem blk_mul (F H : W → W → Matrix (Fin d) (Fin d) ℂ) : blk F * blk H = blk fun x z => ∑ y, F x y * H y z := by
  ext p r
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  show _ = (∑ y, F p.1 y * H y r.1) p.2 r.2
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply]
  rfl

theorem blk_mul_colb (F : W → W → Matrix (Fin d) (Fin d) ℂ) (Y : W → Matrix (Fin d) Unit ℂ) :
    blk F * colb Y = colb fun x => ∑ y, F x y * Y y := by
  ext p r
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  show _ = (∑ y, F p.1 y * Y y) p.2 r
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply]
  rfl

omit [Fintype W] in
theorem blk_star (F : W → W → Matrix (Fin d) (Fin d) ℂ) : (blk F)ᴴ = blk fun x z => (F z x)ᴴ := rfl

omit [Fintype W] in
theorem blk_sub (F H : W → W → Matrix (Fin d) (Fin d) ℂ) : blk F - blk H = blk fun x z => F x z - H x z := rfl

theorem fsq_blk (F : W → W → Matrix (Fin d) (Fin d) ℂ) : fsq (blk F) = ∑ x, ∑ z, fsq (F x z) := by
  rw [fsq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∀ i : Fin d, ∑ r : W × Fin d, ‖blk F (x, i) r‖ ^ 2 = ∑ z, ∑ j, ‖F x z i j‖ ^ 2 := fun i => by
    rw [Fintype.sum_prod_type]
    rfl
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_comm]
  rfl

theorem fsq_colb (Y : W → Matrix (Fin d) Unit ℂ) : fsq (colb Y) = ∑ x, fsq (Y x) := by
  rw [fsq, Fintype.sum_prod_type]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem fsq_blockDiagonal {P : Type} [Fintype P] (M : ι → Matrix P P ℂ) : fsq (blockDiagonal M) = ∑ k, fsq (M k) := by
  rw [fsq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fsq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : ∀ l ∈ Finset.univ, l ≠ k → ‖blockDiagonal M (p, k) (r, l)‖ ^ 2 = 0 := by
    intro l _ hl
    rw [blockDiagonal_apply', if_neg (Ne.symm hl), norm_zero, zero_pow two_ne_zero]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) h, blockDiagonal_apply', if_pos rfl]

/-- The operator norm of a direct sum. -/
theorem norm_blockDiagonal_le [DecidableEq W] {M : ι → Matrix (W × Fin d) (W × Fin d) ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k (Y : W → Matrix (Fin d) Unit ℂ), fsq (M k * colb Y) ≤ C ^ 2 * ∑ x, fsq (Y x)) :
    ‖blockDiagonal M‖ ≤ C := by
  refine norm_le_of_fsq hC fun Y => ?_
  obtain ⟨y, hy⟩ : ∃ y : ι → W → Matrix (Fin d) Unit ℂ, ∀ k x i r, y k x i r = Y ((x, i), k) r :=
    ⟨fun k x i r => Y ((x, i), k) r, fun _ _ _ _ => rfl⟩
  have h1 : fsq (blockDiagonal M * Y) = ∑ k, fsq (M k * colb (y k)) := by
    rw [fsq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fsq]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    have h2 : (blockDiagonal M * Y) (p, k) r = (M k * colb (y k)) p r := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p' _ => ?_
      have h3 : ∀ l ∈ Finset.univ, l ≠ k → blockDiagonal M (p, k) (p', l) * Y (p', l) r = 0 := by
        intro l _ hl
        rw [blockDiagonal_apply', if_neg (Ne.symm hl), zero_mul]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) h3, blockDiagonal_apply', if_pos rfl]
      exact congrArg (M k p p' * ·) (hy k p'.1 p'.2 r).symm
    rw [h2]
  have h4 : fsq Y = ∑ k, ∑ x, fsq (y k x) := by
    rw [fsq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [fsq]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by rw [hy]
  rw [h1, h4, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => h k (y k)

end Blk

/-! ### Replacing a coordinate -/

section Repl

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : ℕ}

/-- The operation "replace the coordinate `k` by `α`". -/
def repl (d : ℕ) (k : ι) (α : κ) : Matrix ((ι → κ) × Fin d) ((ι → κ) × Fin d) ℂ :=
  blk fun x y => if y = Function.update x k α then 1 else 0

theorem repl_mul_blk (k : ι) (α : κ) (F : (ι → κ) → (ι → κ) → Matrix (Fin d) (Fin d) ℂ) :
    repl d k α * blk F = blk fun x z => F (Function.update x k α) z := by
  rw [repl, blk_mul]
  congr 1
  funext x z
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem repl_mul_colb (k : ι) (α : κ) (Y : (ι → κ) → Matrix (Fin d) Unit ℂ) :
    repl d k α * colb Y = colb fun x => Y (Function.update x k α) := by
  rw [repl, blk_mul_colb]
  congr 1
  funext x
  have h : ∀ y : ι → κ, (if y = Function.update x k α then (1 : Matrix (Fin d) (Fin d) ℂ) else 0) * Y y
      = if y = Function.update x k α then Y y else 0 := by
    intro y
    by_cases h : y = Function.update x k α
    · rw [if_pos h, if_pos h, Matrix.one_mul]
    · rw [if_neg h, if_neg h, Matrix.zero_mul]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_ite_eq' Finset.univ (Function.update x k α) Y,
    if_pos (Finset.mem_univ _)]

theorem blk_mul_repl_star (k : ι) (α : κ) (F : (ι → κ) → (ι → κ) → Matrix (Fin d) (Fin d) ℂ) :
    blk F * (repl d k α)ᴴ = blk fun x z => F x (Function.update z k α) := by
  have h : blk F * (repl d k α)ᴴ = (repl d k α * (blk F)ᴴ)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h, blk_star, repl_mul_blk, blk_star]
  simp only [conjTranspose_conjTranspose]

theorem row_diff (k : ι) (α : κ) (F : (ι → κ) → (ι → κ) → Matrix (Fin d) (Fin d) ℂ) :
    (blk F)ᴴ * ((repl d k α)ᴴ * repl d k α) * blk F - (blk F)ᴴ * blk F
      = blk fun z w => ∑ x, (chi α k x : ℂ) • ((F x z)ᴴ * F x w) := by
  have h : (blk F)ᴴ * ((repl d k α)ᴴ * repl d k α) * blk F = (repl d k α * blk F)ᴴ * (repl d k α * blk F) := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h, repl_mul_blk, blk_star, blk_star, blk_mul, blk_mul, blk_sub]
  congr 1
  funext z w
  exact sum_update_sub k α fun x => (F x z)ᴴ * F x w

theorem col_diff (k : ι) (α : κ) (F : (ι → κ) → (ι → κ) → Matrix (Fin d) (Fin d) ℂ) :
    blk F * ((repl d k α)ᴴ * repl d k α) * (blk F)ᴴ - blk F * (blk F)ᴴ
      = blk fun x y => ∑ z, (chi α k z : ℂ) • (F x z * (F y z)ᴴ) := by
  have h : blk F * ((repl d k α)ᴴ * repl d k α) * (blk F)ᴴ
      = blk F * (repl d k α)ᴴ * (blk F * (repl d k α)ᴴ)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h, blk_mul_repl_star, blk_star, blk_star, blk_mul, blk_mul, blk_sub]
  congr 1
  funext x y
  exact sum_update_sub k α fun z => F x z * (F y z)ᴴ

/-- Bessel's inequality for blocks. -/
theorem bessel_blk [Nonempty κ] (α : κ) {Φ : (ι → κ) → (ι → κ) → (ι → κ) → Matrix (Fin d) (Fin d) ℂ} {C : ℝ}
    (h : ∀ x z w, fsq (Φ x z w) ≤ C) :
    ∑ k, fsq (blk fun z w => ∑ x, (chi α k x : ℂ) • Φ x z w)
      ≤ (Fintype.card (ι → κ) : ℝ) * (Fintype.card κ : ℝ) * ((Fintype.card (ι → κ) : ℝ) ^ 3 * C) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (((ι → κ) × Fin d) × ((ι → κ) × Fin d)) (ι → κ) ℂ,
      ∀ p x, M p x = Φ x p.1.1 p.2.1 p.1.2 p.2.2 := ⟨fun p x => Φ x p.1.1 p.2.1 p.1.2 p.2.2, fun _ _ => rfl⟩
  have h1 : ∀ k, fsq (blk fun z w => ∑ x, (chi α k x : ℂ) • Φ x z w)
      = ∑ p, ‖∑ x, (chi α k x : ℂ) * M p x‖ ^ 2 := by
    intro k
    rw [fsq, Fintype.sum_prod_type (fun p : ((ι → κ) × Fin d) × ((ι → κ) × Fin d) =>
      ‖∑ x, (chi α k x : ℂ) * M p x‖ ^ 2)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h2 : blk (fun z w => ∑ x, (chi α k x : ℂ) • Φ x z w) a b = ∑ x, (chi α k x : ℂ) * M (a, b) x := by
      show (∑ x, (chi α k x : ℂ) • Φ x a.1 b.1) a.2 b.2 = _
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, hM]
    rw [h2]
  have h3 : fsq M ≤ (Fintype.card (ι → κ) : ℝ) ^ 3 * C := by
    have h4 : fsq M = ∑ x, fsq (blk (Φ x)) := by
      rw [fsq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, fsq]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [hM]
        rfl
    have h5 : ∀ x, fsq (blk (Φ x)) ≤ (Fintype.card (ι → κ) : ℝ) * ((Fintype.card (ι → κ) : ℝ) * C) := by
      intro x
      rw [fsq_blk]
      refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => h x z w).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h4]
    refine (Finset.sum_le_sum fun x _ => h5 x).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun k _ => h1 k]
  exact (bessel_chi α M).trans (mul_le_mul_of_nonneg_left h3 (by positivity))

theorem fsq_repl_mul_colb_le (k : ι) (α : κ) (Y : (ι → κ) → Matrix (Fin d) Unit ℂ) :
    fsq (repl d k α * colb Y) ≤ (Fintype.card κ : ℝ) ^ 2 * ∑ x, fsq (Y x) := by
  haveI : Nonempty κ := ⟨α⟩
  have hq : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card κ)
  rw [repl_mul_colb, fsq_colb, sum_update k α fun x => fsq (Y x), nsmul_eq_mul]
  have h1 : ∑ x : ι → κ, (if x k = α then fsq (Y x) else 0) ≤ ∑ x, fsq (Y x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h : x k = α
    · rw [if_pos h]
    · rw [if_neg h]
      exact fsq_nonneg _
  have h2 : (Fintype.card κ : ℝ) ≤ (Fintype.card κ : ℝ) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left (by linarith) hq
  exact mul_le_mul h2 h1 (Finset.sum_nonneg fun x _ => by
    by_cases h : x k = α
    · rw [if_pos h]
      exact fsq_nonneg _
    · rw [if_neg h]) (sq_nonneg _)

end Repl

/-! ### The matrices of the imitation -/

section Imitation

variable {G : Type*} [Group G] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : ℕ}

/-- The element of the power that belongs to a tuple from the list. -/
def tup (elt : κ → G) (x : ι → κ) : ι → G := fun k => elt (x k)

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem tup_update (elt : κ → G) (k : ι) {α β α' β' : κ} (h : (elt α)⁻¹ * elt β = (elt α')⁻¹ * elt β') (x z : ι → κ) :
    (tup elt (Function.update x k α))⁻¹ * tup elt (Function.update z k β)
      = (tup elt (Function.update x k α'))⁻¹ * tup elt (Function.update z k β') := by
  funext l
  show (elt (Function.update x k α l))⁻¹ * elt (Function.update z k β l)
    = (elt (Function.update x k α' l))⁻¹ * elt (Function.update z k β' l)
  by_cases hl : l = k
  · subst hl
    simp only [Function.update_self]
    exact h
  · simp only [Function.update_of_ne hl]

variable (v : (ι → G) → Matrix (Fin d) (Fin d) ℂ) (elt : κ → G)

/-- The block at `(x, z)` of the matrix of the imitation. -/
def uBlock (x z : ι → κ) : Matrix (Fin d) (Fin d) ℂ :=
  (((Fintype.card (ι → κ) : ℝ)⁻¹ : ℝ) : ℂ) • v ((tup elt x)⁻¹ * tup elt z)

/-- The matrix of the imitation. -/
def uMat : Matrix ((ι → κ) × Fin d) ((ι → κ) × Fin d) ℂ := blk (uBlock v elt)

/-- One column of blocks. -/
def vMat (z₀ : ι → κ) : Matrix ((ι → κ) × Fin d) ((ι → κ) × Fin d) ℂ :=
  blk fun x z => if z = z₀ then (((√(Fintype.card (ι → κ) : ℝ))⁻¹ : ℝ) : ℂ) • v (tup elt x)⁻¹ else 0

/-- The mean of the products `v (x⁻¹)* v (x⁻¹ z)`. -/
def bMean (z : ι → κ) : Matrix (Fin d) (Fin d) ℂ :=
  (((Fintype.card (ι → κ) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ x : ι → κ, (v (tup elt x)⁻¹)ᴴ * v ((tup elt x)⁻¹ * tup elt z)

/-- Moving the coordinate `k` on both sides by the same element of `G` changes nothing. -/
theorem shift_blk (k : ι) {α β α' β' : κ} (h : (elt α)⁻¹ * elt β = (elt α')⁻¹ * elt β') :
    repl d k α * uMat v elt * (repl d k β)ᴴ = repl d k α' * uMat v elt * (repl d k β')ᴴ := by
  rw [uMat, repl_mul_blk, repl_mul_blk, blk_mul_repl_star, blk_mul_repl_star]
  congr 1
  funext x z
  rw [uBlock, uBlock, tup_update elt k h]

section Nonempty

variable [Nonempty κ]

omit [DecidableEq κ] in
theorem card_tuples_pos : (0 : ℝ) < Fintype.card (ι → κ) := Nat.cast_pos.2 Fintype.card_pos

variable {v} (hv : ∀ x, v x ∈ unitaryGroup (Fin d) ℂ)

include hv

omit [DecidableEq κ] [Nonempty κ] in
theorem fsq_uBlock (x z : ι → κ) : fsq (uBlock v elt x z) = ((Fintype.card (ι → κ) : ℝ)⁻¹) ^ 2 * d := by
  rw [uBlock, fsq_real_smul, fsq_of_unitary (mem_unitaryGroup_iff'.1 (hv _))]

omit [DecidableEq κ] in
theorem fsq_uMat : fsq (uMat v elt) = d := by
  have hw := card_tuples_pos (ι := ι) (κ := κ)
  rw [uMat, fsq_blk]
  simp only [fsq_uBlock elt hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← sq, ← mul_pow, mul_inv_cancel₀ hw.ne', one_pow, one_mul]

omit [DecidableEq κ] in
theorem fsq_uMat_mul_colb_le (Y : (ι → κ) → Matrix (Fin d) Unit ℂ) :
    fsq (uMat v elt * colb Y) ≤ 1 ^ 2 * ∑ x, fsq (Y x) := by
  have hw := card_tuples_pos (ι := ι) (κ := κ)
  obtain ⟨w, hw'⟩ : ∃ w : ℝ, w = Fintype.card (ι → κ) := ⟨_, rfl⟩
  have h1 : ∀ x z, fsq (uBlock v elt x z * Y z) = w⁻¹ ^ 2 * fsq (Y z) := by
    intro x z
    rw [uBlock, Matrix.smul_mul, fsq_real_smul, fsq_iso_mul (mem_unitaryGroup_iff'.1 (hv _)), hw']
  have h2 : ∀ x, fsq (∑ z, uBlock v elt x z * Y z) ≤ w * (w⁻¹ ^ 2 * ∑ z, fsq (Y z)) := by
    intro x
    refine (fsq_sum_le _).trans_eq ?_
    rw [Finset.sum_congr rfl fun z _ => h1 x z, ← Finset.mul_sum, hw']
  rw [uMat, blk_mul_colb, fsq_colb]
  refine (Finset.sum_le_sum fun x _ => h2 x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hw']
  rw [← hw'] at hw
  calc w * (w * (w⁻¹ ^ 2 * ∑ z, fsq (Y z))) = (w * w⁻¹) ^ 2 * ∑ z, fsq (Y z) := by ring
    _ = 1 ^ 2 * ∑ z, fsq (Y z) := by rw [mul_inv_cancel₀ hw.ne']

theorem fsq_vMat (z₀ : ι → κ) : fsq (vMat v elt z₀) = d := by
  have hw := card_tuples_pos (ι := ι) (κ := κ)
  have h1 : ∀ x : ι → κ, ∑ z, fsq (if z = z₀ then (((√(Fintype.card (ι → κ) : ℝ))⁻¹ : ℝ) : ℂ) • v (tup elt x)⁻¹ else 0)
      = (Fintype.card (ι → κ) : ℝ)⁻¹ * d := by
    intro x
    have h2 : ∀ z ∈ Finset.univ, z ≠ z₀ →
        fsq (if z = z₀ then (((√(Fintype.card (ι → κ) : ℝ))⁻¹ : ℝ) : ℂ) • v (tup elt x)⁻¹ else 0) = 0 := by
      intro z _ hz
      rw [if_neg hz, fsq_zero]
    rw [Finset.sum_eq_single_of_mem z₀ (Finset.mem_univ z₀) h2, if_pos rfl, fsq_real_smul,
      fsq_of_unitary (mem_unitaryGroup_iff'.1 (hv _)), inv_pow, Real.sq_sqrt hw.le]
  rw [vMat, fsq_blk, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]

theorem fsq_vMat_mul_colb_le (z₀ : ι → κ) (Y : (ι → κ) → Matrix (Fin d) Unit ℂ) :
    fsq (vMat v elt z₀ * colb Y) ≤ 1 ^ 2 * ∑ x, fsq (Y x) := by
  have hw := card_tuples_pos (ι := ι) (κ := κ)
  have h1 : ∀ x : ι → κ, fsq (∑ z, (if z = z₀ then (((√(Fintype.card (ι → κ) : ℝ))⁻¹ : ℝ) : ℂ) • v (tup elt x)⁻¹
      else 0) * Y z) = (Fintype.card (ι → κ) : ℝ)⁻¹ * fsq (Y z₀) := by
    intro x
    have h2 : ∀ z ∈ Finset.univ, z ≠ z₀ → (if z = z₀ then
        (((√(Fintype.card (ι → κ) : ℝ))⁻¹ : ℝ) : ℂ) • v (tup elt x)⁻¹ else 0) * Y z = 0 := by
      intro z _ hz
      rw [if_neg hz, Matrix.zero_mul]
    rw [Finset.sum_eq_single_of_mem z₀ (Finset.mem_univ z₀) h2, if_pos rfl, Matrix.smul_mul, fsq_real_smul,
      fsq_iso_mul (mem_unitaryGroup_iff'.1 (hv _)), inv_pow, Real.sq_sqrt hw.le]
  rw [vMat, blk_mul_colb, fsq_colb, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_pow]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun x => fsq (Y x)) (fun x _ => fsq_nonneg _)
    (Finset.mem_univ z₀)) zero_le_one

/-- One coordinate is hardly felt in `uMat* uMat`. -/
theorem sum_row_le (α : κ) : ∑ k, fsq ((uMat v elt)ᴴ * ((repl d k α)ᴴ * repl d k α) * uMat v elt
    - (uMat v elt)ᴴ * uMat v elt) ≤ (Fintype.card κ : ℝ) * d := by
  have hw := card_tuples_pos (ι := ι) (κ := κ)
  have h1 : ∀ x z y : ι → κ, fsq ((uBlock v elt x z)ᴴ * uBlock v elt x y)
      ≤ ((Fintype.card (ι → κ) : ℝ)⁻¹) ^ 2 * (((Fintype.card (ι → κ) : ℝ)⁻¹) ^ 2 * d) := by
    intro x z y
    have h2 : (uBlock v elt x z)ᴴ = (((Fintype.card (ι → κ) : ℝ)⁻¹ : ℝ) : ℂ) • (v ((tup elt x)⁻¹ * tup elt z))ᴴ := by
      rw [uBlock, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    have h3 : ((v ((tup elt x)⁻¹ * tup elt z))ᴴ)ᴴ * (v ((tup elt x)⁻¹ * tup elt z))ᴴ = 1 := by
      rw [conjTranspose_conjTranspose]
      exact mem_unitaryGroup_iff.1 (hv _)
    rw [h2, Matrix.smul_mul, fsq_real_smul, fsq_iso_mul h3, fsq_uBlock elt hv]
  have h4 := bessel_blk α h1
  simp only [uMat, row_diff]
  refine h4.trans_eq ?_
  obtain ⟨w, hw'⟩ : ∃ w : ℝ, w = Fintype.card (ι → κ) := ⟨_, rfl⟩
  rw [← hw'] at hw ⊢
  calc w * (Fintype.card κ : ℝ) * (w ^ 3 * (w⁻¹ ^ 2 * (w⁻¹ ^ 2 * d)))
      = (w * w⁻¹) ^ 4 * ((Fintype.card κ : ℝ) * d) := by ring
    _ = (Fintype.card κ : ℝ) * d := by rw [mul_inv_cancel₀ hw.ne', one_pow, one_mul]

/-- One coordinate is hardly felt in `uMat uMat*`. -/
theorem sum_col_le (α : κ) : ∑ k, fsq (uMat v elt * ((repl d k α)ᴴ * repl d k α) * (uMat v elt)ᴴ
    - uMat v elt * (uMat v elt)ᴴ) ≤ (Fintype.card κ : ℝ) * d := by
  have hw := card_tuples_pos (ι := ι) (κ := κ)
  have h1 : ∀ z x y : ι → κ, fsq (uBlock v elt x z * (uBlock v elt y z)ᴴ)
      ≤ ((Fintype.card (ι → κ) : ℝ)⁻¹) ^ 2 * (((Fintype.card (ι → κ) : ℝ)⁻¹) ^ 2 * d) := by
    intro z x y
    have h2 : uBlock v elt x z
        = (((Fintype.card (ι → κ) : ℝ)⁻¹ : ℝ) : ℂ) • v ((tup elt x)⁻¹ * tup elt z) := rfl
    rw [h2, Matrix.smul_mul, fsq_real_smul, fsq_iso_mul (mem_unitaryGroup_iff'.1 (hv _)), fsq_conjTranspose,
      fsq_uBlock elt hv]
  have h4 := bessel_blk α h1
  simp only [uMat, col_diff]
  refine h4.trans_eq ?_
  obtain ⟨w, hw'⟩ : ∃ w : ℝ, w = Fintype.card (ι → κ) := ⟨_, rfl⟩
  rw [← hw'] at hw ⊢
  calc w * (Fintype.card κ : ℝ) * (w ^ 3 * (w⁻¹ ^ 2 * (w⁻¹ ^ 2 * d)))
      = (w * w⁻¹) ^ 4 * ((Fintype.card κ : ℝ) * d) := by ring
    _ = (Fintype.card κ : ℝ) * d := by rw [mul_inv_cancel₀ hw.ne', one_pow, one_mul]

/-! ### Replacing a coordinate makes a difference -/

omit [Nonempty κ] hv in
theorem uMat_star_mul_vMat (z₀ : ι → κ) : (uMat v elt)ᴴ * vMat v elt z₀
    = blk fun z y => if y = z₀ then (((√(Fintype.card (ι → κ) : ℝ))⁻¹ : ℝ) : ℂ) • (bMean v elt z)ᴴ else 0 := by
  rw [uMat, vMat, blk_star, blk_mul]
  congr 1
  funext z y
  by_cases h : y = z₀
  · simp only [if_pos h]
    rw [bMean, conjTranspose_smul, conjTranspose_sum, Complex.star_def, Complex.conj_ofReal, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [uBlock, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      conjTranspose_mul, conjTranspose_conjTranspose, mul_comm]
  · simp only [if_neg h, Matrix.mul_zero, Finset.sum_const_zero]

omit hv in
theorem fsq_moved (z₀ : ι → κ) (k : ι) (γ o : κ) :
    fsq ((repl d k γ - repl d k o) * ((uMat v elt)ᴴ * vMat v elt z₀)) = (Fintype.card (ι → κ) : ℝ)⁻¹
      * ∑ z, fsq (bMean v elt (Function.update z k γ) - bMean v elt (Function.update z k o)) := by
  have hw := card_tuples_pos (ι := ι) (κ := κ)
  rw [uMat_star_mul_vMat, Matrix.sub_mul, repl_mul_blk, repl_mul_blk, blk_sub, fsq_blk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h2 : ∀ y ∈ Finset.univ, y ≠ z₀ →
      fsq ((if y = z₀ then (((√(Fintype.card (ι → κ) : ℝ))⁻¹ : ℝ) : ℂ) • (bMean v elt (Function.update z k γ))ᴴ else 0)
        - if y = z₀ then (((√(Fintype.card (ι → κ) : ℝ))⁻¹ : ℝ) : ℂ) • (bMean v elt (Function.update z k o))ᴴ else 0)
      = 0 := by
    intro y _ hy
    rw [if_neg hy, if_neg hy, sub_self, fsq_zero]
  rw [Finset.sum_eq_single_of_mem z₀ (Finset.mem_univ z₀) h2, if_pos rfl, if_pos rfl, ← smul_sub, fsq_real_smul,
    ← conjTranspose_sub, fsq_conjTranspose, inv_pow, Real.sq_sqrt hw.le]

omit [DecidableEq κ] in
theorem fsq_bMean_le (z : ι → κ) : fsq (bMean v elt z) ≤ d := by
  have hw := card_tuples_pos (ι := ι) (κ := κ)
  obtain ⟨w, hw'⟩ : ∃ w : ℝ, w = Fintype.card (ι → κ) := ⟨_, rfl⟩
  have h1 : ∀ x : ι → κ, fsq ((v (tup elt x)⁻¹)ᴴ * v ((tup elt x)⁻¹ * tup elt z)) = d := by
    intro x
    have h3 : ((v (tup elt x)⁻¹)ᴴ)ᴴ * (v (tup elt x)⁻¹)ᴴ = 1 := by
      rw [conjTranspose_conjTranspose]
      exact mem_unitaryGroup_iff.1 (hv _)
    rw [fsq_iso_mul h3, fsq_of_unitary (mem_unitaryGroup_iff'.1 (hv _))]
  rw [bMean, fsq_real_smul]
  refine (mul_le_mul_of_nonneg_left (fsq_sum_le _) (sq_nonneg _)).trans_eq ?_
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hw']
  rw [← hw'] at hw
  calc w⁻¹ ^ 2 * (w * (w * (d : ℝ))) = (w * w⁻¹) ^ 2 * (d : ℝ) := by ring
    _ = (d : ℝ) := by rw [mul_inv_cancel₀ hw.ne', one_pow, one_mul]

/-- **Replacing a coordinate makes a difference.**  Here `δ` measures how well `v` respects products and `t` bounds its
inner products at different points. -/
theorem moved_ge [Nonempty ι] (hd : 0 < d) {δ t l ω : ℝ} (ht : 0 ≤ t) (hl : 0 < l) (hω : 0 < ω) {o γ : κ}
    (hγ : elt γ ≠ elt o) (z₀ : ι → κ)
    (h1 : ∀ x z : ι → κ, δ * d ≤ ip (v (tup elt x)⁻¹ * v (tup elt z)) (v ((tup elt x)⁻¹ * tup elt z)))
    (h2 : ∀ y z : ι → κ, tup elt y ≠ tup elt z → ip (v (tup elt y)) (v (tup elt z)) ≤ t * d)
    (h3 : ∀ x y z : ι → κ, tup elt y ≠ tup elt z →
      ip (v ((tup elt x)⁻¹ * tup elt y)) (v ((tup elt x)⁻¹ * tup elt z)) ≤ t * d)
    (hbig : t + 2 * l + ω / 2 + (Fintype.card κ : ℝ) / Fintype.card ι * (t + Fintype.card κ + (2 * ω)⁻¹) < δ) :
    l ^ 2 * (Fintype.card ι * d) ≤ ∑ k : ι, fsq ((repl d k γ - repl d k o) * ((uMat v elt)ᴴ * vMat v elt z₀)) := by
  have hw := card_tuples_pos (ι := ι) (κ := κ)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  by_contra hcon
  refine absurd hbig (not_lt.2 ?_)
  have hU : ∀ x, fsq (v x) = d := fun x => fsq_of_unitary (mem_unitaryGroup_iff'.1 (hv x))
  -- different replacements give different elements
  have hne : ∀ (z : ι → κ) (k m : ι), z k = o → z m = o → k ≠ m →
      tup elt (Function.update z k γ) ≠ tup elt (Function.update z m γ) := by
    intro z k m hk _ hkm h
    have h4 : elt (Function.update z k γ k) = elt (Function.update z m γ k) := congrFun h k
    rw [Function.update_self, Function.update_of_ne hkm, hk] at h4
    exact hγ h4
  obtain ⟨w, hw'⟩ : ∃ w : ℝ, w = Fintype.card (ι → κ) := ⟨_, rfl⟩
  refine average_bound (u := fun z => v (tup elt z)) (B := bMean v elt) hd' ht hl hω o γ (fun z => (hU _).le)
    (fsq_bMean_le elt hv) (fun z => ?_) (fun z => ?_) (fun z => ?_) ?_
  · -- `v` and its mean are close
    have h4 : ip (v (tup elt z)) (bMean v elt z) = (Fintype.card (ι → κ) : ℝ)⁻¹
        * ∑ x : ι → κ, ip (v (tup elt x)⁻¹ * v (tup elt z)) (v ((tup elt x)⁻¹ * tup elt z)) := by
      rw [bMean, ip_smul_right, ip_sum_right]
      congr 1
      exact Finset.sum_congr rfl fun x _ => (ip_mul_left _ _ _).symm
    have h5 : (Fintype.card (ι → κ) : ℝ) * (δ * d)
        ≤ ∑ x : ι → κ, ip (v (tup elt x)⁻¹ * v (tup elt z)) (v ((tup elt x)⁻¹ * tup elt z)) := by
      have h6 := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (ι → κ))) => h1 x z
      rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h6
    show δ * d ≤ ip (v (tup elt z)) (bMean v elt z)
    rw [h4, ← div_eq_inv_mul, le_div_iff₀ hw, mul_comm]
    exact h5
  · -- the sum of the values of `v` at the moved points
    rw [moved, cnt]
    exact fsq_sum_ite_le hd'.le ht (fun k => z k = o) (fun k _ => (hU _).le) fun k m hk hm hkm =>
      h2 _ _ (hne z k m hk hm hkm)
  · -- the same for the mean
    have h4 : moved o γ (bMean v elt) z = (((Fintype.card (ι → κ) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ x : ι → κ,
        (v (tup elt x)⁻¹)ᴴ * ∑ k, if z k = o then v ((tup elt x)⁻¹ * tup elt (Function.update z k γ)) else 0 := by
      have h5 : ∀ k, (if z k = o then bMean v elt (Function.update z k γ) else 0)
          = (((Fintype.card (ι → κ) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ x : ι → κ, (v (tup elt x)⁻¹)ᴴ
            * if z k = o then v ((tup elt x)⁻¹ * tup elt (Function.update z k γ)) else 0 := by
        intro k
        by_cases hk : z k = o
        · simp only [if_pos hk]
          rfl
        · simp only [if_neg hk, Matrix.mul_zero, Finset.sum_const_zero, smul_zero]
      rw [moved, Finset.sum_congr rfl fun k _ => h5 k, ← Finset.smul_sum, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun x _ => (Matrix.mul_sum _ _ _).symm
    have h6 : ∀ x : ι → κ, fsq ((v (tup elt x)⁻¹)ᴴ * ∑ k, if z k = o then
        v ((tup elt x)⁻¹ * tup elt (Function.update z k γ)) else 0) ≤ (cnt o z + t * cnt o z ^ 2) * d := by
      intro x
      have h7 : ((v (tup elt x)⁻¹)ᴴ)ᴴ * (v (tup elt x)⁻¹)ᴴ = 1 := by
        rw [conjTranspose_conjTranspose]
        exact mem_unitaryGroup_iff.1 (hv _)
      rw [fsq_iso_mul h7, cnt]
      exact fsq_sum_ite_le hd'.le ht (fun k => z k = o) (fun k _ => (hU _).le) fun k m hk hm hkm =>
        h3 x _ _ (hne z k m hk hm hkm)
    rw [h4, fsq_real_smul]
    refine (mul_le_mul_of_nonneg_left ((fsq_sum_le _).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => h6 x) hw.le)) (sq_nonneg _)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hw']
    rw [← hw'] at hw
    calc w⁻¹ ^ 2 * (w * (w * ((cnt o z + t * cnt o z ^ 2) * d)))
        = (w * w⁻¹) ^ 2 * ((cnt o z + t * cnt o z ^ 2) * d) := by ring
      _ = (cnt o z + t * cnt o z ^ 2) * d := by rw [mul_inv_cancel₀ hw.ne', one_pow, one_mul]
  · -- the difference is small
    have h4 := (not_le.1 hcon).le
    simp only [fsq_moved] at h4
    rw [← Finset.mul_sum, ← div_eq_inv_mul, div_le_iff₀ hw] at h4
    refine h4.trans_eq ?_
    ring

end Nonempty

end Imitation

end

end GroupApproximation.PerfectOrGuessing
