import GroupApproximation.TwoTapes.Hotel.Notice
import GroupApproximation.TwoTapes.Lipschitz
import Mathlib.Analysis.Matrix.PosDef

/-!
# Small changes of a list change the score little: a proof without derivatives

This is property (d) of the score with the proof of Detail D in version 14 of the paper `notes/short-proof/lamps.tex`:
`|m_X(Z) - m_X(Z')| ≤ 6 √|Z - Z'|` for two lists of norm at most `1` (`abs_sc_sub_le`).  As in `Notice.lean`,
`sc v a (cov Z)` is `d` times the score of the text, because the norms of matrices inside `sc` are plain.

`sc_lip'` in `Notice.lean` is a stronger bound, `2 |Z - Z'|`, with another proof: many short steps from `Z` to `Z'`.
Here there is only one step.  The best rules `B` for `Z` are used for `Z'` as well, but switched off in all directions
in which they react strongly.

* `stack`: the errors of all rules together are the entries of one matrix `T`, and `|T M|²` is the error on `M`;
* `along`: the squared length of the part of `M` in the direction of one eigenvector of `Tᴴ T`;
* `calm`, `wild`: the directions in which `T` multiplies squared lengths by at most `1/δ`, and the others; `filt U c`
  keeps the calm ones or the wild ones;
* `score_le_of_near`: the bound for matrices of any shape, with `ν = 2 √δ + δ`;
* `abs_sc_sub_le`: property (d).

`Thirteen.paperGroup_theorem_as_in_text` in `PaperWeigh.lean` uses this file.  `Thirteen.paperGroup_theorem` does
not: its proof follows version 13 of the paper.
-/

namespace GroupApproximation.TwoTapes.Hotel

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

section general

variable {k h n ι : Type*} [Fintype k] [Fintype h] [Fintype n] [Fintype ι]

theorem fsq_le_sq_of_len {M : Matrix k h ℂ} {r : ℝ} (hM : len M ≤ r) : fsq M ≤ r ^ 2 :=
  (Real.sq_sqrt (fsq_nonneg M)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hM 2)

theorem len_le_of_fsq {M : Matrix k h ℂ} {r : ℝ} (hr : 0 ≤ r) (hM : fsq M ≤ r ^ 2) : len M ≤ r :=
  Real.sqrt_le_iff.2 ⟨hr, hM⟩

theorem eq_zero_of_fsq {M : Matrix k h ℂ} (hM : fsq M = 0) : M = 0 := by
  ext i j
  have h1 : ‖M i j‖ ^ 2 ≤ fsq M :=
    (Finset.single_le_sum (f := fun q => ‖M i q‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun p => ∑ q, ‖M p q‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [hM] at h1
  have h2 : ‖M i j‖ = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h1 (sq_nonneg _))
  exact norm_eq_zero.1 h2

/-! ### All rules in one matrix -/

/-- Several matrices, one below the other. -/
def stack (A : ι → Matrix k h ℂ) : Matrix (ι × k) h ℂ := Matrix.of fun p q => A p.1 p.2 q

theorem fsq_stack (A : ι → Matrix k h ℂ) : fsq (stack A) = ∑ i, fsq (A i) := by
  rw [fsq, Fintype.sum_prod_type]
  rfl

theorem stack_mul (A : ι → Matrix k h ℂ) (M : Matrix h n ℂ) : stack A * M = stack fun i => A i * M := by
  ext p j
  simp only [stack, Matrix.mul_apply, Matrix.of_apply]

theorem stack_sub (A B : ι → Matrix k h ℂ) : stack A - stack B = stack fun i => A i - B i := by
  ext p j
  rfl

theorem stack_iso [DecidableEq h] {R : ι → Matrix k h ℂ} (hR : ∑ i, (R i)ᴴ * R i = 1) :
    (stack R)ᴴ * stack R = 1 := by
  rw [← hR]
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  rfl

/-- The cost of the rules `G` on the list `Z`: the error, and the price of the rules. -/
theorem sum_rcost (R G : ι → Matrix k h ℂ) (a : ι → ℝ) (Z : Matrix h n ℂ) :
    ∑ i, rcost (R i) (Z * Zᴴ) (a i) (G i) = fsq ((stack R - stack G) * Z) + ∑ i, a i * fsq (G i) := by
  rw [stack_sub, stack_mul, fsq_stack, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [rcost, quad_eq_fsq]

/-! ### Calm and wild directions -/

/-- The squared length of the part of `M` in the direction of column `p` of `U`. -/
def along (U : Matrix h h ℂ) (M : Matrix h n ℂ) (p : h) : ℝ := ∑ j, ‖(Uᴴ * M) p j‖ ^ 2

theorem along_nonneg (U : Matrix h h ℂ) (M : Matrix h n ℂ) (p : h) : 0 ≤ along U M p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

variable [DecidableEq h]

/-- The map that multiplies column `p` of the unitary matrix `U` by `c p`. -/
def filt (U : Matrix h h ℂ) (c : h → ℂ) : Matrix h h ℂ := U * diagonal c * Uᴴ

/-- `1` in the calm directions, `0` in the wild ones. -/
def calm (δ : ℝ) (l : h → ℝ) (p : h) : ℂ := if δ * l p ≤ 1 then 1 else 0

/-- `0` in the calm directions, `1` in the wild ones. -/
def wild (δ : ℝ) (l : h → ℝ) (p : h) : ℂ := if δ * l p ≤ 1 then 0 else 1

theorem calm_sq (δ : ℝ) (l : h → ℝ) (p : h) : ‖calm δ l p‖ ^ 2 = if δ * l p ≤ 1 then 1 else 0 := by
  unfold calm
  split_ifs <;> simp

theorem wild_sq (δ : ℝ) (l : h → ℝ) (p : h) : ‖wild δ l p‖ ^ 2 = if δ * l p ≤ 1 then 0 else 1 := by
  unfold wild
  split_ifs <;> simp

theorem calm_le (δ : ℝ) (l : h → ℝ) (p : h) : ‖calm δ l p‖ ≤ 1 := by
  unfold calm
  split_ifs <;> simp

theorem filt_calm_add {U : Matrix h h ℂ} (hU : U * Uᴴ = 1) (δ : ℝ) (l : h → ℝ) :
    filt U (calm δ l) + filt U (wild δ l) = 1 := by
  have e : (fun p => calm δ l p + wild δ l p) = fun _ => (1 : ℂ) := funext fun p => by
    unfold calm wild
    split_ifs <;> simp
  rw [filt, filt, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add, e, diagonal_one, Matrix.mul_one, hU]

theorem fsq_eq_along {U : Matrix h h ℂ} (hU : U * Uᴴ = 1) (M : Matrix h n ℂ) :
    fsq M = ∑ p, along U M p := by
  have h1 : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose, hU]
  exact (fsq_iso_mul h1 M).symm

theorem along_filt {U : Matrix h h ℂ} (hU : Uᴴ * U = 1) (c : h → ℂ) (M : Matrix h n ℂ) (p : h) :
    along U (filt U c * M) p = ‖c p‖ ^ 2 * along U M p := by
  have e : Uᴴ * (filt U c * M) = diagonal c * (Uᴴ * M) := by
    simp only [filt, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [along, along, e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [diagonal_mul, norm_mul, mul_pow]

/-- Switching rules off in some directions does not make them larger. -/
theorem fsq_mul_filt_le {U : Matrix h h ℂ} (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) {c : h → ℂ} (hc : ∀ p, ‖c p‖ ≤ 1)
    (F : Matrix k h ℂ) : fsq (F * filt U c) ≤ fsq F := by
  have h1 : Uᴴ * Uᴴᴴ = 1 := by rw [conjTranspose_conjTranspose, hU']
  have e : F * filt U c = F * U * diagonal c * Uᴴ := by simp only [filt, Matrix.mul_assoc]
  rw [e, fsq_mul_coiso h1, ← fsq_mul_coiso hU F]
  show ∑ i, ∑ p, ‖(F * U * diagonal c) i p‖ ^ 2 ≤ ∑ i, ∑ p, ‖(F * U) i p‖ ^ 2
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => ?_
  rw [mul_diagonal, norm_mul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_of_le_one_right (norm_nonneg _) (hc p)) 2

/-- The directions: orthonormal eigenvectors of `Tᴴ T`, as the columns of `U`. -/
theorem exists_directions (T : Matrix k h ℂ) : ∃ (U : Matrix h h ℂ) (l : h → ℝ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
    (∀ p, 0 ≤ l p) ∧ Tᴴ * T = U * diagonal (fun p => (l p : ℂ)) * Uᴴ := by
  have hpos : (Tᴴ * T).PosSemidef := posSemidef_conjTranspose_mul_self T
  have hU := hpos.isHermitian.eigenvectorUnitary.2
  exact ⟨hpos.isHermitian.eigenvectorUnitary, hpos.isHermitian.eigenvalues, mem_unitaryGroup_iff.1 hU,
    mem_unitaryGroup_iff'.1 hU, fun p => hpos.eigenvalues_nonneg p, hpos.isHermitian.spectral_theorem⟩

section bounds

variable {T : Matrix k h ℂ} {U : Matrix h h ℂ} {l : h → ℝ}

theorem fsq_mul_eq_along (hT : Tᴴ * T = U * diagonal (fun p => (l p : ℂ)) * Uᴴ) (M : Matrix h n ℂ) :
    fsq (T * M) = ∑ p, l p * along U M p := by
  have key : ∀ (z : ℂ) (r : ℝ), (star z * ((r : ℂ) * z)).re = r * ‖z‖ ^ 2 := by
    intro z r
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have e : fsq (T * M) = ip (Uᴴ * M) (diagonal (fun p => (l p : ℂ)) * (Uᴴ * M)) := by
    rw [fsq_eq_ip, ip_mul_left T, ip_mul_left Uᴴ, conjTranspose_conjTranspose, ← Matrix.mul_assoc Tᴴ, hT]
    simp only [Matrix.mul_assoc]
  rw [e, ip_eq_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [along, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_mul]
  exact key _ _

variable (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) (hl : ∀ p, 0 ≤ l p)
  (hT : Tᴴ * T = U * diagonal (fun p => (l p : ℂ)) * Uᴴ) {δ : ℝ} (M : Matrix h n ℂ)

include hU' hl hT in
/-- The error on the calm part is at most the whole error. -/
theorem calm_error_le : fsq (T * (filt U (calm δ l) * M)) ≤ fsq (T * M) := by
  rw [fsq_mul_eq_along hT, fsq_mul_eq_along hT]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [along_filt hU', calm_sq]
  by_cases h0 : δ * l p ≤ 1
  · rw [if_pos h0, one_mul]
  · rw [if_neg h0, zero_mul, mul_zero]
    exact mul_nonneg (hl p) (along_nonneg U M p)

include hU hU' hl hT in
/-- The wild part is short, because the rules make large errors there. -/
theorem wild_le_error (hδ : 0 < δ) : fsq (filt U (wild δ l) * M) ≤ δ * fsq (T * M) := by
  rw [fsq_eq_along hU (filt U (wild δ l) * M), fsq_mul_eq_along hT, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [along_filt hU', wild_sq]
  by_cases h0 : δ * l p ≤ 1
  · rw [if_pos h0, zero_mul]
    exact mul_nonneg hδ.le (mul_nonneg (hl p) (along_nonneg U M p))
  · rw [if_neg h0, one_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (along_nonneg U M p) (not_le.1 h0).le

include hU hU' hT in
/-- The error on the calm part is at most `1/δ` times the squared length. -/
theorem calm_error_le_fsq : δ * fsq (T * (filt U (calm δ l) * M)) ≤ fsq M := by
  rw [fsq_mul_eq_along hT, fsq_eq_along hU M, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [along_filt hU', calm_sq]
  by_cases h0 : δ * l p ≤ 1
  · rw [if_pos h0, one_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (along_nonneg U M p) h0
  · rw [if_neg h0, zero_mul, mul_zero, mul_zero]
    exact along_nonneg U M p

include hU hU' in
theorem wild_le_fsq : fsq (filt U (wild δ l) * M) ≤ fsq M := by
  rw [fsq_eq_along hU (filt U (wild δ l) * M), fsq_eq_along hU M]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [along_filt hU', wild_sq]
  by_cases h0 : δ * l p ≤ 1
  · rw [if_pos h0, zero_mul]
    exact along_nonneg U M p
  · rw [if_neg h0, one_mul]

end bounds

/-! ### The new rules -/

/-- If `Y` is within `δ s` of `X`, and `X` has length at most `s`, then the score at `Y` is at most the score at `X`
plus `(2 ν + ν²) s²` with `ν = 2 √δ + δ`. -/
theorem score_le_of_near {R : ι → Matrix k h ℂ} {a : ι → ℝ} (hR : ∑ i, (R i)ᴴ * R i = 1) (ha : ∀ i, 0 < a i)
    {X Y : Matrix h n ℂ} {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) (hX : len X ≤ s) (hXY : len (Y - X) ≤ δ * s) :
    score R a (Y * Yᴴ) ≤ score R a (X * Xᴴ) + (2 * (2 * √δ + δ) + (2 * √δ + δ) ^ 2) * s ^ 2 := by
  have hδ' : 0 ≤ √δ := Real.sqrt_nonneg δ
  have hδ2 : √δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have iso := stack_iso hR
  -- `F` are the best rules for `X`, and `T` is their error
  obtain ⟨F, hF⟩ : ∃ F : ι → Matrix k h ℂ, ∀ i, F i = rfit (R i) (X * Xᴴ) (a i) := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = stack R - stack F := ⟨_, rfl⟩
  have h1 : score R a (X * Xᴴ) = fsq (T * X) + ∑ i, a i * fsq (F i) := by
    have e : score R a (X * Xᴴ) = ∑ i, rcost (R i) (X * Xᴴ) (a i) (F i) := by
      show ∑ i, rcost (R i) (X * Xᴴ) (a i) (rfit (R i) (X * Xᴴ) (a i)) = _
      exact Finset.sum_congr rfl fun i _ => by rw [hF i]
    rw [e, hT]
    exact sum_rcost R F a X
  have hρ : len (T * X) ≤ s := by
    refine len_le_of_fsq hs ?_
    have h2 : 0 ≤ ∑ i, a i * fsq (F i) := Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (fsq_nonneg _)
    linarith [score_le_fsq hR ha X, fsq_le_sq_of_len hX]
  obtain ⟨U, l, hU, hU', hl, hTU⟩ := exists_directions T
  -- the new rules, and their error `E`
  obtain ⟨E, hE⟩ : ∃ E, E = stack R - stack fun i => F i * filt U (calm δ l) := ⟨_, rfl⟩
  have splitE : ∀ M : Matrix h n ℂ,
      E * M = T * (filt U (calm δ l) * M) + stack R * (filt U (wild δ l) * M) := by
    intro M
    have e1 : filt U (wild δ l) * M = M - filt U (calm δ l) * M := by
      rw [eq_sub_iff_add_eq, ← Matrix.add_mul, add_comm, filt_calm_add hU, Matrix.one_mul]
    rw [e1, hE, hT, ← stack_mul F (filt U (calm δ l)), Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have err : ∀ M : Matrix h n ℂ,
      len (E * M) ≤ len (T * (filt U (calm δ l) * M)) + len (filt U (wild δ l) * M) := by
    intro M
    have e1 : len (stack R * (filt U (wild δ l) * M)) = len (filt U (wild δ l) * M) := by
      rw [len, fsq_iso_mul iso, len]
    rw [splitE M, ← e1]
    exact len_add_le _ _
  -- their error on `X`
  have errX : len (E * X) ≤ len (T * X) + √δ * s := by
    refine (err X).trans (add_le_add (Real.sqrt_le_sqrt (calm_error_le hU' hl hTU X)) ?_)
    refine len_le_of_fsq (mul_nonneg hδ' hs) ?_
    rw [mul_pow, hδ2]
    exact (wild_le_error hU hU' hl hTU X hδ).trans (mul_le_mul_of_nonneg_left (fsq_le_sq_of_len hρ) hδ.le)
  -- their error on the difference
  have errD : len (E * (Y - X)) ≤ √δ * s + δ * s := by
    refine (err (Y - X)).trans (add_le_add ?_ ?_)
    · refine len_le_of_fsq (mul_nonneg hδ' hs) ?_
      rw [mul_pow, hδ2]
      refine le_of_mul_le_mul_left ?_ hδ
      calc δ * fsq (T * (filt U (calm δ l) * (Y - X))) ≤ fsq (Y - X) := calm_error_le_fsq hU hU' hTU (Y - X)
        _ ≤ (δ * s) ^ 2 := fsq_le_sq_of_len hXY
        _ = δ * (δ * s ^ 2) := by ring
    · exact (Real.sqrt_le_sqrt (wild_le_fsq hU hU' (Y - X))).trans hXY
  -- their error on `Y`
  have errY : len (E * Y) ≤ len (T * X) + (2 * √δ + δ) * s := by
    have e : E * Y = E * X + E * (Y - X) := by rw [← Matrix.mul_add, add_sub_cancel]
    rw [e]
    linarith [len_add_le (E * X) (E * (Y - X))]
  -- their cost on `Y`
  have h3 : score R a (Y * Yᴴ) ≤ fsq (E * Y) + ∑ i, a i * fsq (F i * filt U (calm δ l)) := by
    rw [hE]
    exact (score_le (posSemidef_self_mul_conjTranspose Y) ha fun i => F i * filt U (calm δ l)).trans_eq
      (sum_rcost R (fun i => F i * filt U (calm δ l)) a Y)
  have h4 : ∑ i, a i * fsq (F i * filt U (calm δ l)) ≤ ∑ i, a i * fsq (F i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (fsq_mul_filt_le hU hU' (calm_le δ l) (F i)) (ha i).le
  have h5 := fsq_le_sq_of_len errY
  have h6 : len (T * X) ^ 2 = fsq (T * X) := Real.sq_sqrt (fsq_nonneg _)
  have h7 : 0 ≤ (2 * √δ + δ) * s := mul_nonneg (by linarith) hs
  have h8 : len (T * X) * ((2 * √δ + δ) * s) ≤ s * ((2 * √δ + δ) * s) := mul_le_mul_of_nonneg_right hρ h7
  have h9 : (len (T * X) + (2 * √δ + δ) * s) ^ 2 =
      len (T * X) ^ 2 + 2 * (len (T * X) * ((2 * √δ + δ) * s)) + (2 * √δ + δ) ^ 2 * s ^ 2 := by ring
  have h10 : (2 * (2 * √δ + δ) + (2 * √δ + δ) ^ 2) * s ^ 2 =
      2 * (s * ((2 * √δ + δ) * s)) + (2 * √δ + δ) ^ 2 * s ^ 2 := by ring
  rw [h9, h6] at h5
  rw [h1, h10]
  linarith

end general

/-! ### Property (d) -/

section lists

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {v : ι → Mat d} {a : ι → ℝ}

theorem len_col_le {D : κ → Mat d} (hD : lnorm D ≤ 1) : len (colMat D) ≤ √(d : ℝ) := by
  rw [len_col]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hD

theorem sc_nonneg (hv : IsOrth v a) (D : κ → Mat d) : 0 ≤ sc v a (cov D) := by
  show 0 ≤ ∑ i, rcost (Rm (v i)) (cov D) (a i) (rfit (Rm (v i)) (cov D) (a i))
  exact Finset.sum_nonneg fun i _ => rcost_nonneg (cov_posSemidef D) (hv.pos i).le _

theorem sc_le_dim (hv : IsOrth v a) {D : κ → Mat d} (hD : lnorm D ≤ 1) : sc v a (cov D) ≤ d := by
  have h1 := score_le_fsq (R := fun i => Rm (v i)) (a := a) (sum_Rm_conj_mul hv.right) hv.pos (colMat D)
  have h2 := fsq_le_sq_of_len (len_col_le hD)
  rw [← cov_eq] at h1
  rw [Real.sq_sqrt (Nat.cast_nonneg d)] at h2
  exact h1.trans h2

theorem sc_le_of_near (hv : IsOrth v a) {D E : κ → Mat d} (hD : lnorm D ≤ 1) (h0 : 0 < lnorm (E - D))
    (h1 : √(lnorm (E - D)) ≤ 1 / 6) : sc v a (cov E) ≤ sc v a (cov D) + d * (6 * √(lnorm (E - D))) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = lnorm (E - D) := ⟨_, rfl⟩
  rw [← hδ] at h0 h1 ⊢
  have h2 : len (colMat E - colMat D) ≤ δ * √(d : ℝ) := by
    have e : len (colMat E - colMat D) = √(d : ℝ) * lnorm (E - D) := len_col (E - D)
    rw [e, hδ]
    exact (mul_comm _ _).le
  have h3 := score_le_of_near (R := fun i => Rm (v i)) (a := a) (sum_Rm_conj_mul hv.right) hv.pos
    (Real.sqrt_nonneg (d : ℝ)) h0 (len_col_le hD) h2
  rw [← cov_eq, ← cov_eq, Real.sq_sqrt (Nat.cast_nonneg d)] at h3
  have h4 : 0 ≤ √δ := Real.sqrt_nonneg δ
  -- the numbers
  obtain ⟨ν, hν⟩ : ∃ ν, ν = 2 * √δ + δ := ⟨_, rfl⟩
  have h5 : δ ≤ √δ * (1 / 6) := by
    calc δ = √δ * √δ := (Real.mul_self_sqrt h0.le).symm
      _ ≤ √δ * (1 / 6) := mul_le_mul_of_nonneg_left h1 h4
  have h6 : ν ≤ 13 / 6 * √δ := by linarith
  have h7 : 0 ≤ ν := by linarith
  have h8 : 2 * ν + ν ^ 2 ≤ 6 * √δ := by
    calc 2 * ν + ν ^ 2 = ν * (2 + ν) := by ring
      _ ≤ 13 / 6 * √δ * (2 + 13 / 36) := mul_le_mul h6 (by linarith) (by linarith) (by linarith)
      _ ≤ 6 * √δ := by linarith
  rw [← hν] at h3
  have h9 : (2 * ν + ν ^ 2) * d ≤ 6 * √δ * d := mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg d)
  have h10 : sc v a (cov E) ≤ sc v a (cov D) + (2 * ν + ν ^ 2) * d := h3
  linarith

/-- **Property (d)** of the score: small changes of a list change the score little. -/
theorem abs_sc_sub_le (hv : IsOrth v a) {D E : κ → Mat d} (hD : lnorm D ≤ 1) (hE : lnorm E ≤ 1) :
    |sc v a (cov D) - sc v a (cov E)| ≤ d * (6 * √(lnorm (D - E))) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rcases (lnorm_nonneg (D - E)).eq_or_lt with h0 | h0
  · -- the lists are equal
    have h1 : len (colMat D - colMat E) = √(d : ℝ) * lnorm (D - E) := len_col (D - E)
    rw [← h0, mul_zero] at h1
    have h2 : fsq (colMat D - colMat E) = 0 :=
      le_antisymm ((fsq_le_sq_of_len h1.le).trans_eq (zero_pow two_ne_zero)) (fsq_nonneg _)
    have h3 : colMat D = colMat E := sub_eq_zero.1 (eq_zero_of_fsq h2)
    rw [cov_eq, cov_eq, h3, sub_self, abs_zero]
    exact mul_nonneg hd (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rcases le_total (√(lnorm (D - E))) (1 / 6) with h1 | h1
  · have h2 := sc_le_of_near hv hE h0 h1
    rw [lnorm_sub_rev] at h0 h1
    have h3 := sc_le_of_near hv hD h0 h1
    rw [lnorm_sub_rev E D] at h3
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · -- both scores lie between `0` and `d`
    have h2 : (d : ℝ) * 1 ≤ d * (6 * √(lnorm (D - E))) := mul_le_mul_of_nonneg_left (by linarith) hd
    have h3 := sc_nonneg hv D
    have h4 := sc_nonneg hv E
    have h5 := sc_le_dim hv hD
    have h6 := sc_le_dim hv hE
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end lists

end

end GroupApproximation.TwoTapes.Hotel
