import GroupApproximation.TwoTapes.Hotel.Fill
import GroupApproximation.TwoTapes.Hotel.View
import GroupApproximation.TwoTapes.Labels.BestOfSix
import GroupApproximation.TwoTapes.Labels.Sift
import GroupApproximation.TwoTapes.Near

/-!
# Lists with labels: the view of a room

What the last part of the proof needs about lists with labels, before any model comes in.

* `LabSym.lconj`, `LabSym.wcat`, `labSym_sifted`: moves, mixtures and the projections by the checks keep a list symmetric
  with its labels.  In `v₁ v₂ v₃ x v₄ v₅ v₆` the star only reverses the order of the factors, and `best` does not see this;
* `honest_sifted`: **the checks make the labels honest.**  Six factors cost less than sixteen patterns bring;
* `honest_fill`, `labSym_fill`, `msq_root`: filling up with one more matrix, of the lowest label;
* `gain_sub_le`, `le_gain_fill`, `gain_mix_left`, `gain_mix_right`, `gain_move`: how the average gain changes if one list changes a little,
  is a mixture, or is moved by a swap.
-/

open Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Labels

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d M : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Symmetric lists -/

section Fine

variable {Λ : Type*} [DecidableEq Λ]

theorem pick_map (l : ι → Λ) (c : Λ) {f : Mat d → Mat d} (h0 : f 0 = 0) (Z : ι → Mat d) :
    pick l c (fun i => f (Z i)) = fun i => f (pick l c Z i) := by
  funext i
  by_cases h : l i = c
  · rw [pick_self h, pick_self h]
  · rw [pick_ne h, pick_ne h, h0]

/-- If the labels are read off finer labels, the covariance of the members with one label is a sum over finer labels. -/
theorem cov_pick_comp [Fintype Λ] (L : ι → Λ) (φ : Λ → Fin (M + 1)) (a : Fin (M + 1)) (Z : ι → Mat d) :
    cov (pick (fun i => φ (L i)) a Z) = ∑ c, if φ c = a then cov (pick L c Z) else 0 := by
  rw [← sum_cov_pick L (pick (fun i => φ (L i)) a Z)]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : φ c = a
  · rw [if_pos h]
    congr 1
    funext i
    by_cases h1 : L i = c
    · have h2 : φ (L i) = a := by rw [h1, h]
      rw [pick_self h1, pick_self h1]
      exact pick_self (l := fun i => φ (L i)) h2
    · rw [pick_ne h1, pick_ne h1]
  · rw [if_neg h, ← cov_zero (ι := ι)]
    congr 1
    funext i
    by_cases h1 : L i = c
    · have h2 : φ (L i) ≠ a := by rw [h1]; exact h
      rw [pick_self h1]
      exact pick_ne (l := fun i => φ (L i)) h2
    · exact pick_ne h1

/-- A list is symmetric with its labels if the star permutes finer labels, and the labels do not see this. -/
theorem labSym_of_rev [Fintype Λ] (L : ι → Λ) (φ : Λ → Fin (M + 1)) (e : Λ ≃ Λ) (hφ : ∀ c, φ (e c) = φ c)
    {Z : ι → Mat d} (h : ∀ c, cov (ladj (pick L c Z)) = cov (pick L (e c) Z)) : LabSym (fun i => φ (L i)) Z := by
  intro a
  show cov (ladj (pick (fun i => φ (L i)) a Z)) = cov (pick (fun i => φ (L i)) a Z)
  rw [ladj_pick, cov_pick_comp, cov_pick_comp]
  calc ∑ c, (if φ c = a then cov (pick L c (ladj Z)) else 0)
      = ∑ c, if φ (e c) = a then cov (pick L (e c) Z) else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hφ, ← ladj_pick, h]
    _ = ∑ c, if φ c = a then cov (pick L c Z) else 0 :=
        e.sum_comp fun c => if φ c = a then cov (pick L c Z) else 0

end Fine

theorem LabSym.lconj {l : ι → Fin (M + 1)} {Z : ι → Mat d} (h : LabSym l Z) (u : UMat d) : LabSym l (lconj u Z) := by
  intro a
  have h0 : (u : Mat d) * 0 * (u : Mat d)ᴴ = 0 := by rw [Matrix.mul_zero, Matrix.zero_mul]
  have e : pick l a (TwoTapes.lconj u Z) = TwoTapes.lconj u (pick l a Z) :=
    pick_map l a (f := fun m => (u : Mat d) * m * (u : Mat d)ᴴ) h0 Z
  rw [e]
  exact LSym.lconj (h a) u

theorem LabSym.map {l : ι → Fin (M + 1)} {Z : ι → Mat d} (h : LabSym l Z) (T : Mat d →ₗ[ℂ] Mat d)
    (hT : ∀ m, (T m)ᴴ = T mᴴ) : LabSym l fun i => T (Z i) := by
  intro a
  have e1 : pick l a (fun i => T (Z i)) = fun i => T (pick l a Z i) := pick_map l a (map_zero T) Z
  have e2 : ladj (fun i => T (pick l a Z i)) = fun i => T (ladj (pick l a Z) i) := funext fun i => hT _
  rw [e1]
  show cov (ladj fun i => T (pick l a Z i)) = cov fun i => T (pick l a Z i)
  rw [e2]
  exact cov_map_congr T (h a)

theorem LabSym.wcat {l : ι → Fin (M + 1)} {X : κ → ι → Mat d} (h : ∀ k, LabSym l (X k)) (c : κ → ℝ) :
    LabSym (fun p : κ × ι => l p.2) (wcat c X) := by
  intro a
  have e : pick (fun p : κ × ι => l p.2) a (TwoTapes.wcat c X) = TwoTapes.wcat c fun k => pick l a (X k) := by
    funext p
    show pick (fun p : κ × ι => l p.2) a (TwoTapes.wcat c X) p = c p.1 • pick l a (X p.1) p.2
    by_cases h1 : l p.2 = a
    · rw [pick_self h1]
      exact pick_self (l := fun p : κ × ι => l p.2) h1
    · rw [pick_ne h1, smul_zero]
      exact pick_ne (l := fun p : κ × ι => l p.2) h1
  rw [e]
  exact lsym_wcat fun k => h k a

theorem LabSym.lavg {l : ι → Fin (M + 1)} {X : κ → ι → Mat d} (h : ∀ k, LabSym l (X k)) :
    LabSym (fun p : κ × ι => l p.2) (lavg X) := by
  rw [lavg_eq_wcat]
  exact LabSym.wcat h _

/-! ### The seven factors, read backwards -/

theorem cov_ladj_three {P₁ P₂ P₃ : ι → Mat d} (h₁ : LSym P₁) (h₂ : LSym P₂) (h₃ : LSym P₃) :
    cov (ladj (lmul (lmul P₁ P₂) P₃)) = cov (lmul (lmul P₃ P₂) P₁) := by
  have h1 : cov (ladj (lmul P₁ P₂)) = cov (lmul P₂ P₁) := (cov_ladj_lmul _ _).trans (cov_lmul_congr h₂ h₁)
  have h2 : cov (ladj (lmul (lmul P₁ P₂) P₃)) = cov (lmul P₃ (lmul P₂ P₁)) :=
    (cov_ladj_lmul _ _).trans (cov_lmul_congr h₃ h1)
  exact h2.trans (cov_lmul_assoc _ _ _).symm

theorem cov_ladj_seven {x : Mat d} (hx : xᴴ = x) {A : ι → Mat d} {B : κ → Mat d} {τ τ' : Type*} [Fintype τ]
    [Fintype τ'] {C : τ → Mat d} {C' : τ' → Mat d} (hA : cov (ladj A) = cov C) (hB : cov (ladj B) = cov C') :
    cov (ladj (lmul (fun p => A p * x) B)) = cov (lmul (fun p => C' p * x) C) := by
  have h1 : ladj (fun p => A p * x) = fun p => x * ladj A p := by
    funext p
    show (A p * x)ᴴ = x * (A p)ᴴ
    rw [conjTranspose_mul, hx]
  have h2 : cov (fun p => x * ladj A p) = cov fun p => x * C p := cov_map_congr (LinearMap.mulLeft ℂ x) hA
  have h3 : lmul C' (fun p => x * C p) = lmul (fun p => C' p * x) C := by
    funext q
    exact (Matrix.mul_assoc _ _ _).symm
  calc cov (ladj (lmul (fun p => A p * x) B)) = cov (lmul (ladj B) (ladj fun p => A p * x)) := cov_ladj_lmul _ _
    _ = cov (lmul C' fun p => x * C p) := cov_lmul_congr hB (by rw [h1, h2])
    _ = cov (lmul (fun p => C' p * x) C) := by rw [h3]

/-- The labels of six members. -/
abbrev Six (M : ℕ) := ((Fin (M + 1) × Fin (M + 1)) × Fin (M + 1)) × ((Fin (M + 1) × Fin (M + 1)) × Fin (M + 1))

/-- The six labels of a product of six members. -/
def lab6 (l : ι → Fin (M + 1)) : ((ι × ι) × ι) × ((ι × ι) × ι) → Six M :=
  Prod.map (Prod.map (Prod.map l l) l) (Prod.map (Prod.map l l) l)

/-- One higher than the best of six labels. -/
def best6 (c : Six M) : Fin (M + 1) := up (max (max (max c.1.1.1 c.1.1.2) c.1.2) (max (max c.2.1.1 c.2.1.2) c.2.2))

/-- The six labels in the reverse order. -/
def rev6 : Six M ≃ Six M where
  toFun c := (((c.2.2, c.2.1.2), c.2.1.1), ((c.1.2, c.1.1.2), c.1.1.1))
  invFun c := (((c.2.2, c.2.1.2), c.2.1.1), ((c.1.2, c.1.1.2), c.1.1.1))
  left_inv _ := rfl
  right_inv _ := rfl

theorem best6_rev (c : Six M) : best6 (rev6 c) = best6 c := by
  have h : ∀ a b e : Fin (M + 1), max (max e b) a = max (max a b) e := fun a b e => by
    rw [max_comm (max e b) a, max_comm e b, ← max_assoc]
  show up (max (max (max c.2.2 c.2.1.2) c.2.1.1) (max (max c.1.2 c.1.1.2) c.1.1.1))
    = up (max (max (max c.1.1.1 c.1.1.2) c.1.2) (max (max c.2.1.1 c.2.1.2) c.2.2))
  rw [h c.2.1.1 c.2.1.2 c.2.2, h c.1.1.1 c.1.1.2 c.1.2]
  exact congrArg up (max_comm _ _)

theorem pick_around1 (l : ι → Fin (M + 1)) (Y : ι → Mat d) (x : Mat d) (c : Six M) :
    pick (lab6 l) c (around1 x Y)
      = lmul (fun p => lmul (lmul (pick l c.1.1.1 Y) (pick l c.1.1.2 Y)) (pick l c.1.2 Y) p * x)
        (lmul (lmul (pick l c.2.1.1 Y) (pick l c.2.1.2 Y)) (pick l c.2.2 Y)) := by
  have h0 : (0 : Mat d) * x = 0 := Matrix.zero_mul x
  have h1 : ∀ c' : (Fin (M + 1) × Fin (M + 1)) × Fin (M + 1), pick (Prod.map (Prod.map l l) l) c' (cube Y)
      = lmul (lmul (pick l c'.1.1 Y) (pick l c'.1.2 Y)) (pick l c'.2 Y) := fun c' => by
    rw [cube, pick_lmul, pick_lmul]
  have h2 : pick (Prod.map (Prod.map l l) l) c.1 (fun p => cube Y p * x)
      = fun p => pick (Prod.map (Prod.map l l) l) c.1 (cube Y) p * x :=
    pick_map (Prod.map (Prod.map l l) l) c.1 (f := fun m => m * x) h0 (cube Y)
  rw [lab6, around1, pick_lmul, h2, h1, h1]

/-- The star of a product of the members with six labels: the same six labels in the reverse order. -/
theorem cov_ladj_pick_around1 {l : ι → Fin (M + 1)} {Y : ι → Mat d} (h : LabSym l Y) {x : Mat d} (hx : xᴴ = x)
    (c : Six M) : cov (ladj (pick (lab6 l) c (around1 x Y))) = cov (pick (lab6 l) (rev6 c) (around1 x Y)) := by
  rw [pick_around1, pick_around1]
  exact cov_ladj_seven hx (cov_ladj_three (h _) (h _) (h _)) (cov_ladj_three (h _) (h _) (h _))

theorem labSym_around1 {l : ι → Fin (M + 1)} {Y : ι → Mat d} (h : LabSym l Y) {x : Mat d} (hx : xᴴ = x) :
    LabSym (best l) (around1 x Y) := labSym_of_rev (lab6 l) best6 rev6 best6_rev (cov_ladj_pick_around1 h hx)

/-! ### The list `H_i` -/

/-- The mixture of the lists `YYY x_b YYY`, after the projections to what answers the checks as `b` says. -/
def sifted {N : ℕ} (w : Fin N → UMat d) (x : (Fin N → Bool) → UMat d) (Y : ι → Mat d) :
    (Fin N → Bool) × (((ι × ι) × ι) × ((ι × ι) × ι)) → Mat d :=
  lavg fun b p => sift w b (around1 (x b : Mat d) Y p)

theorem labSym_sifted {N : ℕ} (w : Fin N → UMat d) {x : (Fin N → Bool) → UMat d}
    (hx : ∀ b, (x b : Mat d)ᴴ = (x b : Mat d)) {l : ι → Fin (M + 1)} {Y : ι → Mat d} (h : LabSym l Y) :
    LabSym (fun c : (Fin N → Bool) × (((ι × ι) × ι) × ((ι × ι) × ι)) => best l c.2) (sifted w x Y) :=
  LabSym.lavg fun b => (labSym_around1 h (hx b)).map (sift w b) (sift_star w b)

theorem bdd_sifted {N : ℕ} (w : Fin N → UMat d) (x : (Fin N → Bool) → UMat d) {Y : ι → Mat d} (h : Bdd Y) :
    Bdd (sifted w x Y) := Bdd.lavg fun b => bdd_sift w b ((bdd_mulu (bdd_cube h) (x b)).lmul (bdd_cube h))

/-- **The checks make the labels honest.**  Six factors cost `2 · 6 = 12`, and the `16` patterns bring `16`. -/
theorem honest_sifted {w : Fin 4 → UMat d} (hw : ∀ α, (w α : Mat d)ᴴ = (w α : Mat d)) (x : (Fin 4 → Bool) → UMat d)
    {l : ι → Fin (M + 1)} {Y : ι → Mat d} (hB : Bdd Y) (hh : Honest Y fun i => weight (l i)) :
    Honest (sifted w x Y) fun c => weight (best l c.2) := fun r => by
  have hcard : (Fintype.card (Fin 4 → Bool) : ℝ) = 16 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have h1 : ∀ b, ∑ p, weight (best l p) * hit (sift w b (around1 (x b : Mat d) Y p)) r
      ≤ 12 * msq (unsift w b r) := fun b => by
    have h2 := six_le hh hB (x b) (unsift w b r)
    calc ∑ p, weight (best l p) * hit (sift w b (around1 (x b : Mat d) Y p)) r
        ≤ ∑ p, 2 * (six (fun i => weight (l i)) p * hit (around1 (x b : Mat d) Y p) (unsift w b r)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [hit_sift hw, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (weight_best_le l p) (hit_nonneg _ _)
      _ = 2 * ∑ p, six (fun i => weight (l i)) p * hit (around1 (x b : Mat d) Y p) (unsift w b r) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 12 * msq (unsift w b r) := by linarith
  have h3 : ∀ b p, hit (sifted w x Y (b, p)) r = 1 / 16 * hit (sift w b (around1 (x b : Mat d) Y p)) r := fun b p => by
    have e : sifted w x Y (b, p)
        = (√(Fintype.card (Fin 4 → Bool) : ℝ))⁻¹ • sift w b (around1 (x b : Mat d) Y p) := rfl
    rw [e, hit_rsmul, inv_sqrt_card_sq, hcard, one_div]
  calc ∑ c : (Fin 4 → Bool) × (((ι × ι) × ι) × ((ι × ι) × ι)), weight (best l c.2) * hit (sifted w x Y c) r
      = ∑ b, 1 / 16 * ∑ p, weight (best l p) * hit (sift w b (around1 (x b : Mat d) Y p)) r := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        show weight (best l p) * hit (sifted w x Y (b, p)) r = _
        rw [h3]
        ring
    _ ≤ ∑ b, 1 / 16 * (12 * msq (unsift w b r)) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h1 b) (by norm_num)
    _ = 3 / 4 * msq r := by
        rw [← sum_msq_unsift w r, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ msq r := by linarith [msq_nonneg r]

/-! ### Filling up -/

theorem sum_unit (f : Unit → ℝ) : ∑ i, f i = f () := Fintype.sum_unique f

/-- The labels of the filled list: the new matrix gets the lowest label. -/
def fillLab (l : ι → Fin (M + 1)) : ι ⊕ Unit → Fin (M + 1) := Sum.elim l fun _ => 0

theorem weight_zero : weight (0 : Fin (M + 1)) = 1 / 128 := by
  show (2 : ℝ) ^ 0 / 128 = 1 / 128
  rw [pow_zero]

theorem msq_root_le {Z : ι → Mat d} (hB : Bdd Z) (hs : LSym Z) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) :
    msq (root η (gramR Z)) ≤ 1 := by
  have h := (full_fill h0 h1 hB hs).lsq_le
  have e : lsq (fill η Z) = lsq (√(1 - η) • Z) + msq (root η (gramR Z)) := by
    rw [fill, lsq_sum]
    congr 1
    exact sum_unit _
  rw [e] at h
  linarith [lsq_nonneg (√(1 - η) • Z)]

theorem honest_fill {l : ι → Fin (M + 1)} {Z : ι → Mat d} (hB : Bdd Z) (hs : LSym Z)
    (hh : Honest Z fun i => weight (l i)) : Honest (fill (1 / 128) Z) fun i => weight (fillLab l i) := fun r => by
  have h2 : ∀ i, hit (fill (1 / 128) Z (Sum.inl i)) r = (1 - 1 / 128) * hit (Z i) r := fun i => by
    have e : fill (1 / 128) Z (Sum.inl i) = √(1 - 1 / 128) • Z i := rfl
    rw [e, hit_rsmul, Real.sq_sqrt (by norm_num)]
  have h3 : hit (root (1 / 128) (gramR Z)) r ≤ msq r :=
    (hit_le _ r).trans (mul_le_of_le_one_left (msq_nonneg r) (msq_root_le hB hs (by norm_num) (by norm_num)))
  have h4 : ∑ i, weight (l i) * hit (Z i) r ≤ msq r := hh r
  calc ∑ i, weight (fillLab l i) * hit (fill (1 / 128) Z i) r
      = ∑ i, weight (l i) * ((1 - 1 / 128) * hit (Z i) r) + 1 / 128 * hit (root (1 / 128) (gramR Z)) r := by
        rw [Fintype.sum_sum_type, sum_unit]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [h2]
          rfl
        · show weight (0 : Fin (M + 1)) * hit (root (1 / 128) (gramR Z)) r = _
          rw [weight_zero]
    _ = (1 - 1 / 128) * ∑ i, weight (l i) * hit (Z i) r + 1 / 128 * hit (root (1 / 128) (gramR Z)) r := by
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ msq r := by linarith

theorem labSym_fill {l : ι → Fin (M + 1)} {Z : ι → Mat d} (hB : Bdd Z) (h : LabSym l Z) {η : ℝ} (h0 : 0 < η)
    (h1 : η ≤ 1) : LabSym (fillLab l) (fill η Z) := by
  intro a
  have hroot := (root_spec hB h0.le h1).1
  have h2 : LSym (√(1 - η) • pick l a Z) := (h a).rsmul _
  have h3 : LSym (fun _ : Unit => if (0 : Fin (M + 1)) = a then root η (gramR Z) else 0) := by
    refine LSym.herm ?_
    split_ifs
    · exact hroot
    · exact conjTranspose_zero
  have e : pick (fillLab l) a (fill η Z)
      = Sum.elim (√(1 - η) • pick l a Z) fun _ : Unit => if (0 : Fin (M + 1)) = a then root η (gramR Z) else 0 := by
    funext i
    rcases i with i | i
    · show pick (fillLab l) a (fill η Z) (Sum.inl i) = √(1 - η) • pick l a Z i
      by_cases h4 : l i = a
      · rw [pick_self h4]
        exact pick_self (l := fillLab l) (i := Sum.inl i) h4
      · rw [pick_ne h4, smul_zero]
        exact pick_ne (l := fillLab l) (i := Sum.inl i) h4
    · rfl
  rw [e]
  exact h2.sum h3

/-- The length of the new matrix. -/
theorem msq_root (hd : 0 < d) {Z : ι → Mat d} (hB : Bdd Z) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    msq (root η (gramR Z)) = 1 - (1 - η) * lsq Z := by
  obtain ⟨a1, a2, -⟩ := root_spec hB h0 h1
  have e1 : ntr (1 : Mat d) = 1 := by
    rw [ntr_apply, trace_one, Fintype.card_fin, Complex.natCast_re, div_self (Nat.cast_ne_zero.2 hd.ne')]
  rw [msq_eq_ntr, a1, a2, map_sub, map_smul, e1, ← lsq_eq_gramR, smul_eq_mul]

/-! ### The average gain -/

theorem abs_msq_sub_le (x y : Mat d) : |msq x - msq y| ≤ mnorm (x - y) * mnorm x + mnorm (x - y) * mnorm y := by
  have h1 : mnorm x ≤ mnorm y + mnorm (x - y) := by
    have h := mnorm_add_le y (x - y)
    rwa [add_sub_cancel] at h
  have h2 : mnorm y ≤ mnorm x + mnorm (x - y) := by
    have h := mnorm_add_le x (y - x)
    rwa [add_sub_cancel, mnorm_sub_rev y x] at h
  have h3 : |mnorm x - mnorm y| ≤ mnorm (x - y) := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : msq x - msq y = (mnorm x - mnorm y) * (mnorm x + mnorm y) := by
    rw [← mnorm_sq x, ← mnorm_sq y]
    ring
  have h5 : 0 ≤ mnorm x + mnorm y := add_nonneg (mnorm_nonneg x) (mnorm_nonneg y)
  rw [h4, abs_mul, abs_of_nonneg h5, ← mul_add]
  exact mul_le_mul_of_nonneg_right h3 h5

/-- The inequality of Cauchy and Schwarz, for the squares of two lists that are close to each other. -/
theorem sum_abs_msq_sub_le (P Q : κ → Mat d) :
    ∑ k, |msq (P k) - msq (Q k)| ≤ lnorm (P - Q) * (lnorm P + lnorm Q) := by
  have h1 : ∀ Z : κ → Mat d, √(∑ k, mnorm (Z k) ^ 2) = lnorm Z := fun Z => by
    rw [lnorm, lsq]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mnorm_sq (Z k)
  have h2 : ∀ Z : κ → Mat d, ∑ k, mnorm (P k - Q k) * mnorm (Z k) ≤ lnorm (P - Q) * lnorm Z := fun Z => by
    rw [← h1 (P - Q), ← h1 Z]
    exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => mnorm (P k - Q k)) fun k => mnorm (Z k)
  calc ∑ k, |msq (P k) - msq (Q k)|
      ≤ ∑ k, (mnorm (P k - Q k) * mnorm (P k) + mnorm (P k - Q k) * mnorm (Q k)) :=
        Finset.sum_le_sum fun k _ => abs_msq_sub_le _ _
    _ ≤ lnorm (P - Q) * (lnorm P + lnorm Q) := by
        rw [Finset.sum_add_distrib, mul_add]
        exact add_le_add (h2 P) (h2 Q)

theorem lnorm_lmul_full (Z : κ → Mat d) {X : ι → Mat d} (hX : Full X) : lnorm (lmul Z X) = lnorm Z := by
  rw [lnorm, lsq_lmul, hX.2, Matrix.mul_one, ← lsq_eq_gramR, lnorm]

/-- If the list `Z` changes a little and keeps its labels, the average gain changes little, however long the lists are. -/
theorem gain_sub_le (l : ι → Fin (M + 1)) {X : ι → Mat d} (hX : Full X) (l' : κ → Fin (M + 1)) (Z Z' : κ → Mat d) :
    gain l X l' Z' - gain l X l' Z ≤ lnorm (Z - Z') * (lnorm Z + lnorm Z') := by
  have e : ∀ W : κ → Mat d, gain l X l' W = ∑ p : κ × ι, win (l p.2) (l' p.1) * msq (lmul W X p) := fun W => by
    rw [gain, Finset.sum_comm, Fintype.sum_prod_type]
    rfl
  have e2 : lmul Z X - lmul Z' X = lmul (Z - Z') X := by
    funext p
    show Z p.1 * X p.2 - Z' p.1 * X p.2 = (Z p.1 - Z' p.1) * X p.2
    rw [Matrix.sub_mul]
  have h1 := sum_abs_msq_sub_le (lmul Z X) (lmul Z' X)
  rw [e2, lnorm_lmul_full _ hX, lnorm_lmul_full _ hX, lnorm_lmul_full _ hX] at h1
  refine le_trans ?_ h1
  rw [e, e, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← mul_sub]
  calc win (l p.2) (l' p.1) * (msq (lmul Z' X p) - msq (lmul Z X p))
      ≤ |win (l p.2) (l' p.1) * (msq (lmul Z' X p) - msq (lmul Z X p))| := le_abs_self _
    _ = |win (l p.2) (l' p.1)| * |msq (lmul Z X p) - msq (lmul Z' X p)| := by rw [abs_mul, abs_sub_comm (msq _)]
    _ ≤ |msq (lmul Z X p) - msq (lmul Z' X p)| := mul_le_of_le_one_left (abs_nonneg _) (abs_win_le _ _)

/-- What the filled list gains, against what the list itself gains. -/
theorem le_gain_fill (l : ι → Fin (M + 1)) {X : ι → Mat d} (hX : Full X) (l' : κ → Fin (M + 1)) (Z : κ → Mat d) {η : ℝ}
    (h1 : η ≤ 1) (u : UMat d) : (1 - η) * gain l X l' (lconj u Z) - msq (root η (gramR Z))
      ≤ gain l X (fillLab l') (lconj u (fill η Z)) := by
  obtain ⟨y, hy⟩ : ∃ y, y = (u : Mat d) * root η (gramR Z) * (u : Mat d)ᴴ := ⟨_, rfl⟩
  have h2 : ∀ i, ∑ j, win (l i) (fillLab l' j) * msq (lconj u (fill η Z) j * X i)
      = (1 - η) * ∑ j, win (l i) (l' j) * msq (lconj u Z j * X i) + win (l i) 0 * msq (y * X i) := fun i => by
    rw [Fintype.sum_sum_type, sum_unit, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have e : lconj u (fill η Z) (Sum.inl j) * X i = √(1 - η) • (lconj u Z j * X i) := by
        show (u : Mat d) * (√(1 - η) • Z j) * (u : Mat d)ᴴ * X i = √(1 - η) • ((u : Mat d) * Z j * (u : Mat d)ᴴ * X i)
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
      rw [e, msq_real_smul, Real.sq_sqrt (by linarith)]
      show win (l i) (l' j) * ((1 - η) * msq (lconj u Z j * X i)) = _
      ring
    · rw [hy]
      rfl
  have h3 : ∑ i, msq (y * X i) = msq y := by
    have h := lsq_mul_left y X
    rw [hX.2, Matrix.mul_one, ← msq_eq_ntr'] at h
    exact h
  have h4 : msq y = msq (root η (gramR Z)) := by rw [hy, msq_conj]
  have h5 : -msq y ≤ ∑ i, win (l i) 0 * msq (y * X i) := by
    rw [← h3, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_right (abs_le.1 (abs_win_le (l i) 0)).1 (msq_nonneg (y * X i))
    linarith
  have h6 : gain l X (fillLab l') (lconj u (fill η Z))
      = (1 - η) * gain l X l' (lconj u Z) + ∑ i, win (l i) 0 * msq (y * X i) := by
    calc gain l X (fillLab l') (lconj u (fill η Z))
        = ∑ i, ((1 - η) * ∑ j, win (l i) (l' j) * msq (lconj u Z j * X i) + win (l i) 0 * msq (y * X i)) :=
          Finset.sum_congr rfl fun i _ => h2 i
      _ = (1 - η) * gain l X l' (lconj u Z) + ∑ i, win (l i) 0 * msq (y * X i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
  rw [h6, ← h4]
  linarith

theorem msq_lavg_mul (X : κ → ι → Mat d) (k : κ) (i : ι) (m : Mat d) :
    msq (lavg X (k, i) * m) = (Fintype.card κ : ℝ)⁻¹ * msq (X k i * m) := by
  have e : lavg X (k, i) * m = (√(Fintype.card κ : ℝ))⁻¹ • (X k i * m) := by
    show ((√(Fintype.card κ : ℝ))⁻¹ • X k i) * m = _
    rw [Matrix.smul_mul]
  rw [e, msq_real_smul, inv_sqrt_card_sq]

theorem msq_mul_lavg (X : κ → ι → Mat d) (k : κ) (i : ι) (m : Mat d) :
    msq (m * lavg X (k, i)) = (Fintype.card κ : ℝ)⁻¹ * msq (m * X k i) := by
  have e : m * lavg X (k, i) = (√(Fintype.card κ : ℝ))⁻¹ • (m * X k i) := by
    show m * ((√(Fintype.card κ : ℝ))⁻¹ • X k i) = _
    rw [Matrix.mul_smul]
  rw [e, msq_real_smul, inv_sqrt_card_sq]

variable {τ : Type*} [Fintype τ]

/-- Against a mixture, the gain is the average of the gains. -/
theorem gain_mix_left (l : ι → Fin (M + 1)) (X : τ → ι → Mat d) (l' : κ → Fin (M + 1)) (Z : κ → Mat d) :
    gain (fun p : τ × ι => l p.2) (lavg X) l' Z = (Fintype.card τ : ℝ)⁻¹ * ∑ t, gain l (X t) l' Z := by
  rw [gain, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [gain, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show win (l i) (l' j) * msq (Z j * TwoTapes.lavg X (t, i)) = _
  rw [msq_mul_lavg]
  ring

/-- The gain of a mixture is the average of the gains. -/
theorem gain_mix_right (l : ι → Fin (M + 1)) (X : ι → Mat d) (l' : κ → Fin (M + 1)) (Z : τ → κ → Mat d) :
    gain l X (fun p : τ × κ => l' p.2) (lavg Z) = (Fintype.card τ : ℝ)⁻¹ * ∑ t, gain l X l' (Z t) := by
  have h1 : ∀ i, ∑ p : τ × κ, win (l i) (l' p.2) * msq (lavg Z p * X i)
      = ∑ t, (Fintype.card τ : ℝ)⁻¹ * ∑ j, win (l i) (l' j) * msq (Z t j * X i) := fun i => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show win (l i) (l' j) * msq (TwoTapes.lavg Z (t, j) * X i) = _
    rw [msq_lavg_mul]
    ring
  calc gain l X (fun p : τ × κ => l' p.2) (lavg Z)
      = ∑ i, ∑ t, (Fintype.card τ : ℝ)⁻¹ * ∑ j, win (l i) (l' j) * msq (Z t j * X i) :=
        Finset.sum_congr rfl fun i _ => h1 i
    _ = ∑ t, ∑ i, (Fintype.card τ : ℝ)⁻¹ * ∑ j, win (l i) (l' j) * msq (Z t j * X i) := Finset.sum_comm
    _ = (Fintype.card τ : ℝ)⁻¹ * ∑ t, gain l X l' (Z t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [gain, Finset.mul_sum]

/-- `|(p u) v| = |u (p v)|` if `p` is a swap. -/
theorem gain_move (l : ι → Fin (M + 1)) (X : ι → Mat d) (l' : κ → Fin (M + 1)) (Z : κ → Mat d) {r : UMat d}
    (hr : r * r = 1) : gain l X l' (lconj r Z) = gain l (lconj r X) l' Z := by
  have h1 : (r : Mat d) * (r : Mat d) = 1 := congrArg Subtype.val hr
  have h2 : (r : Mat d)ᴴ = (r : Mat d) := by
    rw [← coe_inv_eq, inv_eq_of_mul_eq_one_left hr]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : lconj r Z j * X i = (r : Mat d) * (Z j * lconj r X i) * (r : Mat d)ᴴ := by
    show (r : Mat d) * Z j * (r : Mat d)ᴴ * X i = (r : Mat d) * (Z j * ((r : Mat d) * X i * (r : Mat d)ᴴ)) * (r : Mat d)ᴴ
    rw [h2]
    calc (r : Mat d) * Z j * (r : Mat d) * X i = (r : Mat d) * Z j * (r : Mat d) * X i * ((r : Mat d) * (r : Mat d)) := by
          rw [h1, Matrix.mul_one]
      _ = (r : Mat d) * (Z j * ((r : Mat d) * X i * (r : Mat d))) * (r : Mat d) := by simp only [Matrix.mul_assoc]
  rw [e, msq_conj]

end

end GroupApproximation.TwoTapes.Labels
