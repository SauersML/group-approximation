/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BergelsonQuestion118.Averages.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Products along commuting actions

Commuting actions `T 0, T 1, ...` of `Γ` on an algebra `A` are the same as one action `W` of the
group `ℕ → Γ` of all sequences (with pointwise multiplication): `T i g` is `W` of the sequence that
is `g` at the place `i` and `1` elsewhere. So all identities between products of the `T i g` can be
checked place by place.

`U W f k g` is the product of `T 0 g ⋯ T j g (f j)` over `j < k`. The lemmas say what becomes of it
if one of the group elements is moved to the other side.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GroupApproximation.MultipleAverages

universe u

section Seg

variable {Γ : Type u} [Group Γ]

/-- The sequence that is `g` at the places `a ≤ i < b` and `1` elsewhere. -/
def seg (a b : ℕ) (g : Γ) : ℕ → Γ := fun i => if a ≤ i ∧ i < b then g else 1

lemma seg_mul (a b : ℕ) (g h : Γ) : seg a b (g * h) = seg a b g * seg a b h := by
  funext i
  simp only [seg, Pi.mul_apply]
  split_ifs <;> simp

lemma seg_inv (a b : ℕ) (g : Γ) : seg a b g⁻¹ = (seg a b g)⁻¹ := by
  funext i
  simp only [seg, Pi.inv_apply]
  split_ifs <;> simp

lemma seg_self (a : ℕ) (g : Γ) : seg a a g = 1 := by
  funext i
  simp only [seg, Pi.one_apply]
  split_ifs with h
  · omega
  · rfl

lemma seg_mul_seg {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (g : Γ) :
    seg a b g * seg b c g = seg a c g := by
  funext i
  simp only [seg, Pi.mul_apply]
  split_ifs <;> first | omega | simp

lemma seg_mul_seg_inv {b c : ℕ} (hbc : b ≤ c) (g : Γ) :
    seg 0 c g * seg 0 b g⁻¹ = seg b c g := by
  funext i
  simp only [seg, Pi.mul_apply]
  split_ifs <;> first | omega | simp

lemma seg_comm {b c : ℕ} (g h : Γ) : seg b c g * seg 0 b h = seg 0 b h * seg b c g := by
  funext i
  simp only [seg, Pi.mul_apply]
  split_ifs <;> first | omega | simp

/-- Forget the first action. -/
def shiftHom : (ℕ → Γ) →* (ℕ → Γ) where
  toFun x := fun i => if i = 0 then 1 else x (i - 1)
  map_one' := by
    funext i
    simp
  map_mul' x y := by
    funext i
    simp only [Pi.mul_apply]
    split_ifs <;> simp

lemma shiftHom_seg (j : ℕ) (g : Γ) : shiftHom (seg 0 (j + 1) g) = seg 1 (j + 2) g := by
  funext i
  change (if i = 0 then (1 : Γ) else seg 0 (j + 1) g (i - 1)) = _
  simp only [seg]
  split_ifs <;> first | rfl | omega

/-- Put a trivial place in front: forget the first entry of a sequence. -/
def unshiftHom : (ℕ → Γ) →* (ℕ → Γ) where
  toFun x := fun i => x (i + 1)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma unshiftHom_comp_shiftHom : (unshiftHom : (ℕ → Γ) →* (ℕ → Γ)).comp shiftHom =
    MonoidHom.id _ := by
  ext x i
  change (if i + 1 = 0 then (1 : Γ) else x (i + 1 - 1)) = x i
  rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel]

/-- Forget the first of `n + 1` actions and list the others backwards. -/
def revHom (n : ℕ) : (ℕ → Γ) →* (ℕ → Γ) where
  toFun x := fun i => if 1 ≤ i ∧ i ≤ n then x (n - i) else 1
  map_one' := by
    funext i
    simp
  map_mul' x y := by
    funext i
    simp only [Pi.mul_apply]
    split_ifs <;> simp

lemma revHom_seg {n j : ℕ} (hj : j < n) (g : Γ) :
    revHom n (seg 0 (j + 1) g) = seg (n - j) (n + 1) g := by
  funext i
  change (if 1 ≤ i ∧ i ≤ n then seg 0 (j + 1) g (n - i) else (1 : Γ)) = _
  simp only [seg]
  split_ifs <;> first | rfl | omega

end Seg

section Products

variable {Γ : Type u} [Group Γ] {A : Type u} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- An action of all sequences in `Γ`, that is, commuting actions of `Γ`, which preserve the state
and do not increase the norm. -/
structure IsAction (s : State A) (W : (ℕ → Γ) →* (A →ₐ[ℝ] A)) : Prop where
  inv : ∀ x a, s.τ (W x a) = s.τ a
  norm_le : ∀ x a, ‖W x a‖ ≤ ‖a‖

lemma IsAction.comp {s : State A} {W : (ℕ → Γ) →* (A →ₐ[ℝ] A)} (hW : IsAction s W)
    (r : (ℕ → Γ) →* (ℕ → Γ)) : IsAction s (W.comp r) :=
  ⟨fun x a => hW.inv (r x) a, fun x a => hW.norm_le (r x) a⟩

lemma act_act (W : (ℕ → Γ) →* (A →ₐ[ℝ] A)) (x y : ℕ → Γ) (a : A) : W x (W y a) = W (x * y) a := by
  rw [map_mul, AlgHom.mul_apply]

lemma act_one (W : (ℕ → Γ) →* (A →ₐ[ℝ] A)) (a : A) : W 1 a = a := by
  rw [map_one, AlgHom.one_apply]

/-- The product of `T 0 g ⋯ T j g (f j)` over `j < k`. -/
def U (W : (ℕ → Γ) →* (A →ₐ[ℝ] A)) (f : ℕ → A) (k : ℕ) (g : Γ) : A :=
  ∏ j ∈ Finset.range k, W (seg 0 (j + 1) g) (f j)

/-- A bound for all products of `k` factors. -/
def bd (f : ℕ → A) (k : ℕ) : ℝ := ‖(1 : A)‖ * ∏ j ∈ Finset.range k, ‖f j‖

lemma bd_nonneg (f : ℕ → A) (k : ℕ) : 0 ≤ bd f k :=
  mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

lemma norm_prod_le_bd {a f : ℕ → A} (h : ∀ j, ‖a j‖ ≤ ‖f j‖) (k : ℕ) :
    ‖∏ j ∈ Finset.range k, a j‖ ≤ bd f k := by
  induction k with
  | zero => simp [bd]
  | succ k ih =>
    rw [Finset.prod_range_succ]
    refine (norm_mul_le _ _).trans ?_
    have e : bd f (k + 1) = bd f k * ‖f k‖ := by
      unfold bd
      rw [Finset.prod_range_succ, mul_assoc]
    rw [e]
    exact mul_le_mul ih (h k) (norm_nonneg _) (bd_nonneg f k)

lemma bd_mono {f f' : ℕ → A} (h : ∀ j, ‖f' j‖ ≤ ‖f j‖) (k : ℕ) : bd f' k ≤ bd f k :=
  mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h j) (norm_nonneg _)

variable {s : State A} {W : (ℕ → Γ) →* (A →ₐ[ℝ] A)}

lemma norm_U_le (hW : IsAction s W) (f : ℕ → A) (k : ℕ) (g : Γ) : ‖U W f k g‖ ≤ bd f k := by
  unfold U
  exact norm_prod_le_bd (fun j => hW.norm_le _ (f j)) k

lemma U_succ (W : (ℕ → Γ) →* (A →ₐ[ℝ] A)) (f : ℕ → A) (k : ℕ) (g : Γ) :
    U W f (k + 1) g = U W f k g * W (seg 0 (k + 1) g) (f k) := by
  unfold U
  exact Finset.prod_range_succ _ _

lemma U_mul (W : (ℕ → Γ) →* (A →ₐ[ℝ] A)) (f f' : ℕ → A) (k : ℕ) (g : Γ) :
    U W f k g * U W f' k g = U W (fun j => f j * f' j) k g := by
  unfold U
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (map_mul _ _ _).symm

lemma U_one (W : (ℕ → Γ) →* (A →ₐ[ℝ] A)) (k : ℕ) (g : Γ) : U W (fun _ => 1) k g = 1 := by
  unfold U
  exact Finset.prod_eq_one fun _ _ => map_one _

/-- The functions moved by the partial products of the actions at `g`. -/
def tw (W : (ℕ → Γ) →* (A →ₐ[ℝ] A)) (g : Γ) (p : ℕ → A) : ℕ → A :=
  fun j => W (seg 0 (j + 1) g) (p j)

lemma bd_tw_le (hW : IsAction s W) (g : Γ) (p : ℕ → A) (n : ℕ) : bd (tw W g p) n ≤ bd p n :=
  bd_mono (fun _ => hW.norm_le _ _) n

/-- Right translation changes the functions only. -/
lemma U_mul_right (W : (ℕ → Γ) →* (A →ₐ[ℝ] A)) (f : ℕ → A) (k : ℕ) (g b : Γ) :
    U W f k (g * b) = U W (tw W b f) k g := by
  unfold U tw
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [act_act, seg_mul]

/-- The first action can be taken out in front. -/
lemma U_succ_left (W : (ℕ → Γ) →* (A →ₐ[ℝ] A)) (p : ℕ → A) (n : ℕ) (g : Γ) :
    U W p (n + 1) g = W (seg 0 1 g) (p 0 * U (W.comp shiftHom) (fun j => p (j + 1)) n g) := by
  unfold U
  rw [Finset.prod_range_succ', map_mul, map_prod, mul_comm]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun j _ => ?_)
  rw [MonoidHom.comp_apply, shiftHom_seg, act_act, seg_mul_seg (by omega) (by omega)]

/-- All actions at once, applied to a product at `g⁻¹`: the last function becomes free. -/
lemma act_U_inv (W : (ℕ → Γ) →* (A →ₐ[ℝ] A)) (p : ℕ → A) (n : ℕ) (g : Γ) :
    W (seg 0 (n + 1) g) (U W p (n + 1) g⁻¹)
      = p n * ∏ j ∈ Finset.range n, W (seg (j + 1) (n + 1) g) (p j) := by
  unfold U
  rw [map_prod, Finset.prod_range_succ, act_act, seg_mul_seg_inv le_rfl, seg_self, act_one,
    mul_comm]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun j hj => ?_)
  have := Finset.mem_range.1 hj
  rw [act_act, seg_mul_seg_inv (by omega)]

/-- The remaining factors are again a product of the same kind, for the other actions in the
opposite order. -/
lemma prod_eq_U_rev (W : (ℕ → Γ) →* (A →ₐ[ℝ] A)) (p : ℕ → A) (n : ℕ) (g : Γ) :
    ∏ j ∈ Finset.range n, W (seg (j + 1) (n + 1) g) (p j)
      = U (W.comp (revHom n)) (fun j => p (n - 1 - j)) n g := by
  unfold U
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [MonoidHom.comp_apply, revHom_seg hj']
  have e : n - 1 - j + 1 = n - j := by omega
  rw [e]

/-- A correlation as an inner product with a product of one factor less. -/
lemma corr_left (hW : IsAction s W) (p : ℕ → A) (n : ℕ) (g : Γ) :
    s.τ (U W p (n + 1) g) = s.τ (p 0 * U (W.comp shiftHom) (fun j => p (j + 1)) n g) := by
  rw [U_succ_left, hW.inv]

/-- The same for the correlation at `g⁻¹`, from the other end. -/
lemma corr_right (hW : IsAction s W) (p : ℕ → A) (n : ℕ) (g : Γ) :
    s.τ (U W p (n + 1) g⁻¹)
      = s.τ (p n * U (W.comp (revHom n)) (fun j => p (n - 1 - j)) n g) := by
  rw [← hW.inv (seg 0 (n + 1) g), act_U_inv, prod_eq_U_rev]

end Products

end GroupApproximation.MultipleAverages
