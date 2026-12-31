/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Whitney.Cone
public import RankOneMERigidity.Density.Wedge

/-!
# Iterated cones, Whitney forms and the homotopy between them

`K i` is the cone operator moved by a diffeomorphism `g i`. For a closed form `a` of degree `k`
and a partition of unity `φ`, `a` differs on the open set from the Whitney form of its integrals
over the iterated cones by an explicit exact form (`whitney_homotopy`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open ContinuousAlternatingMap MeasureTheory Finset RankOneMERigidity.Lib.Forms
open scoped ContDiff

namespace RankOneMERigidity.Lib.Whitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Forms of all degrees. -/
abbrev Graded (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := (n : ℕ) → Field E n

/-- All degrees are smooth. -/
def Smooth (b : Graded E) : Prop := ∀ n, ContDiff ℝ ∞ (b n)

/-- The exterior derivative. -/
noncomputable def D (b : Graded E) : Graded E
  | 0 => 0
  | n + 1 => extDeriv (b n)

/-- Pullback of a form. -/
noncomputable def pullF {n : ℕ} (g : E → E) (a : Field E n) : Field E n :=
  fun z => (a (g z)).compContinuousLinearMap (fderiv ℝ g z)

/-- A diffeomorphism. -/
structure Diffeo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : E → E
  inv : E → E
  smooth : ContDiff ℝ ∞ toFun
  smooth_inv : ContDiff ℝ ∞ inv
  left_inv : ∀ x, inv (toFun x) = x
  right_inv : ∀ x, toFun (inv x) = x

/-- The cone operator with vertex `g 0`. -/
noncomputable def K (g : Diffeo E) (b : Graded E) : Graded E :=
  fun n => pullF g.inv (cone0 (pullF g.toFun (b (n + 1))))

/-- The value at the vertex of the degree zero part. -/
noncomputable def C (g : Diffeo E) (b : Graded E) : Graded E
  | 0 => fun _ => constOfIsEmpty ℝ E (Fin 0) (b 0 (g.toFun 0) 0)
  | _ + 1 => 0

theorem extDeriv_eq {n : ℕ} (a : Field E n) :
    extDeriv a = fun z => alternatizeUncurryFinCLM ℝ E ℂ (fderiv ℝ a z) := rfl

theorem contDiff_extDeriv {n : ℕ} {a : Field E n} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (extDeriv a) := by
  rw [extDeriv_eq]
  exact (alternatizeUncurryFinCLM ℝ E ℂ).contDiff.comp
    (ha.fderiv_right (m := ∞) (by simp))

theorem extDeriv_zero' {n : ℕ} : extDeriv (0 : Field E n) = 0 := by
  funext z
  rw [extDeriv_eq]
  change alternatizeUncurryFinCLM ℝ E ℂ (fderiv ℝ (fun _ : E => (0 : E [⋀^Fin n]→L[ℝ] ℂ)) z) = 0
  rw [fderiv_fun_const]
  exact map_zero _

theorem Smooth.D {b : Graded E} (hb : Smooth b) : Smooth (D b) := by
  intro n
  cases n with
  | zero => exact contDiff_const
  | succ n => exact contDiff_extDeriv (hb n)

theorem D_D {b : Graded E} (hb : Smooth b) : D (D b) = 0 := by
  funext n
  match n with
  | 0 => rfl
  | 1 => exact extDeriv_zero'
  | n + 2 =>
    funext z
    change extDeriv (extDeriv (b n)) z = 0
    exact extDeriv_extDeriv_apply ((hb n).contDiffAt (x := z))
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)

theorem D_add {a b : Graded E} (ha : Smooth a) (hb : Smooth b) : D (a + b) = D a + D b := by
  funext n
  cases n with
  | zero => exact (add_zero _).symm
  | succ n =>
    funext z
    exact extDeriv_add ((ha n).differentiable (by simp) z) ((hb n).differentiable (by simp) z)

theorem D_smul (r : ℝ) (a : Graded E) : D (r • a) = r • D a := by
  funext n
  cases n with
  | zero =>
    funext z
    ext v
    simp [Whitney.D]
  | succ n =>
    funext z
    exact extDeriv_smul r (a n)

theorem D_zero : D (0 : Graded E) = 0 := by
  funext n
  cases n with
  | zero => rfl
  | succ n => exact extDeriv_zero'

theorem contDiff_pullF {n : ℕ} {g : E → E} (hg : ContDiff ℝ ∞ g) {a : Field E n}
    (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (pullF g a) :=
  contDiff_compForm.comp ((ha.comp hg).prodMk (hg.fderiv_right (m := ∞) (by simp)))

theorem extDeriv_pullF {n : ℕ} {g : E → E} (hg : ContDiff ℝ ∞ g) {a : Field E n}
    (ha : ContDiff ℝ ∞ a) : extDeriv (pullF g a) = pullF g (extDeriv a) := by
  funext z
  exact extDeriv_pullback (𝕜 := ℝ) (r := ∞) (ha.differentiable (by simp) (g z)) hg.contDiffAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)

theorem Smooth.K (g : Diffeo E) {b : Graded E} (hb : Smooth b) : Smooth (K g b) := fun n =>
  contDiff_pullF g.smooth_inv (contDiff_cone0 (contDiff_pullF g.smooth (hb (n + 1))))

theorem Smooth.C (g : Diffeo E) (b : Graded E) : Smooth (C g b) := by
  intro n
  cases n <;> exact contDiff_const

theorem pullF_inv {n : ℕ} (g : Diffeo E) (a : Field E n) :
    pullF g.inv (pullF g.toFun a) = a := by
  funext z
  ext v
  have h : (fderiv ℝ g.toFun (g.inv z)).comp (fderiv ℝ g.inv z) = ContinuousLinearMap.id ℝ E := by
    have h1 := fderiv_comp z (g.smooth.differentiable (by simp) (g.inv z))
      (g.smooth_inv.differentiable (by simp) z)
    have h2 : g.toFun ∘ g.inv = id := funext g.right_inv
    rw [h2, fderiv_id] at h1
    exact h1.symm
  change a (g.toFun (g.inv z))
    (fun i => fderiv ℝ g.toFun (g.inv z) (fderiv ℝ g.inv z (v i))) = a z v
  rw [g.right_inv]
  congr 1
  funext i
  exact congrArg (fun L : E →L[ℝ] E => L (v i)) h

theorem cone0_add {q : ℕ} {a b : Field E (q + 1)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    cone0 (a + b) = cone0 a + cone0 b := by
  funext z
  have hc : ∀ {c : Field E (q + 1)}, ContDiff ℝ ∞ c →
      IntervalIntegrable (fun t : ℝ => t ^ q • (c (t • z)).curryLeft z) volume 0 1 :=
    fun hc => ((contDiff_integrand hc).continuous.comp
      (Continuous.prodMk_right z)).intervalIntegrable 0 1
  change _ = cone0 a z + cone0 b z
  unfold cone0
  rw [← intervalIntegral.integral_add (hc ha) (hc hb)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Pi.add_apply, curryLeft_add]
  exact smul_add _ _ _

theorem cone0_smul {q : ℕ} (r : ℝ) (a : Field E (q + 1)) : cone0 (r • a) = r • cone0 a := by
  funext z
  change _ = r • cone0 a z
  unfold cone0
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Pi.smul_apply, curryLeft_smul]
  exact smul_comm (t ^ q) r ((a (t • z)).curryLeft z)

theorem K_add (g : Diffeo E) {a b : Graded E} (ha : Smooth a) (hb : Smooth b) :
    K g (a + b) = K g a + K g b := by
  funext n
  have h1 : pullF g.toFun ((a + b) (n + 1)) =
      pullF g.toFun (a (n + 1)) + pullF g.toFun (b (n + 1)) := rfl
  change pullF g.inv (cone0 (pullF g.toFun ((a + b) (n + 1)))) = _
  rw [h1, cone0_add (contDiff_pullF g.smooth (ha _)) (contDiff_pullF g.smooth (hb _))]
  rfl

theorem K_smul (g : Diffeo E) (r : ℝ) (a : Graded E) : K g (r • a) = r • K g a := by
  funext n
  have h1 : pullF g.toFun ((r • a) (n + 1)) = r • pullF g.toFun (a (n + 1)) := rfl
  change pullF g.inv (cone0 (pullF g.toFun ((r • a) (n + 1)))) = _
  rw [h1, cone0_smul]
  rfl

theorem K_zero (g : Diffeo E) : K g (0 : Graded E) = 0 := by
  have hs : Smooth (0 : Graded E) := fun _ => contDiff_const
  have h := K_add g hs hs
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem K_C (g h : Diffeo E) (b : Graded E) : K g (C h b) = 0 := by
  funext n
  have h1 : pullF g.toFun (C h b (n + 1)) = 0 := rfl
  have h2 : cone0 (0 : Field E (n + 1)) = 0 := by
    have h3 := cone0_add (a := (0 : Field E (n + 1))) (b := 0) contDiff_const contDiff_const
    rw [add_zero] at h3
    exact left_eq_add.1 h3
  change pullF g.inv (cone0 (pullF g.toFun (C h b (n + 1)))) = 0
  rw [h1, h2]
  rfl

theorem neg_pow_smul (n : ℕ) (x : Graded E) : (-1 : ℝ) ^ (n + 1) • x = -((-1 : ℝ) ^ n • x) := by
  funext m z
  ext v
  simp [pow_succ]

theorem smul_zero' (r : ℝ) : r • (0 : Graded E) = 0 := by
  funext m z
  ext v
  simp

/-- **The cone formula** for the moved cone operator. -/
theorem D_K (g : Diffeo E) {b : Graded E} (hb : Smooth b) :
    D (K g b) + K g (D b) = b - C g b := by
  funext n
  cases n with
  | zero =>
    funext z
    ext w
    change (0 : E [⋀^Fin 0]→L[ℝ] ℂ) w +
      (cone0 (pullF g.toFun (extDeriv (b 0))) (g.inv z)).compContinuousLinearMap
        (fderiv ℝ g.inv z) w = b 0 z w - b 0 (g.toFun 0) 0
    rw [← extDeriv_pullF g.smooth (hb 0), zero_apply, zero_add,
      compContinuousLinearMap_apply,
      cone0_extDeriv_zero (contDiff_pullF g.smooth (hb 0))]
    change b 0 (g.toFun (g.inv z)) _ - b 0 (g.toFun 0) _ = _
    rw [g.right_inv]
    congr 2 <;> exact Subsingleton.elim _ _
  | succ m =>
    funext z
    have ha : ContDiff ℝ ∞ (pullF g.toFun (b (m + 1))) := contDiff_pullF g.smooth (hb _)
    have hK : ContDiff ℝ ∞ (cone0 (pullF g.toFun (b (m + 1)))) := contDiff_cone0 ha
    change extDeriv (pullF g.inv (cone0 (pullF g.toFun (b (m + 1))))) z +
      pullF g.inv (cone0 (pullF g.toFun (extDeriv (b (m + 1))))) z = b (m + 1) z - 0
    rw [← extDeriv_pullF g.smooth (hb _), extDeriv_pullF g.smooth_inv hK, sub_zero]
    have h1 := extDeriv_cone0 ha
    have h2 := congrFun (pullF_inv g (b (m + 1))) z
    rw [← h2]
    change _ = (pullF g.toFun (b (m + 1)) (g.inv z)).compContinuousLinearMap (fderiv ℝ g.inv z)
    rw [← h1 (g.inv z)]
    rfl

/-! ### Iterated cones -/

variable {ι : Type*} (g : ι → Diffeo E)

/-- The iterated cone over a list of vertices. -/
noncomputable def P (l : List ι) (b : Graded E) : Graded E := l.foldr (fun i c => K (g i) c) b

theorem Smooth.P (l : List ι) {b : Graded E} (hb : Smooth b) : Smooth (P g l b) := by
  induction l with
  | nil => exact hb
  | cons i l ih => exact ih.K (g i)

theorem P_zero (l : List ι) : P g l (0 : Graded E) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change K (g i) (P g l 0) = 0
    rw [ih, K_zero]

/-- The term at the vertex. -/
noncomputable def vertexTerm : List ι → Graded E → Graded E
  | [], _ => 0
  | i :: l, b => C (g i) (P g l b)

theorem smooth_zero : Smooth (0 : Graded E) := fun _ => contDiff_const

theorem Smooth.add {a b : Graded E} (ha : Smooth a) (hb : Smooth b) : Smooth (a + b) := fun n =>
  (ha n).add (hb n)

theorem Smooth.sub {a b : Graded E} (ha : Smooth a) (hb : Smooth b) : Smooth (a - b) := fun n =>
  (ha n).sub (hb n)

theorem Smooth.smul (r : ℝ) {a : Graded E} (ha : Smooth a) : Smooth (r • a) := fun n =>
  (ha n).const_smul r

theorem Smooth.sum {κ : Type*} (s : Finset κ) {a : κ → Graded E} (ha : ∀ i ∈ s, Smooth (a i)) :
    Smooth (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smooth_zero (E := E)
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (ha i (mem_insert_self _ _)).add (ih fun j hj => ha j (mem_insert_of_mem hj))

theorem K_sum (i : Diffeo E) {κ : Type*} (s : Finset κ) {a : κ → Graded E}
    (ha : ∀ j ∈ s, Smooth (a j)) : K i (∑ j ∈ s, a j) = ∑ j ∈ s, K i (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using K_zero i
  | insert j s hj ih =>
    have h : ∀ k ∈ s, Smooth (a k) := fun k hk => ha k (mem_insert_of_mem hk)
    rw [sum_insert hj, sum_insert hj, K_add i (ha j (mem_insert_self _ _)) (Smooth.sum s h), ih h]

/-- The derivative of an iterated cone. -/
theorem D_P (l : List ι) {b : Graded E} (hb : Smooth b) :
    D (P g l b) = (∑ j ∈ range l.length, (-1 : ℝ) ^ j • P g (l.eraseIdx j) b) +
      (-1 : ℝ) ^ l.length • P g l (D b) - vertexTerm g l b := by
  induction l with
  | nil => simp [P, vertexTerm]
  | cons i l ih =>
    have hP : Smooth (P g l b) := hb.P g l
    have h1 : D (P g (i :: l) b) = P g l b - C (g i) (P g l b) - K (g i) (D (P g l b)) := by
      have h := D_K (g i) hP
      change D (K (g i) (P g l b)) = _
      rw [← h, add_sub_cancel_right]
    have hs : ∀ j ∈ range l.length, Smooth ((-1 : ℝ) ^ j • P g (l.eraseIdx j) b) :=
      fun j _ => (hb.P g _).smul _
    have hv : Smooth (vertexTerm g l b) := by
      cases l with
      | nil => exact smooth_zero
      | cons k l => exact Smooth.C _ _
    have hKv : K (g i) (vertexTerm g l b) = 0 := by
      cases l with
      | nil => exact K_zero _
      | cons k l => exact K_C _ _ _
    have h2 : K (g i) (D (P g l b)) =
        (∑ j ∈ range l.length, (-1 : ℝ) ^ j • P g ((i :: l).eraseIdx (j + 1)) b) +
          (-1 : ℝ) ^ l.length • P g (i :: l) (D b) := by
      have hx : Smooth ((-1 : ℝ) ^ l.length • P g l (D b)) := (hb.D.P g l).smul _
      have e' : D (P g l b) + vertexTerm g l b =
          (∑ j ∈ range l.length, (-1 : ℝ) ^ j • P g (l.eraseIdx j) b) +
            (-1 : ℝ) ^ l.length • P g l (D b) := by
        rw [ih, sub_add_cancel]
      have h3 := congrArg (K (g i)) e'
      rw [K_add _ hP.D hv, hKv, add_zero, K_add _ (Smooth.sum _ hs) hx, K_sum _ _ hs] at h3
      rw [h3]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        rw [K_smul]
        rfl
      · rw [K_smul]
        rfl
    have h5 : ∑ j ∈ range l.length, (-1 : ℝ) ^ (j + 1) • P g ((i :: l).eraseIdx (j + 1)) b =
        -∑ j ∈ range l.length, (-1 : ℝ) ^ j • P g ((i :: l).eraseIdx (j + 1)) b := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => neg_pow_smul j _
    change D (P g (i :: l) b) =
      (∑ j ∈ range (l.length + 1), (-1 : ℝ) ^ j • P g ((i :: l).eraseIdx j) b) +
        (-1 : ℝ) ^ (l.length + 1) • P g (i :: l) (D b) - C (g i) (P g l b)
    rw [h1, h2, sum_range_succ', pow_zero, one_smul, List.eraseIdx_cons_zero, h5, neg_pow_smul]
    abel

/-! ### Whitney forms -/

variable (φ : ι → E → ℝ)

/-- Multiplication by a function of the partition. -/
noncomputable def M (i : ι) (b : Graded E) : Graded E := fun n z => φ i z • b n z

/-- Wedge with the differential of a function of the partition. -/
noncomputable def W1 (i : ι) (b : Graded E) : Graded E
  | 0 => 0
  | n + 1 => fun z => alternatizeUncurryFin ((fderiv ℝ (φ i) z).smulRight (b n z))

variable {φ}

theorem Smooth.M (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (i : ι) {b : Graded E} (hb : Smooth b) :
    Smooth (M φ i b) := fun n => (hφ i).smul (hb n)

theorem D_M (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (i : ι) {b : Graded E} (hb : Smooth b) :
    D (M φ i b) = W1 φ i b + M φ i (D b) := by
  funext n
  cases n with
  | zero =>
    funext z
    ext v
    simp [Whitney.D, Whitney.M, W1]
  | succ n =>
    funext z
    have h1 : DifferentiableAt ℝ (φ i) z := (hφ i).differentiable (by simp) z
    have h2 : DifferentiableAt ℝ (b n) z := (hb n).differentiable (by simp) z
    change alternatizeUncurryFin (fderiv ℝ (fun y => φ i y • b n y) z) =
      alternatizeUncurryFin ((fderiv ℝ (φ i) z).smulRight (b n z)) +
        φ i z • alternatizeUncurryFin (fderiv ℝ (b n) z)
    rw [fderiv_fun_smul h1 h2, alternatizeUncurryFin_add, alternatizeUncurryFin_smul]
    exact add_comm _ _

theorem Smooth.W1 (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (i : ι) {b : Graded E} (hb : Smooth b) :
    Smooth (W1 φ i b) := by
  have h : Whitney.W1 φ i b =
      Whitney.D (Whitney.M φ i b) - Whitney.M φ i (Whitney.D b) := by
    rw [D_M hφ i hb, add_sub_cancel_right]
  rw [h]
  exact (hb.M hφ i).D.sub (hb.D.M hφ i)

theorem D_W1 (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (i : ι) {b : Graded E} (hb : Smooth b) :
    D (W1 φ i b) = -W1 φ i (D b) := by
  have h1 : D (M φ i b) = W1 φ i b + M φ i (D b) := D_M hφ i hb
  have h2 := congrArg D h1
  rw [D_D (hb.M hφ i), D_add (hb.W1 hφ i) (hb.D.M hφ i), D_M hφ i hb.D, D_D hb] at h2
  have h3 : M φ i (0 : Graded E) = 0 := by
    funext n z
    ext v
    simp [Whitney.M]
  rw [h3, add_zero] at h2
  exact eq_neg_of_add_eq_zero_left h2.symm

/-- The iterated wedge. -/
noncomputable def EW (φ : ι → E → ℝ) (l : List ι) (b : Graded E) : Graded E :=
  l.foldr (fun i c => W1 φ i c) b

theorem Smooth.EW (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (l : List ι) {b : Graded E} (hb : Smooth b) :
    Smooth (EW φ l b) := by
  induction l with
  | nil => exact hb
  | cons i l ih => exact ih.W1 hφ i

theorem W1_smul (i : ι) (r : ℝ) (b : Graded E) : W1 φ i (r • b) = r • W1 φ i b := by
  funext n
  cases n with
  | zero =>
    funext z
    ext v
    simp [W1]
  | succ n =>
    funext z
    change alternatizeUncurryFin ((fderiv ℝ (φ i) z).smulRight (r • b n z)) =
      r • alternatizeUncurryFin ((fderiv ℝ (φ i) z).smulRight (b n z))
    rw [← alternatizeUncurryFin_smul]
    congr 1
    ext u v
    exact smul_comm _ _ _

theorem D_EW (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (l : List ι) {b : Graded E} (hb : Smooth b) :
    D (EW φ l b) = (-1 : ℝ) ^ l.length • EW φ l (D b) := by
  induction l with
  | nil => simp [EW]
  | cons i l ih =>
    change D (W1 φ i (EW φ l b)) = _
    rw [D_W1 hφ i (hb.EW hφ l), ih, W1_smul, List.length_cons, neg_pow_smul]
    rfl

/-- The value of `W1` depends only on the value of the form at the point. -/
theorem W1_apply_sum {κ : Type*} (s : Finset κ) (i : ι) (b : κ → Graded E) (c : Graded E) (z : E)
    (h : ∀ n, c n z = ∑ k ∈ s, b k n z) (n : ℕ) :
    W1 φ i c n z = ∑ k ∈ s, W1 φ i (b k) n z := by
  cases n with
  | zero => exact (sum_const_zero.trans rfl).symm
  | succ n =>
    change alternatizeUncurryFin ((fderiv ℝ (φ i) z).smulRight (c n z)) =
      ∑ k ∈ s, alternatizeUncurryFin ((fderiv ℝ (φ i) z).smulRight (b k n z))
    have e : (fderiv ℝ (φ i) z).smulRight (c n z) =
        ∑ k ∈ s, (fderiv ℝ (φ i) z).smulRight (b k n z) := by
      refine ContinuousLinearMap.ext fun u => ?_
      rw [_root_.sum_apply]
      change fderiv ℝ (φ i) z u • c n z = ∑ k ∈ s, fderiv ℝ (φ i) z u • b k n z
      rw [h, smul_sum]
    rw [e]
    exact map_sum (alternatizeUncurryFinCLM ℝ E ℂ) _ _

variable [Fintype ι]

/-- The differentials of a partition of unity sum to zero, so a slot can be summed out. -/
theorem sum_EW_insert (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) {U : Set E} (hU : IsOpen U)
    (h1 : ∀ z ∈ U, ∑ i, φ i z = 1) (c : Graded E) {m : ℕ} (k : Fin (m + 1)) (y : Fin m → ι)
    (z : E) (hz : z ∈ U) (n : ℕ) :
    ∑ t, EW φ (List.ofFn (Fin.insertNth k t y)) c n z = 0 := by
  have h0 : ∑ i, fderiv ℝ (φ i) z = 0 := by
    have e : (fun w => ∑ i, φ i w) =ᶠ[nhds z] fun _ => (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hz) h1
    rw [← fderiv_fun_sum fun i _ => (hφ i).differentiable (by simp) z, e.fderiv_eq,
      fderiv_fun_const]
  have base : ∀ (b : Graded E) (n : ℕ), ∑ t, W1 φ t b n z = 0 := by
    intro b n
    cases n with
    | zero => exact sum_const_zero
    | succ n =>
      have e : ∑ t, (fderiv ℝ (φ t) z).smulRight (b n z) = 0 := by
        refine ContinuousLinearMap.ext fun u => ?_
        rw [_root_.sum_apply]
        change ∑ t, fderiv ℝ (φ t) z u • b n z = 0
        rw [← sum_smul, ← _root_.sum_apply, h0, _root_.zero_apply,
          zero_smul]
      have h := map_sum (alternatizeUncurryFinCLM ℝ E ℂ)
        (fun t => (fderiv ℝ (φ t) z).smulRight (b n z)) univ
      rw [e, _root_.map_zero] at h
      exact h.symm
  induction m generalizing n with
  | zero =>
    have hk : k = 0 := Subsingleton.elim (α := Fin 1) k 0
    subst hk
    simp only [Fin.insertNth_zero', List.ofFn_cons]
    exact base (EW φ (List.ofFn y) c) n
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.insertNth_zero', List.ofFn_cons]
      exact base (EW φ (List.ofFn y) c) n
    | succ k =>
      have e : ∀ t, List.ofFn (Fin.insertNth k.succ t y) =
          y 0 :: List.ofFn (Fin.insertNth k t (Fin.tail y)) := by
        intro t
        conv_lhs => rw [← Fin.cons_self_tail y]
        rw [Fin.insertNth_succ_cons, List.ofFn_cons]
      simp only [e]
      have h := W1_apply_sum (φ := φ) univ (y 0)
        (fun t => EW φ (List.ofFn (Fin.insertNth k t (Fin.tail y))) c)
        (fun n w => ∑ t, EW φ (List.ofFn (Fin.insertNth k t (Fin.tail y))) c n w) z
        (fun n => rfl) n
      refine h.symm.trans ?_
      cases n with
      | zero => rfl
      | succ n =>
        change alternatizeUncurryFin ((fderiv ℝ (φ (y 0)) z).smulRight
          (∑ t, EW φ (List.ofFn (Fin.insertNth k t (Fin.tail y))) c n z)) = 0
        rw [ih k (Fin.tail y) n]
        have e0 : (fderiv ℝ (φ (y 0)) z).smulRight (0 : E [⋀^Fin n]→L[ℝ] ℂ) = 0 := by
          ext u v
          simp
        rw [e0]
        exact map_zero (alternatizeUncurryFinCLM ℝ E ℂ)

/-- Sum of all the iterated wedges. -/
noncomputable def ZW (φ : ι → E → ℝ) (m : ℕ) (β : (Fin m → ι) → Graded E) : Graded E :=
  ∑ x, EW φ (List.ofFn x) (β x)

/-- The Whitney sum with `m` differentials. -/
noncomputable def WW (φ : ι → E → ℝ) (m : ℕ) (β : (Fin (m + 1) → ι) → Graded E) : Graded E :=
  ∑ x, M φ (x 0) (EW φ (List.ofFn (Fin.tail x)) (β x))

theorem D_sum {κ : Type*} (s : Finset κ) {a : κ → Graded E} (ha : ∀ i ∈ s, Smooth (a i)) :
    D (∑ i ∈ s, a i) = ∑ i ∈ s, D (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D_zero (E := E)
  | insert i s hi ih =>
    have h : ∀ k ∈ s, Smooth (a k) := fun k hk => ha k (mem_insert_of_mem hk)
    rw [sum_insert hi, sum_insert hi, D_add (ha i (mem_insert_self _ _)) (Smooth.sum s h), ih h]

theorem D_WW (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (m : ℕ) (β : (Fin (m + 1) → ι) → Graded E)
    (hβ : ∀ x, Smooth (β x)) :
    D (WW φ m β) = ZW φ (m + 1) β + (-1 : ℝ) ^ m • WW φ m (fun x => D (β x)) := by
  unfold WW ZW
  rw [D_sum _ fun x _ => ((hβ x).EW hφ _).M hφ _, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [D_M hφ _ ((hβ x).EW hφ _), D_EW hφ _ (hβ x), List.length_ofFn]
  congr 1
  · conv_rhs => rw [← Fin.cons_self_tail x]
    rw [List.ofFn_cons, Fin.cons_self_tail]
    rfl
  · funext n z
    exact smul_comm (φ (x 0) z) ((-1 : ℝ) ^ m) (EW φ (List.ofFn (Fin.tail x)) (D (β x)) n z)

theorem EW_apply_sum {κ : Type*} (s : Finset κ) (l : List ι) (b : κ → Graded E) (c : Graded E)
    (r : κ → ℝ) (z : E) (h : ∀ n, c n z = ∑ k ∈ s, r k • b k n z) (n : ℕ) :
    EW φ l c n z = ∑ k ∈ s, r k • EW φ l (b k) n z := by
  induction l generalizing n with
  | nil => exact h n
  | cons i l ih =>
    change W1 φ i (EW φ l c) n z = ∑ k ∈ s, r k • W1 φ i (EW φ l (b k)) n z
    have h1 := W1_apply_sum (φ := φ) s i (fun k => r k • EW φ l (b k)) (EW φ l c) z
      (fun n => ih n) n
    rw [h1]
    refine sum_congr rfl fun k _ => ?_
    rw [W1_smul]
    rfl

/-- The Whitney sum of a coboundary. -/
theorem WW_delta (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) {U : Set E} (hU : IsOpen U)
    (h1 : ∀ z ∈ U, ∑ i, φ i z = 1) (m : ℕ) (β : (Fin (m + 1) → ι) → Graded E)
    (γ : (Fin (m + 2) → ι) → Graded E) (z : E) (hz : z ∈ U) (n : ℕ)
    (hγ : ∀ x n', n' + (m + 1) = n → γ x n' z = ∑ j : Fin (m + 2),
      (-1 : ℝ) ^ (j : ℕ) • β (x ∘ j.succAbove) n' z) :
    WW φ (m + 1) γ n z = ZW φ (m + 1) β n z := by
  -- only the degree `n - (m + 1)` of `γ` enters
  set γ' : (Fin (m + 2) → ι) → Graded E := fun x n' w =>
    ∑ j : Fin (m + 2), (-1 : ℝ) ^ (j : ℕ) • β (x ∘ j.succAbove) n' w with hγ'
  have dep : ∀ (l : List ι) (c c' : Graded E) (n : ℕ),
      (∀ n', n' + l.length = n → c n' z = c' n' z) → EW φ l c n z = EW φ l c' n z := by
    intro l
    induction l with
    | nil => intro c c' n h; exact h n rfl
    | cons i l ih =>
      intro c c' n h
      cases n with
      | zero => rfl
      | succ n =>
        change alternatizeUncurryFin ((fderiv ℝ (φ i) z).smulRight (EW φ l c n z)) =
          alternatizeUncurryFin ((fderiv ℝ (φ i) z).smulRight (EW φ l c' n z))
        rw [ih c c' n fun n' hn => h n' (by rw [List.length_cons]; omega)]
  have e1 : WW φ (m + 1) γ n z = WW φ (m + 1) γ' n z := by
    unfold WW
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun x _ => ?_
    change φ (x 0) z • EW φ (List.ofFn (Fin.tail x)) (γ x) n z =
      φ (x 0) z • EW φ (List.ofFn (Fin.tail x)) (γ' x) n z
    rw [dep _ (γ x) (γ' x) n fun n' hn => hγ x n' (by rwa [List.length_ofFn] at hn)]
  rw [e1]
  unfold WW ZW
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
    ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 2) => ι), Fintype.sum_prod_type]
  have term : ∀ (i : ι) (y : Fin (m + 1) → ι),
      M φ ((Fin.consEquiv fun _ : Fin (m + 2) => ι) (i, y) 0)
        (EW φ (List.ofFn (Fin.tail ((Fin.consEquiv fun _ : Fin (m + 2) => ι) (i, y))))
          (γ' ((Fin.consEquiv fun _ : Fin (m + 2) => ι) (i, y)))) n z =
      φ i z • EW φ (List.ofFn y) (β y) n z + ∑ k : Fin (m + 1), (-1 : ℝ) ^ ((k : ℕ) + 1) •
        (φ i z • EW φ (List.ofFn y) (β (Fin.cons i (k.removeNth y))) n z) := by
    intro i y
    change φ i z • EW φ (List.ofFn y) (γ' (Fin.cons i y)) n z = _
    rw [EW_apply_sum univ (List.ofFn y)
      (fun j : Fin (m + 2) => β ((Fin.cons i y : Fin (m + 2) → ι) ∘ j.succAbove))
      (γ' (Fin.cons i y)) (fun j => (-1 : ℝ) ^ (j : ℕ)) z (fun _ => rfl) n,
      smul_sum, Fin.sum_univ_succ]
    have c0 : (Fin.cons i y : Fin (m + 2) → ι) ∘ (0 : Fin (m + 2)).succAbove = y := by
      funext a
      simp
    have c1 : ∀ k : Fin (m + 1), (Fin.cons i y : Fin (m + 2) → ι) ∘ k.succ.succAbove =
        Fin.cons i (k.removeNth y) := by
      intro k
      funext a
      cases a using Fin.cases with
      | zero => simp
      | succ a => simp [Fin.removeNth]
    rw [Fin.val_zero, pow_zero, one_smul, c0]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [c1, Fin.val_succ, smul_comm]
  simp only [term, sum_add_distrib]
  have first : ∑ i, ∑ y : Fin (m + 1) → ι, φ i z • EW φ (List.ofFn y) (β y) n z =
      ∑ y : Fin (m + 1) → ι, EW φ (List.ofFn y) (β y) n z := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_smul, h1 z hz, one_smul]
  have rest : ∑ i, ∑ y : Fin (m + 1) → ι, ∑ k : Fin (m + 1), (-1 : ℝ) ^ ((k : ℕ) + 1) •
      (φ i z • EW φ (List.ofFn y) (β (Fin.cons i (k.removeNth y))) n z) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    rw [← smul_sum, ← smul_sum, ← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => ι) k),
      Fintype.sum_prod_type, sum_comm]
    have h : ∀ y' : Fin m → ι, ∑ t, EW φ (List.ofFn ((Fin.insertNthEquiv (fun _ => ι) k) (t, y')))
        (β (Fin.cons i (k.removeNth ((Fin.insertNthEquiv (fun _ => ι) k) (t, y'))))) n z = 0 := by
      intro y'
      have e : ∀ t, k.removeNth ((Fin.insertNthEquiv (fun _ => ι) k) (t, y')) = y' := fun t =>
        Fin.removeNth_insertNth (α := fun _ => ι) k t y'
      simp only [e]
      exact sum_EW_insert hφ hU h1 _ k y' z hz n
    rw [sum_eq_zero fun y' _ => h y', smul_zero, smul_zero]
  rw [first, rest, add_zero]

/-! ### The homotopy -/

theorem eraseIdx_ofFn {α : Type*} {m : ℕ} (x : Fin (m + 1) → α) (j : Fin (m + 1)) :
    (List.ofFn x).eraseIdx (j : ℕ) = List.ofFn (x ∘ j.succAbove) := by
  induction m with
  | zero =>
    have hj : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    subst hj
    simp
  | succ m ih =>
    rw [List.ofFn_succ]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero, List.eraseIdx_cons_zero]
      refine congrArg List.ofFn (funext fun a => ?_)
      simp
    | succ j =>
      rw [Fin.val_succ, List.eraseIdx_cons_succ, ih (fun a => x a.succ) j]
      conv_rhs => rw [List.ofFn_succ]
      exact List.cons_eq_cons.2 ⟨by simp, congrArg List.ofFn (funext fun a => by simp)⟩

/-- The signs of the homotopy. -/
noncomputable def sgn : ℕ → ℝ
  | 0 => 1
  | m + 1 => (-1) ^ m * sgn m

/-- The homotopy between a closed form of degree `k` and its Whitney form. -/
noncomputable def hW (g : ι → Diffeo E) (φ : ι → E → ℝ) (k : ℕ) (a : Graded E) : Graded E :=
  ∑ m ∈ range k, sgn m • WW φ m (fun x => P g (List.ofFn x) a)

/-- The integral of `a` over the iterated cone with vertices `x`. -/
noncomputable def integral (g : ι → Diffeo E) {k : ℕ} (a : Graded E) (x : Fin (k + 1) → ι) : ℂ :=
  P g (List.ofFn (Fin.tail x)) a 0 ((g (x 0)).toFun 0) 0

theorem Smooth.WW (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (m : ℕ) {β : (Fin (m + 1) → ι) → Graded E}
    (hβ : ∀ x, Smooth (β x)) : Smooth (Whitney.WW φ m β) :=
  Smooth.sum _ fun x _ => ((hβ x).EW hφ _).M hφ _

/-- The Whitney form of a cochain. -/
noncomputable def whitney (φ : ι → E → ℝ) (m : ℕ) (c : (Fin (m + 1) → ι) → ℂ) : Graded E :=
  WW φ m fun x n _ => match n with
    | 0 => constOfIsEmpty ℝ E (Fin 0) (c x)
    | _ + 1 => 0

/-- **The homotopy formula**: a closed form of degree `k + 1` differs on `U` from the Whitney form
of its integrals by the derivative of `hW`. -/
theorem whitney_homotopy (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) {U : Set E} (hU : IsOpen U)
    (h1 : ∀ z ∈ U, ∑ i, φ i z = 1) {a : Graded E} (ha : Smooth a) (hcl : D a = 0) (k : ℕ)
    (z : E) (hz : z ∈ U) :
    D (hW g φ (k + 1) a) (k + 1) z = a (k + 1) z +
      sgn k • whitney φ (k + 1) (integral g (k := k + 1) a) (k + 1) z := by
  set β : (m : ℕ) → (Fin m → ι) → Graded E := fun m x => P g (List.ofFn x) a with hβ
  have hβs : ∀ m x, Smooth (β m x) := fun m x => ha.P g _
  set Zm : ℕ → E [⋀^Fin (k + 1)]→L[ℝ] ℂ := fun m => ZW φ (m + 1) (β (m + 1)) (k + 1) z with hZ
  -- the derivative of an iterated cone
  have hD : ∀ (m : ℕ) (x : Fin (m + 1) → ι),
      D (β (m + 1) x) = (∑ j : Fin (m + 1), (-1 : ℝ) ^ (j : ℕ) • β m (x ∘ j.succAbove)) -
        C (g (x 0)) (β m (Fin.tail x)) := by
    intro m x
    have h := D_P g (List.ofFn x) ha
    rw [hcl, P_zero, smul_zero', add_zero, List.length_ofFn] at h
    have e : vertexTerm g (List.ofFn x) a = C (g (x 0)) (β m (Fin.tail x)) := by
      rw [List.ofFn_succ]
      rfl
    rw [e, ← Fin.sum_univ_eq_sum_range (fun j => (-1 : ℝ) ^ j • P g ((List.ofFn x).eraseIdx j) a)]
      at h
    simp only [eraseIdx_ofFn] at h
    exact h
  have hDn : ∀ (m : ℕ) (x : Fin (m + 1) → ι) (n : ℕ),
      D (β (m + 1) x) (n + 1) z =
        ∑ j : Fin (m + 1), (-1 : ℝ) ^ (j : ℕ) • β m (x ∘ j.succAbove) (n + 1) z := by
    intro m x n
    rw [hD]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
    exact sub_zero _
  have first : WW φ 0 (fun x => D (β 1 x)) (k + 1) z = a (k + 1) z := by
    unfold WW
    rw [Finset.sum_apply, Finset.sum_apply]
    have e : ∀ x : Fin 1 → ι, M φ (x 0) (EW φ (List.ofFn (Fin.tail x)) (D (β 1 x))) (k + 1) z =
        φ (x 0) z • a (k + 1) z := by
      intro x
      change φ (x 0) z • D (β 1 x) (k + 1) z = _
      rw [hDn 0 x k, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
      have e0 : β 0 (x ∘ (0 : Fin 1).succAbove) = a := by
        change P g (List.ofFn (x ∘ (0 : Fin 1).succAbove)) a = a
        rw [List.ofFn_zero]
        rfl
      rw [e0]
    simp only [e]
    rw [← sum_smul]
    have h : ∑ x : Fin 1 → ι, φ (x 0) z = 1 := by
      rw [← h1 z hz]
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun x => rfl
    rw [h, one_smul]
  have later : ∀ m, m + 1 ≤ k → WW φ (m + 1) (fun x => D (β (m + 2) x)) (k + 1) z = Zm m := by
    intro m hm
    refine WW_delta hφ hU h1 m (β (m + 1)) _ z hz (k + 1) fun x n' hn => ?_
    obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 1 := ⟨n' - 1, by omega⟩
    exact hDn (m + 1) x n''
  have term : ∀ m, D (sgn m • WW φ m (β (m + 1))) (k + 1) z =
      sgn m • (Zm m + (-1 : ℝ) ^ m • WW φ m (fun x => D (β (m + 1 + 0) x)) (k + 1) z) := by
    intro m
    rw [D_smul, D_WW hφ m _ (hβs _)]
    rfl
  have tele : ∀ N, N ≤ k →
      ∑ m ∈ range (N + 1), D (sgn m • WW φ m (β (m + 1))) (k + 1) z =
        a (k + 1) z + sgn N • Zm N := by
    intro N
    induction N with
    | zero =>
      intro _
      rw [sum_range_one, term, pow_zero, one_smul]
      change (1 : ℝ) • (Zm 0 + WW φ 0 (fun x => D (β 1 x)) (k + 1) z) = _
      rw [first, one_smul, show sgn 0 = 1 from rfl, one_smul]
      exact add_comm _ _
    | succ N ih =>
      intro hN
      rw [sum_range_succ, ih (by omega), term]
      change _ + sgn (N + 1) • (Zm (N + 1) +
        (-1 : ℝ) ^ (N + 1) • WW φ (N + 1) (fun x => D (β (N + 2) x)) (k + 1) z) = _
      rw [later N hN, smul_add, smul_smul]
      have e : sgn (N + 1) * (-1 : ℝ) ^ (N + 1) = -sgn N := by
        have h : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        change (-1 : ℝ) ^ N * sgn N * (-1 : ℝ) ^ (N + 1) = _
        rw [pow_succ]
        linear_combination (-sgn N) * h
      rw [e]
      ext v
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        Complex.real_smul, Complex.ofReal_neg]
      ring
  have last : Zm k = whitney φ (k + 1) (integral g (k := k + 1) a) (k + 1) z := by
    refine (WW_delta hφ hU h1 k (β (k + 1)) _ z hz (k + 1) fun x n' hn => ?_).symm
    obtain rfl : n' = 0 := by omega
    have h : D (β (k + 2) x) 0 z = 0 := rfl
    rw [hD (k + 1) x] at h
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply] at h
    exact (sub_eq_zero.1 h).symm
  have total : D (hW g φ (k + 1) a) (k + 1) z =
      ∑ m ∈ range (k + 1), D (sgn m • WW φ m (β (m + 1))) (k + 1) z := by
    unfold hW
    rw [D_sum _ fun m _ => (Smooth.WW hφ m (hβs _)).smul _, Finset.sum_apply, Finset.sum_apply]
  rw [total, tele k le_rfl, last]

end RankOneMERigidity.Lib.Whitney
