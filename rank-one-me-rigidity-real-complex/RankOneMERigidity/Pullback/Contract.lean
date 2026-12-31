/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.Tuples

/-!
# The retraction onto the Rips complex and the homotopy

If the cycles of the Rips complex bound in it, there is an equivariant chain map from the full
simplex onto the Rips complex, and an equivariant homotopy between the identity and any
equivariant family of chain maps into the Rips complex. Both depend measurably on the family.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Pull

open Finset Finsupp MeasureTheory Lib.Chains

variable {G : Type} [Group G] [Countable G] (R : Sc G)

/-- The chain lives in the Rips complex. -/
def IsR {n : ℕ} (z : Ch G n) : Prop := ∀ t ∈ z.support, Rips R t

theorem isR_zero {n : ℕ} : IsR R (0 : Ch G n) := fun t ht => by simp at ht

theorem isR_add {n : ℕ} {a b : Ch G n} (ha : IsR R a) (hb : IsR R b) : IsR R (a + b) := by
  classical
  intro t ht
  rcases mem_union.1 (support_add ht) with h | h
  exacts [ha t h, hb t h]

theorem isR_sub {n : ℕ} {a b : Ch G n} (ha : IsR R a) (hb : IsR R b) : IsR R (a - b) := by
  classical
  intro t ht
  rcases mem_union.1 (support_sub ht) with h | h
  exacts [ha t h, hb t h]

theorem isR_smul {n : ℕ} {a : Ch G n} (r : ℝ) (ha : IsR R a) : IsR R (r • a) :=
  fun t ht => ha t (support_smul ht)

theorem isR_single {n : ℕ} {t : Fin n → G} (h : Rips R t) (r : ℝ) : IsR R (single t r) := by
  intro u hu
  rw [mem_singleton.1 (support_single_subset hu)]
  exact h

theorem isR_lc {n m : ℕ} (f : (Fin m → G) → Ch G n) (z : Ch G m)
    (h : ∀ x ∈ z.support, IsR R (f x)) : IsR R (linearCombination ℝ f z) := by
  rw [linearCombination_apply]
  exact Finset.sum_induction _ (IsR R) (fun _ _ => isR_add R) (isR_zero R)
    fun x hx => isR_smul R _ (h x hx)

theorem isR_push {n : ℕ} (s : G) {z : Ch G n} (hz : IsR R z) : IsR R (push (s * ·) n z) := by
  classical
  intro t ht
  rw [show push (s * ·) n z = mapDomain (fun x => (s * ·) ∘ x) z from rfl] at ht
  obtain ⟨x, hx, rfl⟩ := mem_image.1 (mapDomain_support ht)
  exact (rips_mul R s x).2 (hz x hx)

theorem isR_bd {n : ℕ} {z : Ch G (n + 1)} (hz : IsR R z) : IsR R (bd n z) := by
  have h : ∀ x : Fin (n + 1) → G, Rips R x → IsR R (bd n (single x 1)) := by
    intro x hx
    rw [bd_single]
    exact Finset.sum_induction _ (IsR R) (fun _ _ => isR_add R) (isR_zero R)
      fun j _ => isR_smul R _ (isR_single R (rips_comp R hx _) _)
  have e : bd n z = linearCombination ℝ (fun x => bd n (single x 1)) z := by
    have e : bd n = linearCombination ℝ (fun x : Fin (n + 1) → G => bd n (single x 1)) := by
      refine lhom_ext' fun x => LinearMap.ext_ring ?_
      simp
    exact LinearMap.congr_fun e z
  rw [e]
  exact isR_lc R _ _ fun x hx => h x (hz x hx)

theorem push_push (s t : G) {n : ℕ} (z : Ch G n) :
    push (s * ·) n (push (t * ·) n z) = push ((s * t) * ·) n z := by
  change mapDomain _ (mapDomain _ z) = mapDomain _ z
  rw [← mapDomain_comp]
  congr 1
  funext x i
  exact (mul_assoc _ _ _).symm

theorem push_one {n : ℕ} (z : Ch G n) : push ((1 : G) * ·) n z = z := by
  change mapDomain _ z = z
  have e : (fun x : Fin n → G => ((1 : G) * ·) ∘ x) = id := by
    funext x i
    exact one_mul _
  rw [e, mapDomain_id]

/-- Cycles of the Rips complex bound in it. -/
def Fills : Prop := ∀ (j : ℕ) (z : Ch G (j + 1)), IsR R z → bd j z = 0 →
  ∃ u : Ch G (j + 2), IsR R u ∧ bd (j + 1) u = z

/-! ### The contraction -/

open Classical in
/-- A chosen filling. -/
def fill {j : ℕ} (z : Ch G (j + 1)) : Ch G (j + 2) :=
  if h : ∃ u : Ch G (j + 2), IsR R u ∧ bd (j + 1) u = z then h.choose else 0

theorem isR_fill {j : ℕ} (z : Ch G (j + 1)) : IsR R (fill R z) := by
  unfold fill
  split
  · rename_i h
    exact h.choose_spec.1
  · exact isR_zero R

theorem bd_fill (hF : Fills R) {j : ℕ} {z : Ch G (j + 1)} (hz : IsR R z) (h : bd j z = 0) :
    bd (j + 1) (fill R z) = z := by
  unfold fill
  rw [dif_pos (hF j z hz h)]
  exact (hF j z hz h).choose_spec.2

open Classical in
/-- The contraction of the augmented Rips complex. -/
def contr : (j : ℕ) → Ch G j →ₗ[ℝ] Ch G (j + 1)
  | 0 => linearCombination ℝ fun _ => single (fun _ => (1 : G)) 1
  | j + 1 => linearCombination ℝ fun x =>
      if Rips R x then fill R (single x 1 - contr j (bd j (single x 1))) else 0

theorem rips_one {n : ℕ} (h : R.near 1 1) : Rips R (fun _ : Fin n => (1 : G)) := fun _ _ => h

theorem isR_contr (h1 : R.near 1 1) : ∀ (j : ℕ) (z : Ch G j), IsR R (contr R j z) := by
  intro j z
  cases j with
  | zero => exact isR_lc R _ _ fun _ _ => isR_single R (rips_one R h1) _
  | succ j =>
    refine isR_lc R _ _ fun x _ => ?_
    split
    exacts [isR_fill R _, isR_zero R]

theorem bd_contr (hF : Fills R) (h1 : R.near 1 1) : ∀ (j : ℕ) (z : Ch G (j + 1)), IsR R z →
    bd (j + 1) (contr R (j + 1) z) = z - contr R j (bd j z) := by
  -- it is enough to check this on the simplices
  have lin : ∀ j : ℕ, (∀ x : Fin (j + 1) → G, Rips R x →
      bd (j + 1) (contr R (j + 1) (single x 1)) = single x 1 - contr R j (bd j (single x 1))) →
      ∀ z : Ch G (j + 1), IsR R z →
        bd (j + 1) (contr R (j + 1) z) = z - contr R j (bd j z) := by
    intro j h z hz
    set A : Ch G (j + 1) →ₗ[ℝ] Ch G (j + 1) := (bd (j + 1)).comp (contr R (j + 1)) with hA
    set B : Ch G (j + 1) →ₗ[ℝ] Ch G (j + 1) := LinearMap.id - (contr R j).comp (bd j) with hB
    have e : A z = B z := by
      conv_lhs => rw [← sum_single z]
      conv_rhs => rw [← sum_single z]
      rw [map_finsuppSum, map_finsuppSum]
      refine sum_congr rfl fun x hx => ?_
      have es : single x (z x) = z x • single x (1 : ℝ) := by rw [smul_single_one]
      change A (single x (z x)) = B (single x (z x))
      rw [es, map_smul, map_smul]
      exact congrArg _ (h x (hz x hx))
    exact e
  have key : ∀ (j : ℕ) (x : Fin (j + 1) → G), Rips R x →
      bd j (single x 1 - contr R j (bd j (single x 1))) = 0 →
      bd (j + 1) (contr R (j + 1) (single x 1)) = single x 1 - contr R j (bd j (single x 1)) := by
    intro j x hx hc
    have e : contr R (j + 1) (single x 1) = fill R (single x 1 - contr R j (bd j (single x 1))) := by
      rw [contr, linearCombination_single, one_smul, if_pos hx]
    rw [e]
    exact bd_fill R hF (isR_sub R (isR_single R hx _) (isR_contr R h1 _ _)) hc
  intro j
  induction j with
  | zero =>
    refine lin 0 fun x hx => key 0 x hx ?_
    have h0 : bd 0 (contr R 0 (bd 0 (single x 1))) = bd 0 (single x 1) := by
      have e : ∀ c : Ch G 0, bd 0 (contr R 0 c) = c := by
        intro c
        have e : (bd 0).comp (contr R 0) = LinearMap.id := by
          refine lhom_ext' fun t => LinearMap.ext_ring ?_
          have ht : (fun i : Fin 1 => (1 : G)) ∘ Fin.succAbove (0 : Fin 1) = t := Subsingleton.elim _ _
          change bd 0 (contr R 0 (single t 1)) = single t 1
          rw [contr, linearCombination_single, one_smul, bd_single, Fin.sum_univ_one,
            Fin.val_zero, pow_zero, one_smul]
          exact congrArg (fun a => single a (1 : ℝ)) (Subsingleton.elim _ _)
        exact LinearMap.congr_fun e c
      exact e _
    rw [map_sub, h0, sub_self]
  | succ j ih =>
    refine lin (j + 1) fun x hx => key (j + 1) x hx ?_
    have h := ih (bd (j + 1) (single x 1)) (isR_bd R (isR_single R hx _))
    rw [bd_bd, map_zero, sub_zero] at h
    rw [map_sub, h, sub_self]

/-! ### The retraction -/

/-- The simplex moved so that its first vertex is `1`. -/
def base {j : ℕ} (x : Fin (j + 1) → G) : Fin (j + 1) → G := ((x 0)⁻¹ * ·) ∘ x

theorem base_mul (s : G) {j : ℕ} (x : Fin (j + 1) → G) : base ((s * ·) ∘ x) = base x := by
  funext i
  simp [base, mul_assoc]

theorem push_base {j : ℕ} (x : Fin (j + 1) → G) :
    push (x 0 * ·) (j + 1) (single (base x) 1) = single x 1 := by
  rw [push_single]
  congr 1
  funext i
  exact mul_inv_cancel_left _ _

/-- The equivariant chain map onto the Rips complex. -/
def retr : (j : ℕ) → Ch G j →ₗ[ℝ] Ch G j
  | 0 => LinearMap.id
  | j + 1 => linearCombination ℝ fun x =>
      push (x 0 * ·) (j + 1) (contr R j (retr j (bd j (single (base x) 1))))

theorem retr_single {j : ℕ} (x : Fin (j + 1) → G) : retr R (j + 1) (single x 1) =
    push (x 0 * ·) (j + 1) (contr R j (retr R j (bd j (single (base x) 1)))) := by
  rw [retr, linearCombination_single, one_smul]

theorem isR_retr (h1 : R.near 1 1) (j : ℕ) (z : Ch G (j + 1)) : IsR R (retr R (j + 1) z) :=
  isR_lc R _ _ fun _ _ => isR_push R _ (isR_contr R h1 _ _)

theorem retr_push (s : G) : ∀ (j : ℕ) (z : Ch G j),
    retr R j (push (s * ·) j z) = push (s * ·) j (retr R j z) := by
  intro j z
  cases j with
  | zero => rfl
  | succ j =>
    have e : (retr R (j + 1)).comp (push (s * ·) (j + 1)) =
        (push (s * ·) (j + 1)).comp (retr R (j + 1)) := by
      refine lhom_ext' fun x => LinearMap.ext_ring ?_
      change retr R (j + 1) (push (s * ·) (j + 1) (single x 1)) =
        push (s * ·) (j + 1) (retr R (j + 1) (single x 1))
      rw [push_single, retr_single, retr_single, base_mul, push_push]
      rfl
    exact LinearMap.congr_fun e z

theorem bd_retr (hF : Fills R) (h1 : R.near 1 1) : ∀ (j : ℕ) (z : Ch G (j + 1)),
    bd j (retr R (j + 1) z) = retr R j (bd j z) := by
  have lin : ∀ j : ℕ, (∀ x : Fin (j + 1) → G,
      bd j (retr R (j + 1) (single x 1)) = retr R j (bd j (single x 1))) →
      ∀ z : Ch G (j + 1), bd j (retr R (j + 1) z) = retr R j (bd j z) := by
    intro j h z
    have e : (bd j).comp (retr R (j + 1)) = (retr R j).comp (bd j) := by
      refine lhom_ext' fun x => LinearMap.ext_ring ?_
      exact h x
    exact LinearMap.congr_fun e z
  have step : ∀ (j : ℕ) (x : Fin (j + 1) → G),
      bd j (contr R j (retr R j (bd j (single (base x) 1)))) =
        retr R j (bd j (single (base x) 1)) →
      bd j (retr R (j + 1) (single x 1)) = retr R j (bd j (single x 1)) := by
    intro j x h
    rw [retr_single, bd_push, h, ← retr_push, ← bd_push, push_base]
  intro j
  induction j with
  | zero =>
    refine lin 0 fun x => step 0 x ?_
    have e : ∀ c : Ch G 0, bd 0 (contr R 0 c) = c := by
      intro c
      have e : (bd 0).comp (contr R 0) = LinearMap.id := by
        refine lhom_ext' fun t => LinearMap.ext_ring ?_
        change bd 0 (contr R 0 (single t 1)) = single t 1
        rw [contr, linearCombination_single, one_smul, bd_single, Fin.sum_univ_one,
          Fin.val_zero, pow_zero, one_smul]
        exact congrArg (fun a => single a (1 : ℝ)) (Subsingleton.elim _ _)
      exact LinearMap.congr_fun e c
    exact e _
  | succ j ih =>
    refine lin (j + 1) fun x => step (j + 1) x ?_
    set w := retr R (j + 1) (bd (j + 1) (single (base x) 1)) with hw
    have hwR : IsR R w := isR_retr R h1 _ _
    have hwc : bd j w = 0 := by rw [hw, ih, bd_bd, map_zero]
    rw [bd_contr R hF h1 j w hwR, hwc, map_zero, sub_zero]

/-! ### The homotopy -/

variable {Ω : Type*} [MulAction G Ω] (f : Ω → (j : ℕ) → Ch G j →ₗ[ℝ] Ch G j)

/-- The homotopy between the identity and `f`. -/
def htpy : (j : ℕ) → Ω → Ch G j →ₗ[ℝ] Ch G (j + 1)
  | 0, _ => 0
  | j + 1, ω => linearCombination ℝ fun x =>
      push (x 0 * ·) (j + 2) (contr R (j + 1) (single (base x) 1 -
        f ((x 0)⁻¹ • ω) (j + 1) (single (base x) 1) -
        htpy j ((x 0)⁻¹ • ω) (bd j (single (base x) 1))))

theorem htpy_single {j : ℕ} (ω : Ω) (x : Fin (j + 1) → G) :
    htpy R f (j + 1) ω (single x 1) =
      push (x 0 * ·) (j + 2) (contr R (j + 1) (single (base x) 1 -
        f ((x 0)⁻¹ • ω) (j + 1) (single (base x) 1) -
        htpy R f j ((x 0)⁻¹ • ω) (bd j (single (base x) 1)))) := by
  rw [htpy, linearCombination_single, one_smul]

theorem isR_htpy (h1 : R.near 1 1) (j : ℕ) (ω : Ω) (z : Ch G j) : IsR R (htpy R f j ω z) := by
  cases j with
  | zero => exact isR_zero R
  | succ j => exact isR_lc R _ _ fun _ _ => isR_push R _ (isR_contr R h1 _ _)

theorem htpy_push (s : G) : ∀ (j : ℕ) (ω : Ω) (z : Ch G j),
    htpy R f j (s • ω) (push (s * ·) j z) = push (s * ·) (j + 1) (htpy R f j ω z) := by
  intro j ω z
  cases j with
  | zero => exact (map_zero (push (s * ·) 1)).symm
  | succ j =>
    have e : (htpy R f (j + 1) (s • ω)).comp (push (s * ·) (j + 1)) =
        (push (s * ·) (j + 2)).comp (htpy R f (j + 1) ω) := by
      refine lhom_ext' fun x => LinearMap.ext_ring ?_
      change htpy R f (j + 1) (s • ω) (push (s * ·) (j + 1) (single x 1)) =
        push (s * ·) (j + 2) (htpy R f (j + 1) ω (single x 1))
      have e1 : (((s * ·) ∘ x) 0)⁻¹ • s • ω = (x 0)⁻¹ • ω := by
        change (s * x 0)⁻¹ • s • ω = _
        rw [mul_inv_rev, mul_smul, inv_smul_smul]
      rw [push_single, htpy_single, htpy_single, base_mul, e1, push_push]
      rfl
    exact LinearMap.congr_fun e z

/-- The properties of an equivariant family of chain maps into the Rips complex. -/
structure ChainFamily : Prop where
  chain : ∀ ω j z, bd j (f ω (j + 1) z) = f ω j (bd j z)
  zero : ∀ ω, f ω 0 = LinearMap.id
  push : ∀ (s : G) (ω : Ω) j z, f (s • ω) j (push (s * ·) j z) = push (s * ·) j (f ω j z)
  rips : ∀ ω j (z : Ch G (j + 1)), IsR R (f ω (j + 1) z)

variable {f}

theorem bd_htpy (hF : Fills R) (h1 : R.near 1 1) (hf : ChainFamily R f) :
    ∀ (j : ℕ) (ω : Ω) (z : Ch G (j + 1)), IsR R z →
      bd (j + 1) (htpy R f (j + 1) ω z) + htpy R f j ω (bd j z) = z - f ω (j + 1) z := by
  -- it is enough to check this on the simplices
  have lin : ∀ j : ℕ, (∀ (ω : Ω) (x : Fin (j + 1) → G), Rips R x →
      bd (j + 1) (htpy R f (j + 1) ω (single x 1)) + htpy R f j ω (bd j (single x 1)) =
        single x 1 - f ω (j + 1) (single x 1)) → ∀ (ω : Ω) (z : Ch G (j + 1)), IsR R z →
      bd (j + 1) (htpy R f (j + 1) ω z) + htpy R f j ω (bd j z) = z - f ω (j + 1) z := by
    intro j h ω z hz
    set A : Ch G (j + 1) →ₗ[ℝ] Ch G (j + 1) :=
      (bd (j + 1)).comp (htpy R f (j + 1) ω) + (htpy R f j ω).comp (bd j) with hA
    set B : Ch G (j + 1) →ₗ[ℝ] Ch G (j + 1) := LinearMap.id - f ω (j + 1) with hB
    have e : A z = B z := by
      conv_lhs => rw [← sum_single z]
      conv_rhs => rw [← sum_single z]
      rw [map_finsuppSum, map_finsuppSum]
      refine sum_congr rfl fun x hx => ?_
      have es : single x (z x) = z x • single x (1 : ℝ) := by rw [smul_single_one]
      change A (single x (z x)) = B (single x (z x))
      rw [es, map_smul, map_smul]
      exact congrArg _ (h ω x (hz x hx))
    exact e
  -- and on the simplices beginning at `1`
  have step : ∀ (j : ℕ) (ω : Ω) (x : Fin (j + 1) → G), Rips R x →
      (∀ ω' : Ω, bd j (single (base x) 1 - f ω' (j + 1) (single (base x) 1) -
        htpy R f j ω' (bd j (single (base x) 1))) = 0) →
      bd (j + 1) (htpy R f (j + 1) ω (single x 1)) + htpy R f j ω (bd j (single x 1)) =
        single x 1 - f ω (j + 1) (single x 1) := by
    intro j ω x hx hc
    have hb : Rips R (base x) := (rips_mul R _ x).2 hx
    set ω' := (x 0)⁻¹ • ω with hω'
    set w := single (base x) 1 - f ω' (j + 1) (single (base x) 1) -
      htpy R f j ω' (bd j (single (base x) 1)) with hw
    have hwR : IsR R w := isR_sub R (isR_sub R (isR_single R hb _) (hf.rips _ _ _))
      (isR_htpy R f h1 _ _ _)
    have h2 : bd (j + 1) (contr R (j + 1) w) = w := by
      rw [bd_contr R hF h1 j w hwR, hc ω', map_zero, sub_zero]
    have e1 : x 0 • ω' = ω := smul_inv_smul _ _
    have h3 : htpy R f j ω (bd j (single x 1)) =
        push (x 0 * ·) (j + 1) (htpy R f j ω' (bd j (single (base x) 1))) := by
      rw [← htpy_push, e1, ← bd_push, push_base]
    have h4 : f ω (j + 1) (single x 1) =
        push (x 0 * ·) (j + 1) (f ω' (j + 1) (single (base x) 1)) := by
      rw [← hf.push, e1, push_base]
    rw [htpy_single, bd_push, ← hω', ← hw, h2, h3, h4, hw, map_sub, map_sub, push_base]
    abel
  intro j
  induction j with
  | zero =>
    refine lin 0 fun ω x hx => step 0 ω x hx fun ω' => ?_
    rw [map_sub, map_sub, hf.chain, hf.zero]
    change _ - bd 0 (single (base x) 1) - bd 0 (0 : Ch G 1) = 0
    rw [sub_self, map_zero, sub_zero]
  | succ j ih =>
    refine lin (j + 1) fun ω x hx => step (j + 1) ω x hx fun ω' => ?_
    have hb : Rips R (base x) := (rips_mul R _ x).2 hx
    have h := ih ω' (bd (j + 1) (single (base x) 1)) (isR_bd R (isR_single R hb _))
    rw [bd_bd, map_zero, add_zero] at h
    rw [map_sub, map_sub, hf.chain, h, sub_self]

/-! ### Measurability -/

variable [MeasurableSpace Ω]

/-- The coefficients of a family of chains are measurable. -/
def CMeas {S : Type*} {n : ℕ} (c : Ω → Ch S n) : Prop := ∀ y, Measurable fun ω => c ω y

theorem cMeas_const {S : Type*} {n : ℕ} (c : Ch S n) : CMeas fun _ : Ω => c :=
  fun _ => measurable_const

theorem CMeas.sub {S : Type*} {n : ℕ} {a b : Ω → Ch S n} (ha : CMeas a) (hb : CMeas b) :
    CMeas fun ω => a ω - b ω := fun y => (ha y).sub (hb y)

theorem measurable_tsum_finite {ι : Type*} [Countable ι] {g : ι → Ω → ℝ}
    (hg : ∀ i, Measurable (g i)) (h : ∀ ω, (Function.support fun i => g i ω).Finite) :
    Measurable fun ω => ∑' i, g i ω := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  refine measurable_of_tendsto_metrizable
    (f := fun N ω => ∑ i ∈ (Set.Finite.preimage he.injOn (Set.finite_lt_nat N)).toFinset, g i ω)
    (fun N => Finset.measurable_sum _ fun i _ => hg i) ?_
  rw [tendsto_pi_nhds]
  intro ω
  obtain ⟨N, hN⟩ := ((h ω).image e).bddAbove
  refine tendsto_atTop_of_eventually_const (i₀ := N + 1) fun M hM => ?_
  refine (tsum_eq_sum fun i hi => ?_).symm
  by_contra h0
  refine hi ((Set.Finite.mem_toFinset _).2 ?_)
  have := hN (Set.mem_image_of_mem e (Function.mem_support.2 h0))
  change e i < M
  omega

/-- A linear map applied to a measurable family of chains. -/
theorem CMeas.map {S T : Type*} [Countable S] {m n : ℕ} {c : Ω → Ch S m}
    (hc : CMeas c) (A : Ω → (Fin m → S) → Ch T n) (hA : ∀ x, CMeas fun ω => A ω x) :
    CMeas fun ω => linearCombination ℝ (A ω) (c ω) := by
  intro y
  have e : (fun ω => linearCombination ℝ (A ω) (c ω) y) = fun ω => ∑' x, c ω x * A ω x y := by
    funext ω
    rw [linearCombination_apply, Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      tsum_eq_sum (s := (c ω).support)]
    · rfl
    · intro x hx
      rw [notMem_support_iff.1 hx, zero_mul]
  rw [e]
  refine measurable_tsum_finite (fun x => (hc x).mul (hA x y)) fun ω => ?_
  refine (c ω).support.finite_toSet.subset fun x hx => ?_
  rw [Finset.mem_coe, mem_support_iff]
  exact fun h => hx (by simp [h])

theorem CMeas.linear {S T : Type*} [Countable S] {m n : ℕ} {c : Ω → Ch S m} (hc : CMeas c)
    (L : Ch S m →ₗ[ℝ] Ch T n) : CMeas fun ω => L (c ω) := by
  have e : L = linearCombination ℝ fun x => L (single x 1) := by
    refine lhom_ext' fun x => LinearMap.ext_ring ?_
    simp
  have h := hc.map (fun _ x => L (single x 1)) fun x => cMeas_const _
  rwa [← e] at h

variable (hg : ∀ (s : G), Measurable fun ω : Ω => s • ω)

include hg in
theorem cMeas_htpy (hf : ∀ j x, CMeas fun ω => f ω j (single x 1)) :
    ∀ (j : ℕ) (z : Ch G j), CMeas fun ω => htpy R f j ω z := by
  intro j
  induction j with
  | zero => exact fun z => cMeas_const 0
  | succ j ih =>
    intro z
    have h : ∀ x : Fin (j + 1) → G, CMeas fun ω => htpy R f (j + 1) ω (single x 1) := by
      intro x
      simp only [htpy_single]
      have h1 : CMeas fun ω => single (base x) (1 : ℝ) -
          f ((x 0)⁻¹ • ω) (j + 1) (single (base x) 1) -
          htpy R f j ((x 0)⁻¹ • ω) (bd j (single (base x) 1)) :=
        ((cMeas_const _).sub fun y => (hf (j + 1) (base x) y).comp (hg _)).sub
          fun y => (ih _ y).comp (hg _)
      exact (h1.linear (contr R (j + 1))).linear (push (x 0 * ·) (j + 2))
    have e : (fun ω => htpy R f (j + 1) ω z) =
        fun ω => linearCombination ℝ (fun x => htpy R f (j + 1) ω (single x 1)) z := by
      funext ω
      have e : htpy R f (j + 1) ω =
          linearCombination ℝ (fun x => htpy R f (j + 1) ω (single x 1)) := by
        refine lhom_ext' fun x => LinearMap.ext_ring ?_
        simp
      exact LinearMap.congr_fun e z
    rw [e]
    exact (cMeas_const z).map (fun ω x => htpy R f (j + 1) ω (single x 1)) h

end RankOneMERigidity.Lib.Pull
