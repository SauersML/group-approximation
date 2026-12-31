/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Whitney.Cocycle
public import RankOneMERigidity.Whitney.Estimates

/-!
# The cochain map of a smooth map

A smooth map `f` between two spaces with proper cocompact actions gives a cochain map: take the
Whitney form of a cochain of the target, pull it back by `f` and integrate it over the cones of the
source. It is local, unital and natural for both actions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open ContinuousAlternatingMap Finset
open scoped ContDiff Topology

namespace RankOneMERigidity.Lib.Whitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coboundary of cochains. -/
def cdelta {G : Type*} {m : ℕ} (a : (Fin (m + 1) → G) → ℂ) : (Fin (m + 2) → G) → ℂ :=
  fun x => ∑ j : Fin (m + 2), (-1 : ℂ) ^ (j : ℕ) * a (x ∘ j.succAbove)

theorem W1_zero {ι : Type*} (φ : ι → E → ℝ) (i : ι) : W1 φ i (0 : Graded E) = 0 := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    funext z
    change alternatizeUncurryFin ((fderiv ℝ (φ i) z).smulRight ((0 : Graded E) n z)) = 0
    have e : (fderiv ℝ (φ i) z).smulRight ((0 : Graded E) n z) = 0 := by
      ext u v
      simp
    rw [e]
    exact map_zero (alternatizeUncurryFinCLM ℝ E ℂ)

theorem M_zero {ι : Type*} (φ : ι → E → ℝ) (i : ι) : M φ i (0 : Graded E) = 0 := by
  funext n z
  ext v
  change φ i z • (0 : ℂ) = 0
  exact smul_zero _

theorem D_deg_zero (b : Graded E) : Whitney.D b 0 = 0 := rfl

open Cover

theorem pullG_pullG {f h : E → E} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (b : Graded E) :
    pullG h (pullG f b) = pullG (f ∘ h) b := by
  funext n
  exact (pullF_comp hf hh (b n)).symm

theorem D_pullG {f : E → E} (hf : ContDiff ℝ ∞ f) {b : Graded E} (hb : Smooth b) :
    D (pullG f b) = pullG f (D b) := by
  funext n
  cases n with
  | zero =>
    funext z
    ext v
    rfl
  | succ n => exact extDeriv_pullF hf (hb n)

theorem const0_sum {κ : Type*} (s : Finset κ) (r : κ → ℝ) (z : κ → ℂ) (n : ℕ) (w : E) :
    const0 (E := E) (∑ k ∈ s, (r k : ℂ) * z k) n w = ∑ k ∈ s, r k • const0 (E := E) (z k) n w := by
  cases n with
  | zero =>
    ext v
    simp [const0, ContinuousAlternatingMap.sum_apply, Complex.real_smul]
  | succ n => exact (sum_eq_zero fun k _ => smul_zero (r k)).symm

theorem D_const0 (z : ℂ) : D (const0 (E := E) z) = 0 := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    funext w
    change extDeriv (fun _ : E => const0 (E := E) z n 0) w = 0
    rw [extDeriv, fderiv_fun_const]
    exact map_zero (alternatizeUncurryFinCLM ℝ E ℂ)

/-! ### Linearity of the integrals -/

namespace Cover

variable {Γ : Type*} [Group Γ] [MulAction Γ E] (c : Cover Γ E)

theorem cones_add {m : ℕ} (x : Fin m → Γ) {a b : Graded E} (ha : Smooth a) (hb : Smooth b) :
    c.cones (a + b) m x = c.cones a m x + c.cones b m x := by
  unfold cones
  induction (List.ofFn x) with
  | nil => rfl
  | cons i l ih =>
    change K (c.diffeo i) (P c.diffeo l (a + b)) =
      K (c.diffeo i) (P c.diffeo l a) + K (c.diffeo i) (P c.diffeo l b)
    rw [ih, K_add _ (ha.P _ _) (hb.P _ _)]

theorem integrals_add (k : ℕ) (x : Fin (k + 1) → Γ) {a b : Graded E} (ha : Smooth a)
    (hb : Smooth b) : c.integrals (a + b) k x = c.integrals a k x + c.integrals b k x := by
  unfold integrals
  rw [c.cones_add _ ha hb]
  rfl

theorem integrals_smul (k : ℕ) (x : Fin (k + 1) → Γ) (r : ℝ) (a : Graded E) :
    c.integrals (r • a) k x = r • c.integrals a k x := by
  have h : c.cones (r • a) k (Fin.tail x) = r • c.cones a k (Fin.tail x) := by
    unfold cones
    induction (List.ofFn (Fin.tail x)) with
    | nil => rfl
    | cons i l ih =>
      change K (c.diffeo i) (P c.diffeo l (r • a)) = r • K (c.diffeo i) (P c.diffeo l a)
      rw [ih, K_smul]
  unfold integrals
  rw [h]
  rfl

theorem integrals_zero (k : ℕ) (x : Fin (k + 1) → Γ) : c.integrals (0 : Graded E) k x = 0 := by
  have h := c.integrals_add k x (a := (0 : Graded E)) (b := 0) smooth_zero smooth_zero
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem integrals_sum (k : ℕ) (x : Fin (k + 1) → Γ) {κ : Type*} (s : Finset κ) (r : κ → ℝ)
    {a : κ → Graded E} (ha : ∀ i, Smooth (a i)) :
    c.integrals (∑ i ∈ s, r i • a i) k x = ∑ i ∈ s, r i • c.integrals (a i) k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using c.integrals_zero k x
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, c.integrals_add k x ((ha i).smul _)
      (Smooth.sum _ fun j _ => (ha j).smul _), c.integrals_smul, ih]

/-! ### Stokes -/

/-- The signs which make the integrals commute with the coboundaries. -/
def isgn : ℕ → ℝ
  | 0 => 1
  | m + 1 => (-1) ^ (m + 1) * isgn m

/-- The integrals of the cones, with signs. -/
def J (b : Graded E) (m : ℕ) (x : Fin (m + 1) → Γ) : ℂ := (isgn m : ℂ) * c.integrals b m x

theorem stokes {b : Graded E} (hb : Smooth b) (m : ℕ) (w : Fin (m + 2) → Γ) :
    ∑ j : Fin (m + 2), (-1 : ℂ) ^ (j : ℕ) * c.integrals b m (w ∘ j.succAbove) =
      (-1 : ℂ) ^ (m + 1) * c.integrals (Whitney.D b) (m + 1) w := by
  set u : Fin (m + 1) → Γ := Fin.tail w with hu
  have h := D_P c.diffeo (List.ofFn u) hb
  rw [List.length_ofFn] at h
  have e : vertexTerm c.diffeo (List.ofFn u) b =
      Whitney.C (c.diffeo (u 0)) (c.cones b m (Fin.tail u)) := by
    rw [List.ofFn_succ]
    rfl
  rw [e, ← Fin.sum_univ_eq_sum_range
    (fun j => (-1 : ℝ) ^ j • P c.diffeo ((List.ofFn u).eraseIdx j) b)] at h
  simp only [eraseIdx_ofFn] at h
  have h0 := congrArg (fun F : Graded E => F 0 (w 0 • (0 : E)) 0) h
  have hz : (0 : ℂ) = (∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) *
        c.cones b m (u ∘ j.succAbove) 0 (w 0 • (0 : E)) 0) +
      (-1 : ℂ) ^ (m + 1) * c.cones (Whitney.D b) (m + 1) u 0 (w 0 • (0 : E)) 0 -
        c.cones b m (Fin.tail u) 0 (u 0 • (0 : E)) 0 := by
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] at h0
    exact h0
  have face0 : c.integrals b m (w ∘ (0 : Fin (m + 2)).succAbove) =
      c.cones b m (Fin.tail u) 0 (u 0 • (0 : E)) 0 := by
    have e : w ∘ (0 : Fin (m + 2)).succAbove = u := by
      funext i
      simp [hu, Fin.tail]
    rw [e]
    rfl
  have face : ∀ j : Fin (m + 1), c.integrals b m (w ∘ j.succ.succAbove) =
      c.cones b m (u ∘ j.succAbove) 0 (w 0 • (0 : E)) 0 := by
    intro j
    have e1 : (w ∘ j.succ.succAbove) 0 = w 0 := by simp
    have e2 : Fin.tail (w ∘ j.succ.succAbove) = u ∘ j.succAbove := by
      funext i
      simp [hu, Fin.tail]
    unfold integrals
    rw [e1, e2]
  have hX : c.integrals (Whitney.D b) (m + 1) w =
      c.cones (Whitney.D b) (m + 1) u 0 (w 0 • (0 : E)) 0 := rfl
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, face0, hX]
  simp only [face, Fin.val_succ, pow_succ _ (_ : ℕ), mul_neg_one, neg_mul, sum_neg_distrib]
  rw [pow_succ, mul_neg_one, neg_mul] at hz
  linear_combination hz

theorem delta_J {b : Graded E} (hb : Smooth b) (m : ℕ) (w : Fin (m + 2) → Γ) :
    cdelta (c.J b m) w = c.J (Whitney.D b) (m + 1) w := by
  unfold cdelta J
  have h := c.stokes hb m w
  have e : ∑ j : Fin (m + 2), (-1 : ℂ) ^ (j : ℕ) * ((isgn m : ℂ) * c.integrals b m
      (w ∘ j.succAbove)) = (isgn m : ℂ) *
      ∑ j : Fin (m + 2), (-1 : ℂ) ^ (j : ℕ) * c.integrals b m (w ∘ j.succAbove) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [e, h, isgn]
  push_cast
  ring

/-! ### Whitney forms -/

theorem smooth_whit (m : ℕ) (a : (Fin (m + 1) → Γ) → ℂ) : Smooth (c.whit m a) :=
  c.contDiff_glob fun x => smooth_const0 _

/-- Near a compact set the Whitney form is the finite one. -/
theorem whit_eventually (m : ℕ) (a : (Fin (m + 1) → Γ) → ℂ) {A : Set E} (hA : IsCompact A)
    (n : ℕ) {y : E} (hy : A ∈ 𝓝 y) : ∀ᶠ w in 𝓝 y, c.whit m a n w =
      WW (fun i : c.near A hA => c.φ i.1) m (fun x => const0 (a fun j => (x j).1)) n w :=
  c.glob_eventually (β := fun x => const0 (a x)) (fun x => smooth_const0 _) hA (subset_refl _) n hy

theorem D_WW_const0 (m : ℕ) (a : (Fin (m + 1) → Γ) → ℂ) (T : Finset Γ) (z : E)
    (hsum : ∀ w ∈ Metric.ball z 1, ∑ i : T, c.φ i.1 w = 1) (n : ℕ) :
    Whitney.D (WW (fun i : T => c.φ i.1) m
        (fun x => const0 (a fun j => (x j).1))) n z =
      WW (fun i : T => c.φ i.1) (m + 1)
        (fun x => const0 (cdelta a fun j => (x j).1)) n z := by
  have h0 : WW (fun i : T => c.φ i.1) m
      (fun x => Whitney.D (const0 (E := E) (a fun j => (x j).1))) = 0 := by
    unfold WW
    refine sum_eq_zero fun x _ => ?_
    have e1 : ∀ l : List T, EW (fun i : T => c.φ i.1) l (0 : Graded E) = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons i l ih =>
        change W1 (fun i : T => c.φ i.1) i (EW (fun i : T => c.φ i.1) l 0) = 0
        rw [ih]
        exact W1_zero _ i
    change M (fun i : T => c.φ i.1) (x 0) (EW (fun i : T => c.φ i.1) (List.ofFn (Fin.tail x))
      (Whitney.D (const0 (E := E) (a fun j => (x j).1)))) = 0
    rw [D_const0, e1]
    exact M_zero _ _
  rw [D_WW (fun i : T => c.contDiff_φ i.1) m _ (fun x => smooth_const0 _), h0]
  have e0 : (-1 : ℝ) ^ m • (0 : Graded E) = 0 := by
    funext n w
    ext v
    change (-1 : ℝ) ^ m • (0 : ℂ) = 0
    exact smul_zero _
  rw [e0, add_zero]
  refine (WW_delta (fun i : T => c.contDiff_φ i.1) Metric.isOpen_ball hsum m _
    (fun x => const0 (cdelta a fun j => (x j).1)) z (Metric.mem_ball_self one_pos) n
    fun x n' _ => ?_).symm
  have e : (cdelta a fun j => (x j).1) = ∑ j : Fin (m + 2), (((-1 : ℝ) ^ (j : ℕ) : ℝ) : ℂ) *
      a (fun i => (x (j.succAbove i)).1) := by
    unfold cdelta
    refine sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  rw [e]
  exact const0_sum univ (fun j : Fin (m + 2) => (-1 : ℝ) ^ (j : ℕ))
    (fun j => a fun i => (x (j.succAbove i)).1) n' z

theorem D_whit (m : ℕ) (a : (Fin (m + 1) → Γ) → ℂ) :
    Whitney.D (c.whit m a) = c.whit (m + 1) (cdelta a) := by
  funext n z
  have hA : IsCompact (Metric.closedBall z 1) := isCompact_closedBall z 1
  have hz : Metric.closedBall z 1 ∈ 𝓝 z := Metric.closedBall_mem_nhds z one_pos
  have hsum : ∀ w ∈ Metric.ball z 1, ∑ i : c.near _ hA, c.φ i.1 w = 1 := by
    intro w hw
    have h := c.sum_φ hA (subset_refl (c.near _ hA)) (Metric.ball_subset_closedBall hw)
    exact (sum_coe_sort (c.near _ hA) fun g => c.φ g w).trans h
  have hD : Whitney.D (c.whit m a) n z = Whitney.D (WW (fun i : c.near _ hA => c.φ i.1) m
      (fun x => const0 (a fun j => (x j).1))) n z := by
    cases n with
    | zero => rw [D_deg_zero, D_deg_zero]
    | succ n =>
      have h : c.whit m a n =ᶠ[𝓝 z]
          WW (fun i : c.near _ hA => c.φ i.1) m (fun x => const0 (a fun j => (x j).1)) n :=
        c.whit_eventually m a hA n hz
      exact h.extDeriv_eq
  rw [hD, c.D_WW_const0 m a _ z hsum n]
  exact (c.whit_eventually (m + 1) (cdelta a) hA n hz).self_of_nhds.symm

/-- The Whitney form of a finite combination of cochains. -/
theorem whit_sum (m : ℕ) {κ : Type*} (s : Finset κ) (r : κ → ℝ) (b : κ → (Fin (m + 1) → Γ) → ℂ)
    (a : (Fin (m + 1) → Γ) → ℂ) (h : ∀ x, a x = ∑ k ∈ s, (r k : ℂ) * b k x) :
    c.whit m a = ∑ k ∈ s, r k • c.whit m (b k) := by
  funext n z
  have hA : IsCompact (Metric.closedBall z 1) := isCompact_closedBall z 1
  have hz : Metric.closedBall z 1 ∈ 𝓝 z := Metric.closedBall_mem_nhds z one_pos
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply]
  rw [(c.whit_eventually m a hA n hz).self_of_nhds]
  have e : ∀ k, c.whit m (b k) n z = WW (fun i : c.near _ hA => c.φ i.1) m
      (fun x => const0 (b k fun j => (x j).1)) n z :=
    fun k => (c.whit_eventually m (b k) hA n hz).self_of_nhds
  simp only [e]
  unfold WW
  simp only [Finset.sum_apply]
  simp only [Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  change c.φ (x 0).1 z • EW _ (List.ofFn (Fin.tail x)) (const0 (a fun j => (x j).1)) n z =
    ∑ k ∈ s, r k • (c.φ (x 0).1 z •
      EW _ (List.ofFn (Fin.tail x)) (const0 (b k fun j => (x j).1)) n z)
  rw [EW_apply_sum s (List.ofFn (Fin.tail x)) (fun k => const0 (b k fun j => (x j).1)) _ r z
    (fun n' => by rw [h]; exact const0_sum s r _ n' z) n, Finset.smul_sum]
  exact sum_congr rfl fun k _ => smul_comm _ _ _

/-- The Whitney form of a cochain which vanishes near a compact set vanishes there. -/
theorem whit_eq_zero (m : ℕ) (a : (Fin (m + 1) → Γ) → ℂ) {A : Set E} (hA : IsCompact A)
    (ha : ∀ x : Fin (m + 1) → Γ, (∀ i, x i ∈ c.near A hA) → a x = 0) (n : ℕ) {y : E}
    (hy : A ∈ 𝓝 y) : c.whit m a n y = 0 := by
  rw [(c.whit_eventually m a hA n hy).self_of_nhds]
  have h : c.whit m (0 : (Fin (m + 1) → Γ) → ℂ) n y = 0 := by
    have h := c.whit_sum m (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0) 0 (fun _ => by simp)
    rw [h, sum_empty]
    rfl
  rw [(c.whit_eventually m 0 hA n hy).self_of_nhds] at h
  have e : (fun x : Fin (m + 1) → c.near A hA => const0 (E := E) (a fun j => (x j).1)) =
      fun x => const0 ((0 : (Fin (m + 1) → Γ) → ℂ) fun j => (x j).1) := by
    funext x
    rw [ha _ fun i => (x i).2]
    rfl
  rw [e]
  exact h

theorem whit_zero_one (a : (Fin 1 → Γ) → ℂ) (ha : ∀ x, a x = 1) (z : E) (v : Fin 0 → E) :
    c.whit 0 a 0 z v = 1 := by
  have hA : IsCompact (Metric.closedBall z 1) := isCompact_closedBall z 1
  have hz : Metric.closedBall z 1 ∈ 𝓝 z := Metric.closedBall_mem_nhds z one_pos
  rw [(c.whit_eventually 0 a hA 0 hz).self_of_nhds]
  unfold WW
  rw [Finset.sum_apply, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  have e : ∀ x : Fin 1 → c.near _ hA, (M (fun i : c.near _ hA => c.φ i.1) (x 0)
      (EW (fun i : c.near _ hA => c.φ i.1) (List.ofFn (Fin.tail x))
        (const0 (a fun j => (x j).1)))) 0 z v = (c.φ (x 0).1 z : ℂ) := by
    intro x
    have h0 : List.ofFn (Fin.tail x) = [] := by simp
    rw [h0, ha]
    change c.φ (x 0).1 z • (1 : ℂ) = _
    rw [Complex.real_smul, mul_one]
  simp only [e]
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (c.near _ hA)).symm]
  have h := c.sum_φ hA (subset_refl (c.near _ hA)) (Metric.mem_closedBall_self zero_le_one)
  rw [← sum_coe_sort] at h
  change ∑ i : c.near _ hA, (c.φ i.1 z : ℂ) = 1
  exact_mod_cast h

/-! ### Translating Whitney forms -/

theorem pullG_W1 (s g : Γ) {b : Graded E} (hb : Smooth b) :
    pullG (fun w : E => s • w) (W1 c.φ (s * g) b) =
      W1 c.φ g (pullG (fun w : E => s • w) b) := by
  have hs := c.smooth s
  have hM : ∀ b : Graded E, pullG (fun w : E => s • w) (M c.φ (s * g) b) =
      M c.φ g (pullG (fun w : E => s • w) b) := by
    intro b
    funext n w
    ext v
    change (c.φ (s * g) (s • w) • b n (s • w)) _ = c.φ g w • (b n (s • w)) _
    rw [c.φ_mul]
    rfl
  have h1 : W1 c.φ (s * g) b = Whitney.D (M c.φ (s * g) b) - M c.φ (s * g) (Whitney.D b) := by
    rw [D_M c.contDiff_φ _ hb, add_sub_cancel_right]
  have h2 : W1 c.φ g (pullG (fun w : E => s • w) b) =
      Whitney.D (M c.φ g (pullG (fun w : E => s • w) b)) -
        M c.φ g (Whitney.D (pullG (fun w : E => s • w) b)) := by
    rw [D_M c.contDiff_φ _ (smooth_pullG hs hb), add_sub_cancel_right]
  have hsub : ∀ a a' : Graded E, pullG (fun w : E => s • w) (a - a') =
      pullG (fun w : E => s • w) a - pullG (fun w : E => s • w) a' := fun _ _ => rfl
  rw [h1, h2, hsub, ← D_pullG hs (hb.M c.contDiff_φ _), hM, hM, D_pullG hs hb]

theorem pullG_EW (s : Γ) (l : List Γ) {b : Graded E} (hb : Smooth b) :
    pullG (fun w : E => s • w) (EW c.φ (l.map (s * ·)) b) =
      EW c.φ l (pullG (fun w : E => s • w) b) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change pullG (fun w : E => s • w) (W1 c.φ (s * i) (EW c.φ (l.map (s * ·)) b)) =
      W1 c.φ i (EW c.φ l (pullG (fun w : E => s • w) b))
    rw [c.pullG_W1 s i (hb.EW c.contDiff_φ _), ih]

theorem pullG_term (s : Γ) {m : ℕ} (x : Fin (m + 1) → Γ) (z : ℂ) :
    pullG (fun w : E => s • w) (c.term (fun i => s * x i) (const0 z)) =
      c.term x (const0 z) := by
  have hc : pullG (fun w : E => s • w) (const0 (E := E) z) = const0 z := by
    funext n w
    cases n with
    | zero =>
      ext v
      change const0 (E := E) z 0 0 _ = const0 (E := E) z 0 0 v
      congr 1
    | succ n =>
      ext v
      rfl
  have h := c.pullG_EW s (List.ofFn (Fin.tail x)) (smooth_const0 (E := E) z)
  rw [List.map_ofFn, hc] at h
  have e : (fun i => s * x i : Fin (m + 1) → Γ) 0 = s * x 0 := rfl
  have e2 : Fin.tail (fun i => s * x i : Fin (m + 1) → Γ) = (s * ·) ∘ Fin.tail x := rfl
  unfold term
  rw [e, e2, ← h]
  funext n w
  ext v
  change (c.φ (s * x 0) (s • w) • EW c.φ (List.ofFn ((s * ·) ∘ Fin.tail x)) (const0 z) n (s • w)) _ =
    c.φ (x 0) w • (EW c.φ (List.ofFn ((s * ·) ∘ Fin.tail x)) (const0 z) n (s • w)) _
  rw [c.φ_mul]
  rfl

theorem pullG_whit (s : Γ) (m : ℕ) (a : (Fin (m + 1) → Γ) → ℂ) :
    pullG (fun w : E => s • w) (c.whit m a) = c.whit m fun x => a fun i => s * x i := by
  classical
  funext n w
  have hA : IsCompact (Metric.closedBall (s • w) 1) := isCompact_closedBall _ _
  have hfin : (Function.support fun x : Fin (m + 1) → Γ =>
      c.term x (const0 (a x)) n (s • w)).Finite := by
    refine (Fintype.piFinset fun _ : Fin (m + 1) => c.near _ hA).finite_toSet.subset
      fun x hx => ?_
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
    by_contra h
    exact hx (c.term_eventually_zero (smooth_const0 _) hA h
      (Metric.closedBall_mem_nhds (s • w) one_pos) n).self_of_nhds
  set L : (E [⋀^Fin n]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin n]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM
      (fderiv ℝ (fun y : E => s • y) w) with hL
  have h1 : pullG (fun w : E => s • w) (c.whit m a) n w =
      L (∑ᶠ x : Fin (m + 1) → Γ, c.term x (const0 (a x)) n (s • w)) := rfl
  have h2 := L.toLinearMap.toAddMonoidHom.map_finsum hfin
  have h3 : ∀ x : Fin (m + 1) → Γ, L (c.term (fun i => s * x i) (const0 (a fun i => s * x i)) n
      (s • w)) = c.term x (const0 (a fun i => s * x i)) n w := by
    intro x
    exact congrFun (congrFun (c.pullG_term s x (a fun i => s * x i)) n) w
  rw [h1]
  refine h2.trans ?_
  change ∑ᶠ x : Fin (m + 1) → Γ, L (c.term x (const0 (a x)) n (s • w)) =
    ∑ᶠ x : Fin (m + 1) → Γ, c.term x (const0 (a fun i => s * x i)) n w
  rw [← finsum_comp_equiv (Equiv.piCongrRight fun _ : Fin (m + 1) => Equiv.mulLeft s)]
  exact finsum_congr h3

end Cover

/-! ### The cochain map of a smooth map -/

variable {G H : Type*} [Group G] [Group H] [MulAction G E] [MulAction H E]
  (c : Cover G E) (c' : Cover H E)

/-- Pull back the Whitney form and integrate. -/
def tmap (f : E → E) (m : ℕ) (a : (Fin (m + 1) → H) → ℂ) (x : Fin (m + 1) → G) : ℂ :=
  c.J (pullG f (c'.whit m a)) m x

variable {f : E → E} (hf : ContDiff ℝ ∞ f)

include hf

theorem tmap_delta (m : ℕ) (a : (Fin (m + 1) → H) → ℂ) (w : Fin (m + 2) → G) :
    cdelta (tmap c c' f m a) w = tmap c c' f (m + 1) (cdelta a) w := by
  have h := c.delta_J (smooth_pullG hf (c'.smooth_whit m a)) m w
  rw [D_pullG hf (c'.smooth_whit m a), c'.D_whit] at h
  exact h

theorem tmap_sum (m : ℕ) {κ : Type*} (s : Finset κ) (r : κ → ℝ) (b : κ → (Fin (m + 1) → H) → ℂ)
    (a : (Fin (m + 1) → H) → ℂ) (h : ∀ y, a y = ∑ k ∈ s, (r k : ℂ) * b k y)
    (x : Fin (m + 1) → G) : tmap c c' f m a x = ∑ k ∈ s, (r k : ℂ) * tmap c c' f m (b k) x := by
  unfold tmap Cover.J
  have e : pullG f (c'.whit m a) = ∑ k ∈ s, r k • pullG f (c'.whit m (b k)) := by
    rw [c'.whit_sum m s r b a h]
    funext n z
    ext v
    change ((∑ k ∈ s, r k • c'.whit m (b k)) n (f z)) (fun i => fderiv ℝ f z (v i)) = _
    simp only [Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply]
    rfl
  rw [e, c.integrals_sum m x s r fun k => smooth_pullG hf (c'.smooth_whit m _), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.real_smul]
  ring

/-- The cochain map is local. -/
theorem tmap_local (F : Frame c) (m : ℕ) (x : Fin (m + 1) → G) :
    ∃ S : Finset (Fin (m + 1) → H), ∀ a : (Fin (m + 1) → H) → ℂ, (∀ y ∈ S, a y = 0) →
      tmap c c' f m a x = 0 := by
  classical
  -- the integrals only see a compact set
  have hB : ∃ B : Set E, IsCompact B ∧ ∀ b : Graded E, Smooth b → (∀ w ∈ B, b m w = 0) →
      c.integrals b m x = 0 := by
    cases m with
    | zero =>
      refine ⟨{x 0 • (0 : E)}, isCompact_singleton, fun b _ hb => ?_⟩
      change b 0 (x 0 • (0 : E)) 0 = 0
      rw [hb _ rfl]
      rfl
    | succ k =>
      obtain ⟨B, hBc, C, _, h⟩ := F.exists_integrals_bound k {x}
      refine ⟨B, hBc, fun b hbs hb => ?_⟩
      have h1 := h b hbs 1 0 le_rfl (fun w hw => ?_) x (mem_singleton_self x)
      · rw [mul_zero] at h1
        have e : (fun i => (1 : G) * x i) = x := funext fun i => one_mul _
        rw [e] at h1
        exact norm_le_zero_iff.1 h1
      · rw [one_smul]
        have e : F.nz b (k + 1) w = 0 := by
          unfold Frame.nz
          rw [hb w hw]
          rfl
        rw [e, norm_zero]
  obtain ⟨B, hBc, hBv⟩ := hB
  have hA : IsCompact (Metric.cthickening 1 (f '' B)) := (hBc.image hf.continuous).cthickening
  refine ⟨Fintype.piFinset fun _ : Fin (m + 1) => c'.near _ hA, fun a ha => ?_⟩
  unfold tmap Cover.J
  rw [hBv _ (smooth_pullG hf (c'.smooth_whit m a)) fun w hw => ?_, mul_zero]
  have hy : Metric.cthickening 1 (f '' B) ∈ 𝓝 (f w) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds (f w) one_pos)
      (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_cthickening (Set.mem_image_of_mem f hw) 1))
  change (c'.whit m a m (f w)).compContinuousLinearMap (fderiv ℝ f w) = 0
  rw [c'.whit_eq_zero m a hA (fun y hy => ha y (Fintype.mem_piFinset.2 hy)) m hy]
  rfl

theorem tmap_one (x : Fin 1 → G) (a : (Fin 1 → H) → ℂ) (ha : ∀ y, a y = 1) :
    tmap c c' f 0 a x = 1 := by
  have h : tmap c c' f 0 a x = c'.whit 0 a 0 (f (x 0 • (0 : E)))
      (fun i => fderiv ℝ f (x 0 • (0 : E)) ((0 : Fin 0 → E) i)) := by
    unfold tmap Cover.J Cover.isgn Cover.integrals
    rw [Complex.ofReal_one, one_mul]
    rfl
  rw [h]
  exact c'.whit_zero_one a ha _ _

/-- Naturality for the action on the source. -/
theorem tmap_left (s : G) (m : ℕ) (a : (Fin (m + 1) → H) → ℂ) (x : Fin (m + 1) → G) :
    tmap c c' (f ∘ fun w : E => s⁻¹ • w) m a (fun i => s * x i) = tmap c c' f m a x := by
  unfold tmap Cover.J
  congr 1
  have hs := c.smooth s
  have hs' := c.smooth s⁻¹
  have e : c.cones (pullG (f ∘ fun w : E => s⁻¹ • w) (c'.whit m a)) m
      (fun i => s * Fin.tail x i) =
      pullG (fun w : E => s⁻¹ • w) (c.cones (pullG f (c'.whit m a)) m (Fin.tail x)) := by
    have h := P_map_trans c.diffeo (c.diffeo s) (fun i => s * i) (fun i => c.diffeo_mul s i)
      (List.ofFn (Fin.tail x)) (pullG (f ∘ fun w : E => s⁻¹ • w) (c'.whit m a))
    rw [List.map_ofFn] at h
    refine h.trans ?_
    change pullG (fun w : E => s⁻¹ • w) (c.cones (pullG (fun w : E => s • w)
      (pullG (f ∘ fun w : E => s⁻¹ • w) (c'.whit m a))) m (Fin.tail x)) = _
    rw [pullG_pullG (hf.comp hs') hs]
    have e2 : (f ∘ fun w : E => s⁻¹ • w) ∘ (fun w : E => s • w) = f := by
      funext w
      simp [Function.comp_apply, inv_smul_smul]
    rw [e2]
  have et : Fin.tail (fun i => s * x i) = fun i => s * Fin.tail x i := rfl
  unfold Cover.integrals
  rw [et, e]
  change (c.cones (pullG f (c'.whit m a)) m (Fin.tail x) 0 (s⁻¹ • ((s * x 0) • (0 : E))))
    (fun i => fderiv ℝ (fun w : E => s⁻¹ • w) ((s * x 0) • (0 : E)) ((0 : Fin 0 → E) i)) = _
  rw [mul_smul, inv_smul_smul]
  congr 1
  exact Subsingleton.elim _ _

/-- Naturality for the action on the target. -/
theorem tmap_right (t : H) (m : ℕ) (a : (Fin (m + 1) → H) → ℂ) (x : Fin (m + 1) → G) :
    tmap c c' ((fun w : E => t • w) ∘ f) m a x =
      tmap c c' f m (fun y => a fun i => t * y i) x := by
  unfold tmap
  rw [← c'.pullG_whit, pullG_pullG (c'.smooth t) hf]

end RankOneMERigidity.Lib.Whitney
