/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.Between

/-!
# Several times: only pairs of functions count

Two rules `R` and `Q` act on functions, and `J` is the sum over all states of a product of increasing
functions, each at its own time.  The rule `R` gives the larger values (`J_le_J` in `Between`).  The
difference is at most the sum of the differences for the pairs of these functions, each pair at the
two times at which it is used (`J_sub_le`).

`lossAt ν R Q t U V` is the sum of `U * (e^(t R) V - e^(t Q) V)`, the difference for the pair `U`, `V` at
the distance `t`.  It is linear in both functions and nonnegative if both increase.  For increasing `F`
and `V` with values in `[0, 1]` the function `F + V - F * V = 1 - (1 - F) * (1 - V)` increases too, so
the loss of `F * V` is at most the loss of `F` plus the loss of `V`.  Losses on neighbouring intervals of
time add up (`LosesLess.loss_split`).

Splitting products in this way is due to C. M. Newman, *Normal fluctuations and the FKG inequalities*,
Comm. Math. Phys. 74 (1980), for associated random variables.  `Exact.Times` has the same reduction for
exclusion processes in boxes, with other weights.
-/

@[expose] public section

set_option autoImplicit false

open scoped Nat

namespace FiniteRangeExclusion.Growth.Window

open Sign (Op Bdd flow Dual Factor chain J)

variable {X : Type*} {ν a : X → ℝ}

/-! ### Sums over lists -/

theorem sum_map_le {κ : Type*} (s : List κ) {u v : κ → ℝ} (h : ∀ i ∈ s, u i ≤ v i) :
    (s.map u).sum ≤ (s.map v).sum := by
  induction s with
  | nil => exact le_rfl
  | cons i s ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact add_le_add (h i List.mem_cons_self) (ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj))

theorem sum_map_add {κ : Type*} (s : List κ) (u v : κ → ℝ) :
    (s.map fun i ↦ u i + v i).sum = (s.map u).sum + (s.map v).sum := by
  induction s with
  | nil => exact (add_zero 0).symm
  | cons i s ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ih]
    ring

/-! ### The flow on bounded functions -/

theorem hasSum_flow {A A' : Op X} (hA : Dual ν A A') {B : X → ℝ} (hB : Bdd B) (t : ℝ) (h : X) :
    HasSum (fun n : ℕ ↦ t ^ n / n ! * (A' ^ n) B h) (flow A' t B h) := by
  obtain ⟨C, M, -, -, hb⟩ := Sign.pow_bdd hA hB
  have h1 : Summable fun n : ℕ ↦ |t| ^ n / n ! * (C ^ n * M) := by
    refine ((Real.summable_pow_div_factorial (|t| * C)).mul_right M).congr fun n ↦ ?_
    rw [mul_pow]
    ring
  have h2 : Summable fun n : ℕ ↦ t ^ n / n ! * (A' ^ n) B h := by
    refine Summable.of_norm_bounded h1 fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hb n h) (by positivity)
  exact h2.hasSum

theorem flow_add {A A' : Op X} (hA : Dual ν A A') {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) (t : ℝ) :
    flow A' t (f + g) = flow A' t f + flow A' t g := by
  funext h
  have h1 := (hasSum_flow hA hf t h).add (hasSum_flow hA hg t h)
  change ∑' n : ℕ, t ^ n / n ! * (A' ^ n) (f + g) h = flow A' t f h + flow A' t g h
  rw [← h1.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [map_add, Pi.add_apply, mul_add]

theorem flow_sub {A A' : Op X} (hA : Dual ν A A') {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) (t : ℝ) :
    flow A' t (f - g) = flow A' t f - flow A' t g := by
  funext h
  have h1 := (hasSum_flow hA hf t h).sub (hasSum_flow hA hg t h)
  change ∑' n : ℕ, t ^ n / n ! * (A' ^ n) (f - g) h = flow A' t f h - flow A' t g h
  rw [← h1.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [map_sub, Pi.sub_apply, mul_sub]

theorem flow_zero_right (A : Op X) (t : ℝ) : flow A t (0 : X → ℝ) = 0 := by
  funext h
  change ∑' n : ℕ, t ^ n / n ! * (A ^ n) (0 : X → ℝ) h = 0
  simp only [map_zero, Pi.zero_apply, mul_zero, tsum_zero]

theorem flow_zero_left (A : Op X) (f : X → ℝ) : flow A 0 f = f := by
  funext h
  change ∑' n : ℕ, (0 : ℝ) ^ n / n ! * (A ^ n) f h = f h
  refine (tsum_eq_single 0 fun n hn ↦ ?_).trans ?_
  · rw [zero_pow hn, zero_div, zero_mul]
  rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Module.End.one_apply]

/-! ### Increasing functions -/

section Rises

variable [Preorder X] {F G : X → ℝ}

theorem rises_zero : Rises (0 : X → ℝ) :=
  ⟨⟨0, fun _ ↦ le_of_eq abs_zero⟩, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩

theorem Rises.add (hF : Rises F) (hG : Rises G) : Rises (F + G) := by
  obtain ⟨M, hM⟩ := hF.1
  obtain ⟨M', hM'⟩ := hG.1
  exact ⟨⟨M + M', fun h ↦ (abs_add_le _ _).trans (add_le_add (hM h) (hM' h))⟩,
    fun _ _ e ↦ add_le_add (hF.2.1 e) (hG.2.1 e), fun h ↦ add_nonneg (hF.2.2 h) (hG.2.2 h)⟩

theorem rises_sum {A : List (X → ℝ)} (hA : ∀ U ∈ A, Rises U) : Rises A.sum := by
  induction A with
  | nil => exact rises_zero
  | cons U A ih =>
    rw [List.sum_cons]
    exact (hA U List.mem_cons_self).add (ih fun V hV ↦ hA V (List.mem_cons_of_mem _ hV))

/-- With `F` and `G` the function `1 - (1 - F) * (1 - G)` increases too. -/
theorem Rises.join (hF : Rises F) (hG : Rises G) (hF1 : ∀ h, F h ≤ 1) (hG1 : ∀ h, G h ≤ 1) :
    Rises (F + G - F * G) := by
  have e : ∀ h, (F + G - F * G) h = 1 - (1 - F h) * (1 - G h) := fun h ↦ by
    change F h + G h - F h * G h = _
    ring
  have h0 : ∀ h, 0 ≤ (1 - F h) * (1 - G h) := fun h ↦
    mul_nonneg (sub_nonneg.2 (hF1 h)) (sub_nonneg.2 (hG1 h))
  have h1 : ∀ h, (1 - F h) * (1 - G h) ≤ 1 := fun h ↦ by
    have h2 := mul_le_mul (sub_le_self 1 (hF.2.2 h)) (sub_le_self 1 (hG.2.2 h))
      (sub_nonneg.2 (hG1 h)) zero_le_one
    rwa [one_mul] at h2
  refine ⟨⟨1, fun h ↦ ?_⟩, fun x y hxy ↦ ?_, fun h ↦ ?_⟩
  · rw [e, abs_le]
    constructor
    · linarith [h1 h]
    · linarith [h0 h]
  · rw [e, e]
    exact sub_le_sub_left (mul_le_mul (sub_le_sub_left (hF.2.1 hxy) 1)
      (sub_le_sub_left (hG.2.1 hxy) 1) (sub_nonneg.2 (hG1 y)) (sub_nonneg.2 (hF1 x))) 1
  · rw [e]
    exact sub_nonneg.2 (h1 h)

end Rises

theorem flow_sum {A A' : Op X} (hA : Dual ν A A') (t : ℝ) {s : List (X → ℝ)} (hs : ∀ U ∈ s, Bdd U) :
    Bdd s.sum ∧ flow A' t s.sum = (s.map (flow A' t)).sum := by
  induction s with
  | nil => exact ⟨⟨0, fun _ ↦ le_of_eq abs_zero⟩, flow_zero_right A' t⟩
  | cons U s ih =>
    obtain ⟨h1, h2⟩ := ih fun V hV ↦ hs V (List.mem_cons_of_mem _ hV)
    have h3 := hs U List.mem_cons_self
    rw [List.sum_cons, List.map_cons, List.sum_cons, ← h2]
    refine ⟨?_, flow_add hA h3 h1 t⟩
    obtain ⟨M, hM⟩ := h3
    obtain ⟨M', hM'⟩ := h1
    exact ⟨M + M', fun h ↦ (abs_add_le _ _).trans (add_le_add (hM h) (hM' h))⟩

/-! ### The flow on functions near the reference function

These statements carry the weight `ν h` on both sides, because nothing is known where it vanishes. -/

section Near

variable {R R' : Op X}

/-- The flow as a linear map on pairs. -/
theorem exists_flow_map (hR : Dual ν R R') (hRa : Summable fun h ↦ ν h * R a h) :
    ∃ Φ : ℝ → Sign.Pairs X →L[ℝ] Sign.Pairs X, (∀ s t e, Φ s (Φ t e) = Φ (s + t) e) ∧
      ∀ t e f, Sign.Rep ν a e f → Sign.Rep ν a (Φ t e) (flow R t f) := by
  obtain ⟨T, hT⟩ := Sign.exists_lift hR.sum hRa
  refine ⟨fun t ↦ NormedSpace.exp (t • T), fun s t e ↦ ?_, fun t e f h ↦ hT.rep_exp t h⟩
  have h1 : Commute (s • T) (t • T) := ((Commute.refl T).smul_left s).smul_right t
  change NormedSpace.exp (s • T) (NormedSpace.exp (t • T) e) = NormedSpace.exp ((s + t) • T) e
  letI : NormedAlgebra ℚ (Sign.Pairs X →L[ℝ] Sign.Pairs X) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [add_smul, NormedSpace.exp_add_of_commute h1]
  rfl

theorem flow_congr (hR : Dual ν R R') (hRa : Summable fun h ↦ ν h * R a h) {f g : X → ℝ}
    (hf : Summable fun h ↦ ν h * (f h - a h)) (e : ∀ h, ν h * f h = ν h * g h) (t : ℝ) (h : X) :
    ν h * flow R t f h = ν h * flow R t g h := by
  obtain ⟨Φ, -, hΦ⟩ := exists_flow_map hR hRa
  have h1 := Sign.rep_near hf
  have h2 : Sign.Rep ν a (1, Sign.toL1 _ hf) g := fun h ↦ (e h).symm.trans (h1 h)
  exact (hΦ t _ _ h1 h).trans (hΦ t _ _ h2 h).symm

theorem flow_flow (hR : Dual ν R R') (hRa : Summable fun h ↦ ν h * R a h) {f : X → ℝ}
    (hf : Summable fun h ↦ ν h * (f h - a h)) (s t : ℝ) (h : X) :
    ν h * flow R s (flow R t f) h = ν h * flow R (s + t) f h := by
  obtain ⟨Φ, hs, hΦ⟩ := exists_flow_map hR hRa
  have h1 := Sign.rep_near hf
  have h2 := hΦ s _ _ (hΦ t _ _ h1) h
  rw [hs] at h2
  exact h2.trans (hΦ (s + t) _ _ h1 h).symm

theorem flow_join (hR : Dual ν R R') (hRa : Summable fun h ↦ ν h * R a h) {f g p q : X → ℝ}
    (hf : Summable fun h ↦ ν h * (f h - a h)) (hg : Summable fun h ↦ ν h * (g h - a h))
    (hp : Summable fun h ↦ ν h * (p h - a h)) (hq : Summable fun h ↦ ν h * (q h - a h))
    (e : ∀ h, ν h * (f h + g h) = ν h * (p h + q h)) (t : ℝ) (h : X) :
    ν h * (flow R t f h + flow R t g h) = ν h * (flow R t p h + flow R t q h) := by
  obtain ⟨Φ, -, hΦ⟩ := exists_flow_map hR hRa
  have e1 : ((1, Sign.toL1 _ hf) : Sign.Pairs X) + (1, Sign.toL1 _ hg) =
      (1, Sign.toL1 _ hp) + (1, Sign.toL1 _ hq) := by
    refine Prod.ext rfl (lp.ext (funext fun x ↦ ?_))
    change ν x * (f x - a x) + ν x * (g x - a x) = ν x * (p x - a x) + ν x * (q x - a x)
    linear_combination e x
  have e2 : Φ t (1, Sign.toL1 _ hf) + Φ t (1, Sign.toL1 _ hg) =
      Φ t (1, Sign.toL1 _ hp) + Φ t (1, Sign.toL1 _ hq) := by
    rw [← map_add, ← map_add, e1]
  have e3 : (Φ t (1, Sign.toL1 _ hf)).1 + (Φ t (1, Sign.toL1 _ hg)).1 =
      (Φ t (1, Sign.toL1 _ hp)).1 + (Φ t (1, Sign.toL1 _ hq)).1 := congrArg Prod.fst e2
  have e4 : (Φ t (1, Sign.toL1 _ hf)).2 h + (Φ t (1, Sign.toL1 _ hg)).2 h =
      (Φ t (1, Sign.toL1 _ hp)).2 h + (Φ t (1, Sign.toL1 _ hq)).2 h :=
    congrArg (fun z : Sign.Pairs X ↦ z.2 h) e2
  have k1 := hΦ t _ _ (Sign.rep_near hf) h
  have k2 := hΦ t _ _ (Sign.rep_near hg) h
  have k3 := hΦ t _ _ (Sign.rep_near hp) h
  have k4 := hΦ t _ _ (Sign.rep_near hq) h
  linear_combination k1 + k2 - k3 - k4 + (ν h * a h) * e3 + e4

end Near

/-! ### The loss of a pair -/

/-- The sum of `U * (e^(t R) V - e^(t Q) V)`. -/
noncomputable def lossAt (ν : X → ℝ) (R Q : Op X) (t : ℝ) (U V : X → ℝ) : ℝ :=
  ∑' h, ν h * (U h * (flow R t V h - flow Q t V h))

/-- Two rules with their adjoints.  The rule `R` and the adjoint `Q'` of `Q` keep order and the bound
`1`, and the form of `R - Q` is not negative on increasing functions. -/
structure LosesLess [Preorder X] (ν a : X → ℝ) (R R' Q Q' : Op X) : Prop where
  dual : Dual ν R R'
  dual' : Dual ν Q Q'
  ref : Summable fun h ↦ ν h * R a h
  ref' : Summable fun h ↦ ν h * Q a h
  order : Sign.KeepsOrder R
  order' : Sign.KeepsOrder Q'
  le_one : ∀ t, 0 ≤ t → ∀ G, Bdd G → (∀ h, G h ≤ 1) → ∀ h, flow R t G h ≤ 1
  le_one' : ∀ t, 0 ≤ t → ∀ G, Bdd G → (∀ h, G h ≤ 1) → ∀ h, flow Q' t G h ≤ 1
  form : ∀ F G : X → ℝ, Rises F → Rises G → (Summable fun h ↦ ν h * (G h - a h)) →
    0 ≤ ∑' h, ν h * (F h * (R G h - Q G h))

/-- An increasing function with values in `[0, 1]` that is near the reference function `a`. -/
structure Level [Preorder X] (ν a F : X → ℝ) : Prop where
  rises : Rises F
  le_one : ∀ h, F h ≤ 1
  near : Summable fun h ↦ ν h * (F h - a h)

/-- The functions that are still to come, each with the time from now to its use.  The list is read as
in `chain`. -/
def later (G : X → ℝ) : List ((X → ℝ) × ℝ) → List ((X → ℝ) × ℝ)
  | [] => [(G, 0)]
  | (F, t) :: l => (F, 0) :: (later G l).map fun p ↦ (p.1, t + p.2)

/-- The sum of the losses of all pairs of functions in a chain, each at its two times. -/
noncomputable def pairLoss (ν : X → ℝ) (R Q : Op X) (G : X → ℝ) : List ((X → ℝ) × ℝ) → ℝ
  | [] => 0
  | (F, t) :: l => ((later G l).map fun p ↦ lossAt ν R Q (t + p.2) F p.1).sum + pairLoss ν R Q G l

/-- The functions that are still to come are functions of the chain, and their times are not negative. -/
theorem later_level [Preorder X] {G : X → ℝ} (hG : Level ν a G) : ∀ l : List ((X → ℝ) × ℝ),
    (∀ p ∈ l, Level ν a p.1 ∧ Factor ν a p.1 ∧ 0 ≤ p.2) →
      ∀ p ∈ later G l, Level ν a p.1 ∧ 0 ≤ p.2 := by
  intro l
  induction l with
  | nil =>
    intro _ p hp
    obtain rfl : p = (G, 0) := List.mem_singleton.1 hp
    exact ⟨hG, le_rfl⟩
  | cons q l ih =>
    intro hl p hp
    obtain ⟨F, τ⟩ := q
    obtain ⟨hF, -, hτ⟩ : Level ν a F ∧ Factor ν a F ∧ 0 ≤ τ := hl (F, τ) List.mem_cons_self
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨hF, le_rfl⟩
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      obtain ⟨h1, h2⟩ := ih (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) p' hp'
      exact ⟨h1, add_nonneg hτ h2⟩

namespace LosesLess

variable [Preorder X] {R R' Q Q' : Op X} (H : LosesLess ν a R R' Q Q')

include H

theorem summable_loss {U V : X → ℝ} (hU : Bdd U) (hV : Summable fun h ↦ ν h * (V h - a h)) (t : ℝ) :
    Summable fun h ↦ ν h * (U h * (flow R t V h - flow Q t V h)) := by
  refine Sign.summable_bdd_mul hU (((Sign.near_flow H.dual H.ref t hV).sub
    (Sign.near_flow H.dual' H.ref' t hV)).congr fun h ↦ ?_)
  ring

theorem loss_nonneg {U V : X → ℝ} (hU : Rises U) (hV : Rises V)
    (hVa : Summable fun h ↦ ν h * (V h - a h)) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ lossAt ν R Q t U V :=
  tsum_flow_sub_nonneg H.dual H.dual' H.ref H.ref' H.order H.order' H.form hU hV hVa ht

theorem loss_congr {V V' : X → ℝ} (hV : Summable fun h ↦ ν h * (V h - a h))
    (e : ∀ h, ν h * V h = ν h * V' h) (t : ℝ) (U : X → ℝ) :
    lossAt ν R Q t U V = lossAt ν R Q t U V' := by
  refine tsum_congr fun h ↦ ?_
  have h1 := flow_congr H.dual H.ref hV e t h
  have h2 := flow_congr H.dual' H.ref' hV e t h
  linear_combination U h * h1 - U h * h2

theorem loss_join {U f g p q : X → ℝ} (hU : Bdd U) (hf : Summable fun h ↦ ν h * (f h - a h))
    (hg : Summable fun h ↦ ν h * (g h - a h)) (hp : Summable fun h ↦ ν h * (p h - a h))
    (hq : Summable fun h ↦ ν h * (q h - a h)) (e : ∀ h, ν h * (f h + g h) = ν h * (p h + q h))
    (t : ℝ) : lossAt ν R Q t U f + lossAt ν R Q t U g = lossAt ν R Q t U p + lossAt ν R Q t U q := by
  unfold lossAt
  rw [← (H.summable_loss hU hf t).tsum_add (H.summable_loss hU hg t),
    ← (H.summable_loss hU hp t).tsum_add (H.summable_loss hU hq t)]
  refine tsum_congr fun h ↦ ?_
  have h1 := flow_join H.dual H.ref hf hg hp hq e t h
  have h2 := flow_join H.dual' H.ref' hf hg hp hq e t h
  linear_combination U h * h1 - U h * h2

/-- The loss is linear in the first function. -/
theorem loss_sum {V : X → ℝ} (hV : Summable fun h ↦ ν h * (V h - a h)) (t : ℝ)
    {A : List (X → ℝ)} (hA : ∀ U ∈ A, Rises U) :
    lossAt ν R Q t A.sum V = (A.map fun U ↦ lossAt ν R Q t U V).sum := by
  induction A with
  | nil =>
    change ∑' h, ν h * ((0 : ℝ) * (flow R t V h - flow Q t V h)) = 0
    simp only [zero_mul, mul_zero, tsum_zero]
  | cons U A ih =>
    have h1 := fun W hW ↦ hA W (List.mem_cons_of_mem _ hW)
    rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih h1]
    unfold lossAt
    rw [← (H.summable_loss (hA U List.mem_cons_self).1 hV t).tsum_add
      (H.summable_loss (rises_sum h1).1 hV t)]
    refine tsum_congr fun h ↦ ?_
    change ν h * ((U h + A.sum h) * _) = _
    ring

/-- If a sum of increasing functions minus `U` increases, the loss of `U` is at most the sum of their
losses. -/
theorem loss_le_sum {U V : X → ℝ} {A : List (X → ℝ)} (hA : ∀ W ∈ A, Rises W) (hU : Rises U)
    (hc : Rises (A.sum - U)) (hV : Rises V) (hVa : Summable fun h ↦ ν h * (V h - a h)) {t : ℝ}
    (ht : 0 ≤ t) : lossAt ν R Q t U V ≤ (A.map fun W ↦ lossAt ν R Q t W V).sum := by
  have h1 := H.loss_nonneg hc hV hVa ht
  have h2 : lossAt ν R Q t (A.sum - U) V = lossAt ν R Q t A.sum V - lossAt ν R Q t U V := by
    unfold lossAt
    rw [← (H.summable_loss (rises_sum hA).1 hVa t).tsum_sub (H.summable_loss hU.1 hVa t)]
    refine tsum_congr fun h ↦ ?_
    change ν h * ((A.sum h - U h) * _) = _
    ring
  rw [h2, H.loss_sum hVa t hA] at h1
  exact sub_nonneg.1 h1

/-- **Losses on neighbouring intervals of time add up.** -/
theorem loss_split {U V : X → ℝ} (hU : Bdd U) (hV : Summable fun h ↦ ν h * (V h - a h)) (t u : ℝ) :
    lossAt ν R Q t U (flow R u V) + lossAt ν R Q u (flow Q' t U) V = lossAt ν R Q (t + u) U V := by
  have n1 := Sign.near_flow H.dual H.ref u hV
  have n2 := Sign.near_flow H.dual' H.ref' u hV
  have h1 := tsum_mul_flow_sub H.dual' H.ref' t hU n1 n2
  have s1 : Summable fun h ↦ ν h * (U h * (flow Q t (flow R u V) h - flow Q t (flow Q u V) h)) := by
    refine Sign.summable_bdd_mul hU (((Sign.near_flow H.dual' H.ref' t n1).sub
      (Sign.near_flow H.dual' H.ref' t n2)).congr fun h ↦ ?_)
    ring
  unfold lossAt
  rw [← h1, ← (H.summable_loss hU n1 t).tsum_add s1]
  refine tsum_congr fun h ↦ ?_
  have h2 := flow_flow H.dual H.ref hV t u h
  have h3 := flow_flow H.dual' H.ref' hV t u h
  linear_combination U h * h2 - U h * h3

/-! ### Chains -/

variable {G : X → ℝ}

theorem chain_level (hG : Level ν a G) : ∀ l : List ((X → ℝ) × ℝ),
    (∀ p ∈ l, Level ν a p.1 ∧ Factor ν a p.1 ∧ 0 ≤ p.2) → Level ν a (chain R l G) := by
  intro l
  induction l with
  | nil => exact fun _ ↦ hG
  | cons p l ih =>
    intro hl
    obtain ⟨F, t⟩ := p
    obtain ⟨hF, -, ht⟩ : Level ν a F ∧ Factor ν a F ∧ 0 ≤ t := hl (F, t) List.mem_cons_self
    have h1 := ih fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)
    have h2 := h1.rises.flow H.order ht
    exact ⟨hF.rises.mul h2, fun h ↦ mul_le_one₀ (hF.le_one h) (h2.2.2 h)
      (H.le_one t ht _ h1.rises.1 h1.le_one h),
      Sign.summable_chain H.dual H.ref hG.near _ fun p hp ↦ (hl p hp).2.1⟩

/-- What lies after an interval of time: the loss with the whole chain is at most the sum of the losses
with its functions. -/
theorem loss_chain_le (hG : Level ν a G) {U : X → ℝ} (hU : Rises U) {t : ℝ} (ht : 0 ≤ t) :
    ∀ l : List ((X → ℝ) × ℝ), (∀ p ∈ l, Level ν a p.1 ∧ Factor ν a p.1 ∧ 0 ≤ p.2) →
      ∀ u : ℝ, 0 ≤ u → lossAt ν R Q t U (flow R u (chain R l G)) ≤
        ((later G l).map fun p ↦ lossAt ν R Q t U (flow R (u + p.2) p.1)).sum := by
  intro l
  induction l with
  | nil =>
    intro _ u _
    change lossAt ν R Q t U (flow R u G) ≤ lossAt ν R Q t U (flow R (u + 0) G) + 0
    rw [add_zero, add_zero]
  | cons p l ih =>
    intro hl u hu
    obtain ⟨F, τ⟩ := p
    obtain ⟨hF, -, hτ⟩ : Level ν a F ∧ Factor ν a F ∧ 0 ≤ τ := hl (F, τ) List.mem_cons_self
    have hl' : ∀ p ∈ l, Level ν a p.1 ∧ Factor ν a p.1 ∧ 0 ≤ p.2 := fun p hp ↦
      hl p (List.mem_cons_of_mem _ hp)
    have hC := H.chain_level hG l hl'
    obtain ⟨V, hVe⟩ : ∃ V, V = flow R τ (chain R l G) := ⟨_, rfl⟩
    have hV : Rises V := by
      rw [hVe]
      exact hC.rises.flow H.order hτ
    have hV1 : ∀ h, V h ≤ 1 := by
      rw [hVe]
      exact H.le_one τ hτ _ hC.rises.1 hC.le_one
    have nV : Summable fun h ↦ ν h * (V h - a h) := by
      rw [hVe]
      exact Sign.near_flow H.dual H.ref τ hC.near
    have hFV : chain R ((F, τ) :: l) G = F * V := by
      rw [hVe]
      rfl
    have nFV : Summable fun h ↦ ν h * ((F * V) h - a h) := by
      rw [← hFV]
      exact (H.chain_level hG _ hl).near
    have nJ : Summable fun h ↦ ν h * ((F + V - F * V) h - a h) := by
      refine ((hF.near.add nV).sub nFV).congr fun h ↦ ?_
      change _ = ν h * (F h + V h - (F * V) h - a h)
      ring
    have hJ := hF.rises.join hV hF.le_one hV1
    have h1 := H.loss_nonneg hU (hJ.flow H.order hu) (Sign.near_flow H.dual H.ref u nJ) ht
    have h2 := H.loss_join hU.1 (Sign.near_flow H.dual H.ref u nJ)
      (Sign.near_flow H.dual H.ref u nFV) (Sign.near_flow H.dual H.ref u hF.near)
      (Sign.near_flow H.dual H.ref u nV) (fun h ↦ flow_join H.dual H.ref nJ nFV hF.near nV
        (fun x ↦ by
          change ν x * (F x + V x - (F * V) x + (F * V) x) = ν x * (F x + V x)
          ring) u h) t
    have h3 : lossAt ν R Q t U (flow R u V) = lossAt ν R Q t U (flow R (u + τ) (chain R l G)) := by
      refine H.loss_congr (Sign.near_flow H.dual H.ref u nV) (fun h ↦ ?_) t U
      rw [hVe]
      exact flow_flow H.dual H.ref hC.near u τ h
    have h4 := ih hl' (u + τ) (add_nonneg hu hτ)
    have h5 : ((later G ((F, τ) :: l)).map fun p ↦ lossAt ν R Q t U (flow R (u + p.2) p.1)).sum =
        lossAt ν R Q t U (flow R u F) +
          ((later G l).map fun p ↦ lossAt ν R Q t U (flow R (u + τ + p.2) p.1)).sum := by
      change ((((F, (0 : ℝ)) :: (later G l).map fun p ↦ (p.1, τ + p.2))).map fun p ↦
        lossAt ν R Q t U (flow R (u + p.2) p.1)).sum = _
      rw [List.map_cons, List.sum_cons, List.map_map]
      change lossAt ν R Q t U (flow R (u + 0) F) + _ = _
      rw [add_zero]
      refine congrArg (lossAt ν R Q t U (flow R u F) + ·) (congrArg List.sum
        (List.map_congr_left fun p _ ↦ ?_))
      change lossAt ν R Q t U (flow R (u + (τ + p.2)) p.1) = _
      rw [add_assoc]
    rw [h5, hFV]
    linarith

/-- What lies before an interval of time is covered by the list `A` of increasing functions. -/
theorem tsum_chain_le (hG : Level ν a G) : ∀ l : List ((X → ℝ) × ℝ),
    (∀ p ∈ l, Level ν a p.1 ∧ Factor ν a p.1 ∧ 0 ≤ p.2) → ∀ (t : ℝ), 0 ≤ t →
      ∀ (U : X → ℝ) (A : List (X → ℝ)), Rises U → (∀ h, U h ≤ 1) → (∀ W ∈ A, Rises W) →
        Rises (A.sum - U) →
        ∑' h, ν h * (U h * (flow R t (chain R l G) h - flow Q t (chain Q l G) h)) ≤
          (A.map fun W ↦ ((later G l).map fun p ↦ lossAt ν R Q (t + p.2) W p.1).sum).sum +
            pairLoss ν R Q G l := by
  intro l
  induction l with
  | nil =>
    intro _ t ht U A hU _ hA hc
    refine le_trans (H.loss_le_sum hA hU hc hG.rises hG.near ht) (le_of_eq ?_)
    change _ = (A.map fun W ↦ lossAt ν R Q (t + 0) W G + 0).sum + 0
    simp only [add_zero]
  | cons p l ih =>
    obtain ⟨F, τ⟩ := p
    intro hl t ht U A hU hU1 hA hc
    obtain ⟨hF, -, hτ⟩ : Level ν a F ∧ Factor ν a F ∧ 0 ≤ τ := hl (F, τ) List.mem_cons_self
    have hl' : ∀ p ∈ l, Level ν a p.1 ∧ Factor ν a p.1 ∧ 0 ≤ p.2 := fun p hp ↦
      hl p (List.mem_cons_of_mem _ hp)
    have cR := H.chain_level hG _ hl
    have nQ := Sign.summable_chain H.dual' H.ref' hG.near ((F, τ) :: l) fun p hp ↦ (hl p hp).2.1
    -- the interval after this one
    have hP : Rises (flow Q' t U) := hU.flow H.order' ht
    have hP1 : ∀ h, flow Q' t U h ≤ 1 := H.le_one' t ht U hU.1 hU1
    have hA' : ∀ W ∈ F :: A.map (flow Q' t), Rises W := by
      intro W hW
      rcases List.mem_cons.1 hW with rfl | hW
      · exact hF.rises
      · obtain ⟨V, hV, rfl⟩ := List.mem_map.1 hW
        exact (hA V hV).flow H.order' ht
    have hc' : Rises ((F :: A.map (flow Q' t)).sum - flow Q' t U * F) := by
      have e : (F :: A.map (flow Q' t)).sum - flow Q' t U * F =
          flow Q' t (A.sum - U) + (flow Q' t U + F - flow Q' t U * F) := by
        rw [List.sum_cons, ← (flow_sum H.dual' t fun W hW ↦ (hA W hW).1).2,
          flow_sub H.dual' (rises_sum hA).1 hU.1 t]
        ring
      rw [e]
      exact (hc.flow H.order' ht).add (hP.join hF.rises hP1 hF.le_one)
    have h1 := ih hl' τ hτ (flow Q' t U * F) (F :: A.map (flow Q' t)) (hP.mul hF.rises)
      (fun h ↦ mul_le_one₀ (hP1 h) (hF.rises.2.2 h) (hF.le_one h)) hA' hc'
    obtain ⟨f, hf⟩ : ∃ f : (X → ℝ) → ℝ,
        ∀ W, f W = ((later G l).map fun p ↦ lossAt ν R Q (τ + p.2) W p.1).sum := ⟨_, fun _ ↦ rfl⟩
    have h2 : ((F :: A.map (flow Q' t)).map fun W ↦
        ((later G l).map fun p ↦ lossAt ν R Q (τ + p.2) W p.1).sum).sum =
          f F + (A.map fun W ↦ f (flow Q' t W)).sum := by
      rw [List.map_cons, List.sum_cons, List.map_map, hf]
      refine congrArg (((later G l).map fun p ↦ lossAt ν R Q (τ + p.2) F p.1).sum + ·)
        (congrArg List.sum (List.map_congr_left fun W _ ↦ ?_))
      exact (hf _).symm
    rw [h2] at h1
    have h3 : pairLoss ν R Q G ((F, τ) :: l) = f F + pairLoss ν R Q G l := by
      rw [hf]
      rfl
    -- this interval and the later ones
    have h4 : ∑' h, ν h * (U h * (flow R t (chain R ((F, τ) :: l) G) h -
        flow Q t (chain Q ((F, τ) :: l) G) h)) = lossAt ν R Q t U (chain R ((F, τ) :: l) G) +
          ∑' h, ν h * ((flow Q' t U * F) h *
            (flow R τ (chain R l G) h - flow Q τ (chain Q l G) h)) := by
      have k1 := tsum_mul_flow_sub H.dual' H.ref' t hU.1 cR.near nQ
      have k2 : ∑' h, ν h * ((flow Q' t U * F) h *
          (flow R τ (chain R l G) h - flow Q τ (chain Q l G) h)) =
            ∑' h, ν h * (flow Q' t U h *
              (chain R ((F, τ) :: l) G h - chain Q ((F, τ) :: l) G h)) := by
        refine tsum_congr fun h ↦ ?_
        change ν h * (flow Q' t U h * F h * _) = ν h * (flow Q' t U h *
          (F h * flow R τ (chain R l G) h - F h * flow Q τ (chain Q l G) h))
        ring
      have k3 : Summable fun h ↦ ν h * (U h * (flow Q t (chain R ((F, τ) :: l) G) h -
          flow Q t (chain Q ((F, τ) :: l) G) h)) := by
        refine Sign.summable_bdd_mul hU.1 (((Sign.near_flow H.dual' H.ref' t cR.near).sub
          (Sign.near_flow H.dual' H.ref' t nQ)).congr fun h ↦ ?_)
        ring
      rw [k2, ← k1]
      unfold lossAt
      rw [← (H.summable_loss hU.1 cR.near t).tsum_add k3]
      refine tsum_congr fun h ↦ ?_
      ring
    have h5 := H.loss_le_sum hA hU hc cR.rises cR.near ht
    have h6 : (A.map fun W ↦ lossAt ν R Q t W (chain R ((F, τ) :: l) G)).sum +
        (A.map fun W ↦ f (flow Q' t W)).sum ≤ (A.map fun W ↦
          ((later G ((F, τ) :: l)).map fun p ↦ lossAt ν R Q (t + p.2) W p.1).sum).sum := by
      rw [← sum_map_add]
      refine sum_map_le A fun W hW ↦ ?_
      have k1 := H.loss_chain_le hG (hA W hW) ht _ hl 0 le_rfl
      rw [flow_zero_left] at k1
      refine (add_le_add k1 le_rfl).trans (le_of_eq ?_)
      change ((((F, (0 : ℝ)) :: (later G l).map fun p ↦ (p.1, τ + p.2))).map fun p ↦
          lossAt ν R Q t W (flow R (0 + p.2) p.1)).sum + f (flow Q' t W) =
        ((((F, (0 : ℝ)) :: (later G l).map fun p ↦ (p.1, τ + p.2))).map fun p ↦
          lossAt ν R Q (t + p.2) W p.1).sum
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.map_map, List.map_map]
      change lossAt ν R Q t W (flow R (0 + 0) F) + _ + _ = lossAt ν R Q (t + 0) W F + _
      rw [add_zero, add_zero, flow_zero_left, hf, add_assoc, ← sum_map_add]
      refine congrArg (lossAt ν R Q t W F + ·) (congrArg List.sum (List.map_congr_left fun p hp ↦ ?_))
      change lossAt ν R Q t W (flow R (0 + (τ + p.2)) p.1) + lossAt ν R Q (τ + p.2) (flow Q' t W) p.1 =
        lossAt ν R Q (t + (τ + p.2)) W p.1
      rw [zero_add]
      exact H.loss_split (hA W hW).1 (later_level hG l hl' p hp).1.near t (τ + p.2)
    rw [h3, h4]
    linarith

/-- **Only pairs count.**  For increasing functions with values in `[0, 1]`, each at its own time, `J`
for `R` exceeds `J` for `Q` by at most the sum of the losses of all pairs of these functions. -/
theorem J_sub_le (hG : Level ν a G) {l : List ((X → ℝ) × ℝ)} (hne : l ≠ [])
    (hl : ∀ p ∈ l, Level ν a p.1 ∧ Factor ν a p.1 ∧ 0 ≤ p.2) :
    J ν a R l G - J ν a Q l G ≤ pairLoss ν R Q G l := by
  obtain ⟨p, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨F, t⟩ := p
  obtain ⟨hF, -, ht⟩ : Level ν a F ∧ Factor ν a F ∧ 0 ≤ t := hl (F, t) List.mem_cons_self
  have nR := Sign.summable_chain H.dual H.ref hG.near ((F, t) :: l) fun p hp ↦ (hl p hp).2.1
  have nQ := Sign.summable_chain H.dual' H.ref' hG.near ((F, t) :: l) fun p hp ↦ (hl p hp).2.1
  have h1 := H.tsum_chain_le hG l (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)) t ht F [F] hF.rises
    hF.le_one (fun W hW ↦ by
      rw [List.mem_singleton.1 hW]
      exact hF.rises) (by
      rw [List.sum_singleton, sub_self]
      exact rises_zero)
  have h2 : J ν a R ((F, t) :: l) G - J ν a Q ((F, t) :: l) G =
      ∑' h, ν h * (F h * (flow R t (chain R l G) h - flow Q t (chain Q l G) h)) := by
    rw [J, J, ← nR.tsum_sub nQ]
    refine tsum_congr fun h ↦ ?_
    change ν h * (F h * flow R t (chain R l G) h - a h) -
      ν h * (F h * flow Q t (chain Q l G) h - a h) = _
    ring
  rw [List.map_singleton, List.sum_singleton] at h1
  rw [h2]
  exact h1

end LosesLess

end FiniteRangeExclusion.Growth.Window
