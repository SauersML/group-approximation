/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FreeActionsGeometricDimension.Choice
public import FreeActionsGeometricDimension.Rows

/-!
# An action of the free group `A` with levels

`A` acts on the two-sided sequences `x : ℤ → {0, ..., N}` with independent uniformly distributed letters:
`b_{k,98}` is the shift `S`, `b_{k,99}` is `T_k S⁻¹`, where `T_k` exchanges the letters `0` and `k + 1` at the
place `1`, and all other generators act trivially. Then `u_{k,i}` acts trivially for `i ≤ 98`,
`u_{k,99}` acts by `S` and `u_{k,100}` by `T_k`.

The level of a step along `a_k` from `x` is twice the distance from the place `0` back to the last `0` of
`x`. The step along `c` from `x` has level `0` if `x 1 = 0`, and else one more than the steps along the
`a_k`. `isLeveled_seq` checks that this action is leveled. The steps along `a_k` have level `0` with
probability `1 / (N + 1)`, and so do the steps along `c`; together this is `1`.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension

open MeasureTheory
open scoped ENNReal

/-! ### Sequences with independent letters -/

/-- Another choice of coordinates preserves a product of equal measures. -/
theorem measurePreserving_reindex {ι κ α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {j : ι → κ} (hj : Function.Injective j) :
    MeasurePreserving (fun (z : κ → α) (i : ι) => z (j i))
      (Measure.infinitePi fun _ : κ => ν) (Measure.infinitePi fun _ : ι => ν) := by
  classical
  have hm : Measurable fun (z : κ → α) (i : ι) => z (j i) :=
    Measurable.of_eval fun i => measurable_pi_apply (j i)
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have h : (fun (z : κ → α) (i : ι) => z (j i)) ⁻¹' (Set.pi (s : Set ι) t)
      = Set.pi ((s.image j : Finset κ) : Set κ) (Function.extend j t fun _ => Set.univ) := by
    ext z
    constructor
    · intro hz k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hk)
      rw [hj.extend_apply]
      exact hz i hi
    · intro hz i hi
      have h2 := hz (j i) (Finset.mem_coe.mpr (Finset.mem_image_of_mem j (Finset.mem_coe.mp hi)))
      rw [hj.extend_apply] at h2
      exact h2
  have hs : ∀ k ∈ s.image j, MeasurableSet (Function.extend j t (fun _ => Set.univ) k) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    rw [hj.extend_apply]
    exact ht i hi
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi), h,
    Measure.infinitePi_pi _ hs, Finset.prod_image hj.injOn]
  exact Finset.prod_congr rfl fun i _ => by rw [hj.extend_apply]

/-- Maps of the single letters preserve the product. -/
theorem measurePreserving_letters {ι α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : ι → α → α} (hf : ∀ i, MeasurePreserving (f i) ν ν) :
    MeasurePreserving (fun (z : ι → α) i => f i (z i)) (Measure.infinitePi fun _ : ι => ν)
      (Measure.infinitePi fun _ : ι => ν) := by
  have hm : Measurable fun (z : ι → α) i => f i (z i) :=
    Measurable.of_eval fun i => (hf i).measurable.comp (measurable_pi_apply i)
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have h : (fun (z : ι → α) i => f i (z i)) ⁻¹' (Set.pi (s : Set ι) t)
      = Set.pi (s : Set ι) fun i => f i ⁻¹' t i := rfl
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi), h,
    Measure.infinitePi_pi _ fun i hi => (hf i).measurable (ht i hi)]
  exact Finset.prod_congr rfl fun i hi => (hf i).measure_preimage (ht i hi).nullMeasurableSet

/-- The space of the sequences. -/
abbrev Seq (N : ℕ) : Type := ℤ → Fin (N + 1)

/-- The uniform distribution of a letter. -/
noncomputable def unif (N : ℕ) : Measure (Fin (N + 1)) :=
  ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.count

instance (N : ℕ) : IsProbabilityMeasure (unif N) := by
  refine ⟨?_⟩
  rw [unif, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)) (ENNReal.natCast_ne_top _)

/-- The distribution of a sequence. -/
noncomputable def seqMeasure (N : ℕ) : Measure (Seq N) := Measure.infinitePi fun _ : ℤ => unif N

instance (N : ℕ) : IsProbabilityMeasure (seqMeasure N) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℤ => unif N))

variable {N : ℕ}

theorem unif_singleton (a : Fin (N + 1)) : unif N {a} = ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [unif, Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

theorem measurePreserving_unif (e : Equiv.Perm (Fin (N + 1))) :
    MeasurePreserving e (unif N) (unif N) := by
  refine ⟨measurable_of_finite _, Measure.ext_of_singleton fun a => ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton a)]
  have h : (e : Fin (N + 1) → Fin (N + 1)) ⁻¹' {a} = {e.symm a} := by
    ext x
    exact (Equiv.eq_symm_apply e).symm
  rw [h, unif_singleton, unif_singleton]

theorem seqMeasure_letter (i : ℤ) (a : Fin (N + 1)) :
    seqMeasure N {x | x i = a} = ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℤ => unif N) i).measure_preimage
    (measurableSet_singleton a).nullMeasurableSet
  rw [unif_singleton] at h
  exact h

/-- Almost every sequence has the letter `0` somewhere to the left of the place `0`. -/
theorem ae_exists_zero : ∀ᵐ x ∂seqMeasure N, ∃ n : ℕ, x (-(n : ℤ)) = 0 := by
  classical
  have hq : unif N {0}ᶜ < 1 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton _), unif_singleton]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  have h1 : ∀ m : ℕ, seqMeasure N {x | ¬ ∃ n : ℕ, x (-(n : ℤ)) = 0} ≤ unif N {0}ᶜ ^ m := by
    intro m
    have hinj : Function.Injective fun n : ℕ => -(n : ℤ) := fun a b h =>
      Int.ofNat_injective (neg_injective h)
    have h2 : {x : Seq N | ¬ ∃ n : ℕ, x (-(n : ℤ)) = 0} ⊆
        Set.pi (((Finset.range m).image fun n : ℕ => -(n : ℤ) : Finset ℤ) : Set ℤ)
          fun _ => ({0}ᶜ : Set (Fin (N + 1))) := by
      intro x hx i hi
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi)
      exact fun h => hx ⟨n, h⟩
    refine (measure_mono h2).trans (le_of_eq ?_)
    rw [seqMeasure, Measure.infinitePi_pi _ fun i _ => (measurableSet_singleton _).compl,
      Finset.prod_const, Finset.card_image_of_injective _ hinj, Finset.card_range]
  rw [ae_iff]
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) h1) zero_le

/-! ### The levels -/

/-- The distance back to the last `0`. -/
noncomputable def back (x : Seq N) : ℕ := sInf {n : ℕ | x (-(n : ℤ)) = 0}

/-- The level of a step along `a_k`. -/
noncomputable def lev (x : Seq N) : ℕ := 2 * back x

/-- The level of a step along `c`. -/
noncomputable def levT (x : Seq N) : ℕ := if x 1 = 0 then 0 else lev x + 1

theorem back_eq_zero {x : Seq N} (hx : ∃ n : ℕ, x (-(n : ℤ)) = 0) : back x = 0 ↔ x 0 = 0 := by
  constructor
  · intro h
    have h1 : x (-(back x : ℤ)) = 0 := Nat.sInf_mem (s := {n : ℕ | x (-(n : ℤ)) = 0}) hx
    rw [h] at h1
    exact h1
  · intro h
    exact Nat.sInf_eq_zero.2 (Or.inl h)

theorem lev_eq_zero {x : Seq N} (hx : ∃ n : ℕ, x (-(n : ℤ)) = 0) : lev x = 0 ↔ x 0 = 0 := by
  rw [← back_eq_zero hx, lev]
  omega

theorem levT_eq_zero {x : Seq N} : levT x = 0 ↔ x 1 = 0 := by
  by_cases h : x 1 = 0
  · exact ⟨fun _ => h, fun _ => by rw [levT, ite_eq_left h]⟩
  · refine ⟨fun h1 => absurd h1 ?_, fun h1 => absurd h1 h⟩
    rw [levT, ite_eq_right h]
    exact Nat.succ_ne_zero _

theorem meas_letter (i : ℤ) : Meas fun x : Seq N => x i := by
  intro a
  have h : Measurable fun x : Seq N => x i := measurable_pi_apply i
  have h1 := h (measurableSet_singleton a)
  exact h1

theorem meas_back : Meas (back : Seq N → ℕ) :=
  meas_sInf fun k => (meas_letter (-(k : ℤ))).map fun a => a = 0

theorem meas_lev : Meas (lev : Seq N → ℕ) := meas_back.map fun n => 2 * n

theorem meas_levT_eq : Meas fun x : Seq N => levT x = 0 := by
  have h : (fun x : Seq N => levT x = 0) = fun x => x 1 = 0 := funext fun x => propext levT_eq_zero
  rw [h]
  exact (meas_letter 1).map fun a => a = 0

/-! ### The action -/

/-- The shift. -/
def shiftS (N : ℕ) : Equiv.Perm (Seq N) where
  toFun x i := x (i + 1)
  invFun x i := x (i - 1)
  left_inv x := funext fun i => congrArg x (sub_add_cancel i 1)
  right_inv x := funext fun i => congrArg x (add_sub_cancel_right i 1)

/-- The exchange of the letters `0` and `k + 1` at the place `1`. -/
def flipT (k : Fin N) : Equiv.Perm (Seq N) :=
  Function.Involutive.toPerm
    (fun x i => (if i = 1 then Equiv.swap 0 k.succ else Equiv.refl _ : Equiv.Perm (Fin (N + 1))) (x i))
    (by
      intro x
      funext i
      change (if i = 1 then Equiv.swap 0 k.succ else Equiv.refl _ : Equiv.Perm (Fin (N + 1)))
        ((if i = 1 then Equiv.swap 0 k.succ else Equiv.refl _ : Equiv.Perm (Fin (N + 1))) (x i)) = x i
      split_ifs
      · exact Equiv.swap_apply_self 0 k.succ (x i)
      · rfl)

theorem flipT_apply_one (k : Fin N) (x : Seq N) : flipT k x 1 = Equiv.swap 0 k.succ (x 1) := rfl

theorem flipT_apply_of_ne (k : Fin N) (x : Seq N) {i : ℤ} (hi : i ≠ 1) : flipT k x i = x i := by
  change (if i = 1 then Equiv.swap 0 k.succ else Equiv.refl _ : Equiv.Perm (Fin (N + 1))) (x i) = x i
  rw [ite_eq_right hi]
  rfl

theorem measurePreserving_shiftS : MeasurePreserving (shiftS N) (seqMeasure N) (seqMeasure N) :=
  measurePreserving_reindex (unif N) (j := fun i : ℤ => i + 1) (add_left_injective 1)

theorem measurePreserving_shiftS_inv :
    MeasurePreserving ((shiftS N)⁻¹ : Equiv.Perm (Seq N)) (seqMeasure N) (seqMeasure N) :=
  measurePreserving_reindex (unif N) (j := fun i : ℤ => i - 1) (sub_left_injective)

theorem measurePreserving_flipT (k : Fin N) :
    MeasurePreserving (flipT k) (seqMeasure N) (seqMeasure N) :=
  measurePreserving_letters (unif N) fun i : ℤ =>
    measurePreserving_unif (if i = 1 then Equiv.swap 0 k.succ else Equiv.refl _)

/-- The action of `A` on the sequences. -/
def seqAct (N : ℕ) : FA N →* Equiv.Perm (Seq N) :=
  FreeGroup.lift (Sum.elim (fun _ => 1) (Sum.elim
    (fun p => if p.2.1 = 98 then shiftS N else if p.2.1 = 99 then flipT p.1 * (shiftS N)⁻¹ else 1)
    fun _ => 1))

/-- Permutations that preserve the measure together with their inverses. -/
def Pres (e : Equiv.Perm (Seq N)) : Prop :=
  MeasurePreserving e (seqMeasure N) (seqMeasure N) ∧
    MeasurePreserving (e⁻¹ : Equiv.Perm (Seq N)) (seqMeasure N) (seqMeasure N)

theorem Pres.mul {e e' : Equiv.Perm (Seq N)} (h : Pres e) (h' : Pres e') : Pres (e * e') := by
  refine ⟨h.1.comp h'.1, ?_⟩
  rw [mul_inv_rev]
  exact h'.2.comp h.2

theorem Pres.inv {e : Equiv.Perm (Seq N)} (h : Pres e) : Pres e⁻¹ :=
  ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem pres_one : Pres (1 : Equiv.Perm (Seq N)) :=
  ⟨MeasurePreserving.id _, by rw [inv_one]; exact MeasurePreserving.id _⟩

theorem pres_seqAct (g : FA N) : Pres (seqAct N g) := by
  have hS : Pres (shiftS N) := ⟨measurePreserving_shiftS, measurePreserving_shiftS_inv⟩
  have hT : ∀ k, Pres (flipT (N := N) k) := fun k =>
    ⟨measurePreserving_flipT k, measurePreserving_flipT k⟩
  have hof : ∀ s, Pres (seqAct N (FreeGroup.of s)) := by
    intro s
    rw [seqAct, FreeGroup.lift_apply_of]
    rcases s with k | ⟨k, i⟩ | ⟨⟩
    · exact pres_one
    · change Pres (if i.1 = 98 then shiftS N else
        if i.1 = 99 then flipT k * (shiftS N)⁻¹ else 1)
      split_ifs
      · exact hS
      · exact (hT k).mul hS.inv
      · exact pres_one
    · exact pres_one
  induction g using FreeGroup.induction_on with
  | one =>
    rw [map_one]
    exact pres_one
  | of s => exact hof s
  | inv_of s _ =>
    rw [map_inv]
    exact (hof s).inv
  | mul x y hx hy =>
    rw [map_mul]
    exact hx.mul hy

/-! ### The words of a row -/

theorem seqAct_elA (k : Fin N) : seqAct N (elA k) = 1 := FreeGroup.lift_apply_of

theorem seqAct_elB' (k : Fin N) {i : ℕ} (hi : i < 100) : seqAct N (elB' k i) =
    if i = 98 then shiftS N else if i = 99 then flipT k * (shiftS N)⁻¹ else 1 := by
  have h : (elB' k i : FA N) = elB k ⟨i, hi⟩ := dite_eq_left hi
  rw [h]
  exact FreeGroup.lift_apply_of

theorem seqAct_elU_succ (k : Fin N) (i : ℕ) :
    seqAct N (elU k (i + 1)) = seqAct N (elB' k i) * seqAct N (elU k i) := by
  change seqAct N (elB' k i * elA k * elU k i) = _
  rw [map_mul, map_mul, seqAct_elA, mul_one]

theorem seqAct_elU (k : Fin N) (i : ℕ) (hi : i ≤ 98) : seqAct N (elU k i) = 1 := by
  induction i with
  | zero => exact map_one _
  | succ i ih =>
    rw [seqAct_elU_succ, ih (by omega), seqAct_elB' k (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), mul_one]

theorem seqAct_elU_99 (k : Fin N) : seqAct N (elU k 99) = shiftS N := by
  rw [seqAct_elU_succ k 98, seqAct_elU k 98 le_rfl, seqAct_elB' k (by omega), ite_eq_left rfl, mul_one]

theorem seqAct_elU_100 (k : Fin N) : seqAct N (elU k 100) = flipT k := by
  rw [seqAct_elU_succ k 99, seqAct_elU_99, seqAct_elB' k (by omega), ite_eq_right (by omega), ite_eq_left rfl,
    inv_mul_cancel_right]

/-! ### The levels along the words -/

theorem lev_shiftS_of_eq {x : Seq N} (h : x 1 = 0) : lev (shiftS N x) = 0 := by
  have h1 : back (shiftS N x) = 0 := by
    refine Nat.sInf_eq_zero.2 (Or.inl ?_)
    change x (-((0 : ℕ) : ℤ) + 1) = 0
    simpa using h
  rw [lev, h1]

theorem lev_shiftS_of_ne {x : Seq N} (hx : ∃ n : ℕ, x (-(n : ℤ)) = 0) (h : x 1 ≠ 0) :
    lev (shiftS N x) = lev x + 2 := by
  have h1 : ∀ n : ℕ, shiftS N x (-((n + 1 : ℕ) : ℤ)) = x (-(n : ℤ)) := by
    intro n
    change x (-((n + 1 : ℕ) : ℤ) + 1) = x (-(n : ℤ))
    refine congrArg x ?_
    push_cast
    ring
  have h2 : x (-(back x : ℤ)) = 0 := Nat.sInf_mem (s := {n : ℕ | x (-(n : ℤ)) = 0}) hx
  have h3 : back (shiftS N x) ≤ back x + 1 := by
    refine Nat.sInf_le ?_
    change shiftS N x (-((back x + 1 : ℕ) : ℤ)) = 0
    rw [h1, h2]
  have h4 : shiftS N x (-(back (shiftS N x) : ℤ)) = 0 := by
    have h5 : ∃ n : ℕ, shiftS N x (-(n : ℤ)) = 0 := ⟨back x + 1, by rw [h1, h2]⟩
    exact Nat.sInf_mem (s := {n : ℕ | shiftS N x (-(n : ℤ)) = 0}) h5
  have h6 : back x + 1 ≤ back (shiftS N x) := by
    obtain ⟨m, hm⟩ : ∃ m, m = back (shiftS N x) := ⟨_, rfl⟩
    rw [← hm] at h4 ⊢
    cases m with
    | zero =>
      refine absurd ?_ h
      have h7 : x (-((0 : ℕ) : ℤ) + 1) = 0 := h4
      simpa using h7
    | succ m =>
      rw [h1] at h4
      exact Nat.succ_le_succ (Nat.sInf_le h4)
  rw [lev, lev]
  omega

theorem lev_flipT (k : Fin N) (x : Seq N) : lev (flipT k x) = lev x := by
  have h : ∀ n : ℕ, flipT k x (-(n : ℤ)) = x (-(n : ℤ)) := fun n =>
    flipT_apply_of_ne k x (by omega)
  have h1 : back (flipT k x) = back x :=
    congrArg sInf (Set.ext fun n => by
      change flipT k x (-(n : ℤ)) = 0 ↔ x (-(n : ℤ)) = 0
      rw [h])
  rw [lev, lev, h1]

theorem flipT_eq_succ (k : Fin N) (x : Seq N) : flipT k x 1 = k.succ ↔ x 1 = 0 := by
  rw [flipT_apply_one]
  constructor
  · intro h
    have h1 : Equiv.swap 0 k.succ (x 1) = Equiv.swap 0 k.succ 0 := by rw [h, Equiv.swap_apply_left]
    exact (Equiv.swap 0 k.succ).injective h1
  · intro h
    rw [h, Equiv.swap_apply_left]

theorem levT_flipT_of_eq (k : Fin N) {x : Seq N} (h : x 1 = 0) : levT (flipT k x) = lev x + 1 := by
  have h1 : flipT k x 1 ≠ 0 := by
    rw [(flipT_eq_succ k x).2 h]
    exact Fin.succ_ne_zero k
  rw [levT, ite_eq_right h1, lev_flipT]

theorem levT_flipT_le (k : Fin N) (x : Seq N) : levT (flipT k x) ≤ lev x + 1 := by
  rw [levT, lev_flipT]
  split_ifs
  · exact Nat.zero_le _
  · exact le_rfl

/-- **The levels.** An action of `A` that lies over the action on good sequences is leveled. -/
theorem isLeveled_seq {V : Type*} [MulAction (FA N) V] {π : V → Seq N}
    (hπ : ∀ g v, π (g • v) = seqAct N g (π v)) (hgood : ∀ v, ∃ n : ℕ, π v (-(n : ℤ)) = 0) :
    IsLeveled (fun _ v => lev (π v)) (fun v => levT (π v)) fun (_ : Fin N) v => π v 1 = 0 := by
  have hU : ∀ (k : Fin N) (i : ℕ) (v : V), i ≤ 98 → π (elU k i • v) = π v := by
    intro k i v hi
    rw [hπ, seqAct_elU k i hi]
    rfl
  have h99 : ∀ (k : Fin N) (v : V), π (elU k 99 • v) = shiftS N (π v) := by
    intro k v
    rw [hπ, seqAct_elU_99]
  have h100 : ∀ (k : Fin N) (v : V), π (elU k 100 • v) = flipT k (π v) := by
    intro k v
    rw [hπ, seqAct_elU_100]
  have hy : ∀ (k : Fin N) (y : V), π ((elU k 100)⁻¹ • y) 1 = 0 ↔ π y 1 = k.succ := by
    intro k y
    obtain ⟨z, rfl⟩ : ∃ z, y = elU k 100 • z := ⟨(elU k 100)⁻¹ • y, (smul_inv_smul _ _).symm⟩
    rw [inv_smul_smul, h100, flipT_eq_succ]
  refine ⟨fun k x hk i hi => ?_, fun k x hk => ?_, fun k x hk i hi => ?_, fun k x hk => ?_,
    fun y h => ?_, fun y k k' h h' => ?_⟩
  · refine (?_ : lev (π (elU k i • x)) < lev (π (elU k 99 • x)))
    rw [hU k i x (by omega), h99, lev_shiftS_of_ne (hgood x) hk]
    omega
  · refine (?_ : levT (π (elU k 100 • x)) < lev (π (elU k 99 • x)))
    rw [h100, h99, lev_shiftS_of_ne (hgood x) hk]
    exact Nat.lt_succ_of_le (levT_flipT_le k _)
  · refine (?_ : lev (π (elU k i • x)) < levT (π (elU k 100 • x)))
    have hk' : π x 1 = 0 := hk
    rw [h100, levT_flipT_of_eq k hk']
    by_cases h : i ≤ 98
    · rw [hU k i x h]
      exact Nat.lt_succ_self _
    · obtain rfl : i = 99 := by omega
      rw [h99, lev_shiftS_of_eq hk']
      exact Nat.succ_pos _
  · refine (?_ : lev (π (elU k 99 • x)) = 0)
    rw [h99, lev_shiftS_of_eq hk]
  · have h1 : π y 1 ≠ 0 := fun h2 => h (levT_eq_zero.2 h2)
    obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 h1
    exact ⟨k, (hy k y).2 hk.symm⟩
  · have h1 := (hy k y).1 h
    have h2 := (hy k' y).1 h'
    exact Fin.succ_injective _ (h1.symm.trans h2)

end FreeActionsGeometricDimension
