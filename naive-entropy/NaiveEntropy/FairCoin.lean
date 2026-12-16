/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/NaiveEntropy/FairCoin.lean` in the repository
SauersML/group-approximation (commit 13b0ec556).
-/
module

public import NaiveEntropy.Topological
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# An example: the fair-coin shift

This file is not used in the proofs of the theorems. It shows that the hypotheses of
`finite_stabilizers_of_naiveEntropy_pos` hold for an infinite group: the integers act on the sequences of coin tosses
by the shift, the action is ergodic, and its measure naive entropy is at least `log 2`
(`exists_ergodic_pos_naiveEntropy`).

* *Entropy.* For the partition by the coin at one place, the refinement along `W` has `2 ^ |W|` sets of the same measure.
  So its entropy is `|W| log 2`.
* *Ergodic.* Let `E` be an invariant set and `C` a set that depends on finitely many places. There are infinitely many
  translates of `C` that depend on disjoint sets of places, so they are independent, and `E` meets all of them in the same
  measure. Such a measure can only be `μ E * μ C` (`eq_mul_of_translates`, a bound for the second moment). Hence `E` is
  independent of every measurable set, also of itself, and its measure is `0` or `1`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

open scoped ENNReal InnerProductSpace

namespace NaiveEntropy

/-! ### Many independent sets -/

/-- If a vector `x` has the same inner product with arbitrarily many perpendicular vectors of length at most `1`, then
this inner product is `0`. -/
theorem eq_zero_of_perpendicular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : H) (a : ℝ)
    (h : ∀ n : ℕ, ∃ f : Fin n → H, (∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) ∧ (∀ i, ‖f i‖ ^ 2 ≤ 1) ∧ ∀ i, ⟪x, f i⟫_ℝ = a) :
    a = 0 := by
  have key : ∀ n : ℕ, (n : ℝ) * a ^ 2 ≤ ‖x‖ ^ 2 := by
    intro n
    obtain ⟨f, h1, h2, h3⟩ := h n
    have h4 : ⟪x, ∑ i, f i⟫_ℝ = n * a := by
      rw [inner_sum, Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have h5 : ‖∑ i, f i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · exact real_inner_self_eq_norm_sq _
      · exact fun j _ hj => h1 i j hj.symm
      · exact fun hi => absurd (Finset.mem_univ i) hi
    have h6 : ‖∑ i, f i‖ ^ 2 ≤ n := by
      rw [h5]
      refine (Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h7 := real_inner_mul_inner_self_le x (∑ i, f i)
    rw [h4, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h7
    have h8 := h7.trans (mul_le_mul_of_nonneg_left h6 (sq_nonneg ‖x‖))
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn, Nat.cast_zero, zero_mul]
      exact sq_nonneg _
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      refine le_of_mul_le_mul_left ?_ hn'
      linarith
  by_contra ha
  have ha' : 0 < a ^ 2 := lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 ha))
  obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ ^ 2 / a ^ 2)
  rw [div_lt_iff₀ ha'] at hn
  linarith [key n]

section Translates

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The indicator function of a set, as a square integrable function. -/
noncomputable def ind {A : Set X} (hA : MeasurableSet A) : Lp ℝ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)

theorem inner_ind {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ⟪ind μ hA, ind μ hB⟫_ℝ = μ.real (A ∩ B) :=
  L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hA hB (measure_ne_top μ A) (measure_ne_top μ B)

/-- **Second moment.** Suppose that for every `n` there are `n` sets of measure `c`, any two of them independent, that all
meet `E` in the measure `e`. Then `e = μ E * c`. -/
theorem eq_mul_of_translates {E : Set X} (hE : MeasurableSet E) (e c : ℝ)
    (h : ∀ n : ℕ, ∃ C : Fin n → Set X, (∀ i, MeasurableSet (C i)) ∧ (∀ i, μ.real (C i) = c) ∧
      (∀ i j, i ≠ j → μ.real (C i ∩ C j) = c * c) ∧ ∀ i, μ.real (E ∩ C i) = e) : e = μ.real E * c := by
  refine sub_eq_zero.1 (eq_zero_of_perpendicular (ind μ hE) (e - μ.real E * c) fun n => ?_)
  obtain ⟨C, h1, h2, h3, h4⟩ := h n
  -- the indicator functions minus their mean
  have key : ∀ i j, ⟪ind μ (h1 i) - c • ind μ MeasurableSet.univ, ind μ (h1 j) - c • ind μ MeasurableSet.univ⟫_ℝ
      = μ.real (C i ∩ C j) - c * c := by
    intro i j
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, inner_ind, inner_ind, inner_ind, inner_ind, Set.inter_univ,
      Set.univ_inter, Set.univ_inter, probReal_univ, h2 i, h2 j]
    ring
  refine ⟨fun i => ind μ (h1 i) - c • ind μ MeasurableSet.univ, fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
  · rw [key i j, h3 i j hij, sub_self]
  · rw [← real_inner_self_eq_norm_sq, key i i, Set.inter_self, h2 i]
    have h5 : c ≤ 1 := by
      rw [← h2 i]
      exact measureReal_le_one
    linarith [mul_self_nonneg c]
  · rw [inner_sub_right, real_inner_smul_right, inner_ind, inner_ind, Set.inter_univ, h4 i]
    ring

end Translates

/-! ### The space of coin tosses -/

/-- The fair coin. -/
noncomputable def coin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  cases b <;> simp [coin]

instance : IsProbabilityMeasure coin := ⟨by
  rw [coin, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, measure_univ, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two⟩

/-- The sequences of coin tosses, indexed by the integers. -/
def Coins : Type := Z → Bool

instance : MeasurableSpace Coins := inferInstanceAs (MeasurableSpace (Z → Bool))

instance : StandardBorelSpace Coins := inferInstanceAs (StandardBorelSpace (Z → Bool))

/-- The shift. -/
instance : MulAction Z Coins where
  smul g F := fun a => F (a * g)
  one_smul F := funext fun a => congrArg F (mul_one a)
  mul_smul g h F := funext fun a => congrArg F (mul_assoc a g h).symm

theorem measurable_coin (a : Z) : Measurable fun F : Coins => F a := measurable_pi_apply (X := fun _ : Z => Bool) a

instance : MeasurableConstSMul Z Coins where
  measurable_const_smul g := Measurable.of_eval (X := fun _ : Z => Bool) fun a => measurable_coin (a * g)

theorem measurable_shift (g : Z) : Measurable fun F : Coins => g • F := MeasurableConstSMul.measurable_const_smul g

/-- The measure: all tosses are fair and independent. -/
noncomputable def fair : Measure Coins := Measure.infinitePi fun _ : Z => coin

instance : IsProbabilityMeasure fair := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : Z => coin))

instance : SMulInvariantMeasure Z Coins fair where
  measure_preimage_smul g s hs := by
    have h1 : fair.map (fun F => g • F) = fair :=
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Z => coin) (f := fun a : Z => a * g) (mul_left_injective g)
    rw [← Measure.map_apply (measurable_shift g) hs, h1]

/-- The tosses at the places in `S`. -/
def look (S : Finset Z) (F : Coins) : S → Bool := fun a => F a

theorem measurableSet_look (S : Finset Z) (B : Set (S → Bool)) : MeasurableSet (look S ⁻¹' B) :=
  (Measurable.of_eval (f := look S) fun a => measurable_coin a) (Set.toFinite B).measurableSet

/-- Sets that depend on disjoint sets of places are independent. -/
theorem fair_look {S T : Finset Z} (hST : Disjoint S T) (B : Set (S → Bool)) (D : Set (T → Bool)) :
    fair (look S ⁻¹' B ∩ look T ⁻¹' D) = fair (look S ⁻¹' B) * fair (look T ⁻¹' D) := by
  have h1 : iIndepFun (fun (a : Z) (F : Z → Bool) => F a) (Measure.infinitePi fun _ : Z => coin) :=
    iIndepFun_infinitePi (𝓧 := fun _ => Bool) (X := fun _ b => b) fun _ => measurable_id
  have h2 := h1.indepFun_finset S T hST fun a => measurable_pi_apply a
  exact indepFun_iff_measure_inter_preimage_eq_mul.1 h2 B D (Set.toFinite B).measurableSet (Set.toFinite D).measurableSet

/-- The translate of a set that depends on the places in `S` depends on the places in `S * g`. -/
theorem shift_look (S : Finset Z) (B : Set (S → Bool)) (g : Z) : (fun F : Coins => g • F) ⁻¹' (look S ⁻¹' B) =
    look (S.image (· * g)) ⁻¹' {k | (fun a : S => k ⟨(a : Z) * g, Finset.mem_image_of_mem _ a.2⟩) ∈ B} := rfl

/-! ### The shift is ergodic -/

/-- For every finite set of places there are as many translates as we like that have no common place. -/
theorem exists_apart (S : Finset Z) (n : ℕ) :
    ∃ g : Fin n → Z, ∀ i j, i ≠ j → Disjoint (S.image (· * g i)) (S.image (· * g j)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = ∑ a ∈ S, |Multiplicative.toAdd a| := ⟨_, rfl⟩
  have hle : ∀ a ∈ S, |Multiplicative.toAdd a| ≤ M := fun a ha => by
    rw [hM]
    exact Finset.single_le_sum (f := fun a : Z => |Multiplicative.toAdd a|) (fun _ _ => abs_nonneg _) ha
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have key : ∀ a ∈ S, ∀ b ∈ S, ∀ i j : ℤ, i < j →
      Multiplicative.toAdd a + i * (2 * M + 1) ≠ Multiplicative.toAdd b + j * (2 * M + 1) := by
    intro a ha b hb i j hij h
    have h1 := le_mul_of_one_le_left (show 0 ≤ 2 * M + 1 by omega) (show 1 ≤ j - i by omega)
    have h2 : (j - i) * (2 * M + 1) = j * (2 * M + 1) - i * (2 * M + 1) := by ring
    have h3 := abs_le.1 (hle a ha)
    have h4 := abs_le.1 (hle b hb)
    linarith [h3.1, h3.2, h4.1, h4.2]
  refine ⟨fun i => Multiplicative.ofAdd (((i : ℕ) : ℤ) * (2 * M + 1)), fun i j hij => ?_⟩
  refine Finset.disjoint_left.2 fun x hx hy => ?_
  obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 hx
  obtain ⟨b, hb, hbx⟩ := Finset.mem_image.1 hy
  have h1 : Multiplicative.toAdd a + ((i : ℕ) : ℤ) * (2 * M + 1) =
      Multiplicative.toAdd b + ((j : ℕ) : ℤ) * (2 * M + 1) := congrArg Multiplicative.toAdd (hax.trans hbx.symm)
  rcases lt_or_gt_of_ne fun h : (i : ℕ) = j => hij (Fin.ext h) with h2 | h2
  · exact key a ha b hb _ _ (Nat.cast_lt.2 h2) h1
  · exact key b hb a ha _ _ (Nat.cast_lt.2 h2) h1.symm

/-- An invariant set is independent of every set that depends on finitely many places. -/
theorem fair_inter_look {E : Set Coins} (hE : MeasurableSet E) (hinv : ∀ g : Z, (fun F : Coins => g • F) ⁻¹' E =ᵐ[fair] E)
    (S : Finset Z) (B : Set (S → Bool)) :
    fair.real (E ∩ look S ⁻¹' B) = fair.real E * fair.real (look S ⁻¹' B) := by
  have hC := measurableSet_look S B
  have h0 : ∀ g : Z, fair ((fun F : Coins => g • F) ⁻¹' (look S ⁻¹' B)) = fair (look S ⁻¹' B) := fun g =>
    SMulInvariantMeasure.measure_preimage_smul g hC
  refine eq_mul_of_translates fair hE _ _ fun n => ?_
  obtain ⟨g, hg⟩ := exists_apart S n
  refine ⟨fun i => (fun F : Coins => g i • F) ⁻¹' (look S ⁻¹' B), fun i => measurable_shift (g i) hC, fun i => ?_,
    fun i j hij => ?_, fun i => ?_⟩
  · exact congrArg ENNReal.toReal (h0 (g i))
  · have h1 := fair_look (hg i j hij) {k | (fun a : S => k ⟨(a : Z) * g i, Finset.mem_image_of_mem _ a.2⟩) ∈ B}
      {k | (fun a : S => k ⟨(a : Z) * g j, Finset.mem_image_of_mem _ a.2⟩) ∈ B}
    rw [← shift_look, ← shift_look, h0, h0] at h1
    exact (congrArg ENNReal.toReal h1).trans ENNReal.toReal_mul
  · have h1 : (E ∩ (fun F : Coins => g i • F) ⁻¹' (look S ⁻¹' B) : Set Coins) =ᵐ[fair]
        ((fun F : Coins => g i • F) ⁻¹' E ∩ (fun F : Coins => g i • F) ⁻¹' (look S ⁻¹' B) : Set Coins) :=
      ae_eq_set_inter (hinv (g i)).symm Filter.EventuallyEqSet.rfl
    have h2 : fair ((fun F : Coins => g i • F) ⁻¹' (E ∩ look S ⁻¹' B)) = fair (E ∩ look S ⁻¹' B) :=
      SMulInvariantMeasure.measure_preimage_smul (g i) (hE.inter hC)
    exact congrArg ENNReal.toReal ((measure_congr h1).trans h2)

/-- An invariant set is independent of every measurable set. -/
theorem restrict_eq {E : Set Coins} (hE : MeasurableSet E) (hinv : ∀ g : Z, (fun F : Coins => g • F) ⁻¹' E =ᵐ[fair] E) :
    fair.restrict E = fair E • fair := by
  refine ext_of_generate_finite (measurableCylinders fun _ : Z => Bool) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun s hs => ?_) ?_
  · obtain ⟨S, B, _, rfl⟩ := (mem_measurableCylinders s).1 hs
    have h1 := fair_inter_look hE hinv S B
    have h2 : fair (E ∩ look S ⁻¹' B) = fair E * fair (look S ⁻¹' B) :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 (h1.trans ENNReal.toReal_mul.symm)
    have h3 : fair.restrict E (look S ⁻¹' B) = fair (look S ⁻¹' B ∩ E) := Measure.restrict_apply (measurableSet_look S B)
    rw [Set.inter_comm] at h3
    show fair.restrict E (look S ⁻¹' B) = (fair E • fair) (look S ⁻¹' B)
    rw [_root_.smul_apply, smul_eq_mul]
    exact h3.trans h2
  · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]

instance : ErgodicSMul Z Coins fair where
  toSMulInvariantMeasure := inferInstance
  aeconst_of_forall_preimage_smul_ae_eq := @fun E hE hinv => by
    have h1 : fair E = fair E * fair E := by
      have h : fair.restrict E E = (fair E • fair) E :=
        congrArg (fun ν : Measure Coins => ν E) (restrict_eq hE hinv)
      rw [_root_.smul_apply, smul_eq_mul] at h
      have h' : fair.restrict E E = fair (E ∩ E) := Measure.restrict_apply hE
      rw [Set.inter_self] at h'
      exact h'.symm.trans h
    have h2 : (fair E).toReal = (fair E).toReal * (fair E).toReal :=
      (congrArg ENNReal.toReal h1).trans ENNReal.toReal_mul
    have h3 : (fair E).toReal * ((fair E).toReal - 1) = 0 := by
      rw [mul_sub, mul_one, ← h2, sub_self]
    refine Filter.eventuallyEmptyOrUniv_iff'.2 ?_
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Or.inl (ae_eq_empty.2 (((ENNReal.toReal_eq_zero_iff _).1 h4).resolve_right (measure_ne_top _ _)))
    · refine Or.inr (ae_eq_univ.2 ((prob_compl_eq_zero_iff hE).2 ?_))
      exact (ENNReal.toReal_eq_one_iff _).1 (sub_eq_zero.1 h4)

/-! ### The entropy -/

/-- The partition by the toss at the place `1`. All sets after the first two are empty. -/
def tossPartition (n : ℕ) : Set Coins := {F | (F 1).toNat = n}

theorem toNat_lt_two : ∀ b : Bool, b.toNat < 2 := by decide

theorem toNat_injective : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide

theorem isMeasurablePartition_toss : IsMeasurablePartition tossPartition := by
  refine ⟨fun n => ?_, fun m n hmn => ?_, ?_⟩
  · exact measurable_coin 1 (Set.toFinite {b : Bool | b.toNat = n}).measurableSet
  · exact Set.disjoint_left.2 fun F h1 h2 => hmn (Eq.trans (Eq.symm h1) h2)
  · exact Set.eq_univ_of_forall fun F => Set.mem_iUnion.2 ⟨(F 1).toNat, rfl⟩

theorem shannonEntropy_toss : shannonEntropy fair tossPartition ≠ ∞ := by
  have h : ∀ n ∉ Finset.range 2,
      ENNReal.ofReal (-(fair.real (tossPartition n) * Real.log (fair.real (tossPartition n)))) = 0 := by
    intro n hn
    have h1 : tossPartition n = ∅ := Set.eq_empty_of_forall_notMem fun F hF => hn (by
      have h2 : (F 1).toNat = n := hF
      rw [← h2]
      exact Finset.mem_range.2 (toNat_lt_two _))
    rw [h1, measureReal_empty, zero_mul, neg_zero, ENNReal.ofReal_zero]
  rw [shannonEntropy, tsum_eq_sum h]
  exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top

/-- Each of the `2 ^ |W|` sets of the refinement along `W` has the measure `2 ^ (-|W|)`. -/
theorem fair_refinement (W : Finset Z) (b : W → Bool) :
    fair.real (refinement tossPartition W fun w => (b w).toNat) = (2⁻¹ : ℝ) ^ W.card := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : Z → Set Bool, ∀ a, t a = if h : a ∈ W then {b ⟨a, h⟩} else Set.univ := ⟨_, fun _ => rfl⟩
  have h1 : refinement tossPartition W (fun w => (b w).toNat) = (Set.pi (W : Set Z) t : Set (Z → Bool)) := by
    refine Set.ext fun F => ⟨fun h a ha => ?_, fun h w => ?_⟩
    · have ha' : a ∈ W := Finset.mem_coe.1 ha
      have h2 : (F (1 * a)).toNat = (b ⟨a, ha'⟩).toNat := h ⟨a, ha'⟩
      rw [one_mul] at h2
      rw [ht, dite_eq_left ha']
      exact toNat_injective _ _ h2
    · have h2 : F (w : Z) ∈ t w := h w (Finset.mem_coe.2 w.2)
      rw [ht, dite_eq_left w.2] at h2
      have h3 : F (w : Z) = b w := h2
      show (F (1 * (w : Z))).toNat = (b w).toNat
      rw [one_mul, h3]
  have h2 : fair (Set.pi (W : Set Z) t : Set (Z → Bool)) = (2⁻¹ : ℝ≥0∞) ^ W.card := by
    have h3 : fair (Set.pi (W : Set Z) t : Set (Z → Bool)) = ∏ a ∈ W, coin (t a) :=
      Measure.infinitePi_pi (μ := fun _ : Z => coin) fun a _ => (Set.toFinite (t a)).measurableSet
    rw [h3, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun a ha => by rw [ht, dite_eq_left ha, coin_singleton]
  rw [h1]
  exact (congrArg ENNReal.toReal h2).trans
    (by rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat])

/-- The entropy of the refinement along `W` is at least `|W| log 2`. -/
theorem le_shannonEntropy (W : Finset Z) :
    ENNReal.ofReal (Real.log 2) * (W.card : ℝ≥0∞) ≤ shannonEntropy fair (refinement tossPartition W) := by
  classical
  have hinj : Function.Injective fun (b : W → Bool) (w : W) => (b w).toNat := fun b b' h =>
    funext fun w => toNat_injective _ _ (congrFun h w)
  have hterm : ∀ b : W → Bool, ENNReal.ofReal (-(fair.real (refinement tossPartition W fun w => (b w).toNat) *
      Real.log (fair.real (refinement tossPartition W fun w => (b w).toNat)))) =
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ W.card * (W.card * Real.log 2)) := by
    intro b
    rw [fair_refinement, Real.log_pow, Real.log_inv]
    refine congrArg ENNReal.ofReal ?_
    ring
  have hsum : ENNReal.ofReal (Real.log 2) * (W.card : ℝ≥0∞) =
      ∑ _b : W → Bool, ENNReal.ofReal ((2⁻¹ : ℝ) ^ W.card * (W.card * Real.log 2)) := by
    have h1 : (2 : ℝ) ^ W.card * (2⁻¹ : ℝ) ^ W.card = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    have h2 : ((2 ^ W.card : ℕ) : ℝ) * ((2⁻¹ : ℝ) ^ W.card * (W.card * Real.log 2)) = Real.log 2 * W.card := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, h1, one_mul, mul_comm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Real.log_nonneg one_le_two),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), h2]
  have hfin : ∀ g : (W → Bool) → ℝ≥0∞, ∑ b, g b = ∑' b, g b := fun g => (tsum_fintype g).symm
  rw [hsum, shannonEntropy, ← Finset.sum_congr rfl fun b _ => hterm b, hfin]
  exact tsum_comp_le_tsum_of_injective hinj fun i : W → ℕ =>
    ENNReal.ofReal (-(fair.real (refinement tossPartition W i) * Real.log (fair.real (refinement tossPartition W i))))

/-- The measure naive entropy of the fair-coin shift is at least `log 2`. -/
theorem log_two_le_naiveEntropy : ENNReal.ofReal (Real.log 2) ≤ naiveEntropy Z fair := by
  have h : ENNReal.ofReal (Real.log 2) ≤ naiveEntropyOf Z fair tossPartition := by
    refine le_iInf fun W => le_iInf fun hW => ?_
    have hW0 : (W.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hW).ne'
    exact (ENNReal.le_div_iff_mul_le (Or.inl hW0) (Or.inl (ENNReal.natCast_ne_top _))).2 (le_shannonEntropy W)
  exact h.trans (le_iSup_of_le tossPartition (le_iSup_of_le isMeasurablePartition_toss
    (le_iSup_of_le shannonEntropy_toss le_rfl)))

/-- **The hypotheses of `finite_stabilizers_of_naiveEntropy_pos` can hold for an infinite group.** The integers have an ergodic action with
positive measure naive entropy. -/
theorem exists_ergodic_pos_naiveEntropy :
    ∃ (Γ X : Type) (_ : Group Γ) (_ : Countable Γ) (_ : Infinite Γ) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (_ : MulAction Γ X) (_ : MeasurableConstSMul Γ X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (_ : ErgodicSMul Γ X μ), 0 < naiveEntropy Γ μ :=
  ⟨Z, Coins, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fair, inferInstance, inferInstance,
    (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).trans_le log_two_le_naiveEntropy⟩

end NaiveEntropy
