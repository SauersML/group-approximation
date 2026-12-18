/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Cone
public import KExclusionFlux.KExclusion.Price.Moments
public import KExclusionFlux.KExclusion.Price.Near
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Probability.IdentDistrib

/-!
# Excesses: low ones are local, all moments are finite, and a way can be cut into pieces

* `max_sub_excess_congr`: `max (H - excess) 0` depends only on the rings in a strip, as soon as
  every way out of the strip costs too much.  So the *negative* part of an excess is a function of
  near rings, without any exceptional readings of the clocks.
* `identDistrib_excess`: the law of an excess depends only on the time and on the number of steps.
* `HasMoments`: all powers are integrable.  It holds for prices in every region that has a clock in
  each unit of time, also if the region moves (`hasMoments_price`).
* `excess_sum_le`, `exists_path`: the excess of a way and those of its pieces.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open Finset (range)
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

/-! ### Near rings are enough -/

variable {a b : ℝ}

theorem exists_mem_univ (k : ℕ) : ∃ i : ℤ, (i, k) ∈ (Set.univ : Set (ℤ × ℕ)) :=
  ⟨0, trivial⟩

/-- A way that leaves the region pays at least `H`. -/
theorem min_price_le (ha : 0 ≤ a) (hb : 0 ≤ b) {A : Set (ℤ × ℕ)} {H : ℝ} {x : ℤ}
    (hH : ∀ e ∉ A, H ≤ toll a b x e.1) (ω : Blocks) (m n : ℕ) (y : ℤ) :
    min (price a b A ω m n x y) H ≤ price a b Set.univ ω m n x y := by
  have h := min_le_cost ha hb hH ω m n y
  have h₁ := cost_ne_top (a := a) (b := b) exists_mem_univ ω m n x y
  rcases min_le_iff.1 h with h | h
  · exact (min_le_left _ _).trans (ENNReal.toReal_mono h₁ h)
  · exact (min_le_right _ _).trans ((ENNReal.ofReal_le_iff_le_toReal h₁).1 h)

/-- **Low prices depend on near rings only.** -/
theorem max_sub_price_eq (ha : 0 ≤ a) (hb : 0 ≤ b) {A : Set (ℤ × ℕ)} (hA : ∀ k, ∃ i, (i, k) ∈ A)
    {H : ℝ} {x : ℤ} (hH : ∀ e ∉ A, H ≤ toll a b x e.1) (ω : Blocks) (m n : ℕ) (y : ℤ) :
    max (H - price a b Set.univ ω m n x y) 0 = max (H - price a b A ω m n x y) 0 := by
  have h₁ := price_le_price (a := a) (b := b) hA (Set.subset_univ A) ω m n x y
  rcases min_le_iff.1 (min_price_le ha hb hH ω m n y) with h | h
  · rw [le_antisymm h₁ h]
  · rw [max_eq_right (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 (h.trans h₁))]

/-- The clocks at a distance of at most `L` from the place `x`. -/
def strip (x : ℤ) (L : ℕ) : Set (ℤ × ℕ) :=
  {e | |e.1 - x| ≤ L}

theorem exists_mem_strip (x : ℤ) (L k : ℕ) : ∃ i, (i, k) ∈ strip x L :=
  ⟨x, by
    change |x - x| ≤ (L : ℤ)
    rw [sub_self, abs_zero]
    exact Int.natCast_nonneg L⟩

theorem toll_le_mul_abs (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℤ) :
    toll a b x y ≤ max a b * |(y : ℝ) - x| := by
  have h₀ := abs_nonneg ((y : ℝ) - x)
  refine max_le ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) ha).trans
      (mul_le_mul_of_nonneg_right (le_max_left a b) h₀)
  · rw [abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hb).trans
      (mul_le_mul_of_nonneg_right (le_max_right a b) (abs_nonneg _))

theorem le_toll_of_notMem_strip (ha : 0 ≤ a) (hb : 0 ≤ b) {c x : ℤ} {L : ℕ} {d : ℝ}
    (hx : |(x : ℝ) - c| ≤ d) : ∀ e ∉ strip c L, min a b * (L - d) ≤ toll a b x e.1 := by
  intro e h
  have h₁ : (L : ℤ) < |e.1 - c| := not_le.1 h
  have h₂ : (L : ℝ) < |(e.1 : ℝ) - c| := by exact_mod_cast h₁
  have h₃ := abs_sub_le (e.1 : ℝ) x c
  exact (mul_le_mul_of_nonneg_left (by linarith) (le_min ha hb)).trans (min_mul_le_toll a b x e.1)

/-- The price depends only on the rings of the region between its two times. -/
theorem cost_congr_time {A : Set (ℤ × ℕ)} {ω ω' : Blocks} (m n : ℕ) (x : ℤ) :
    (∀ i k, (i, k) ∈ A → m ≤ k → k < m + n → ω (i, k) = ω' (i, k)) →
      ∀ y, cost a b A ω m n x y = cost a b A ω' m n x y := by
  induction n with
  | zero => exact fun _ y ↦ rfl
  | succ n ih =>
    intro h y
    rw [cost_succ, cost_succ]
    exact iInf_congr fun z ↦ congrArg₂ (· + ·)
      (ih (fun i k hi h₁ h₂ ↦ h i k hi h₁ (by omega)) z)
      (unitCost_congr (fun i hi ↦ h i (m + n) hi (by omega) (by omega)) z y)

theorem price_congr_time {A : Set (ℤ × ℕ)} {ω ω' : Blocks} {m n : ℕ}
    (h : ∀ i k, (i, k) ∈ A → m ≤ k → k < m + n → ω (i, k) = ω' (i, k)) (x y : ℤ) :
    price a b A ω m n x y = price a b A ω' m n x y :=
  congrArg ENNReal.toReal (cost_congr_time m n x h y)

/-! ### Excesses -/

variable {w : ℝ}

theorem measurable_excess (a b w : ℝ) (m n : ℕ) (x y : ℤ) :
    Measurable fun ω : Blocks ↦ excess a b w ω m n x y :=
  (measurable_price a b Set.univ m n x y).sub_const _

/-- An excess depends only on the rings between its two times. -/
theorem excess_congr_time {ω ω' : Blocks} {m n : ℕ}
    (h : ∀ (i : ℤ) (k : ℕ), m ≤ k → k < m + n → ω (i, k) = ω' (i, k)) (x y : ℤ) :
    excess a b w ω m n x y = excess a b w ω' m n x y := by
  unfold excess
  rw [price_congr_time (fun i k _ h₁ h₂ ↦ h i k h₁ h₂) x y]

/-- The clocks at a distance of at most `L` from the place `c`, in the units of time from `m` to
`m + n`. -/
def block (c : ℤ) (L m n : ℕ) : Set (ℤ × ℕ) :=
  {e | |e.1 - c| ≤ L ∧ m ≤ e.2 ∧ e.2 < m + n}

/-- **Low excesses depend on near rings only.** -/
theorem max_sub_excess_congr (ha : 0 ≤ a) (hb : 0 ≤ b) {c x : ℤ} {L m n : ℕ} {d H : ℝ}
    (hx : |(x : ℝ) - c| ≤ d) (hH : H + w * n ≤ min a b * (L - d)) {ω ω' : Blocks}
    (h : ∀ e ∈ block c L m n, ω e = ω' e) (y : ℤ) :
    max (H - excess a b w ω m n x y) 0 = max (H - excess a b w ω' m n x y) 0 := by
  have h₁ := fun ω : Blocks ↦ max_sub_price_eq ha hb (exists_mem_strip c L)
    (fun e he ↦ hH.trans (le_toll_of_notMem_strip ha hb hx e he)) ω m n y
  have h₂ : price a b (strip c L) ω m n x y = price a b (strip c L) ω' m n x y :=
    price_congr_time (fun i k hi h₃ h₄ ↦ h (i, k) ⟨hi, h₃, h₄⟩) x y
  have h₃ : ∀ ω : Blocks, H - excess a b w ω m n x y =
      H + w * n - price a b Set.univ ω m n x y := fun ω ↦ by
    unfold excess
    ring
  rw [h₃, h₃, h₁, h₁, h₂]

theorem excess_shift (a b w : ℝ) (ω : Blocks) (u : ℤ) (k m n : ℕ) (x y : ℤ) :
    excess a b w (shift u k ω) m n x y = excess a b w ω (m + k) n (x + u) (y + u) := by
  have h := price_shift a b Set.univ ω u k m n x y
  have e : {e : ℤ × ℕ | (e.1 + u, e.2 + k) ∈ (Set.univ : Set (ℤ × ℕ))} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ trivial
  rw [e] at h
  unfold excess
  rw [h]

theorem measurable_shift_blocks (u : ℤ) (k : ℕ) : Measurable (shift u k) :=
  measurable_pi_iff.2 fun e ↦ measurable_pi_apply (e.1 + u, e.2 + k)

/-- **All places and all units of time are alike.** -/
theorem identDistrib_shift {β : Type*} [MeasurableSpace β] {f : Blocks → β} (hf : Measurable f)
    (u : ℤ) (k : ℕ) : IdentDistrib (fun ω ↦ f (shift u k ω)) f blockLaw blockLaw where
  aemeasurable_fst := (hf.comp (measurable_shift_blocks u k)).aemeasurable
  aemeasurable_snd := hf.aemeasurable
  map_eq := by
    have h := Measure.map_map (μ := blockLaw) hf (measurable_shift_blocks u k)
    rw [map_shift] at h
    exact h.symm

theorem identDistrib_excess (a b w : ℝ) (m n : ℕ) (x y : ℤ) :
    IdentDistrib (fun ω ↦ excess a b w ω m n x y) (fun ω ↦ excess a b w ω 0 n 0 (y - x))
      blockLaw blockLaw := by
  have h := identDistrib_shift (measurable_excess a b w 0 n 0 (y - x)) x m
  have e : (fun ω ↦ excess a b w (shift x m ω) 0 n 0 (y - x)) =
      fun ω ↦ excess a b w ω m n x y := funext fun ω ↦ by
    rw [excess_shift, Nat.zero_add, zero_add, sub_add_cancel]
  rwa [e] at h

theorem real_excess_mem (a b w : ℝ) (m n : ℕ) (x y : ℤ) {s : Set ℝ} (hs : MeasurableSet s) :
    blockLaw.real {ω | excess a b w ω m n x y ∈ s} =
      blockLaw.real {ω | excess a b w ω 0 n 0 (y - x) ∈ s} :=
  congrArg ENNReal.toReal ((identDistrib_excess a b w m n x y).measure_mem_eq hs)

/-! ### All moments are finite -/

/-- A measurable function whose powers are all integrable. -/
def HasMoments (f : Blocks → ℝ) : Prop :=
  Measurable f ∧ ∀ q : ℕ, Integrable (fun ω ↦ |f ω| ^ q) blockLaw

namespace HasMoments

variable {f g : Blocks → ℝ}

theorem integrable_pow (hf : HasMoments f) (q : ℕ) : Integrable (fun ω ↦ f ω ^ q) blockLaw :=
  (hf.2 q).mono' (hf.1.pow_const q).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_pow])

theorem integrable (hf : HasMoments f) : Integrable f blockLaw := by
  have h := hf.integrable_pow 1
  simpa only [pow_one] using h

theorem mono (hf : HasMoments f) (hg : Measurable g) (h : ∀ ω, |g ω| ≤ |f ω|) : HasMoments g :=
  ⟨hg, fun q ↦ (hf.2 q).mono' (hg.abs.pow_const q).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h ω) q)⟩

theorem const (c : ℝ) : HasMoments fun _ ↦ c :=
  ⟨measurable_const, fun _ ↦ integrable_const _⟩

theorem add (hf : HasMoments f) (hg : HasMoments g) : HasMoments fun ω ↦ f ω + g ω :=
  ⟨hf.1.add hg.1, fun q ↦ (((hf.2 q).add (hg.2 q)).const_mul (2 ^ (q - 1))).mono'
    ((hf.1.add hg.1).abs.pow_const q).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) q).trans
        (add_pow_le (abs_nonneg _) (abs_nonneg _) q))⟩

theorem abs (hf : HasMoments f) : HasMoments fun ω ↦ |f ω| :=
  hf.mono hf.1.abs fun ω ↦ (abs_abs (f ω)).le

theorem neg (hf : HasMoments f) : HasMoments fun ω ↦ -f ω :=
  hf.mono hf.1.neg fun ω ↦ (abs_neg (f ω)).le

theorem sub (hf : HasMoments f) (hg : HasMoments g) : HasMoments fun ω ↦ f ω - g ω := by
  have h := hf.add hg.neg
  simpa only [sub_eq_add_neg] using h

theorem max_zero (hf : HasMoments f) : HasMoments fun ω ↦ max (f ω) 0 :=
  hf.mono (hf.1.max measurable_const) fun ω ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Blocks → ℝ} (h : ∀ i ∈ s, HasMoments (F i)) :
    HasMoments fun ω ↦ ∑ i ∈ s, F i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end HasMoments

theorem hasMoments_count (e : ℤ × ℕ) : HasMoments fun ω : Blocks ↦ ((ω e).1 : ℝ) := by
  have h₂ : Integrable (fun ω : Blocks ↦ Real.exp (1 * ((ω e).1 : ℝ))) blockLaw := by
    have h₃ := integrable_exp_number 1
    rw [← map_clock e] at h₃
    exact h₃.comp_measurable (measurable_pi_apply e)
  have hm := measurable_number_at e
  refine ⟨hm, fun q ↦ (h₂.const_mul (q.factorial : ℝ)).mono'
    (hm.abs.pow_const q).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)⟩
  have h₃ : (0 : ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  have h₄ := Real.pow_div_factorial_le_exp ((ω e).1 : ℝ) (Nat.cast_nonneg _) q
  rw [div_le_iff₀ h₃] at h₄
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _), abs_of_nonneg (Nat.cast_nonneg _),
    one_mul, mul_comm]
  exact h₄

section Region

variable {A : Set (ℤ × ℕ)}

theorem price_zero (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Blocks) (m : ℕ) (x y : ℤ) :
    price a b A ω m 0 x y = toll a b x y := by
  rw [price, cost_zero, ENNReal.toReal_ofReal (toll_nonneg ha hb x y)]

theorem price_succ_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k, ∃ i, (i, k) ∈ A) (ω : Blocks)
    (m n : ℕ) (x y : ℤ) {i : ℤ} (hi : (i, m + n) ∈ A) :
    price a b A ω m (n + 1) x y ≤
      price a b A ω m n x y + ((toll a b y i + toll a b i y) + (ω (i, m + n)).1) := by
  have h₀ := toll_nonneg ha hb y i
  have h₁ := toll_nonneg ha hb i y
  have h₂ := cost_ne_top (a := a) (b := b) hA ω m n x y
  have h₃ : cost a b A ω m (n + 1) x y ≤ cost a b A ω m n x y +
      ENNReal.ofReal (toll a b y i + rings (ω (i, m + n)) 0 1 + toll a b i y) := by
    rw [cost_succ]
    exact iInf_le_of_le y (add_le_add le_rfl (unitCost_le_stay hi _ y y))
  have h₄ := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₂, ENNReal.ofReal_ne_top⟩) h₃
  have h₅ : (0 : ℝ) ≤ rings (ω (i, m + n)) 0 1 := Nat.cast_nonneg _
  rw [ENNReal.toReal_add h₂ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h₄
  have h₆ := rings_le (ω (i, m + n)) 0 1
  unfold price
  linarith

theorem hasMoments_price (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k, ∃ i, (i, k) ∈ A) (m n : ℕ)
    (x y : ℤ) : HasMoments fun ω ↦ price a b A ω m n x y := by
  induction n with
  | zero =>
    simp only [price_zero ha hb]
    exact HasMoments.const _
  | succ n ih =>
    obtain ⟨i, hi⟩ := hA (m + n)
    refine (ih.add ((HasMoments.const (toll a b y i + toll a b i y)).add
      (hasMoments_count (i, m + n)))).mono (measurable_price a b A m (n + 1) x y) fun ω ↦ ?_
    rw [abs_of_nonneg (price_nonneg a b A ω m (n + 1) x y)]
    exact (price_succ_le ha hb hA ω m n x y hi).trans (le_abs_self _)

end Region

/-- **All moments of an excess are finite.** -/
theorem hasMoments_excess (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℝ) (m n : ℕ) (x y : ℤ) :
    HasMoments fun ω ↦ excess a b w ω m n x y := by
  unfold excess
  exact (hasMoments_price ha hb exists_mem_univ m n x y).sub (HasMoments.const _)

/-! ### Cutting a way into pieces -/

theorem excess_add_le (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℝ) (ω : Blocks) (m n n' : ℕ) (x y z : ℤ) :
    excess a b w ω m (n + n') x z ≤ excess a b w ω m n x y + excess a b w ω (m + n) n' y z := by
  have h := price_add_le ha hb exists_mem_univ ω m n n' x y z
  unfold excess
  push_cast
  linarith

theorem excess_zero (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℝ) (ω : Blocks) (m : ℕ) (x : ℤ) :
    excess a b w ω m 0 x x = 0 := by
  rw [excess, price_zero ha hb, toll_self, Nat.cast_zero, mul_zero, sub_zero]

theorem toll_sub_le_excess (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℝ) (ω : Blocks) (m n : ℕ) (x y : ℤ) :
    toll a b x y - w * n ≤ excess a b w ω m n x y :=
  sub_le_sub_right (toll_le_price ha hb exists_mem_univ ω m n x y) _

/-- **The excess of a way is at most the sum over its pieces.** -/
theorem excess_sum_le (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℝ) (ω : Blocks) (m : ℕ) (t : ℕ → ℕ)
    (z : ℕ → ℤ) (M : ℕ) :
    excess a b w ω m (∑ i ∈ range M, t i) (z 0) (z M) ≤
      ∑ i ∈ range M, excess a b w ω (m + ∑ l ∈ range i, t l) (t i) (z i) (z (i + 1)) := by
  induction M with
  | zero =>
    rw [Finset.sum_range_zero, Finset.sum_range_zero, excess_zero ha hb]
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (excess_add_le ha hb w ω m _ _ _ (z M) _).trans (add_le_add ih le_rfl)

/-- **A nearly best way through equal pieces of time.** -/
theorem exists_path (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℝ) (ω : Blocks) (m f : ℕ) (x : ℤ) (M : ℕ) :
    ∀ (y : ℤ) {ε : ℝ}, 0 < ε → ∃ z : ℕ → ℤ, z 0 = x ∧ z (M + 1) = y ∧
      ∑ i ∈ range (M + 1), excess a b w ω (m + i * f) f (z i) (z (i + 1)) ≤
        excess a b w ω m ((M + 1) * f) x y + ε := by
  induction M with
  | zero =>
    intro y ε hε
    refine ⟨fun i ↦ if i = 0 then x else y, rfl, rfl, ?_⟩
    rw [Finset.sum_range_one, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul]
    exact le_add_of_nonneg_right hε.le
  | succ M ih =>
    intro y ε hε
    obtain ⟨y', h₁⟩ := exists_split ha hb exists_mem_univ ω m ((M + 1) * f) f x y (half_pos hε)
    obtain ⟨z, h₂, h₃, h₄⟩ := ih y' (half_pos hε)
    refine ⟨Function.update z (M + 1 + 1) y, ?_, Function.update_self _ _ _, ?_⟩
    · rw [Function.update_of_ne (by omega), h₂]
    · have h₅ : ∀ i ∈ range (M + 1), excess a b w ω (m + i * f) f
          (Function.update z (M + 1 + 1) y i) (Function.update z (M + 1 + 1) y (i + 1)) =
            excess a b w ω (m + i * f) f (z i) (z (i + 1)) := by
        intro i hi
        have h₆ := Finset.mem_range.1 hi
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      rw [Finset.sum_range_succ, Finset.sum_congr rfl h₅, Function.update_self,
        Function.update_of_ne (by omega), h₃, Nat.succ_mul (M + 1) f]
      unfold excess at h₄ ⊢
      push_cast at h₄ ⊢
      linarith

end KExclusionFlux.KExclusion.Price
