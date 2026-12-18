/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Boxes
public import KExclusionFlux.KExclusion.Price.Contact

/-!
# Crossing ways can be exchanged

A way from `x` to `y'` and a way from `x'` to `y`, with `x ≤ x'` and `y ≤ y'`, meet somewhere.
There they can change partners, so the prices from `x` to `y` and from `x'` to `y'` are together not
larger than the prices from `x` to `y'` and from `x'` to `y`.  This holds for almost all readings of
the clocks, for all times and places at once (`ae_exchange`).

*Proof.*  With the clocks in a finite set of places the prices are found ring by ring, and the rule
`pay` keeps the order of the increments (`pay_sub_mono`).  The prices with all clocks are the prices
with the clocks of a large set of places (`eventually_price_hush`).

* `ae_whole`: if `a + b` is a whole number, then the price from `x` to `y` is a whole number plus
  `a * (y - x)`.
* `IsBorder.unique`: two families of ways have at most one border.
* `IsBorder.mem_Ioc`: there is none if the handicap is larger than the price of the steps between
  the two starts.

Inequalities of this kind for matrices are named after G. Monge.  That heights of growth rules are
least prices of ways is due to T. Seppäläinen (Ann. Probab. 27 (1999), 361-415).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory

namespace KExclusionFlux.KExclusion.Price

open Growth Growth.Rings

variable {a b : ℝ}

/-! ### Ring by ring -/

/-- The prices of the steps from two places: the order of the increments. -/
theorem toll_sub_mono (ha : 0 ≤ a) (hb : 0 ≤ b) {x x' : ℤ} (h : x ≤ x') :
    Monotone fun z ↦ toll a b x z - toll a b x' z := by
  intro z z' hz
  have h1 : (x : ℝ) ≤ x' := Int.cast_le.2 h
  have h2 : (z : ℝ) ≤ z' := Int.cast_le.2 hz
  have g1 := mul_nonneg ha (sub_nonneg.2 h1)
  have g2 := mul_nonneg hb (sub_nonneg.2 h1)
  have g3 := mul_nonneg ha (sub_nonneg.2 h2)
  have g4 := mul_nonneg hb (sub_nonneg.2 h2)
  have r1 : a * ((z' : ℝ) - x) ≤ toll a b x z' := le_max_left _ _
  have r2 : b * ((x : ℝ) - z') ≤ toll a b x z' := le_max_right _ _
  have r3 : a * ((z : ℝ) - x') ≤ toll a b x' z := le_max_left _ _
  have r4 : b * ((x' : ℝ) - z) ≤ toll a b x' z := le_max_right _ _
  have h3 : toll a b x z + toll a b x' z' ≤ toll a b x z' + toll a b x' z := by
    have e1 : toll a b x z ≤ toll a b x z' + toll a b x' z - toll a b x' z' := by
      refine max_le ?_ ?_
      · have e2 : toll a b x' z' ≤ toll a b x z' + toll a b x' z - a * ((z : ℝ) - x) :=
          max_le (by linarith) (by linarith)
        linarith
      · have e2 : toll a b x' z' ≤ toll a b x z' + toll a b x' z - b * ((x : ℝ) - z) :=
          max_le (by linarith) (by linarith)
        linarith
    linarith
  change toll a b x z - toll a b x' z ≤ toll a b x z' - toll a b x' z'
  linarith

theorem run_sub_mono {s : Finset ℤ} (l : List s) : ∀ {A B : ℤ → ℝ}, (Monotone fun z ↦ A z - B z) →
    Monotone fun z ↦ (prices a b s).run A l z - (prices a b s).run B l z := by
  induction l with
  | nil => exact fun h ↦ h
  | cons i l ih =>
    intro A B h
    exact ih (A := pay a b i A) (B := pay a b i B) (pay_sub_mono h a b i)

/-- If `a + b` is a whole number, then prices are whole numbers in the tilted frame. -/
theorem run_whole {K : ℤ} (hK : a + b = K) (x : ℤ) {s : Finset ℤ} (l : List s) : ∀ {A : ℤ → ℝ},
    (∀ z, ∃ k : ℤ, A z = k + a * ((z : ℝ) - x)) →
      ∀ z, ∃ k : ℤ, (prices a b s).run A l z = k + a * ((z : ℝ) - x) := by
  induction l with
  | nil => exact fun h ↦ h
  | cons i l ih =>
    intro A h
    refine ih (A := pay a b i A) fun z ↦ ?_
    rcases eq_or_ne z i with hz | hz
    · rw [hz, pay_same]
      rcases paid_cases a b i A with h1 | h1 | h1
      · obtain ⟨k, hk⟩ := h i
        refine ⟨k + 1, ?_⟩
        rw [h1, hk]
        push_cast
        ring
      · obtain ⟨k, hk⟩ := h (i - 1)
        refine ⟨k, ?_⟩
        rw [h1, hk]
        push_cast
        ring
      · obtain ⟨k, hk⟩ := h (i + 1)
        refine ⟨k + K, ?_⟩
        rw [h1, hk]
        push_cast
        rw [← hK]
        ring
    · rw [pay_of_ne a b hz]
      exact h z

theorem toll_whole {K : ℤ} (hK : a + b = K) (x z : ℤ) :
    ∃ k : ℤ, toll a b x z = k + a * ((z : ℝ) - x) := by
  rcases max_choice (a * ((z : ℝ) - x)) (b * ((x : ℝ) - z)) with e | e
  · refine ⟨0, ?_⟩
    have e1 : toll a b x z = _ := e
    rw [e1, Int.cast_zero, zero_add]
  · refine ⟨K * (x - z), ?_⟩
    have e1 : toll a b x z = _ := e
    rw [e1]
    push_cast
    rw [← hK]
    ring

/-! ### From finitely many clocks to all clocks -/

/-- With the clocks at the places in `s`, the prices from all places are found by the same list of
rings. -/
theorem ae_exists_run (ha : 0 ≤ a) (hb : 0 ≤ b) (s : Finset ℤ) (n : ℕ) :
    ∀ᵐ ω ∂law, ∃ l : List s, ∀ x y, price a b Set.univ (hush (columns s) (blocks ω)) 0 n x y =
      (prices a b s).run (toll a b x) l y := by
  have hq : ∀ _ : ℤ, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  obtain ⟨L, hL⟩ := Growth.Line.exists_record hq s n
  have g1 := Growth.Line.ae_simple_rates fun _ : ℤ ↦ (1 : ℝ)
  have g2 := Growth.Line.ae_rates_mem fun _ : ℤ ↦ (1 : ℝ)
  rw [← law_eq_field] at g1 g2
  filter_upwards [g1, g2] with ω g3 g4
  refine ⟨L ((n : ℝ), true) ω, fun x y ↦ ?_⟩
  have hA := fair_toll ha hb x
  have hA0 := toll_nonneg ha hb x
  have g5 := ofReal_state ha hb (⟨hL, g3, g4⟩ : Recorded n L ω) hA hA0 n le_rfl y
  rw [← best_toll ha hb]
  unfold best
  rw [← g5]
  exact ENNReal.toReal_ofReal (state_nonneg hA hA0 L ω _ y)

/-- The four prices between two starts and two ends. -/
noncomputable def four (a b : ℝ) (ω : Blocks) (m n : ℕ) (x x' y y' : ℤ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((price a b Set.univ ω m n x y, price a b Set.univ ω m n x' y'),
    (price a b Set.univ ω m n x y', price a b Set.univ ω m n x' y))

theorem measurable_four (a b : ℝ) (m n : ℕ) (x x' y y' : ℤ) :
    Measurable fun ω ↦ four a b ω m n x x' y y' :=
  ((measurable_price a b _ m n x y).prodMk (measurable_price a b _ m n x' y')).prodMk
    ((measurable_price a b _ m n x y').prodMk (measurable_price a b _ m n x' y))

theorem measurable_shift (u : ℤ) (k : ℕ) : Measurable (shift u k) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

/-- What holds for four prices after every list of rings holds for almost all readings. -/
theorem ae_four (ha : 0 < a) (hb : 0 < b) (x x' y y' : ℤ) {B : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    (hB : MeasurableSet B)
    (h : ∀ (s : Finset ℤ) (l : List s),
      (((prices a b s).run (toll a b x) l y, (prices a b s).run (toll a b x') l y'),
        ((prices a b s).run (toll a b x) l y', (prices a b s).run (toll a b x') l y)) ∈ B)
    (m n : ℕ) : ∀ᵐ ω ∂blockLaw, four a b ω m n x x' y y' ∈ B := by
  have hm := measurable_four a b 0 n x x' y y'
  have h1 : ∀ R : ℕ, ∀ᵐ ω ∂blockLaw,
      four a b (hush (columns (wide R)) ω) 0 n x x' y y' ∈ B := by
    intro R
    rw [← map_blocks]
    refine (ae_map_iff measurable_blocks.aemeasurable
      ((hm.comp (measurable_hush (columns (wide R)))) hB)).2 ?_
    filter_upwards [ae_exists_run ha.le hb.le (wide R) n] with ω hω
    obtain ⟨l, hl⟩ := hω
    change four a b (hush (columns (wide R)) (blocks ω)) 0 n x x' y y' ∈ B
    unfold four
    rw [hl, hl, hl, hl]
    exact h (wide R) l
  have h2 : ∀ᵐ ω ∂blockLaw, four a b ω 0 n x x' y y' ∈ B := by
    filter_upwards [ae_all_iff.2 h1] with ω hω
    obtain ⟨R, ⟨r1, r2⟩, r3, r4⟩ :=
      (((eventually_price_hush ha hb ω n x y).and (eventually_price_hush ha hb ω n x' y')).and
        ((eventually_price_hush ha hb ω n x y').and (eventually_price_hush ha hb ω n x' y))).exists
    have h3 := hω R
    unfold four at h3 ⊢
    rwa [r1, r2, r3, r4] at h3
  have h3 : MeasurePreserving (shift 0 m) blockLaw blockLaw := ⟨measurable_shift 0 m, map_shift 0 m⟩
  filter_upwards [h3.quasiMeasurePreserving.ae h2] with ω hω
  have h4 : ∀ x y, price a b Set.univ (shift 0 m ω) 0 n x y = price a b Set.univ ω m n x y := by
    intro x y
    have h5 := price_shift a b Set.univ ω 0 m 0 n x y
    rw [Nat.zero_add, add_zero, add_zero] at h5
    exact h5
  unfold four at hω ⊢
  rwa [h4, h4, h4, h4] at hω

/-! ### Exchange -/

/-- Crossing ways can be exchanged, at all times and places. -/
def Exchange (a b : ℝ) (ω : Blocks) : Prop :=
  ∀ (m n : ℕ) (x x' y y' : ℤ), x ≤ x' → y ≤ y' →
    price a b Set.univ ω m n x y + price a b Set.univ ω m n x' y' ≤
      price a b Set.univ ω m n x y' + price a b Set.univ ω m n x' y

/-- **Crossing ways can be exchanged,** for almost all readings of the clocks. -/
theorem ae_exchange (ha : 0 < a) (hb : 0 < b) : ∀ᵐ ω ∂blockLaw, Exchange a b ω := by
  refine ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n ↦ ae_all_iff.2 fun x ↦ ae_all_iff.2 fun x' ↦
    ae_all_iff.2 fun y ↦ ae_all_iff.2 fun y' ↦ ae_all_iff.2 fun hx ↦ ae_all_iff.2 fun hy ↦ ?_
  have hB : MeasurableSet {v : (ℝ × ℝ) × (ℝ × ℝ) | v.1.1 + v.1.2 ≤ v.2.1 + v.2.2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  refine ae_four ha hb x x' y y' hB (fun s l ↦ ?_) m n
  have h1 : (prices a b s).run (toll a b x) l y - (prices a b s).run (toll a b x') l y ≤
      (prices a b s).run (toll a b x) l y' - (prices a b s).run (toll a b x') l y' :=
    run_sub_mono l (toll_sub_mono ha.le hb.le hx) hy
  change (prices a b s).run (toll a b x) l y + (prices a b s).run (toll a b x') l y' ≤
    (prices a b s).run (toll a b x) l y' + (prices a b s).run (toll a b x') l y
  linarith

/-- **Prices are whole numbers in the tilted frame,** for almost all readings of the clocks. -/
theorem ae_whole {K : ℤ} (hK : a + b = K) (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ ω ∂blockLaw, ∀ (m n : ℕ) (x y : ℤ), ∃ k : ℤ,
      price a b Set.univ ω m n x y = k + a * ((y : ℝ) - x) := by
  refine ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n ↦ ae_all_iff.2 fun x ↦ ae_all_iff.2 fun y ↦ ?_
  have hB : MeasurableSet
      {v : (ℝ × ℝ) × (ℝ × ℝ) | ∃ k : ℤ, v.1.1 = k + a * ((y : ℝ) - x)} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun k ↦ measurableSet_eq_fun (by fun_prop) measurable_const
  exact ae_four ha hb x x y y hB (fun s l ↦ run_whole hK x l (toll_whole hK x) y) m n

/-! ### The border of two families -/

variable {K p : ℝ} {ω : Blocks} {l : ℤ} {c : ℝ} {k : ℕ}

/-- The advantage of the first family falls from the left to the right. -/
theorem Exchange.mono (h : Exchange a b ω) (hl : 0 ≤ l) (k : ℕ) : Monotone fun z ↦
    price a b Set.univ ω 0 k 0 z - price a b Set.univ ω 0 k l z := by
  intro z z' hz
  have h1 := h 0 k 0 l z z' hl hz
  change price a b Set.univ ω 0 k 0 z - price a b Set.univ ω 0 k l z ≤
    price a b Set.univ ω 0 k 0 z' - price a b Set.univ ω 0 k l z'
  linarith

/-- **There is at most one border.** -/
theorem IsBorder.unique (h : Exchange (K - p) p ω) (hl : 0 ≤ l) {z z' : ℤ}
    (h1 : IsBorder K p ω l c k z) (h2 : IsBorder K p ω l c k z') : z = z' := by
  have h3 : ∀ {z z' : ℤ}, IsBorder K p ω l c k z → IsBorder K p ω l c k z' → z ≤ z' := by
    intro z z' g1 g2
    by_contra g3
    have g4 := h 0 k 0 l (z' + 1) z hl (by omega)
    linarith [g1.1, g2.2]
  exact le_antisymm (h3 h1 h2) (h3 h2 h1)

/-- The handicap at a border is not larger than the price of the steps between the two starts. -/
theorem IsBorder.mem_Ioc (hp : 0 ≤ p) (hpK : p ≤ K) (hl : 0 ≤ l) {z : ℤ}
    (h : IsBorder K p ω l c k z) : c ∈ Set.Ioc (-(p * l)) ((K - p) * l) := by
  have ha : 0 ≤ K - p := sub_nonneg.2 hpK
  have hl' : (0 : ℝ) ≤ l := Int.cast_nonneg hl
  have hA : ∀ k : ℕ, ∃ i : ℤ, (i, k) ∈ (Set.univ : Set (ℤ × ℕ)) := fun _ ↦ ⟨0, Set.mem_univ _⟩
  have h1 := price_le_toll_add ha hp hA ω 0 k l 0 z
  have h2 := price_le_toll_add ha hp hA ω 0 k 0 l (z + 1)
  have h3 : toll (K - p) p l 0 = p * l := by
    unfold toll
    rw [Int.cast_zero, zero_sub, sub_zero]
    refine max_eq_right ?_
    have h4 := mul_nonneg ha hl'
    have h5 := mul_nonneg hp hl'
    linarith
  have h4 : toll (K - p) p 0 l = (K - p) * l := by
    unfold toll
    rw [Int.cast_zero, zero_sub, sub_zero]
    refine max_eq_left ?_
    have h4 := mul_nonneg ha hl'
    have h5 := mul_nonneg hp hl'
    linarith
  rw [h3] at h1
  rw [h4] at h2
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end KExclusionFlux.KExclusion.Price
