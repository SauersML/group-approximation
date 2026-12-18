/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Noisy.Segments
public import KExclusionFlux.KExclusion.Price.Large

/-!
# The mean of the lowest new price

In the new picture there are clocks at all places from `lo` to `hi + m`, and which of them are the
fresh ones depends on the border.  By the law of the new picture this doesn't matter for means.  So
the lowest new price at the time `N` has the mean of the smaller one of two prices to a flat end:
that of a way from `0`, and that of a way from `l + m` with the handicap `c`
(`integral_lowest_new`).

The lowest price is cut off at `-M` (`lowest`).  This changes nothing for the prices here, but then
the lowest price is a tame function of all prices (`tame_lowest`).

*Credits.*  See `KExclusion/Noisy/Strip` and `KExclusion/Noisy/Fresh`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace KExclusionFlux.KExclusion.Noisy

open Finset (Icc)
open Growth Growth.Rings
open Growth.Line (IsRecord)
open Price

variable {a b M : ℝ} {A B : ℤ → ℝ} {s : Finset ℤ} {lo hi : ℤ} {m N : ℕ}

/-! ### The lowest price -/

/-- The lowest one of the prices `A`, but at least `-M`. -/
noncomputable def lowest (M : ℝ) (A : ℤ → ℝ) : ℝ :=
  ⨅ y, max (A y) (-M)

theorem lowest_le (M : ℝ) (A : ℤ → ℝ) (y : ℤ) : lowest M A ≤ max (A y) (-M) :=
  ciInf_le ⟨-M, by rintro _ ⟨z, rfl⟩; exact le_max_right _ _⟩ y

theorem neg_le_lowest (M : ℝ) (A : ℤ → ℝ) : -M ≤ lowest M A :=
  le_ciInf fun _ ↦ le_max_right _ _

/-- A ring costs at most one. -/
theorem run_le_add (a b : ℝ) (l : List s) (z : ℤ) :
    ∀ A : ℤ → ℝ, (prices a b s).run A l z ≤ A z + l.length := by
  induction l with
  | nil =>
    intro A
    rw [List.length_nil, Nat.cast_zero, add_zero]
    exact le_rfl
  | cons i l ih =>
    intro A
    have h1 := ih (pay a b i A)
    have h2 := pay_le_wait a b i A z
    have h3 : (prices a b s).run A (i :: l) z = (prices a b s).run (pay a b i A) l z := rfl
    rw [h3, List.length_cons, Nat.cast_succ]
    linarith

theorem tame_lowest (a b : ℝ) (s : Finset ℤ) (hM : 0 ≤ M) : (prices a b s).Tame (lowest M) := by
  intro A
  have hS : 0 ≤ M + |A 0| := add_nonneg hM (abs_nonneg _)
  refine ⟨M + |A 0| + 1, 2, by linarith, zero_le_two, fun l ↦ ?_⟩
  have h1 := lowest_le M ((prices a b s).run A l) 0
  have h2 := neg_le_lowest M ((prices a b s).run A l)
  have h3 := run_le_add a b l 0 A
  have h4 : ((l.length + 1 : ℕ) : ℝ) ≤ ((2 ^ l.length : ℕ) : ℝ) :=
    Nat.cast_le.2 Nat.lt_two_pow_self
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h4
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 ^ l.length := ⟨_, rfl⟩
  rw [← hq] at h4 ⊢
  have h5 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have h6 : (M + |A 0|) * 1 ≤ (M + |A 0|) * q := mul_le_mul_of_nonneg_left (by linarith) hS
  have h7 := le_abs_self (A 0)
  have h8 := abs_nonneg (A 0)
  have h9 : max ((prices a b s).run A l 0) (-M) ≤ M + |A 0| + l.length :=
    max_le (by linarith) (by linarith)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem run_inf (a b : ℝ) (l : List s) : ∀ A B : ℤ → ℝ,
    (prices a b s).run (A ⊓ B) l = (prices a b s).run A l ⊓ (prices a b s).run B l := by
  induction l with
  | nil => exact fun _ _ ↦ rfl
  | cons i l ih =>
    intro A B
    have h1 : (prices a b s).run (A ⊓ B) (i :: l) = (prices a b s).run (pay a b i (A ⊓ B)) l := rfl
    rw [h1, pay_min]
    exact ih _ _

theorem run_add_const (a b : ℝ) (l : List s) (c : ℝ) : ∀ A : ℤ → ℝ,
    (prices a b s).run (fun z ↦ A z + c) l = fun z ↦ (prices a b s).run A l z + c := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons i l ih =>
    intro A
    have h1 : (prices a b s).run (fun z ↦ A z + c) (i :: l) =
        (prices a b s).run (pay a b i fun z ↦ A z + c) l := rfl
    rw [h1, pay_add_const]
    exact ih _

/-- The price after all rings is the price of a way. -/
theorem run_startAt (ha : 0 ≤ a) (hb : 0 ≤ b) {L : ℝ × Bool → Clocks → List s} {ω : Clocks}
    (hL : Recorded N L ω) (z y : ℤ) :
    (prices a b s).run (startAt a b z 0) (L ((N : ℝ), true) ω) y =
      price a b Set.univ (hush (columns s) (blocks ω)) 0 N z y := by
  have h1 := ofReal_state ha hb hL (fair_toll ha hb z) (toll_nonneg ha hb z) N le_rfl y
  rw [startAt_eq_toll, ← best_toll ha hb]
  unfold best
  rw [← h1]
  exact (ENNReal.toReal_ofReal
    (state_nonneg (fair_toll ha hb z) (toll_nonneg ha hb z) L _ _ y)).symm

/-- The lowest price of two families is the smaller one of their prices to a flat end. -/
theorem lowest_eq {K p : ℝ} (hp : 0 < p) (hpK : p < K) {η : Blocks} {l : ℤ} {c : ℝ}
    (hA : ∀ y, A y = min (price (K - p) p Set.univ η 0 N 0 y)
      (price (K - p) p Set.univ η 0 N l y + c)) (hM : 0 ≤ M) (hc : -M ≤ c) :
    lowest M A = min (flat K p η 0 N 0) (flat K p η 0 N l + c) := by
  have f1 := flat_nonneg K p η 0 N 0
  have f2 := flat_nonneg K p η 0 N l
  refine le_antisymm (le_min ?_ ?_) (le_ciInf fun y ↦ ?_)
  · obtain ⟨y, hy⟩ := exists_flat hp hpK η 0 N 0
    refine (lowest_le M A y).trans (max_le ?_ (by linarith))
    rw [hA y, ← hy]
    exact min_le_left _ _
  · obtain ⟨y, hy⟩ := exists_flat hp hpK η 0 N l
    refine (lowest_le M A y).trans (max_le ?_ (by linarith))
    rw [hA y, ← hy]
    exact min_le_right _ _
  · refine le_trans ?_ (le_max_left _ _)
    rw [hA y]
    exact min_le_min (flat_le_price K p η 0 N 0 y)
      (by linarith [flat_le_price K p η 0 N l y])

/-! ### The new picture, with the names of the true places -/

/-- The new picture, if its clocks have the names of the places from `lo` to `hi + m`: the last `m`
of them are the fresh ones. -/
noncomputable def renamed (a b : ℝ) (m : ℕ) (h : lo ≤ hi + 1) :
    Rings Picture ↥(Icc lo (hi + m)) where
  rate _ := 1
  move i := (fresh a b lo hi m).move (toFresh m h i)

/-- The place in the new picture of the clock with the name `i`. -/
noncomputable def relabel (m : ℕ) (h : lo ≤ hi + 1) (x : Picture) :
    ↥(Icc lo (hi + m)) ≃ ↥(Icc lo (hi + m)) :=
  (toFresh m h).trans (number m (border_mem h x.first x.second).1 (border_mem h x.first x.second).2)

theorem run_renamed (a b : ℝ) (h : lo ≤ hi + 1) (v : List ↥(Icc lo (hi + m))) :
    ∀ x, (renamed a b m h).run x v = (fresh a b lo hi m).run x (v.map (toFresh m h)) := by
  induction v with
  | nil => exact fun _ ↦ rfl
  | cons i v ih => exact fun x ↦ ih ((fresh a b lo hi m).move (toFresh m h i) x)

theorem move_relabel (a b : ℝ) (h : lo ≤ hi + 1) (x : Picture) (i : ↥(Icc lo (hi + m))) :
    (prices a b (Icc lo (hi + m))).move (relabel m h x i) x.new =
      ((renamed a b m h).move i x).new :=
  rfl

/-- **For the mean it doesn't matter which clocks are the fresh ones.** -/
theorem integral_lowest (a b : ℝ) (h : lo ≤ hi + 1) (hM : 0 ≤ M)
    {L : ℝ × Bool → Clocks → List ↥(Icc lo (hi + m))} (hL : IsRecord (Icc lo (hi + m)) N L)
    (x : Picture) :
    ∫ ω, lowest M ((fresh a b lo hi m).run x (listed L h ω N)).new ∂law =
      ∫ ω, lowest M ((prices a b (Icc lo (hi + m))).run x.new (L ((N : ℝ), true) ω)) ∂law := by
  have hr : ∀ _ : ℤ, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hT := tame_lowest a b (Icc lo (hi + m)) hM
  have hT' : (renamed a b m h).Tame fun x ↦ lowest M x.new :=
    hT.renumber (R := renamed a b m h) (σ := Picture.new) (e := relabel m h) (move_relabel a b h)
  have h1 : ∫ ω, lowest M ((renamed a b m h).run x (L ((N : ℝ), true) ω)).new ∂law =
      (renamed a b m h).semi N (fun x ↦ lowest M x.new) x := by
    rw [law_eq_field]
    exact hL.mean hr (Nat.cast_nonneg N) le_rfl (R := renamed a b m h) (fun _ ↦ rfl) hT' x
  have h2 : ∫ ω, lowest M ((prices a b (Icc lo (hi + m))).run x.new (L ((N : ℝ), true) ω)) ∂law =
      (prices a b (Icc lo (hi + m))).semi N (lowest M) x.new := by
    rw [law_eq_field]
    exact hL.mean hr (Nat.cast_nonneg N) le_rfl (R := prices a b (Icc lo (hi + m)))
      (fun _ ↦ rfl) hT x.new
  have h3 : (renamed a b m h).semi N (fun x ↦ lowest M x.new) x =
      (prices a b (Icc lo (hi + m))).semi N (lowest M) x.new :=
    semi_renumber (R := renamed a b m h) (R' := prices a b (Icc lo (hi + m))) (σ := Picture.new)
      (e := relabel m h) (fun _ _ ↦ rfl) (move_relabel a b h) hT (N : ℝ) x
  have h4 : ∀ ω, (fresh a b lo hi m).run x (listed L h ω N) =
      (renamed a b m h).run x (L ((N : ℝ), true) ω) := fun ω ↦ (run_renamed a b h _ x).symm
  simp only [h4]
  exact h1.trans (h3.trans h2.symm)

/-- The lowest new price depends measurably on the clocks. -/
theorem measurable_lowest_listed (M a b : ℝ) (h : lo ≤ hi + 1)
    {L : ℝ × Bool → Clocks → List ↥(Icc lo (hi + m))} (hL : IsRecord (Icc lo (hi + m)) N L)
    (x : Picture) :
    Measurable fun ω ↦ lowest M ((fresh a b lo hi m).run x (listed L h ω N)).new := by
  obtain ⟨F, hF⟩ : ∃ F : List ↥(Icc lo (hi + m)) → ℝ, F = fun v ↦
      lowest M ((fresh a b lo hi m).run x (v.map (toFresh m h))).new := ⟨_, rfl⟩
  have g1 : Measurable fun ω : Clocks ↦ ((N : ℝ), ω) := measurable_const.prodMk measurable_id
  have g2 : Measurable fun ω : Clocks ↦ F (L ((N : ℝ), true) ω) := (hL.measurable_at F).comp g1
  rw [hF] at g2
  exact g2

/-! ### Almost all clocks -/

theorem ae_recorded {L : ℝ × Bool → Clocks → List s} (hL : IsRecord s N L) :
    ∀ᵐ ω ∂law, Recorded N L ω := by
  have g1 := Growth.Line.ae_simple_rates fun _ : ℤ ↦ (1 : ℝ)
  have g2 := Growth.Line.ae_rates_mem fun _ : ℤ ↦ (1 : ℝ)
  rw [← law_eq_field] at g1 g2
  filter_upwards [g1, g2] with ω g3 g4
  exact ⟨hL, g3, g4⟩

/-- Means of functions of the clocks, counted from the beginning of each unit of time. -/
theorem integral_blocks {f : Blocks → ℝ} (hf : Measurable f) :
    ∫ ω, f (blocks ω) ∂law = ∫ ω, f ω ∂blockLaw := by
  rw [← map_blocks]
  exact (integral_map measurable_blocks.aemeasurable hf.aestronglyMeasurable).symm

/-- **The mean of the lowest new price.** -/
theorem integral_lowest_new {K p : ℝ} (hp : 0 < p) (hpK : p < K) (h : lo ≤ hi + 1) (hM : 0 ≤ M)
    {L : ℝ × Bool → Clocks → List ↥(Icc lo (hi + m))} (hL : IsRecord (Icc lo (hi + m)) N L)
    (l : ℤ) {c : ℝ} (hc : -M ≤ c) :
    ∫ ω, lowest M ((fresh (K - p) p lo hi m).run (start (K - p) p l c m)
      (listed L h ω N)).new ∂law =
        ∫ ω, min (flat K p (hush (columns (Icc lo (hi + m))) ω) 0 N 0)
          (flat K p (hush (columns (Icc lo (hi + m))) ω) 0 N (l + m) + c) ∂blockLaw := by
  have ha : 0 ≤ K - p := (sub_pos.2 hpK).le
  have h1 : Measurable fun ω ↦ min (flat K p (hush (columns (Icc lo (hi + m))) ω) 0 N 0)
      (flat K p (hush (columns (Icc lo (hi + m))) ω) 0 N (l + m) + c) :=
    (measurable_min_flat K p N (l + m) c).comp (measurable_hush (columns (Icc lo (hi + m))))
  rw [integral_lowest (K - p) p h hM hL, ← integral_blocks h1]
  refine integral_congr_ae ?_
  filter_upwards [ae_recorded hL] with ω hω
  refine lowest_eq hp hpK (fun y ↦ ?_) hM hc
  have h2 : (start (K - p) p l c m).new = startAt (K - p) p 0 0 ⊓ startAt (K - p) p (l + m) c := rfl
  have h3 : (prices (K - p) p (Icc lo (hi + m))).run (startAt (K - p) p (l + m) c)
      (L ((N : ℝ), true) ω) y = price (K - p) p Set.univ
        (hush (columns (Icc lo (hi + m))) (blocks ω)) 0 N (l + m) y + c := by
    rw [startAt_add (K - p) p (l + m) c, run_add_const]
    exact congrArg (· + c) (run_startAt ha hp.le hω (l + m) y)
  rw [h2, run_inf]
  exact congrArg₂ min (run_startAt ha hp.le hω 0 y) h3

end KExclusionFlux.KExclusion.Noisy
