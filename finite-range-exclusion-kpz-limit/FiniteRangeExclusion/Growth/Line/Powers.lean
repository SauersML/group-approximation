/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Frame.Defs
public import FiniteRangeExclusion.Growth.Rings.Semigroup

/-!
# Powers of the generator on functions of finitely many heights

Let every clock ring at a rate of at most `M`, let every height be changed by at most `b` clocks, and
let every clock look at no more than `c` heights (`IsShort`).  The number of clocks does not matter.
If `F` depends on `s` heights and `|F| ≤ B`, then the `n`-th power of the generator satisfies

`|(R.gen ^ n) F| ≤ B * ((b * (2 * M) * (s + c)) ^ n * n !)`   (`IsShort.gen_pow_le`).

For `(R.gen ^ n) F` is a sum over words of `n` clocks, and the letter number `i + 1` must change one of
the at most `s + c * i` heights seen so far.  This is the classical estimate behind the construction of
infinite particle systems.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteRangeExclusion.Growth.Line

/-- `F` depends on the heights at the sites in `S` only. -/
def Sees (S : Finset ℤ) (F : Front → ℝ) : Prop :=
  ∀ h g : Front, (∀ x ∈ S, h x = g x) → F h = F g

theorem Sees.mono {S T : Finset ℤ} {F : Front → ℝ} (hF : Sees S F) (h : S ⊆ T) : Sees T F :=
  fun g g' e ↦ hF g g' fun x hx ↦ e x (h hx)

theorem Sees.mul {S T : Finset ℤ} {F G : Front → ℝ} (hF : Sees S F) (hG : Sees T G) :
    Sees (S ∪ T) fun h ↦ F h * G h := by
  intro g g' e
  have h1 := hF g g' fun x hx ↦ e x (mem_union_left _ hx)
  have h2 := hG g g' fun x hx ↦ e x (mem_union_right _ hx)
  change F g * G g = F g' * G g'
  rw [h1, h2]

variable {I : Type*}

/-- All clocks are slow and local, with bounds that do not depend on the number of clocks. -/
structure IsShort (R : Rings Front I) (b c : ℕ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  rate_nonneg : R.Nonneg
  rate_le : ∀ i, R.rate i ≤ M
  /-- the height at `x` is changed by at most `b` clocks -/
  near : ∃ near : ℤ → Finset I, (∀ x, #(near x) ≤ b) ∧
    ∀ (i : I) (h : Front) (x : ℤ), i ∉ near x → R.move i h x = h x
  /-- the new height at `x` depends on the old one and on at most `c` more -/
  look : ∃ look : I → Finset ℤ, (∀ i, #(look i) ≤ c) ∧
    ∀ (i : I) (h g : Front) (x : ℤ), h x = g x → (∀ y ∈ look i, h y = g y) →
      R.move i h x = R.move i g x

/-- The part of the generator that belongs to the clock `i`. -/
def part (R : Rings Front I) (i : I) (F : Front → ℝ) (h : Front) : ℝ :=
  R.rate i * (F (R.move i h) - F h)

namespace IsShort

variable {R : Rings Front I} {b c : ℕ} {M : ℝ}

/-- The clocks that change a height in `S`. -/
noncomputable def touch (hR : IsShort R b c M) (S : Finset ℤ) : Finset I :=
  open Classical in S.biUnion hR.near.choose

/-- The sites at which these clocks look, together with `S`. -/
noncomputable def reach (hR : IsShort R b c M) (S : Finset ℤ) : Finset ℤ :=
  S ∪ (hR.touch S).biUnion hR.look.choose

theorem card_touch (hR : IsShort R b c M) (S : Finset ℤ) : #(hR.touch S) ≤ #S * b := by
  classical
  exact card_biUnion_le_card_mul _ _ _ fun x _ ↦ hR.near.choose_spec.1 x

theorem card_look (hR : IsShort R b c M) (S : Finset ℤ) (i : I) :
    #(S ∪ hR.look.choose i) ≤ #S + c :=
  (card_union_le _ _).trans (Nat.add_le_add_left (hR.look.choose_spec.1 i) _)

theorem part_eq_zero (hR : IsShort R b c M) {S : Finset ℤ} {F : Front → ℝ} (hF : Sees S F) {i : I}
    (hi : i ∉ hR.touch S) (h : Front) : part R i F h = 0 := by
  classical
  have h1 : F (R.move i h) = F h := by
    refine hF _ _ fun x hx ↦ hR.near.choose_spec.2 i h x fun h2 ↦ hi ?_
    exact mem_biUnion.2 ⟨x, hx, h2⟩
  rw [part, h1, sub_self, mul_zero]

theorem part_sees (hR : IsShort R b c M) {S : Finset ℤ} {F : Front → ℝ} (hF : Sees S F) (i : I) :
    Sees (S ∪ hR.look.choose i) (part R i F) := by
  intro h g e
  have h1 : F h = F g := hF h g fun x hx ↦ e x (mem_union_left _ hx)
  have h2 : F (R.move i h) = F (R.move i g) := hF _ _ fun x hx ↦
    hR.look.choose_spec.2 i h g x (e x (mem_union_left _ hx)) fun y hy ↦
      e y (mem_union_right _ hy)
  rw [part, part, h1, h2]

theorem part_le (hR : IsShort R b c M) {F : Front → ℝ} {B : ℝ} (hB : ∀ h, |F h| ≤ B) (i : I)
    (h : Front) : |part R i F h| ≤ 2 * M * B := by
  have h1 : |F (R.move i h) - F h| ≤ B + B :=
    (Rings.abs_sub_le_add _ _).trans (add_le_add (hB _) (hB _))
  rw [part, abs_mul, abs_of_nonneg (hR.rate_nonneg i)]
  calc R.rate i * |F (R.move i h) - F h| ≤ M * (B + B) :=
        mul_le_mul (hR.rate_le i) h1 (abs_nonneg _) hR.nonneg
    _ = 2 * M * B := by ring

variable [Fintype I]

/-- On a function of the heights in `S` only the clocks count that change one of them. -/
theorem gen_eq (hR : IsShort R b c M) {S : Finset ℤ} {F : Front → ℝ} (hF : Sees S F) :
    R.gen F = ∑ i ∈ hR.touch S, part R i F := by
  funext h
  rw [Rings.gen_apply, Finset.sum_apply]
  exact (sum_subset (subset_univ _) fun _ _ hi ↦ hR.part_eq_zero hF hi h).symm

theorem gen_sees (hR : IsShort R b c M) {S : Finset ℤ} {F : Front → ℝ} (hF : Sees S F) :
    Sees (hR.reach S) (R.gen F) := by
  intro h g e
  rw [hR.gen_eq hF, Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun i hi ↦ (hR.part_sees hF i).mono ?_ h g e
  exact union_subset_union_right (subset_biUnion_of_mem hR.look.choose hi)

/-- The bound for the powers of the generator, as a product. -/
theorem gen_pow_le_prod (hR : IsShort R b c M) (n : ℕ) :
    ∀ (s : ℕ) (S : Finset ℤ) (F : Front → ℝ) (B : ℝ), Sees S F → #S ≤ s → (∀ h, |F h| ≤ B) →
      ∀ h, |(R.gen ^ n) F h| ≤ (∏ i ∈ range n, (b * (2 * M) * (s + c * i) : ℝ)) * B := by
  have hM := hR.nonneg
  induction n with
  | zero =>
    intro s S F B _ _ hB h
    rw [pow_zero, Module.End.one_apply, range_zero, prod_empty, one_mul]
    exact hB h
  | succ n ih =>
    intro s S F B hF hS hB h
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB h)
    have h1 : (R.gen ^ (n + 1)) F h = ∑ i ∈ hR.touch S, (R.gen ^ n) (part R i F) h := by
      rw [pow_succ, Module.End.mul_apply, hR.gen_eq hF, map_sum, Finset.sum_apply]
    have h2 : ∀ i ∈ hR.touch S, |(R.gen ^ n) (part R i F) h| ≤
        (∏ i ∈ range n, (b * (2 * M) * ((s + c : ℕ) + c * i) : ℝ)) * (2 * M * B) := fun i _ ↦
      ih (s + c) _ _ _ (hR.part_sees hF i) ((hR.card_look S i).trans (Nat.add_le_add_right hS c))
        (hR.part_le hB i) h
    have h3 : 0 ≤ (∏ i ∈ range n, (b * (2 * M) * ((s + c : ℕ) + c * i) : ℝ)) * (2 * M * B) :=
      mul_nonneg (prod_nonneg fun i _ ↦ by positivity) (by positivity)
    have h4 : (#(hR.touch S) : ℝ) ≤ (s : ℝ) * b := by
      exact_mod_cast (hR.card_touch S).trans (Nat.mul_le_mul_right b hS)
    have h5 : ∏ i ∈ range (n + 1), (b * (2 * M) * (s + c * i) : ℝ) =
        (∏ i ∈ range n, (b * (2 * M) * ((s + c : ℕ) + c * i) : ℝ)) * (b * (2 * M) * s) := by
      rw [prod_range_succ']
      congr 1
      · refine prod_congr rfl fun i _ ↦ ?_
        push_cast
        ring
      · push_cast
        ring
    rw [h1, h5]
    calc |∑ i ∈ hR.touch S, (R.gen ^ n) (part R i F) h|
        ≤ ∑ i ∈ hR.touch S, |(R.gen ^ n) (part R i F) h| := abs_sum_le_sum_abs _ _
      _ ≤ #(hR.touch S) •
          ((∏ i ∈ range n, (b * (2 * M) * ((s + c : ℕ) + c * i) : ℝ)) * (2 * M * B)) :=
        sum_le_card_nsmul _ _ _ h2
      _ ≤ (s * b : ℝ) *
          ((∏ i ∈ range n, (b * (2 * M) * ((s + c : ℕ) + c * i) : ℝ)) * (2 * M * B)) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right h4 h3
      _ = _ := by ring

/-- **The powers of the generator grow at most like `a ^ n * n !`.** -/
theorem gen_pow_le (hR : IsShort R b c M) {S : Finset ℤ} {F : Front → ℝ} {B : ℝ} (hF : Sees S F)
    (hB : ∀ h, |F h| ≤ B) (n : ℕ) (h : Front) :
    |(R.gen ^ n) F h| ≤ B * ((b * (2 * M) * (#S + c)) ^ n * (n ! : ℝ)) := by
  have hM := hR.nonneg
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB h)
  refine (hR.gen_pow_le_prod n #S S F B hF le_rfl hB h).trans ?_
  rw [mul_comm _ B]
  refine mul_le_mul_of_nonneg_left ?_ hB0
  have h1 : ∏ i ∈ range n, (b * (2 * M) * (#S + c * i) : ℝ) ≤
      ∏ i ∈ range n, (b * (2 * M) * (#S + c)) * ((i + 1 : ℕ) : ℝ) := by
    refine prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
    rw [mul_assoc (b * (2 * M) : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : (0 : ℝ) ≤ (#S : ℝ) * i := by positivity
    have h3 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have h4 : ((#S : ℝ) + c) * ((i + 1 : ℕ) : ℝ) = #S + c * i + (#S * i + c) := by
      push_cast
      ring
    rw [h4]
    linarith
  refine h1.trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const, card_range, ← prod_range_add_one_eq_factorial, Nat.cast_prod]

end IsShort

end FiniteRangeExclusion.Growth.Line
