/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Frame.Statement
public import FiniteRangeExclusion.Growth.Rings.Rising

/-!
# Two exclusion processes, seen by increasing functions

`loss N m a b c t F G` is the sum over all fronts, with the weight of the box, of
`F * (P₀ G - P G)`.  Here `P₀` and `P` are the means after the time `t` for the exclusion process
with parameter `0` and for the one with parameter `c` (minima rise at rate `1 + c`, maxima fall at
rate `c`).  For increasing `F` and `G` it is not
negative (`loss_nonneg`, from `Falls`).

So it grows with both functions, in the following sense.  A list of increasing functions `Covers`
the increasing function `F` if a multiple `C` of their sum minus `F` is increasing.  Then the loss
of `F` is at most `C + 1` times the sum of the losses of the list (`loss_left_le`,
`loss_right_le`).
This is Newman's inequality for associated random variables (C. M. Newman 1980), used for the
difference of two processes.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace FiniteRangeExclusion.Growth.Exact

variable {N m : ℕ} {a b c t : ℝ} {F G : Front → ℝ} {𝓕 : List (Front → ℝ)}

/-! ### Rising functions -/

/-- `Rising` with some constant. -/
def Goes (F : Front → ℝ) : Prop :=
  ∃ D, Rising D F

theorem Goes.mono (h : Goes F) : Monotone F := by
  obtain ⟨D, h⟩ := h
  exact h.mono

theorem Goes.nonneg (h : Goes F) (g : Front) : 0 ≤ F g := by
  obtain ⟨D, h⟩ := h
  exact h.nonneg g

theorem Goes.le_one (h : Goes F) (g : Front) : F g ≤ 1 := by
  obtain ⟨D, h⟩ := h
  exact h.le_one g

theorem Goes.abs_le (h : Goes F) (g : Front) : |F g| ≤ 1 := by
  rw [abs_of_nonneg (h.nonneg g)]
  exact h.le_one g

theorem Goes.tame {I : Type*} [Fintype I] {R : Rings Front I} (h : Goes F) : R.Tame F :=
  Rings.tame_of_bounded h.abs_le

theorem Goes.mul (hF : Goes F) (hG : Goes G) : Goes fun h ↦ F h * G h := by
  obtain ⟨D, hF⟩ := hF
  obtain ⟨E, hG⟩ := hG
  exact ⟨_, (hF.weaken (le_max_left D E)).mul (hG.weaken (le_max_right D E))⟩

theorem Goes.semi (hG : Goes G) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    Goes ((boxRule N m a b p q 0).semi t G) := by
  obtain ⟨D, hG⟩ := hG
  exact ⟨_, hG.semi hp (le_max_left p q) hq (le_max_right p q) le_rfl
    (hp.trans (le_max_left p q)) ht⟩

theorem weight_nonneg (N : ℕ) (a b : ℝ) (h : Front) : 0 ≤ boxWeight N a b h := by
  unfold boxWeight
  split_ifs
  · have h1 := Real.cosh_pos a
    have h2 := Real.cosh_pos b
    positivity
  · exact le_rfl

theorem Goes.near (hF : Goes F) (hC : Converges) (hab : |a - b| ≤ 1 / 2) :
    Summable fun h ↦ boxWeight N a b h * |F h - isUp h| := by
  obtain ⟨D, hF⟩ := hF
  exact hC N a b D F hab hF

theorem Goes.near' (hF : Goes F) (hC : Converges) (hab : |a - b| ≤ 1 / 2) :
    Summable fun h ↦ boxWeight N a b h * (F h - isUp h) := by
  refine Summable.of_norm ((hF.near (N := N) hC hab).congr fun h ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg N a b h)]

theorem Goes.diff (hF : Goes F) (hG : Goes G) (hC : Converges) (hab : |a - b| ≤ 1 / 2) :
    Summable fun h ↦ boxWeight N a b h * |F h - G h| := by
  refine Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (weight_nonneg N a b h) (abs_nonneg _))
    (fun h ↦ ?_) ((hF.near (N := N) hC hab).add (hG.near (N := N) hC hab))
  have h1 : |F h - G h| ≤ |F h - isUp h| + |G h - isUp h| := by
    have h2 := abs_sub_le (F h) (isUp h) (G h)
    rwa [abs_sub_comm (isUp h) (G h)] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (weight_nonneg N a b h)
  rwa [mul_add] at h3

/-- A bounded function times a summable one. -/
theorem summable_mul {B d : Front → ℝ} {M : ℝ} (hB : ∀ h, |B h| ≤ M)
    (hd : Summable fun h ↦ boxWeight N a b h * |d h|) :
    Summable fun h ↦ boxWeight N a b h * (B h * d h) := by
  refine Summable.of_norm_bounded (hd.mul_left M) fun h ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (weight_nonneg N a b h)]
  have h1 := mul_le_mul_of_nonneg_right (hB h)
    (mul_nonneg (weight_nonneg N a b h) (abs_nonneg (d h)))
  linarith

/-! ### Monotone functions with known ends -/

theorem shift_le (h : Front) (n : ℕ) : h.shift (-(n : ℤ)) ≤ h :=
  Front.le_iff.2 fun z ↦ by
    rw [Front.shift_apply]
    omega

theorem le_shift (h : Front) (n : ℕ) : h ≤ h.shift (n : ℤ) :=
  Front.le_iff.2 fun z ↦ by
    rw [Front.shift_apply]
    omega

theorem tendsto_low (E r : ℝ) :
    Tendsto (fun n : ℕ ↦ E * Real.exp (r + n * (-2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))
  have h2 := h1.const_mul (E * Real.exp r)
  rw [mul_zero] at h2
  refine h2.congr fun n ↦ ?_
  rw [Real.exp_add, Real.exp_nat_mul]
  ring

/-- An increasing function that is hardly negative for low fronts is not negative. -/
theorem nonneg_of_low {H : Front → ℝ} {E : ℝ} (hm : Monotone H)
    (hl : ∀ h : Front, -(E * Real.exp (h 0)) ≤ H h) (h : Front) : 0 ≤ H h := by
  have h1 := (tendsto_low E (h 0)).neg
  rw [neg_zero] at h1
  refine le_of_tendsto' h1 fun n ↦ ?_
  have h2 := (hl (h.shift (-(n : ℤ)))).trans (hm (shift_le h n))
  have e : (((h.shift (-(n : ℤ))) 0 : ℤ) : ℝ) = (h 0 : ℝ) + n * (-2) := by
    rw [Front.shift_apply]
    push_cast
    ring
  rwa [e] at h2

/-- An increasing function that hardly exceeds `1` for high fronts is at most `1`. -/
theorem le_one_of_high {H : Front → ℝ} {E : ℝ} (hm : Monotone H)
    (hl : ∀ h : Front, H h ≤ 1 + E * Real.exp (-h 0)) (h : Front) : H h ≤ 1 := by
  have h1 := (tendsto_low E (-h 0)).const_add 1
  rw [add_zero] at h1
  refine ge_of_tendsto' h1 fun n ↦ ?_
  have h2 := (hm (le_shift h n)).trans (hl (h.shift (n : ℤ)))
  have e : -(((h.shift (n : ℤ)) 0 : ℤ) : ℝ) = -(h 0 : ℝ) + n * (-2) := by
    rw [Front.shift_apply]
    push_cast
    ring
  rwa [e] at h2

/-! ### Lists of functions -/

/-- The sum of the functions of a list. -/
def pile (𝓕 : List (Front → ℝ)) (h : Front) : ℝ :=
  (𝓕.map fun F ↦ F h).sum

theorem pile_nil (h : Front) : pile [] h = 0 :=
  rfl

theorem pile_cons (F : Front → ℝ) (𝓕 : List (Front → ℝ)) (h : Front) :
    pile (F :: 𝓕) h = F h + pile 𝓕 h := by
  unfold pile
  rw [List.map_cons, List.sum_cons]

theorem pile_append (𝓕 𝓖 : List (Front → ℝ)) (h : Front) :
    pile (𝓕 ++ 𝓖) h = pile 𝓕 h + pile 𝓖 h := by
  unfold pile
  rw [List.map_append, List.sum_append]

theorem exists_common (h𝓕 : ∀ A ∈ 𝓕, Goes A) : ∃ D, 0 ≤ D ∧ ∀ A ∈ 𝓕, Rising D A := by
  induction 𝓕 with
  | nil => exact ⟨0, le_rfl, fun A hA ↦ by cases hA⟩
  | cons F 𝓕 ih =>
    obtain ⟨D, h0, hD⟩ := ih fun A hA ↦ h𝓕 A (List.mem_cons_of_mem F hA)
    obtain ⟨E, hE⟩ := h𝓕 F List.mem_cons_self
    refine ⟨max D E, h0.trans (le_max_left D E), fun A hA ↦ ?_⟩
    rcases List.mem_cons.1 hA with rfl | hA
    · exact hE.weaken (le_max_right D E)
    · exact (hD A hA).weaken (le_max_left D E)

theorem pile_mono (h𝓕 : ∀ A ∈ 𝓕, Goes A) : Monotone (pile 𝓕) := by
  induction 𝓕 with
  | nil => exact fun _ _ _ ↦ le_rfl
  | cons F 𝓕 ih =>
    intro g h hgh
    rw [pile_cons, pile_cons]
    exact add_le_add ((h𝓕 F List.mem_cons_self).mono hgh)
      (ih (fun A hA ↦ h𝓕 A (List.mem_cons_of_mem F hA)) hgh)

theorem pile_bounds {D : ℝ} (h𝓕 : ∀ A ∈ 𝓕, Rising D A) (h : Front) :
    0 ≤ pile 𝓕 h ∧ pile 𝓕 h ≤ 𝓕.length ∧ pile 𝓕 h ≤ 𝓕.length * (D * Real.exp (h 0)) ∧
      𝓕.length - pile 𝓕 h ≤ 𝓕.length * (D * Real.exp (-h 0)) := by
  induction 𝓕 with
  | nil =>
    rw [pile_nil, List.length_nil, Nat.cast_zero, zero_mul, zero_mul, sub_zero]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | cons F 𝓕 ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih fun A hA ↦ h𝓕 A (List.mem_cons_of_mem F hA)
    have hF := h𝓕 F List.mem_cons_self
    have j1 := hF.nonneg h
    have j2 := hF.le_one h
    have j3 := hF.low h
    have j4 := hF.high h
    rw [pile_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Covers -/

/-- `C` times the sum of the list minus `F` is increasing. -/
def Covers (C : ℝ) (𝓕 : List (Front → ℝ)) (F : Front → ℝ) : Prop :=
  Monotone fun h ↦ C * pile 𝓕 h - F h

/-- What is left of a covered function, divided by its largest value, is again a rising function. -/
theorem Covers.rest {C : ℝ} (hF : Covers C 𝓕 F) (hC : 0 < C) (hn : 𝓕 ≠ []) (h𝓕 : ∀ A ∈ 𝓕, Goes A)
    (hG : Goes F) : ∃ (e : ℝ) (W : Front → ℝ), 0 < e ∧ Goes W ∧
      ∀ h, F h = (C + 1) * pile 𝓕 h + -e * W h := by
  obtain ⟨D, hD0, hD⟩ := exists_common h𝓕
  obtain ⟨E, hE⟩ := hG
  have hn1 : (1 : ℝ) ≤ 𝓕.length := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 fun e ↦ hn (List.length_eq_zero_iff.1 e)
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (C + 1) * 𝓕.length - 1 := ⟨_, rfl⟩
  have he0 : 0 < e := by
    have h1 := mul_le_mul_of_nonneg_left hn1 (by linarith : 0 ≤ C + 1)
    rw [he]
    linarith
  have hC1 : 0 ≤ C + 1 := by linarith
  have e1 : ∀ x : ℝ, e * (e⁻¹ * x) = x := fun x ↦ mul_inv_cancel_left₀ he0.ne' x
  have hi : 0 ≤ e⁻¹ := (inv_pos.2 he0).le
  obtain ⟨W, hW⟩ : ∃ W : Front → ℝ, ∀ h, W h = e⁻¹ * ((C + 1) * pile 𝓕 h - F h) :=
    ⟨fun h ↦ e⁻¹ * ((C + 1) * pile 𝓕 h - F h), fun _ ↦ rfl⟩
  have mW : Monotone W := by
    intro g h hgh
    have h1 : C * pile 𝓕 g - F g ≤ C * pile 𝓕 h - F h := hF hgh
    have h2 := pile_mono h𝓕 hgh
    rw [hW, hW]
    exact mul_le_mul_of_nonneg_left (by linarith) hi
  have low : ∀ h, W h ≤ e⁻¹ * ((C + 1) * (𝓕.length * D)) * Real.exp (h 0) := fun h ↦ by
    obtain ⟨-, -, i3, -⟩ := pile_bounds hD h
    have i := mul_le_mul_of_nonneg_left i3 hC1
    have j := hE.nonneg h
    rw [hW, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hi
  have high : ∀ h, 1 - W h ≤ e⁻¹ * ((C + 1) * (𝓕.length * D)) * Real.exp (-h 0) := fun h ↦ by
    obtain ⟨-, -, -, i4⟩ := pile_bounds hD h
    have i := mul_le_mul_of_nonneg_left i4 hC1
    have j := hE.le_one h
    have k : 1 - W h = e⁻¹ * (e - ((C + 1) * pile 𝓕 h - F h)) := by
      rw [hW, mul_sub e⁻¹ e, inv_mul_cancel₀ he0.ne']
    rw [k, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hi
    rw [he]
    linarith
  have h0 : ∀ h, 0 ≤ W h := nonneg_of_low (E := e⁻¹ * E) mW fun h ↦ by
    obtain ⟨i1, -, -, -⟩ := pile_bounds hD h
    have i := mul_nonneg hC1 i1
    have j := hE.low h
    have k : -(E * Real.exp (h 0)) ≤ (C + 1) * pile 𝓕 h - F h := by linarith
    have k1 := mul_le_mul_of_nonneg_left k hi
    rw [hW]
    linarith
  have h1 : ∀ h, W h ≤ 1 := le_one_of_high (E := e⁻¹ * E) mW fun h ↦ by
    obtain ⟨-, i2, -, -⟩ := pile_bounds hD h
    have i := mul_le_mul_of_nonneg_left i2 hC1
    have j := hE.high h
    have k : (C + 1) * pile 𝓕 h - F h ≤ e + E * Real.exp (-h 0) := by
      rw [he]
      linarith
    have k1 := mul_le_mul_of_nonneg_left k hi
    rw [mul_add, inv_mul_cancel₀ he0.ne'] at k1
    rw [hW]
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M = e⁻¹ * ((C + 1) * (𝓕.length * D)) := ⟨_, rfl⟩
  rw [← hM] at low high
  refine ⟨e, W, he0, ⟨M, mW, h0, h1, low, high⟩, fun h ↦ ?_⟩
  have k := e1 ((C + 1) * pile 𝓕 h - F h)
  have k1 : e * W h = (C + 1) * pile 𝓕 h - F h := by rw [hW]; exact k
  linarith

/-- The product of two covered functions is covered by both lists together. -/
theorem Covers.mul {C : ℝ} {𝓖 : List (Front → ℝ)} (hF : Covers C 𝓕 F) (hG : Covers C 𝓖 G)
    (gF : Goes F) (gG : Goes G) : Covers C (𝓕 ++ 𝓖) fun h ↦ F h * G h := by
  intro g h hgh
  have h1 : C * pile 𝓕 g - F g ≤ C * pile 𝓕 h - F h := hF hgh
  have h2 : C * pile 𝓖 g - G g ≤ C * pile 𝓖 h - G h := hG hgh
  have h3 := mul_nonneg (sub_nonneg.2 (gF.mono hgh)) (sub_nonneg.2 (gG.le_one h))
  have h4 := mul_nonneg (sub_nonneg.2 (gG.mono hgh)) (sub_nonneg.2 (gF.le_one g))
  change C * pile (𝓕 ++ 𝓖) g - F g * G g ≤ C * pile (𝓕 ++ 𝓖) h - F h * G h
  rw [pile_append, pile_append]
  linarith

/-! ### Means of sums -/

theorem semi_lin {Ω I : Type*} [Fintype I] {R : Rings Ω I} {f g : Ω → ℝ} (hf : R.Tame f)
    (hg : R.Tame g) (α β t : ℝ) (x : Ω) :
    R.semi t (fun y ↦ α * f y + β * g y) x = α * R.semi t f x + β * R.semi t g x := by
  have h1 := ((hf.summable t x).hasSum.mul_left α).add ((hg.summable t x).hasSum.mul_left β)
  refine (tsum_congr fun l ↦ ?_).trans h1.tsum_eq
  change R.weight t l * (α * f (R.run x l) + β * g (R.run x l)) =
    α * (R.weight t l * f (R.run x l)) + β * (R.weight t l * g (R.run x l))
  ring

theorem tame_pile {I : Type*} [Fintype I] {R : Rings Front I} (h𝓕 : ∀ A ∈ 𝓕, Goes A) :
    R.Tame (pile 𝓕) := by
  obtain ⟨D, -, hD⟩ := exists_common h𝓕
  refine Rings.tame_of_bounded (M := (𝓕.length : ℝ)) fun h ↦ ?_
  obtain ⟨i1, i2, -, -⟩ := pile_bounds hD h
  rwa [abs_of_nonneg i1]

theorem semi_pile {I : Type*} [Fintype I] {R : Rings Front I} (h𝓕 : ∀ A ∈ 𝓕, Goes A) (t : ℝ)
    (h : Front) : R.semi t (pile 𝓕) h = pile (𝓕.map (R.semi t)) h := by
  induction 𝓕 with
  | nil =>
    have h1 := semi_lin (R := R) (f := pile []) (g := pile []) (tame_pile h𝓕) (tame_pile h𝓕) 0 0 t h
    rw [zero_mul, add_zero] at h1
    have e : (fun y ↦ 0 * pile [] y + 0 * pile [] y) = pile [] := funext fun y ↦ by
      rw [zero_mul, add_zero, pile_nil]
    rw [e] at h1
    exact h1
  | cons F 𝓕 ih =>
    have h2 : ∀ A ∈ 𝓕, Goes A := fun A hA ↦ h𝓕 A (List.mem_cons_of_mem F hA)
    have h1 := semi_lin (R := R) (h𝓕 F List.mem_cons_self).tame (tame_pile h2) 1 1 t h
    have e : (fun y ↦ 1 * F y + 1 * pile 𝓕 y) = pile (F :: 𝓕) := funext fun y ↦ by
      rw [one_mul, one_mul, pile_cons]
    rw [e, one_mul, one_mul, ih h2] at h1
    rw [h1, List.map_cons, pile_cons]

/-- A rule keeps covers. -/
theorem Covers.semi {C p q : ℝ} (hF : Covers C 𝓕 F) (h𝓕 : ∀ A ∈ 𝓕, Goes A) (gF : Goes F)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    Covers C (𝓕.map ((boxRule N m a b p q 0).semi t)) ((boxRule N m a b p q 0).semi t F) := by
  have e : ∀ h, (boxRule N m a b p q 0).semi t (fun g ↦ C * pile 𝓕 g + -1 * F g) h =
      C * pile (𝓕.map ((boxRule N m a b p q 0).semi t)) h -
        (boxRule N m a b p q 0).semi t F h := fun h ↦ by
    rw [semi_lin (R := boxRule N m a b p q 0) (tame_pile h𝓕) gF.tame,
      semi_pile (R := boxRule N m a b p q 0) h𝓕]
    ring
  have hm : Monotone fun g ↦ C * pile 𝓕 g + -1 * F g := fun g h hgh ↦ by
    have h1 : C * pile 𝓕 g - F g ≤ C * pile 𝓕 h - F h := hF hgh
    change C * pile 𝓕 g + -1 * F g ≤ C * pile 𝓕 h + -1 * F h
    linarith
  have ht' : (boxRule N m a b p q 0).Tame fun g ↦ C * pile 𝓕 g + -1 * F g := by
    obtain ⟨D, -, hD⟩ := exists_common h𝓕
    refine Rings.tame_of_bounded (M := |C| * 𝓕.length + 1) fun h ↦ ?_
    obtain ⟨i1, i2, -, -⟩ := pile_bounds hD h
    have j1 := abs_add_le (C * pile 𝓕 h) (-1 * F h)
    have j2 := gF.abs_le h
    have j3 := mul_le_mul_of_nonneg_left i2 (abs_nonneg C)
    rw [abs_mul C, abs_of_nonneg i1, abs_mul (-1), abs_neg, abs_one, one_mul] at j1
    change |C * pile 𝓕 h + -1 * F h| ≤ _
    linarith
  intro g h hgh
  have h1 := semi_boxRule_mono hp hq le_rfl ht ht' hm hgh
  rw [e, e] at h1
  exact h1

/-! ### The loss -/

/-- The difference of the two means. -/
noncomputable def lead (N m : ℕ) (a b c t : ℝ) (G : Front → ℝ) (h : Front) : ℝ :=
  (grow N m a b 0 0).semi t G h - (grow N m a b c 0).semi t G h

/-- See the head of the file. -/
noncomputable def loss (N m : ℕ) (a b c t : ℝ) (F G : Front → ℝ) : ℝ :=
  ∑' h, boxWeight N a b h * (F h * lead N m a b c t G h)

/-- The size of the box, the slopes, and the asymmetry are in the range of the theorems. -/
structure InRange (N : ℕ) (a b c : ℝ) : Prop where
  size : 0 < N
  left : |a| ≤ 1
  right : |b| ≤ 1
  close : |a - b| ≤ 1 / 2
  rate : 0 ≤ c

theorem InRange.zero (h : InRange N a b c) : InRange N a b 0 :=
  ⟨h.size, h.left, h.right, h.close, le_rfl⟩

theorem Goes.grow (hG : Goes G) (hc : 0 ≤ c) (ht : 0 ≤ t) : Goes ((grow N m a b c 0).semi t G) :=
  hG.semi (by linarith) hc ht

theorem Goes.growBack (hG : Goes G) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Goes ((growBack N m a b c 0).semi t G) :=
  hG.semi hc (by linarith) ht

theorem summable_lead (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t) (hG : Goes G) :
    Summable fun h ↦ boxWeight N a b h * |lead N m a b c t G h| :=
  (hG.grow (N := N) (m := m) (a := a) (b := b) le_rfl ht).diff
    (hG.grow (N := N) (m := m) (a := a) (b := b) hr.rate ht) hC hr.close

theorem summable_loss (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t) (hG : Goes G)
    {M : ℝ} (hF : ∀ h, |F h| ≤ M) :
    Summable fun h ↦ boxWeight N a b h * (F h * lead N m a b c t G h) :=
  summable_mul hF (summable_lead hC hr ht hG)

theorem loss_eq (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t) (hF : Goes F) (hG : Goes G) :
    loss N m a b c t F G = boxJ N a b (Growth.grow N m a b 0 0) [(F, t)] G -
      boxJ N a b (Growth.grow N m a b c 0) [(F, t)] G := by
  have h1 := (hF.mul (hG.grow (N := N) (m := m) (a := a) (b := b) le_rfl ht)).near' (N := N) hC
    hr.close
  have h2 := (hF.mul (hG.grow (N := N) (m := m) (a := a) (b := b) hr.rate ht)).near' (N := N) hC
    hr.close
  refine (tsum_congr fun h ↦ ?_).trans (h1.hasSum.sub h2.hasSum).tsum_eq
  change boxWeight N a b h * (F h * ((Growth.grow N m a b 0 0).semi t G h -
    (Growth.grow N m a b c 0).semi t G h)) =
      boxWeight N a b h * (F h * (Growth.grow N m a b 0 0).semi t G h - isUp h) -
        boxWeight N a b h * (F h * (Growth.grow N m a b c 0).semi t G h - isUp h)
  ring

/-- **The loss of increasing functions is not negative.** -/
theorem loss_nonneg (hO : Falls) (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t)
    (hF : Goes F) (hG : Goes G) : 0 ≤ loss N m a b c t F G := by
  rw [loss_eq hC hr ht hF hG]
  obtain ⟨D, hF⟩ := hF
  obtain ⟨E, hG⟩ := hG
  exact sub_nonneg.2 (hO N m a b 0 0 c 0 t (max D E) F G hr.size hr.left hr.right hr.close le_rfl
    le_rfl hr.rate le_rfl ht (hF.weaken (le_max_left D E)) (hG.weaken (le_max_right D E)))

theorem hasSum_loss_left (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t) (hG : Goes G)
    (h𝓕 : ∀ A ∈ 𝓕, Goes A) :
    HasSum (fun h ↦ boxWeight N a b h * (pile 𝓕 h * lead N m a b c t G h))
      (𝓕.map fun A ↦ loss N m a b c t A G).sum := by
  induction 𝓕 with
  | nil =>
    refine hasSum_zero.congr_fun fun h ↦ ?_
    rw [pile_nil, zero_mul, mul_zero]
  | cons F 𝓕 ih =>
    have h1 := (summable_loss (m := m) hC hr ht hG (h𝓕 F List.mem_cons_self).abs_le).hasSum
    have h2 := ih fun A hA ↦ h𝓕 A (List.mem_cons_of_mem F hA)
    rw [List.map_cons, List.sum_cons]
    refine (h1.add h2).congr_fun fun h ↦ ?_
    change boxWeight N a b h * (pile (F :: 𝓕) h * lead N m a b c t G h) =
      boxWeight N a b h * (F h * lead N m a b c t G h) +
        boxWeight N a b h * (pile 𝓕 h * lead N m a b c t G h)
    rw [pile_cons]
    ring

/-- **A cover on the left.** -/
theorem loss_left_le (hO : Falls) (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t) {C : ℝ}
    (hC0 : 0 < C) (hn : 𝓕 ≠ []) (h𝓕 : ∀ A ∈ 𝓕, Goes A) (hF : Goes F) (hG : Goes G)
    (h : Covers C 𝓕 F) :
    loss N m a b c t F G ≤ (C + 1) * (𝓕.map fun A ↦ loss N m a b c t A G).sum := by
  obtain ⟨e, W, he, hW, e1⟩ := h.rest hC0 hn h𝓕 hF
  have h1 := (hasSum_loss_left (m := m) hC hr ht hG h𝓕).mul_left (C + 1)
  have h2 := (summable_loss (m := m) hC hr ht hG hW.abs_le).hasSum.mul_left (-e)
  have h3 : loss N m a b c t F G = (C + 1) * (𝓕.map fun A ↦ loss N m a b c t A G).sum +
      -e * loss N m a b c t W G := by
    refine (tsum_congr fun h ↦ ?_).trans (h1.add h2).tsum_eq
    change boxWeight N a b h * (F h * lead N m a b c t G h) =
      (C + 1) * (boxWeight N a b h * (pile 𝓕 h * lead N m a b c t G h)) +
        -e * (boxWeight N a b h * (W h * lead N m a b c t G h))
    rw [e1 h]
    ring
  have h4 := mul_nonneg he.le (loss_nonneg (m := m) hO hC hr ht hW hG)
  linarith

theorem lead_lin (α β : ℝ) {A B : Front → ℝ} (hA : ∀ {I : Type} [Fintype I] {R : Rings Front I},
    R.Tame A) (hB : ∀ {I : Type} [Fintype I] {R : Rings Front I}, R.Tame B) (h : Front) :
    lead N m a b c t (fun g ↦ α * A g + β * B g) h =
      α * lead N m a b c t A h + β * lead N m a b c t B h := by
  unfold lead
  rw [semi_lin (R := grow N m a b 0 0) hA hB, semi_lin (R := grow N m a b c 0) hA hB]
  ring

theorem lead_pile (h𝓕 : ∀ A ∈ 𝓕, Goes A) (h : Front) :
    lead N m a b c t (pile 𝓕) h = pile (𝓕.map (lead N m a b c t)) h := by
  change (grow N m a b 0 0).semi t (pile 𝓕) h - (grow N m a b c 0).semi t (pile 𝓕) h = _
  rw [semi_pile (R := grow N m a b 0 0) h𝓕, semi_pile (R := grow N m a b c 0) h𝓕]
  induction 𝓕 with
  | nil => exact sub_self _
  | cons F 𝓕 ih =>
    have h1 := ih fun A hA ↦ h𝓕 A (List.mem_cons_of_mem F hA)
    rw [List.map_cons, List.map_cons, List.map_cons, pile_cons, pile_cons, pile_cons, ← h1]
    unfold lead
    ring

theorem hasSum_loss_right (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t) (hF : Goes F)
    (h𝓕 : ∀ A ∈ 𝓕, Goes A) :
    HasSum (fun h ↦ boxWeight N a b h * (F h * pile (𝓕.map (lead N m a b c t)) h))
      (𝓕.map fun A ↦ loss N m a b c t F A).sum := by
  induction 𝓕 with
  | nil =>
    refine hasSum_zero.congr_fun fun h ↦ ?_
    rw [List.map_nil, pile_nil, mul_zero, mul_zero]
  | cons A 𝓕 ih =>
    have h1 := (summable_loss (m := m) hC hr ht (h𝓕 A List.mem_cons_self) hF.abs_le).hasSum
    have h2 := ih fun A' hA ↦ h𝓕 A' (List.mem_cons_of_mem A hA)
    have e : ((A :: 𝓕).map fun A ↦ loss N m a b c t F A).sum =
        loss N m a b c t F A + (𝓕.map fun A ↦ loss N m a b c t F A).sum := by
      rw [List.map_cons, List.sum_cons]
    rw [e]
    refine (h1.add h2).congr_fun fun h ↦ ?_
    change boxWeight N a b h * (F h * pile ((A :: 𝓕).map (lead N m a b c t)) h) =
      boxWeight N a b h * (F h * lead N m a b c t A h) +
        boxWeight N a b h * (F h * pile (𝓕.map (lead N m a b c t)) h)
    rw [List.map_cons, pile_cons]
    ring

/-- **A cover on the right.** -/
theorem loss_right_le (hO : Falls) (hC : Converges) (hr : InRange N a b c) (ht : 0 ≤ t) {C : ℝ}
    (hC0 : 0 < C) (hn : 𝓕 ≠ []) (h𝓕 : ∀ A ∈ 𝓕, Goes A) (hF : Goes F) (hG : Goes G)
    (h : Covers C 𝓕 G) :
    loss N m a b c t F G ≤ (C + 1) * (𝓕.map fun A ↦ loss N m a b c t F A).sum := by
  obtain ⟨e, W, he, hW, e1⟩ := h.rest hC0 hn h𝓕 hG
  have h1 := (hasSum_loss_right (m := m) hC hr ht hF h𝓕).mul_left (C + 1)
  have h2 := (summable_loss (m := m) hC hr ht hW hF.abs_le).hasSum.mul_left (-e)
  have e2 : G = fun g ↦ (C + 1) * pile 𝓕 g + -e * W g := funext e1
  have h3 : loss N m a b c t F G = (C + 1) * (𝓕.map fun A ↦ loss N m a b c t F A).sum +
      -e * loss N m a b c t F W := by
    refine (tsum_congr fun h ↦ ?_).trans (h1.add h2).tsum_eq
    have e3 : lead N m a b c t G h = (C + 1) * pile (𝓕.map (lead N m a b c t)) h +
        -e * lead N m a b c t W h := by
      rw [← lead_pile h𝓕, ← lead_lin (C + 1) (-e) (tame_pile h𝓕) hW.tame, ← e2]
    change boxWeight N a b h * (F h * lead N m a b c t G h) =
      (C + 1) * (boxWeight N a b h * (F h * pile (𝓕.map (lead N m a b c t)) h)) +
        -e * (boxWeight N a b h * (F h * lead N m a b c t W h))
    rw [e3]
    ring
  have h4 := mul_nonneg he.le (loss_nonneg (m := m) hO hC hr ht hF hW)
  linarith

end FiniteRangeExclusion.Growth.Exact
