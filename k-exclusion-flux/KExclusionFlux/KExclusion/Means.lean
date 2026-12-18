/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Rings.Order
public import KExclusionFlux.Growth.Variance.Mix
public import KExclusionFlux.KExclusion.Rule

/-!
# Mean heights when finitely many bonds have clocks

The bonds in a finite set `s` of places have clocks that ring at rate one, independently; the other
bonds never ring (`box K s`).  The heights are arbitrary real functions on `ℤ`, and every height is
a tame function of the state (`tame_height`), so the equations of Kolmogorov in `Growth/Rings` hold
for it.  `meanHeight K s t z h` is the mean of the height at `z` at the time `t` for the start `h`.

* From all starts: it keeps the order, commutes with constants, and is concave (`meanHeight_mono`,
  `meanHeight_add_const`, `meanHeight_concave`).  What a ring at the time zero adds to it, summed
  over the bonds in `s`, is its speed `meanRaise K s t z h` (`sum_meanHeight_ringAt`).
* From admissible starts: a ring of any bond at the time zero raises it by a number between zero and
  one (`meanHeight_ringAt`).  Its speed lies between zero and one too (`meanRaise_mem`), so it grows
  with the time, at most at speed one (`meanHeight_time`).
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

variable {K : ℝ} {s : Finset ℤ} {h g : ℤ → ℝ}

/-- The bonds in `s` have clocks that ring at rate one. -/
noncomputable def box (K : ℝ) (s : Finset ℤ) : Rings (ℤ → ℝ) s where
  rate _ := 1
  move i h := ringAt K i h

theorem box_nonneg (K : ℝ) (s : Finset ℤ) : (box K s).Nonneg := fun _ ↦ zero_le_one

theorem run_box (K : ℝ) (s : Finset ℤ) (l : List s) :
    ∀ h, (box K s).run h l = after K (l.map Subtype.val) h := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons i l ih => exact fun h ↦ ih (ringAt K i h)

theorem Admissible.run_box (hh : Admissible K h) (hK : 0 ≤ K) (l : List s) :
    Admissible K ((box K s).run h l) := by
  rw [KExclusion.run_box]
  exact hh.after hK _

/-! ### Heights are tame -/

/-- One ring changes a bound for the heights on `N` by at most `1 + |K|`, if `N` contains the bond
and its two neighbours. -/
theorem abs_ringAt_le {N : Set ℤ} {i : ℤ} (hi : i ∈ N) (hr : i + 1 ∈ N) (hl : i - 1 ∈ N) {m : ℝ}
    (hm : ∀ x ∈ N, |h x| ≤ m) : ∀ x ∈ N, |ringAt K i h x| ≤ m + (1 + |K|) := by
  intro x hx
  have h0 := abs_nonneg K
  have h1 := abs_le.1 (hm i hi)
  have h2 := abs_le.1 (hm _ hr)
  have h3 := abs_le.1 (hm _ hl)
  have h4 := abs_le.1 (hm x hx)
  have h5 := abs_le.1 (le_refl |K|)
  rcases eq_or_ne x i with rfl | hxi
  · rw [ringAt_same]
    refine abs_le.2 ⟨le_raised ?_ ?_ ?_, (raised_le_self K x h).trans ?_⟩
    · linarith [h1.1]
    · linarith [h2.1]
    · linarith [h3.1, h5.1]
    · linarith [h1.2]
  · rw [ringAt_of_ne K hxi]
    exact abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩

theorem abs_run_box_le {N : Set ℤ} (hN : ∀ i ∈ s, i ∈ N ∧ i + 1 ∈ N ∧ i - 1 ∈ N) (l : List s) :
    ∀ {h : ℤ → ℝ} {m : ℝ}, (∀ x ∈ N, |h x| ≤ m) →
      ∀ x ∈ N, |(box K s).run h l x| ≤ m + l.length * (1 + |K|) := by
  induction l with
  | nil =>
    intro h m hm x hx
    rw [List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    exact hm x hx
  | cons i l ih =>
    intro h m hm x hx
    obtain ⟨h1, h2, h3⟩ := hN i i.2
    have h4 : |(box K s).run h (i :: l) x| ≤ m + (1 + |K|) + l.length * (1 + |K|) :=
      ih (abs_ringAt_le h1 h2 h3 hm) x hx
    refine h4.trans (le_of_eq ?_)
    rw [List.length_cons, Nat.cast_succ]
    ring

/-- **The height at a place is a tame function of the state**, from every start. -/
theorem tame_height (K : ℝ) (s : Finset ℤ) (z : ℤ) : (box K s).Tame fun h ↦ h z := by
  intro h
  obtain ⟨N, hN⟩ : ∃ N : Finset ℤ, N = insert z (s ∪ s.image (· + 1) ∪ s.image (· - 1)) := ⟨_, rfl⟩
  have hzN : z ∈ N := by
    rw [hN]
    exact Finset.mem_insert_self _ _
  have hsN : ∀ i ∈ s, i ∈ (N : Set ℤ) ∧ i + 1 ∈ (N : Set ℤ) ∧ i - 1 ∈ (N : Set ℤ) := by
    intro i hi
    have h1 : i + 1 ∈ s.image (· + 1) := Finset.mem_image_of_mem _ hi
    have h2 : i - 1 ∈ s.image (· - 1) := Finset.mem_image_of_mem _ hi
    simp only [hN, Finset.mem_coe, Finset.mem_insert, Finset.mem_union, hi, h1, h2, true_or,
      or_true, and_self]
  have hm : ∀ x ∈ (N : Set ℤ), |h x| ≤ ∑ y ∈ N, |h y| := fun x hx ↦
    Finset.single_le_sum (f := fun y ↦ |h y|) (fun y _ ↦ abs_nonneg _) (Finset.mem_coe.1 hx)
  have hm0 : 0 ≤ ∑ y ∈ N, |h y| := Finset.sum_nonneg fun y _ ↦ abs_nonneg _
  have hc : 0 ≤ 1 + |K| := by positivity
  refine ⟨∑ y ∈ N, |h y| + (1 + |K|), 2, add_nonneg hm0 hc, zero_le_two, fun l ↦ ?_⟩
  refine (abs_run_box_le hsN l hm z (Finset.mem_coe.2 hzN)).trans ?_
  have h1 : (1 : ℝ) ≤ 2 ^ l.length := one_le_pow₀ one_le_two
  have h2 : (l.length : ℝ) ≤ 2 ^ l.length := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [add_mul]
  refine add_le_add (le_mul_of_one_le_right hm0 h1) ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h2 hc

/-! ### The mean height -/

/-- The mean of the height at `z` at the time `t`, for the start `h`. -/
noncomputable def meanHeight (K : ℝ) (s : Finset ℤ) (t : ℝ) (z : ℤ) (h : ℤ → ℝ) : ℝ :=
  (box K s).semi t (fun g ↦ g z) h

variable {t : ℝ}

theorem meanHeight_mono (ht : 0 ≤ t) (z : ℤ) (hg : h ≤ g) :
    meanHeight K s t z h ≤ meanHeight K s t z g :=
  semi_mono (box_nonneg K s) (fun _ _ _ h1 ↦ ringAt_mono h1) ht (tame_height K s z)
    (fun _ _ h1 ↦ h1 z) hg

theorem meanHeight_add_const (K : ℝ) (s : Finset ℤ) (t : ℝ) (z : ℤ) (h : ℤ → ℝ) (c : ℝ) :
    meanHeight K s t z (fun x ↦ h x + c) = meanHeight K s t z h + c := by
  have h1 := semi_comm (R := box K s) (σ := fun g x ↦ g x + c)
    (fun i g ↦ ringAt_add_const K i g c) t (fun g ↦ g z) h
  have h2 := Variance.semi_add_fun (tame_height K s z) (tame_const c) t h
  rw [semi_const] at h2
  exact h1.trans h2

/-- Two starts that differ by at most `c` have means that differ by at most `c`. -/
theorem abs_meanHeight_sub_le (ht : 0 ≤ t) (z : ℤ) {c : ℝ} (hc : ∀ x, |h x - g x| ≤ c) :
    |meanHeight K s t z h - meanHeight K s t z g| ≤ c := by
  have h1 := meanHeight_mono (K := K) (s := s) ht z (h := h) (g := fun x ↦ g x + c)
    fun x ↦ (by linarith [(abs_le.1 (hc x)).2] : h x ≤ g x + c)
  have h2 := meanHeight_mono (K := K) (s := s) ht z (h := g) (g := fun x ↦ h x + c)
    fun x ↦ (by linarith [(abs_le.1 (hc x)).1] : g x ≤ h x + c)
  rw [meanHeight_add_const] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The mean height is a concave function of the start.** -/
theorem meanHeight_concave {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : 0 ≤ t)
    (z : ℤ) (h g : ℤ → ℝ) :
    a * meanHeight K s t z h + b * meanHeight K s t z g ≤
      meanHeight K s t z fun x ↦ a * h x + b * g x := by
  have h1 := ((tame_height K s z).summable t h).hasSum.mul_left a
  have h2 := ((tame_height K s z).summable t g).hasSum.mul_left b
  refine hasSum_le (fun l ↦ ?_) (h1.add h2)
    ((tame_height K s z).summable t fun x ↦ a * h x + b * g x).hasSum
  have h3 : a * (box K s).run h l z + b * (box K s).run g l z ≤
      (box K s).run (fun x ↦ a * h x + b * g x) l z := by
    rw [run_box, run_box, run_box]
    exact after_concave ha hb hab K _ h g z
  have h4 := mul_le_mul_of_nonneg_left h3 (weight_nonneg (box_nonneg K s) ht l)
  have h5 : a * ((box K s).weight t l * (box K s).run h l z) +
      b * ((box K s).weight t l * (box K s).run g l z) ≤
        (box K s).weight t l * (box K s).run (fun x ↦ a * h x + b * g x) l z := by linarith
  exact h5

/-! ### What one ring contributes -/

/-- The mean speed at which the height at `z` rises at the time `t`: the mean of
`raised K z g - g z` if `z` is in `s`, and zero otherwise (`gen_height`). -/
noncomputable def meanRaise (K : ℝ) (s : Finset ℤ) (t : ℝ) (z : ℤ) (h : ℤ → ℝ) : ℝ :=
  (box K s).semi t ((box K s).gen fun g ↦ g z) h

/-- The raise at `z` in a unit of time in the state `g`: only the bond `z` matters. -/
theorem gen_height (K : ℝ) (s : Finset ℤ) (z : ℤ) (g : ℤ → ℝ) :
    (box K s).gen (fun g ↦ g z) g = if z ∈ s then raised K z g - g z else 0 := by
  have h1 : (box K s).gen (fun g ↦ g z) g = ∑ i : s, (ringAt K i g z - g z) := by
    rw [gen_apply]
    exact Finset.sum_congr rfl fun i _ ↦ one_mul _
  have h2 : ∀ i : ℤ, i ≠ z → ringAt K i g z - g z = 0 := fun i hi ↦ by
    rw [ringAt_of_ne K hi.symm, sub_self]
  rw [h1]
  split_ifs with hz
  · rw [Finset.sum_eq_single (⟨z, hz⟩ : s)]
    · exact congrArg (· - g z) (ringAt_same K z g)
    · exact fun i _ hi ↦ h2 i fun e ↦ hi (Subtype.ext e)
    · exact fun h3 ↦ absurd (Finset.mem_univ _) h3
  · exact Finset.sum_eq_zero fun i _ ↦ h2 i fun e ↦ hz (e ▸ i.2)

theorem Admissible.gen_height_mem (hg : Admissible K g) (s : Finset ℤ) (z : ℤ) :
    0 ≤ (box K s).gen (fun g ↦ g z) g ∧ (box K s).gen (fun g ↦ g z) g ≤ 1 := by
  rw [gen_height]
  split_ifs
  · have h1 := hg.le_ringAt z z
    rw [ringAt_same] at h1
    exact ⟨by linarith, by linarith [raised_le_self K z g]⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- **The mean raise lies between zero and one.** -/
theorem meanRaise_mem (hh : Admissible K h) (hK : 0 ≤ K) (ht : 0 ≤ t) (s : Finset ℤ) (z : ℤ) :
    0 ≤ meanRaise K s t z h ∧ meanRaise K s t z h ≤ 1 := by
  have h1 := semi_le_semi_of_run (box_nonneg K s) ht (tame_const 0) (tame_height K s z).gen
    (x := h) (y := h) fun l ↦ ((hh.run_box hK l).gen_height_mem s z).1
  have h2 := semi_le_semi_of_run (box_nonneg K s) ht (tame_height K s z).gen (tame_const 1)
    (x := h) (y := h) fun l ↦ ((hh.run_box hK l).gen_height_mem s z).2
  rw [semi_const] at h1 h2
  exact ⟨h1, h2⟩

/-- The mean raise is the derivative of the mean height in the time. -/
theorem hasDerivAt_meanHeight (K : ℝ) (s : Finset ℤ) (z : ℤ) (h : ℤ → ℝ) (t : ℝ) :
    HasDerivAt (fun r ↦ meanHeight K s r z h) (meanRaise K s t z h) t :=
  hasDerivAt_semi (tame_height K s z) t h

/-- **A ring at the time zero raises the mean height by a number between zero and one.** -/
theorem meanHeight_ringAt (hh : Admissible K h) (ht : 0 ≤ t) (s : Finset ℤ) (z i : ℤ) :
    meanHeight K s t z h ≤ meanHeight K s t z (ringAt K i h) ∧
      meanHeight K s t z (ringAt K i h) ≤ meanHeight K s t z h + 1 := by
  refine ⟨meanHeight_mono ht z (hh.le_ringAt i), ?_⟩
  rw [← meanHeight_add_const]
  refine meanHeight_mono ht z fun x ↦ ?_
  have h1 : ringAt K i h x ≤ h x + 1 := by
    refine (ringAt_le K i h x).trans ?_
    split_ifs <;> linarith
  exact h1

/-- **What the single rings contribute adds up to the mean raise.** -/
theorem sum_meanHeight_ringAt (K : ℝ) (s : Finset ℤ) (t : ℝ) (z : ℤ) (h : ℤ → ℝ) :
    ∑ i ∈ s, (meanHeight K s t z (ringAt K i h) - meanHeight K s t z h) =
      meanRaise K s t z h := by
  have h1 := congrFun (gen_semi (tame_height K s z) t) h
  refine Eq.trans ?_ h1
  rw [← Finset.sum_coe_sort s fun i ↦ meanHeight K s t z (ringAt K i h) - meanHeight K s t z h]
  exact Finset.sum_congr rfl fun i _ ↦ (one_mul _).symm

/-- The mean height grows with the time, at most at speed one. -/
theorem meanHeight_time (hh : Admissible K h) (hK : 0 ≤ K) (s : Finset ℤ) (z : ℤ) {t t' : ℝ}
    (ht : 0 ≤ t) (htt : t ≤ t') :
    meanHeight K s t z h ≤ meanHeight K s t' z h ∧
      meanHeight K s t' z h ≤ meanHeight K s t z h + (t' - t) := by
  have hd := hasDerivAt_meanHeight K s z h
  have hi : ∀ r ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ r := fun r hr ↦
    Set.mem_Ici.1 (interior_subset hr)
  have h1 : MonotoneOn (fun r ↦ meanHeight K s r z h) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun r _ ↦ (hd r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hd r).differentiableAt.differentiableWithinAt) fun r hr ↦ by
        rw [(hd r).deriv]
        exact (meanRaise_mem hh hK (hi r hr) s z).1
  have hd' : ∀ r, HasDerivAt (fun r ↦ meanHeight K s r z h - r) (meanRaise K s r z h - 1) r :=
    fun r ↦ (hd r).sub (hasDerivAt_id' r)
  have h2 : AntitoneOn (fun r ↦ meanHeight K s r z h - r) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun r _ ↦ (hd' r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hd' r).differentiableAt.differentiableWithinAt) fun r hr ↦ by
        rw [(hd' r).deriv]
        exact sub_nonpos.2 (meanRaise_mem hh hK (hi r hr) s z).2
  have h3 : meanHeight K s t' z h - t' ≤ meanHeight K s t z h - t :=
    h2 (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (ht.trans htt)) htt
  exact ⟨h1 (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (ht.trans htt)) htt, by linarith⟩

end KExclusionFlux.KExclusion
