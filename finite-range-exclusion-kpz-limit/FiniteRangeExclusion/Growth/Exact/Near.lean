/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.ValleyStatement
public import FiniteRangeExclusion.Growth.Frame.Defs
public import FiniteRangeExclusion.Growth.Variance.Mix

/-!
# Growth rules that are the exclusion process on a window

The *window* of size `M` is the exclusion process with moves at the sites `-M < y < M` only, all
other heights stay.  A growth rule `R` *shows* this window through `v` (`Shows`) if some of its
clocks do the same to the heights `v ω y`, `-M < y < M`, and all other clocks do not change them.
Rings longer than twice the window and boxes larger than the window, with any ends, do so.

`exists_window`: the mean of a function of the height at `x` after the time `t` is then the same as
in the window, up to `ε`, if the window is large enough.  How large depends on the growth of the
function, on `x`, `t`, `c`, `ε` and a bound of the first height at `x`, but not on the rule `R`.

For the proof the window uses the clocks of `R`.  A site is *bad* if the two heights there differ,
and the ends of the window are always bad.  A ring at `y` can make `y` bad only if `y - 1` or
`y + 1` is bad.  So the sum of `2 ^ (-|y - x|)` over all bad sites `y` has a mean that grows at most
by the factor `exp (4 * (1 + 2 * c) * t)`.  At the start it is about `2 ^ (-M)`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Function

namespace FiniteRangeExclusion.Growth.Exact

open Rings Variance

/-! ### Moves at one site -/

section Moves

variable {V W : Type*} [CommRing V] [DecidableEq V] [CommRing W] [DecidableEq W]

theorem lift_ne {y z : V} (h : z ≠ y) (g : V → ℤ) : lift y g z = g z := by
  unfold lift
  split_ifs
  · exact update_of_ne h _ _
  · rfl

theorem drop_ne {y z : V} (h : z ≠ y) (g : V → ℤ) : drop y g z = g z := by
  unfold drop
  split_ifs
  · exact update_of_ne h _ _
  · rfl

/-- The new height at a site depends on the old heights there and at the two neighbours only. -/
theorem lift_congr {y : V} {z : W} {g : V → ℤ} {h : W → ℤ} (h0 : g y = h z)
    (h1 : g (y - 1) = h (z - 1)) (h2 : g (y + 1) = h (z + 1)) : lift y g y = lift z h z := by
  unfold lift
  rw [h1, h2]
  split_ifs
  · rw [update_self, update_self]
  · exact h0

theorem drop_congr {y : V} {z : W} {g : V → ℤ} {h : W → ℤ} (h0 : g y = h z)
    (h1 : g (y - 1) = h (z - 1)) (h2 : g (y + 1) = h (z + 1)) : drop y g y = drop z h z := by
  unfold drop
  rw [h1, h2]
  split_ifs
  · rw [update_self, update_self]
  · exact h0

theorem lift_self_cases (y : V) (g : V → ℤ) :
    lift y g y = g y ∨ g (y - 1) = g (y + 1) ∧ lift y g y = g (y + 1) + 1 := by
  unfold lift
  split_ifs with h
  · exact Or.inr ⟨h, update_self _ _ _⟩
  · exact Or.inl rfl

theorem drop_self_cases (y : V) (g : V → ℤ) :
    drop y g y = g y ∨ g (y - 1) = g (y + 1) ∧ drop y g y = g (y + 1) - 1 := by
  unfold drop
  split_ifs with h
  · exact Or.inr ⟨h, update_self _ _ _⟩
  · exact Or.inl rfl

end Moves

/-! ### The window -/

/-- The exclusion process with moves at the sites between `-M` and `M` only. -/
abbrev window (M : ℕ) (c : ℝ) : Rings (ℤ → ℤ) (Inner M ⊕ Inner M) :=
  exclusionOn (fun j : Inner M ↦ (j : ℤ)) c

variable {M : ℕ} {c : ℝ}

/-- The site of a clock of the window. -/
def spot : Inner M ⊕ Inner M → ℤ :=
  Sum.elim (fun j ↦ (j : ℤ)) fun j ↦ (j : ℤ)

theorem spot_mem (k : Inner M ⊕ Inner M) : -(M : ℤ) < spot k ∧ spot k < M := by
  rcases k with j | j
  · exact mem_Ioo.1 j.2
  · exact mem_Ioo.1 j.2

theorem window_ne {k : Inner M ⊕ Inner M} {z : ℤ} (h : z ≠ spot k) (g : ℤ → ℤ) :
    (window M c).move k g z = g z := by
  rcases k with j | j
  · exact lift_ne h g
  · exact drop_ne h g

theorem window_congr (k : Inner M ⊕ Inner M) {g h : ℤ → ℤ} (h0 : g (spot k) = h (spot k))
    (h1 : g (spot k - 1) = h (spot k - 1)) (h2 : g (spot k + 1) = h (spot k + 1)) :
    (window M c).move k g (spot k) = (window M c).move k h (spot k) := by
  rcases k with j | j
  · exact lift_congr h0 h1 h2
  · exact drop_congr h0 h1 h2

theorem window_cases (k : Inner M ⊕ Inner M) (g : ℤ → ℤ) :
    (window M c).move k g (spot k) = g (spot k) ∨
      g (spot k - 1) = g (spot k + 1) ∧
        ((window M c).move k g (spot k) = g (spot k + 1) + 1 ∨
          (window M c).move k g (spot k) = g (spot k + 1) - 1) := by
  rcases k with j | j
  · exact (lift_self_cases (j : ℤ) g).imp_right fun h ↦ ⟨h.1, Or.inl h.2⟩
  · exact (drop_self_cases (j : ℤ) g).imp_right fun h ↦ ⟨h.1, Or.inr h.2⟩

theorem window_nonneg (hc : 0 ≤ c) : (window M c).Nonneg := by
  rintro (j | j)
  · change 0 ≤ 1 + c
    linarith
  · exact hc

/-- All steps from `-M` to `M` are `1` or `-1`. -/
def Steps (M : ℕ) (g : ℤ → ℤ) : Prop :=
  ∀ y : ℤ, -(M : ℤ) ≤ y → y < M → g (y + 1) = g y + 1 ∨ g (y + 1) = g y - 1

theorem Steps.move {g : ℤ → ℤ} (hg : Steps M g) (k : Inner M ⊕ Inner M) :
    Steps M ((window M c).move k g) := by
  intro y h1 h2
  have h3 := hg y h1 h2
  obtain ⟨s, hs⟩ : ∃ s, s = spot k := ⟨_, rfl⟩
  have h4 := window_cases (c := c) k g
  have h5 : ∀ z, z ≠ s → (window M c).move k g z = g z := fun _ hz ↦
    window_ne (fun h ↦ hz (h.trans hs.symm)) g
  rw [← hs] at h4
  by_cases e1 : y = s
  · have h6 := h5 (y + 1) (by omega)
    rw [e1] at h3 h6 ⊢
    omega
  · by_cases e2 : y + 1 = s
    · have h6 := h5 y e1
      have e3 : s - 1 = y := by omega
      rw [e3] at h4
      rw [e2] at h3 ⊢
      omega
    · rw [h5 y e1, h5 (y + 1) e2]
      exact h3

/-- If every clock does nothing or the same as a clock of the window, then functions of the height
at one site that grow at most exponentially are tame. -/
theorem tame_window {I : Type*} {R : Rings (ℤ → ℤ) I}
    (h : ∀ i, R.move i = id ∨ ∃ k, R.move i = (window M c).move k) {x : ℤ}
    (hx : -(M : ℤ) < x ∧ x < M) {f : ℤ → ℝ} (hf : Mild f) : R.Tame fun g ↦ f (g x) := by
  obtain ⟨a, b, ha, hf⟩ := hf
  refine tame_of_size
    (S := fun (g : ℤ → ℤ) K ↦ ∀ y : ℤ, -(M : ℤ) ≤ y → y ≤ M → -K ≤ g y ∧ g y ≤ K) (fun g ↦ ?_)
    (fun i g K hK hg y h1 h2 ↦ ?_) ha fun _ K hK hg ↦
      hf _ K hK (hg x hx.1.le hx.2.le).1 (hg x hx.1.le hx.2.le).2
  · exact ⟨∑ y ∈ Icc (-(M : ℤ)) M, |g y|, sum_nonneg fun _ _ ↦ abs_nonneg _, fun y h1 h2 ↦
      abs_le.1 (single_le_sum (f := fun y ↦ |g y|) (fun _ _ ↦ abs_nonneg _)
        (mem_Icc.2 ⟨h1, h2⟩))⟩
  · have h3 := hg y h1 h2
    rcases h i with e | ⟨k, e⟩
    · rw [e]
      change -(K + 2) ≤ g y ∧ g y ≤ K + 2
      omega
    · rw [e]
      by_cases h4 : y = spot k
      · have h5 := spot_mem k
        have h6 := hg (y + 1) (by omega) (by omega)
        have h7 := window_cases (c := c) k g
        rw [← h4] at h7
        omega
      · rw [window_ne h4]
        omega

/-! ### Rules that show the window -/

/-- Seen through `v`, the clocks `e k` of `R` do the same between `-M` and `M` as the clocks `k` of
the window, and all other clocks do nothing there.  The states in `S` have steps `1` and `-1`. -/
structure Shows {Ω I : Type*} (R : Rings Ω I) (v : Ω → ℤ → ℤ) (S : Ω → Prop) (c : ℝ) (M : ℕ)
    (e : Inner M ⊕ Inner M → I) : Prop where
  nonneg : R.Nonneg
  inj : Injective e
  rate : ∀ k, R.rate (e k) = (window M c).rate k
  near : ∀ k ω (y : ℤ), -(M : ℤ) < y → y < M →
    v (R.move (e k) ω) y = (window M c).move k (v ω) y
  far : ∀ i ∉ Set.range e, R.rate i = 0 ∨
    ∀ ω (y : ℤ), -(M : ℤ) < y → y < M → v (R.move i ω) y = v ω y
  keeps : ∀ i ω, S ω → S (R.move i ω)
  steps : ∀ ω, S ω → Steps M (v ω)
  tame : ∀ x : ℤ, -(M : ℤ) < x → x < M → ∀ f : ℤ → ℝ, Mild f → R.Tame fun ω ↦ f (v ω x)

/-- The window shows itself. -/
theorem shows_window (hc : 0 ≤ c) :
    Shows (window M c) (fun g ↦ g) (Steps M) c M fun k ↦ k where
  nonneg := window_nonneg hc
  inj := fun _ _ h ↦ h
  rate := fun _ ↦ rfl
  near := fun _ _ _ _ _ ↦ rfl
  far := fun i hi ↦ absurd ⟨i, rfl⟩ hi
  keeps := fun k _ hg ↦ hg.move k
  steps := fun _ hg ↦ hg
  tame := fun _ h1 h2 _ hf ↦ tame_window (c := c) (fun k ↦ Or.inr ⟨k, rfl⟩) ⟨h1, h2⟩ hf

theorem sum_clocks {K I : Type*} [Fintype K] [Fintype I] {e : K → I} (he : Injective e)
    {F : I → ℝ} (h : ∀ i ∉ Set.range e, F i = 0) : ∑ i, F i = ∑ k, F (e k) := by
  have h1 : ∑ i ∈ univ.map ⟨e, he⟩, F i = ∑ i, F i := by
    refine sum_subset (subset_univ _) fun i _ hi ↦ h i fun hk ↦ hi ?_
    obtain ⟨k, hk⟩ := hk
    exact mem_map.2 ⟨k, mem_univ k, hk⟩
  exact h1.symm.trans (sum_map univ ⟨e, he⟩ F)

section Shown

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I} {v : Ω → ℤ → ℤ} {S : Ω → Prop}
  {e : Inner M ⊕ Inner M → I} {x : ℤ}

omit [Fintype I] in
theorem Shows.run (h : Shows R v S c M e) (l : List I) : ∀ {ω : Ω}, S ω → S (R.run ω l) := by
  induction l with
  | nil => exact fun hω ↦ hω
  | cons i l ih => exact fun hω ↦ ih (h.keeps i _ hω)

/-- The generator on a function of the height at one site. -/
theorem Shows.gen_site (h : Shows R v S c M e) (hx : -(M : ℤ) < x ∧ x < M) (F : ℤ → ℝ) (ω : Ω) :
    R.gen (fun ω ↦ F (v ω x)) ω =
      (1 + c) * (F (lift x (v ω) x) - F (v ω x)) + c * (F (drop x (v ω) x) - F (v ω x)) := by
  obtain ⟨X, hX⟩ : ∃ X : Inner M, (X : ℤ) = x := ⟨⟨x, mem_Ioo.2 hx⟩, rfl⟩
  have h1 : ∀ k, F (v (R.move (e k) ω) x) = F ((window M c).move k (v ω) x) := fun k ↦ by
    rw [h.near k ω x hx.1 hx.2]
  have h2 : R.gen (fun ω ↦ F (v ω x)) ω =
      ∑ k, (window M c).rate k * (F ((window M c).move k (v ω) x) - F (v ω x)) := by
    rw [gen_apply]
    refine (sum_clocks h.inj fun i hi ↦ ?_).trans (sum_congr rfl fun k _ ↦ ?_)
    · rcases h.far i hi with h3 | h3
      · rw [h3, zero_mul]
      · rw [h3 ω x hx.1 hx.2, sub_self, mul_zero]
    · rw [h.rate, h1]
  have h3 : ∀ j : Inner M, j ≠ X → x ≠ (j : ℤ) := fun _ hj h4 ↦
    hj (Subtype.ext (h4.symm.trans hX.symm))
  rw [h2, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (sum_eq_single X (fun j _ hj ↦ ?_) fun h4 ↦ absurd (mem_univ X) h4).trans ?_
    · change (1 + c) * (F (lift (j : ℤ) (v ω) x) - F (v ω x)) = 0
      rw [lift_ne (h3 j hj), sub_self, mul_zero]
    · change (1 + c) * (F (lift (X : ℤ) (v ω) x) - F (v ω x)) = _
      rw [hX]
  · refine (sum_eq_single X (fun j _ hj ↦ ?_) fun h4 ↦ absurd (mem_univ X) h4).trans ?_
    · change c * (F (drop (j : ℤ) (v ω) x) - F (v ω x)) = 0
      rw [drop_ne (h3 j hj), sub_self, mul_zero]
    · change c * (F (drop (X : ℤ) (v ω) x) - F (v ω x)) = _
      rw [hX]

/-- **Moments.**  They do not depend on the size of the system. -/
theorem Shows.semi_exp_le (h : Shows R v S c M e) (hc : 0 ≤ c) (hx : -(M : ℤ) < x ∧ x < M) {β : ℝ}
    (hβ : 0 ≤ β) {E : ℤ → ℝ} (hE : ∀ u, E u = Real.exp (β * |(u : ℝ)|)) (hm : Mild E) {t : ℝ}
    (ht : 0 ≤ t) {ω : Ω} (hω : S ω) : R.semi t (fun ω ↦ E (v ω x)) ω ≤
      Real.exp ((1 + 2 * c) * Real.exp (2 * β) * t) * E (v ω x) := by
  have h2 : ∀ u w : ℤ, w = u ∨ w = u + 2 ∨ w = u - 2 → E w ≤ Real.exp (2 * β) * E u := by
    intro u w hw
    rw [hE, hE, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : |(w : ℝ)| ≤ |(u : ℝ)| + 2 := by
      have h4 : |w| ≤ |u| + 2 := by
        have a1 := le_abs_self u
        have a2 := neg_abs_le u
        exact abs_le.2 ⟨by omega, by omega⟩
      exact_mod_cast h4
    have h5 := mul_le_mul_of_nonneg_left h3 hβ
    linarith
  refine semi_le_exp (f := fun ω ↦ E (v ω x)) h.nonneg (h.tame x hx.1 hx.2 E hm) (fun l ↦ ?_) ht
  obtain ⟨ω', hω'⟩ : ∃ ω', ω' = R.run ω l := ⟨_, rfl⟩
  have h3 : S ω' := by
    rw [hω']
    exact h.run l hω
  rw [← hω', h.gen_site hx E ω']
  change _ ≤ (1 + 2 * c) * Real.exp (2 * β) * E (v ω' x)
  have h4 := h.steps ω' h3 x hx.1.le hx.2
  have h5 := lift_self_cases x (v ω')
  have h6 := drop_self_cases x (v ω')
  have h7 := h2 (v ω' x) (lift x (v ω') x) (by omega)
  have h8 := h2 (v ω' x) (drop x (v ω') x) (by omega)
  have h9 : 0 ≤ E (v ω' x) := by
    rw [hE]
    exact (Real.exp_pos _).le
  have a1 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ 1 + c)
  have a2 := mul_le_mul_of_nonneg_left h8 hc
  have a3 := mul_nonneg (by linarith : 0 ≤ 1 + 2 * c) h9
  linarith

/-! ### The window with the clocks of `R` -/

omit [Fintype I] in
/-- What a clock of `R` does to the window. -/
noncomputable def follow (e : Inner M ⊕ Inner M → I) (c : ℝ) : I → (ℤ → ℤ) → ℤ → ℤ :=
  extend e (window M c).move fun _ ↦ id

omit [Fintype I] in
theorem follow_near (he : Injective e) (k : Inner M ⊕ Inner M) :
    follow e c (e k) = (window M c).move k :=
  he.extend_apply _ _ k

omit [Fintype I] in
theorem follow_far {i : I} (hi : i ∉ Set.range e) : follow e c i = id :=
  extend_apply' _ _ i hi

omit [Fintype I] in
theorem tame_second (h : Shows R v S c M e) (hx : -(M : ℤ) < x ∧ x < M) {f : ℤ → ℝ}
    (hf : Mild f) : (second R (follow e c)).Tame fun g ↦ f (g x) := by
  refine tame_window (c := c) (fun i ↦ ?_) hx hf
  by_cases hi : i ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hi
    exact Or.inr ⟨k, follow_near h.inj k⟩
  · exact Or.inl (follow_far hi)

/-- The clocks that do nothing may be left out. -/
theorem semi_second (h : Shows R v S c M e) (hx : -(M : ℤ) < x ∧ x < M) {f : ℤ → ℝ}
    (hf : Mild f) (t : ℝ) (g : ℤ → ℤ) : (second R (follow e c)).semi t (fun g ↦ f (g x)) g =
      (window M c).semi t (fun g ↦ f (g x)) g := by
  refine semi_comp (R := second R (follow e c)) (R' := window M c) (e := fun g ↦ g)
    (P := fun _ ↦ True) (fun _ _ ↦ trivial) (fun F _ g ↦ ?_) (g := fun g ↦ f (g x)) trivial
    (tame_second h hx hf) (tame_window (c := c) (fun k ↦ Or.inr ⟨k, rfl⟩) hx hf) t g
  change ∑ i, R.rate i * (F (follow e c i g) - F g) =
    ∑ k, (window M c).rate k * (F ((window M c).move k g) - F g)
  refine (sum_clocks h.inj fun i hi ↦ ?_).trans (sum_congr rfl fun k _ ↦ ?_)
  · have h1 : follow e c i g = g := by
      rw [follow_far hi]
      rfl
    rw [h1, sub_self, mul_zero]
  · rw [h.rate, follow_near h.inj]

omit [Fintype I] in
theorem tame_fst {Ω' : Type*} {m : I → Ω' → Ω'} {f : Ω → ℝ} (hf : R.Tame f) :
    (couple R m).Tame fun p ↦ f p.1 := by
  rintro ⟨y, z⟩
  obtain ⟨C, B, hC, hB, h1⟩ := hf y
  refine ⟨C, B, hC, hB, fun l ↦ ?_⟩
  rw [run_couple]
  exact h1 l

omit [Fintype I] in
theorem tame_snd {Ω' : Type*} {m : I → Ω' → Ω'} {f : Ω' → ℝ} (hf : (second R m).Tame f) :
    (couple R m).Tame fun p ↦ f p.2 := by
  rintro ⟨y, z⟩
  obtain ⟨C, B, hC, hB, h1⟩ := hf z
  refine ⟨C, B, hC, hB, fun l ↦ ?_⟩
  rw [run_couple]
  exact h1 l

theorem abs_semi_sub_le {f g H : Ω → ℝ} (hR : R.Nonneg) (hf : R.Tame f) (hg : R.Tame g)
    (hH : R.Tame H) (h : ∀ ω, |f ω - g ω| ≤ H ω) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    |R.semi t f ω - R.semi t g ω| ≤ R.semi t H ω := by
  have h1 : R.semi t f ω ≤ R.semi t (fun y ↦ g y + H y) ω :=
    semi_le_semi hR ht hf (tame_add hg hH) (fun y ↦ by linarith [(abs_le.1 (h y)).2]) ω
  have h2 : R.semi t g ω ≤ R.semi t (fun y ↦ f y + H y) ω :=
    semi_le_semi hR ht hg (tame_add hf hH) (fun y ↦ by linarith [(abs_le.1 (h y)).1]) ω
  rw [semi_add_fun hg hH] at h1
  rw [semi_add_fun hf hH] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Shown

/-! ### Bad sites -/

/-- The weight `2 ^ (-|y - x|)`. -/
noncomputable def nearWeight (x y : ℤ) : ℝ :=
  (1 / 2) ^ (y - x).natAbs

/-- `1` if `y` is a bad site: it is not inside the window, or the two heights at `y` differ. -/
noncomputable def bad (M : ℕ) (h g : ℤ → ℤ) (y : ℤ) : ℝ :=
  if -(M : ℤ) < y ∧ y < M ∧ h y = g y then 0 else 1

/-- The sum of the weights of the bad sites from `-M` to `M`. -/
noncomputable def badSum (M : ℕ) (x : ℤ) (h g : ℤ → ℤ) : ℝ :=
  ∑ y ∈ Icc (-(M : ℤ)) M, nearWeight x y * bad M h g y

theorem nearWeight_nonneg (x y : ℤ) : 0 ≤ nearWeight x y := by
  unfold nearWeight
  positivity

theorem nearWeight_self (x : ℤ) : nearWeight x x = 1 := by
  rw [nearWeight, sub_self, Int.natAbs_zero, pow_zero]

theorem nearWeight_le {x y z : ℤ} (h : (z - x).natAbs ≤ (y - x).natAbs + 1) :
    nearWeight x y ≤ 2 * nearWeight x z := by
  have h1 : ((1 : ℝ) / 2) ^ ((y - x).natAbs + 1) ≤ (1 / 2) ^ (z - x).natAbs :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  rw [pow_succ] at h1
  unfold nearWeight
  linarith

theorem bad_nonneg (M : ℕ) (h g : ℤ → ℤ) (y : ℤ) : 0 ≤ bad M h g y := by
  unfold bad
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem bad_le_one (M : ℕ) (h g : ℤ → ℤ) (y : ℤ) : bad M h g y ≤ 1 := by
  unfold bad
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem bad_cases (M : ℕ) (h g : ℤ → ℤ) (y : ℤ) : h y = g y ∨ bad M h g y = 1 := by
  by_cases e : h y = g y
  · exact Or.inl e
  · exact Or.inr (if_neg fun e' ↦ e e'.2.2)

theorem bad_congr {h g h' g' : ℤ → ℤ} {y : ℤ} (e1 : -(M : ℤ) < y → y < M → h' y = h y)
    (e2 : g' y = g y) : bad M h' g' y = bad M h g y :=
  if_congr (and_congr_right fun a1 ↦ and_congr_right fun a2 ↦ by rw [e1 a1 a2, e2]) rfl rfl

theorem badSum_nonneg (M : ℕ) (x : ℤ) (h g : ℤ → ℤ) : 0 ≤ badSum M x h g :=
  sum_nonneg fun y _ ↦ mul_nonneg (nearWeight_nonneg x y) (bad_nonneg M h g y)

theorem badSum_le (M : ℕ) (x : ℤ) (h g : ℤ → ℤ) :
    badSum M x h g ≤ ∑ y ∈ Icc (-(M : ℤ)) M, nearWeight x y :=
  sum_le_sum fun y _ ↦ mul_le_of_le_one_right (nearWeight_nonneg x y) (bad_le_one M h g y)

theorem one_le_badSum {x : ℤ} (hx : -(M : ℤ) < x ∧ x < M) {h g : ℤ → ℤ} (hne : h x ≠ g x) :
    1 ≤ badSum M x h g := by
  have h1 : nearWeight x x * bad M h g x ≤ badSum M x h g :=
    single_le_sum (f := fun y ↦ nearWeight x y * bad M h g y)
      (fun y _ ↦ mul_nonneg (nearWeight_nonneg x y) (bad_nonneg M h g y))
      (mem_Icc.2 ⟨hx.1.le, hx.2.le⟩)
  rwa [nearWeight_self, one_mul, (bad_cases M h g x).resolve_left hne] at h1

/-- If the heights inside the window agree, then only the two ends are bad. -/
theorem badSum_start (x : ℤ) {h g : ℤ → ℤ} (e : ∀ y : ℤ, -(M : ℤ) < y → y < M → h y = g y) :
    badSum M x h g ≤ 2 * (1 / 2) ^ (M - x.natAbs) := by
  have h1 : ∑ y ∈ ({-(M : ℤ), (M : ℤ)} : Finset ℤ), nearWeight x y * bad M h g y =
      badSum M x h g := by
    refine sum_subset (fun y hy ↦ ?_) fun y hy hy' ↦ ?_
    · rw [mem_insert, mem_singleton] at hy
      exact mem_Icc.2 (by omega)
    · rw [mem_insert, mem_singleton] at hy'
      have h2 := mem_Icc.1 hy
      have h3 : -(M : ℤ) < y ∧ y < M := by omega
      have h4 : bad M h g y = 0 := if_pos ⟨h3.1, h3.2, e y h3.1 h3.2⟩
      rw [h4, mul_zero]
  have h2 : ∀ y ∈ ({-(M : ℤ), (M : ℤ)} : Finset ℤ),
      nearWeight x y * bad M h g y ≤ (1 / 2) ^ (M - x.natAbs) := by
    intro y hy
    rw [mem_insert, mem_singleton] at hy
    refine (mul_le_of_le_one_right (nearWeight_nonneg x y) (bad_le_one M h g y)).trans ?_
    change (1 / 2 : ℝ) ^ (y - x).natAbs ≤ _
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [← h1]
  refine (sum_le_card_nsmul _ _ _ h2).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_two

/-- What a clock of the window does to the bad sites. -/
theorem badSum_move (k : Inner M ⊕ Inner M) (x : ℤ) {h h' : ℤ → ℤ} (g : ℤ → ℤ)
    (e : ∀ y : ℤ, -(M : ℤ) < y → y < M → h' y = (window M c).move k h y) :
    badSum M x h' ((window M c).move k g) ≤ badSum M x h g +
      nearWeight x (spot k) * (bad M h g (spot k + -1) + bad M h g (spot k + 1)) := by
  have hs := spot_mem k
  have h1 : bad M h' ((window M c).move k g) (spot k) ≤
      bad M h g (spot k) + (bad M h g (spot k + -1) + bad M h g (spot k + 1)) := by
    have n0 := bad_nonneg M h g (spot k)
    have n1 := bad_nonneg M h g (spot k + -1)
    have n2 := bad_nonneg M h g (spot k + 1)
    have n3 := bad_le_one M h' ((window M c).move k g) (spot k)
    rcases bad_cases M h g (spot k) with a0 | a0
    · rcases bad_cases M h g (spot k + -1) with a1 | a1
      · rcases bad_cases M h g (spot k + 1) with a2 | a2
        · have h2 : bad M h' ((window M c).move k g) (spot k) = 0 := by
            refine if_pos ⟨hs.1, hs.2, ?_⟩
            have a3 : h (spot k - 1) = g (spot k - 1) := by
              rw [sub_eq_add_neg]
              exact a1
            rw [e _ hs.1 hs.2]
            exact window_congr k a0 a3 a2
          linarith
        · linarith
      · linarith
    · linarith
  have h3 : badSum M x h' ((window M c).move k g) ≤
      ∑ y ∈ Icc (-(M : ℤ)) M, (nearWeight x y * bad M h g y + if y = spot k then
        nearWeight x (spot k) * (bad M h g (spot k + -1) + bad M h g (spot k + 1)) else 0) := by
    refine sum_le_sum fun y _ ↦ ?_
    by_cases hy : y = spot k
    · rw [if_pos hy, hy, ← mul_add]
      exact mul_le_mul_of_nonneg_left h1 (nearWeight_nonneg x _)
    · rw [if_neg hy, add_zero]
      exact le_of_eq (congrArg (nearWeight x y * ·)
        (bad_congr (fun a1 a2 ↦ (e y a1 a2).trans (window_ne hy h)) (window_ne hy g)))
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_Icc.2 ⟨hs.1.le, hs.2.le⟩)] at h3
  exact h3

theorem sum_shift_le {F : ℤ → ℝ} (hF : ∀ y, 0 ≤ F y) {a : ℤ} (ha : a = -1 ∨ a = 1) :
    ∑ j ∈ Ioo (-(M : ℤ)) M, F (j + a) ≤ ∑ y ∈ Icc (-(M : ℤ)) M, F y := by
  refine (sum_map (Ioo (-(M : ℤ)) M) (addRightEmbedding a) F).symm.le.trans
    (sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_) fun y _ _ ↦ hF y)
  obtain ⟨j, hj, rfl⟩ := mem_map.1 hy
  have h1 := mem_Ioo.1 hj
  refine mem_Icc.2 ?_
  change -(M : ℤ) ≤ j + a ∧ j + a ≤ M
  omega

/-- The two sums over neighbours are at most four times the whole sum. -/
theorem sum_beside_le (M : ℕ) (x : ℤ) (h g : ℤ → ℤ) :
    ∑ j : Inner M, nearWeight x j * (bad M h g ((j : ℤ) + -1) + bad M h g ((j : ℤ) + 1)) ≤
      4 * badSum M x h g := by
  obtain ⟨F, hF⟩ : ∃ F : ℤ → ℝ, ∀ y, F y = nearWeight x y * bad M h g y := ⟨_, fun _ ↦ rfl⟩
  have hF0 : ∀ y, 0 ≤ F y := fun y ↦ by
    rw [hF]
    exact mul_nonneg (nearWeight_nonneg x y) (bad_nonneg M h g y)
  have h1 : ∀ j : ℤ, nearWeight x j * (bad M h g (j + -1) + bad M h g (j + 1)) ≤
      2 * F (j + -1) + 2 * F (j + 1) := by
    intro j
    rw [hF, hF]
    have h2 := mul_le_mul_of_nonneg_right (nearWeight_le (x := x) (y := j) (z := j + -1) (by omega))
      (bad_nonneg M h g (j + -1))
    have h3 := mul_le_mul_of_nonneg_right (nearWeight_le (x := x) (y := j) (z := j + 1) (by omega))
      (bad_nonneg M h g (j + 1))
    linarith
  have h2 := sum_shift_le (M := M) hF0 (Or.inl rfl)
  have h3 := sum_shift_le (M := M) hF0 (Or.inr rfl)
  have h4 : badSum M x h g = ∑ y ∈ Icc (-(M : ℤ)) M, F y := sum_congr rfl fun y _ ↦ (hF y).symm
  have h5 := (sum_coe_sort (Ioo (-(M : ℤ)) M) fun j ↦
    nearWeight x j * (bad M h g (j + -1) + bad M h g (j + 1))).le.trans
      (sum_le_sum fun j _ ↦ h1 j)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h5
  rw [h4]
  refine h5.trans ?_
  linarith

section Shown

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I} {v : Ω → ℤ → ℤ} {S : Ω → Prop}
  {e : Inner M ⊕ Inner M → I} {x : ℤ}

/-- **The mean weight of the bad sites grows at most exponentially.** -/
theorem semi_badSum_le (h : Shows R v S c M e) (hc : 0 ≤ c) (x : ℤ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω)
    (g : ℤ → ℤ) : (couple R (follow e c)).semi t (fun p ↦ badSum M x (v p.1) p.2) (ω, g) ≤
      Real.exp (4 * (1 + 2 * c) * t) * badSum M x (v ω) g := by
  refine semi_le_exp (R := couple R (follow e c)) (f := fun p ↦ badSum M x (v p.1) p.2) h.nonneg
    (tame_of_bounded (M := ∑ y ∈ Icc (-(M : ℤ)) M, nearWeight x y) fun p ↦ ?_) (fun l ↦ ?_) ht
  · rw [abs_of_nonneg (badSum_nonneg M x _ _)]
    exact badSum_le M x _ _
  obtain ⟨⟨ω', g'⟩, hp⟩ : ∃ p, p = (couple R (follow e c)).run (ω, g) l := ⟨_, rfl⟩
  rw [← hp]
  change ∑ i, R.rate i * (badSum M x (v (R.move i ω')) (follow e c i g') - badSum M x (v ω') g') ≤
    4 * (1 + 2 * c) * badSum M x (v ω') g'
  obtain ⟨B, hB⟩ : ∃ B : ℤ → ℝ, ∀ j, B j =
      nearWeight x j * (bad M (v ω') g' (j + -1) + bad M (v ω') g' (j + 1)) := ⟨_, fun _ ↦ rfl⟩
  have h1 : ∑ i, R.rate i * (badSum M x (v (R.move i ω')) (follow e c i g') -
      badSum M x (v ω') g') = ∑ k, (window M c).rate k *
        (badSum M x (v (R.move (e k) ω')) ((window M c).move k g') - badSum M x (v ω') g') := by
    refine (sum_clocks h.inj fun i hi ↦ ?_).trans (sum_congr rfl fun k _ ↦ ?_)
    · rcases h.far i hi with h3 | h3
      · rw [h3, zero_mul]
      · have h4 : badSum M x (v (R.move i ω')) (follow e c i g') = badSum M x (v ω') g' := by
          rw [follow_far hi]
          exact sum_congr rfl fun y _ ↦ congrArg (nearWeight x y * ·) (bad_congr (h3 ω' y) rfl)
        rw [h4, sub_self, mul_zero]
    · rw [h.rate, follow_near h.inj]
  have h2 : ∑ k, (window M c).rate k * (badSum M x (v (R.move (e k) ω'))
      ((window M c).move k g') - badSum M x (v ω') g') ≤ ∑ k, (window M c).rate k * B (spot k) := by
    refine sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (window_nonneg hc k)
    rw [hB]
    linarith [badSum_move (c := c) k x (h := v ω') (h' := v (R.move (e k) ω')) g' (h.near k ω')]
  have h3 : ∑ k, (window M c).rate k * B (spot k) = (1 + 2 * c) * ∑ j : Inner M, B j := by
    rw [Fintype.sum_sum_type]
    change ∑ j : Inner M, (1 + c) * B j + ∑ j : Inner M, c * B j = _
    rw [← mul_sum, ← mul_sum]
    ring
  have h4 : ∑ j : Inner M, B j ≤ 4 * badSum M x (v ω') g' := by
    have h6 : ∑ j : Inner M, B j = ∑ j : Inner M, nearWeight x j *
        (bad M (v ω') g' ((j : ℤ) + -1) + bad M (v ω') g' ((j : ℤ) + 1)) :=
      sum_congr rfl fun j _ ↦ hB j
    rw [h6]
    exact sum_beside_le M x (v ω') g'
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 + 2 * c)
  rw [h1]
  linarith

theorem mul_le_sq_add {a s δ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hδ : 0 < δ) :
    a * s ≤ δ * s ^ 2 + a ^ 2 / δ := by
  refine le_of_mul_le_mul_left ?_ hδ
  have h0 : δ ≠ 0 := hδ.ne'
  have e : δ * (a ^ 2 / δ) = a ^ 2 := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self h0, mul_one]
  rw [mul_add, e]
  nlinarith [sq_nonneg (δ * s - a), mul_nonneg (mul_nonneg hδ.le ha) hs]

/-- **The rule and the window**, with explicit constants. -/
theorem Shows.close (h : Shows R v S c M e) (hc : 0 ≤ c) (hx : -(M : ℤ) < x ∧ x < M)
    {f : ℤ → ℝ} (hm : Mild f) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hf : ∀ u : ℤ, |f u| ≤ a * Real.exp (β * |(u : ℝ)|)) {t : ℝ} (ht : 0 ≤ t) {δ : ℝ} (hδ : 0 < δ)
    {ω : Ω} {g : ℤ → ℤ} (hω : S ω) (hg : Steps M g)
    (hωg : ∀ y : ℤ, -(M : ℤ) < y → y < M → v ω y = g y) :
    |R.semi t (fun ω ↦ f (v ω x)) ω - (window M c).semi t (fun g ↦ f (g x)) g| ≤
      δ * (2 * (Real.exp ((1 + 2 * c) * Real.exp (2 * (2 * β)) * t) *
        Real.exp (2 * β * |(v ω x : ℝ)|))) +
      2 * a ^ 2 / δ * (Real.exp (4 * (1 + 2 * c) * t) * (2 * (1 / 2) ^ (M - x.natAbs))) := by
  obtain ⟨E, hE⟩ : ∃ E : ℤ → ℝ, ∀ u, E u = Real.exp (2 * β * |(u : ℝ)|) := ⟨_, fun _ ↦ rfl⟩
  have hβ' : 0 ≤ 2 * β := by linarith
  have hEm : Mild E := ⟨1, 2 * β, zero_le_one, fun _ _ _ h1 h2 ↦ by
    rw [hE, Real.abs_exp, one_mul]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hβ')
    exact_mod_cast abs_le.2 ⟨h1, h2⟩⟩
  have hE0 : ∀ u, 0 ≤ E u := fun _ ↦ by
    rw [hE]
    exact (Real.exp_pos _).le
  have hfE : ∀ u, |f u| ≤ δ * E u + a ^ 2 / δ := fun u ↦ by
    have h1 : E u = Real.exp (β * |(u : ℝ)|) ^ 2 := by
      rw [hE, sq, ← Real.exp_add]
      refine congrArg Real.exp ?_
      ring
    rw [h1]
    exact (hf u).trans (mul_le_sq_add ha (Real.exp_pos _).le hδ)
  obtain ⟨C, hC⟩ : ∃ C : Rings (Ω × (ℤ → ℤ)) I, C = couple R (follow e c) := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : Ω × (ℤ → ℤ) → ℝ, E₁ = fun p ↦ E (v p.1 x) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : Ω × (ℤ → ℤ) → ℝ, E₂ = fun p ↦ E (p.2 x) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Ω × (ℤ → ℤ) → ℝ, A = fun p ↦ badSum M x (v p.1) p.2 := ⟨_, rfl⟩
  have hK : 0 ≤ 2 * a ^ 2 / δ := by positivity
  -- all these functions are tame
  have t1 : C.Tame E₁ := by
    rw [hC, hE₁]
    exact tame_fst (f := fun ω ↦ E (v ω x)) (h.tame x hx.1 hx.2 E hEm)
  have t2 : C.Tame E₂ := by
    rw [hC, hE₂]
    exact tame_snd (f := fun g : ℤ → ℤ ↦ E (g x)) (tame_second h hx hEm)
  have t3 : C.Tame A := by
    refine tame_of_bounded (M := ∑ y ∈ Icc (-(M : ℤ)) M, nearWeight x y) fun p ↦ ?_
    rw [hA, abs_of_nonneg (badSum_nonneg M x _ _)]
    exact badSum_le M x _ _
  have t4 : C.Tame fun p ↦ f (v p.1 x) := by
    rw [hC]
    exact tame_fst (f := fun ω ↦ f (v ω x)) (h.tame x hx.1 hx.2 f hm)
  have t5 : C.Tame fun p ↦ f (p.2 x) := by
    rw [hC]
    exact tame_snd (f := fun g : ℤ → ℤ ↦ f (g x)) (tame_second h hx hm)
  have t6 := tame_mul_left (tame_add t1 t2) δ
  have t7 := tame_mul_left t3 (2 * a ^ 2 / δ)
  -- the difference is paid by the bad sites and by the large heights
  have h1 : ∀ p : Ω × (ℤ → ℤ), |f (v p.1 x) - f (p.2 x)| ≤
      δ * (E₁ p + E₂ p) + 2 * a ^ 2 / δ * A p := by
    intro p
    have b1 := hE0 (v p.1 x)
    have b2 := hE0 (p.2 x)
    rw [hE₁, hE₂, hA]
    change |f (v p.1 x) - f (p.2 x)| ≤
      δ * (E (v p.1 x) + E (p.2 x)) + 2 * a ^ 2 / δ * badSum M x (v p.1) p.2
    by_cases hp : v p.1 x = p.2 x
    · rw [hp, sub_self, abs_zero]
      exact add_nonneg (mul_nonneg hδ.le (add_nonneg b2 b2)) (mul_nonneg hK (badSum_nonneg M x _ _))
    · have b3 := mul_le_mul_of_nonneg_left (one_le_badSum hx hp) hK
      have b4 := hfE (v p.1 x)
      have b5 := hfE (p.2 x)
      have b6 : 2 * a ^ 2 / δ = a ^ 2 / δ + a ^ 2 / δ := by ring
      have b7 := Rings.abs_sub_le_add (f (v p.1 x)) (f (p.2 x))
      calc |f (v p.1 x) - f (p.2 x)|
          ≤ δ * (E (v p.1 x) + E (p.2 x)) + 2 * a ^ 2 / δ * 1 := by
            rw [mul_one, b6]
            linarith
        _ ≤ _ := by linarith
  have hCn : C.Nonneg := by
    rw [hC]
    exact h.nonneg
  have h2 := abs_semi_sub_le hCn t4 t5 (tame_add t6 t7) h1 ht (ω, g)
  have h3 : C.semi t (fun p ↦ δ * (E₁ p + E₂ p) + 2 * a ^ 2 / δ * A p) (ω, g) =
      δ * (C.semi t E₁ (ω, g) + C.semi t E₂ (ω, g)) + 2 * a ^ 2 / δ * C.semi t A (ω, g) := by
    rw [semi_add_fun t6 t7, semi_mul_left, semi_mul_left, semi_add_fun t1 t2]
  rw [h3] at h2
  -- the three means
  have m1 : C.semi t E₁ (ω, g) ≤
      Real.exp ((1 + 2 * c) * Real.exp (2 * (2 * β)) * t) * E (v ω x) := by
    rw [hC, hE₁, semi_couple_fst R (follow e c) t (fun ω ↦ E (v ω x)) ω g]
    exact h.semi_exp_le hc hx hβ' hE hEm ht hω
  have m2 : C.semi t E₂ (ω, g) ≤
      Real.exp ((1 + 2 * c) * Real.exp (2 * (2 * β)) * t) * E (v ω x) := by
    rw [hC, hE₂, semi_couple_snd R (follow e c) t (fun g ↦ E (g x)) ω g, semi_second h hx hEm,
      hωg x hx.1 hx.2]
    exact (shows_window hc).semi_exp_le hc hx hβ' hE hEm ht hg
  have m3 : C.semi t A (ω, g) ≤
      Real.exp (4 * (1 + 2 * c) * t) * (2 * (1 / 2) ^ (M - x.natAbs)) := by
    rw [hC, hA]
    exact (semi_badSum_le h hc x ht ω g).trans
      (mul_le_mul_of_nonneg_left (badSum_start x hωg) (Real.exp_pos _).le)
  have e1 : C.semi t (fun p ↦ f (v p.1 x)) (ω, g) = R.semi t (fun ω ↦ f (v ω x)) ω := by
    rw [hC]
    exact semi_couple_fst R (follow e c) t (fun ω ↦ f (v ω x)) ω g
  have e2 : C.semi t (fun p ↦ f (p.2 x)) (ω, g) = (window M c).semi t (fun g ↦ f (g x)) g := by
    rw [hC]
    exact (semi_couple_snd R (follow e c) t (fun g ↦ f (g x)) ω g).trans (semi_second h hx hm t g)
  rw [e1, e2] at h2
  rw [hE] at m1 m2
  have n1 := mul_le_mul_of_nonneg_left (add_le_add m1 m2) hδ.le
  have n2 := mul_le_mul_of_nonneg_left m3 hK
  linarith

end Shown

/-- The window of size `M` decides, up to `ε`, the mean of `f (h x)` after the time `t`, for every
rule that shows it and every start with `|h x| ≤ A`. -/
def Settles (M : ℕ) (f : ℤ → ℝ) (c t : ℝ) (x : ℤ) (A ε : ℝ) : Prop :=
  (-(M : ℤ) < x ∧ x < M) ∧
    ∀ ⦃Ω I : Type⦄ [Fintype I] ⦃R : Rings Ω I⦄ ⦃v : Ω → ℤ → ℤ⦄ ⦃S : Ω → Prop⦄
      ⦃e : Inner M ⊕ Inner M → I⦄, Shows R v S c M e → ∀ ⦃ω : Ω⦄ ⦃g : ℤ → ℤ⦄, S ω → Steps M g →
        (∀ y : ℤ, -(M : ℤ) < y → y < M → v ω y = g y) → |(v ω x : ℝ)| ≤ A →
        |R.semi t (fun ω ↦ f (v ω x)) ω - (window M c).semi t (fun g ↦ f (g x)) g| ≤ ε

/-- The growth of a mild function, in one formula. -/
theorem exists_growth {f : ℤ → ℝ} (hf : Mild f) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ u : ℤ, |f u| ≤ a * Real.exp (b * |(u : ℝ)|) := by
  obtain ⟨a, b, ha, h1⟩ := hf
  refine ⟨a, |b|, ha, abs_nonneg b, fun u ↦ ?_⟩
  have h3 := h1 u |u| (abs_nonneg _) (neg_abs_le _) (le_abs_self _)
  refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ha)
  rw [Int.cast_abs]
  exact mul_le_mul_of_nonneg_right (le_abs_self b) (abs_nonneg _)

theorem mild_of_growth {f : ℤ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ u : ℤ, |f u| ≤ a * Real.exp (b * |(u : ℝ)|)) : Mild f := by
  refine ⟨a, b, ha, fun u K _ h1 h2 ↦ (h u).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hb)) ha
  exact_mod_cast abs_le.2 ⟨h1, h2⟩

/-- **All rules that show a large window have the same means**, up to `ε`.  One window serves for
all times up to `t` and for all functions that grow with the same constants, and it can be taken as
large as one likes. -/
theorem exists_window_upto {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) (hc : 0 ≤ c)
    (x : ℤ) (A : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, m ≤ M ∧ ∀ s, 0 ≤ s → s ≤ t →
      ∀ f : ℤ → ℝ, (∀ u : ℤ, |f u| ≤ a * Real.exp (b * |(u : ℝ)|)) → Settles M f c s x A ε := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.exp ((1 + 2 * c) * Real.exp (2 * (2 * b)) * t) *
      Real.exp (2 * b * A) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQ]
    positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (4 * Q) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hδQ : δ * (2 * Q) = ε / 2 := by
    have h3 : ε / (4 * Q) * (2 * Q) = ε / 2 * (Q / Q) := by ring
    rw [hδ, h3, div_self hQ0.ne', mul_one]
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * a ^ 2 / δ * (Real.exp (4 * (1 + 2 * c) * t) * 2) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * (P + 1)) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hn' : P * (1 / 2) ^ n ≤ ε / 2 := by
    have h3 := (lt_div_iff₀ (by positivity : 0 < 2 * (P + 1))).1 hn
    have h4 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    linarith
  refine ⟨n + x.natAbs + 1 + m, by omega, fun s hs hst f hf ↦ ⟨by omega, ?_⟩⟩
  intro Ω I _ R v S e h ω g hω hg hωg hA
  refine (h.close hc (by omega) (mild_of_growth ha hb hf) ha hb hf hs hδ0 hω hg hωg).trans ?_
  have h3 : Real.exp ((1 + 2 * c) * Real.exp (2 * (2 * b)) * s) *
      Real.exp (2 * b * |(v ω x : ℝ)|) ≤ Q := by
    rw [hQ]
    have k1 : 0 ≤ (1 + 2 * c) * Real.exp (2 * (2 * b)) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hst k1))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hA (by linarith))) (Real.exp_pos _).le
      (Real.exp_pos _).le
  have h4 : ((1 : ℝ) / 2) ^ (n + x.natAbs + 1 + m - x.natAbs) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ δ * 2)
  have h6 := mul_le_mul_of_nonneg_left h4 hP0
  have h7 : 2 * a ^ 2 / δ * (Real.exp (4 * (1 + 2 * c) * s) *
      (2 * (1 / 2) ^ (n + x.natAbs + 1 + m - x.natAbs))) ≤
        P * (1 / 2) ^ (n + x.natAbs + 1 + m - x.natAbs) := by
    have k1 : Real.exp (4 * (1 + 2 * c) * s) ≤ Real.exp (4 * (1 + 2 * c) * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hst (by linarith))
    have k2 : 0 ≤ 2 * a ^ 2 / δ * (2 * (1 / 2) ^ (n + x.natAbs + 1 + m - x.natAbs)) := by
      positivity
    have k3 := mul_le_mul_of_nonneg_left k1 k2
    rw [hP]
    linarith
  linarith

/-- The same for one time. -/
theorem exists_window {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (x : ℤ) (A : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, m ≤ M ∧
      ∀ f : ℤ → ℝ, (∀ u : ℤ, |f u| ≤ a * Real.exp (b * |(u : ℝ)|)) → Settles M f c t x A ε := by
  obtain ⟨M, h1, h2⟩ := exists_window_upto ha hb t hc x A m hε
  exact ⟨M, h1, h2 t ht le_rfl⟩

end FiniteRangeExclusion.Growth.Exact
