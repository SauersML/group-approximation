/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.Valley

/-!
# The influence of a site forwards and backwards in time is negatively correlated

The surface is a closed path: heights on the integers modulo `N` with steps `1` and `-1`.  Fix a
site `y` whose neighbours have the same height, and give them the height `0`.  The other heights
form a path between two fixed ends, an *arc*.  The arcs are finitely many, and the minimum and the
maximum of two arcs are arcs.  So the four functions theorem applies (`harris`; T. E. Harris 1960,
C. M. Fortuin, P. W. Kasteleyn, J. Ginibre 1971): over all arcs an increasing and a decreasing
function are negatively correlated.

Let `resp y u a` be the change of `u` if `y` changes from a minimum to a maximum.

* `resp_mono`: if `u` satisfies `Valley c`, this grows with the arc.  It is enough to look at one
  raised site at a time (`mono_of_raise`).
* `resp_opp_anti`: for the surface upside down it falls.  Backwards in time, that is for the adjoint
  process, minima rise at rate `c` and maxima fall at rate `1 + c`.  This is the process forwards in
  time for the surface upside down, hence the title.
* `sum_resp_mul_le`: so the mean of the product of the two is at most the product of the means.
-/

@[expose] public section

set_option autoImplicit false

open Finset Function
open scoped FinsetFamily

namespace FiniteRangeExclusion.Growth.Exact

/-! ### An increasing and a decreasing function -/

/-- On a finite set that is closed under minimum and maximum, an increasing and a decreasing
function are negatively correlated. -/
theorem harris {α : Type*} [DistribLattice α] [DecidableEq α] {P : Finset α}
    (hi : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P) (hs : ∀ a ∈ P, ∀ b ∈ P, a ⊔ b ∈ P) {f g : α → ℝ}
    (hf : ∀ a ∈ P, ∀ b ∈ P, a ≤ b → f b ≤ f a) (hg : ∀ a ∈ P, ∀ b ∈ P, a ≤ b → g a ≤ g b) :
    (#P : ℝ) * ∑ a ∈ P, f a * g a ≤ (∑ a ∈ P, f a) * ∑ a ∈ P, g a := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ a ∈ P, f a ≤ M := ⟨∑ a ∈ P, |f a|, fun a ha ↦ (le_abs_self _).trans
    (single_le_sum (f := fun a ↦ |f a|) (fun _ _ ↦ abs_nonneg _) ha)⟩
  obtain ⟨m, hm⟩ : ∃ m, ∀ a ∈ P, m ≤ g a := ⟨-∑ a ∈ P, |g a|, fun a ha ↦
    (neg_le_neg (single_le_sum (f := fun a ↦ |g a|) (fun _ _ ↦ abs_nonneg _) ha)).trans
      (neg_abs_le _)⟩
  -- two increasing nonnegative functions, and the indicator function of `P`
  obtain ⟨F, hF⟩ : ∃ F : α → ℝ, F = fun a ↦ if a ∈ P then M - f a else 0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : α → ℝ, G = fun a ↦ if a ∈ P then g a - m else 0 := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : α → ℝ, χ = fun a ↦ if a ∈ P then 1 else 0 := ⟨_, rfl⟩
  have F1 : ∀ a ∈ P, F a = M - f a := fun a ha ↦ by
    rw [hF]
    exact if_pos ha
  have G1 : ∀ a ∈ P, G a = g a - m := fun a ha ↦ by
    rw [hG]
    exact if_pos ha
  have χ1 : ∀ a ∈ P, χ a = 1 := fun a ha ↦ by
    rw [hχ]
    exact if_pos ha
  have F0 : ∀ a, a ∉ P → F a = 0 := fun a ha ↦ by
    rw [hF]
    exact if_neg ha
  have G0 : ∀ a, a ∉ P → G a = 0 := fun a ha ↦ by
    rw [hG]
    exact if_neg ha
  have Fn : ∀ a, 0 ≤ F a := fun a ↦ by
    by_cases ha : a ∈ P
    · rw [F1 a ha]
      exact sub_nonneg.2 (hM a ha)
    · exact (F0 a ha).ge
  have Gn : ∀ a, 0 ≤ G a := fun a ↦ by
    by_cases ha : a ∈ P
    · rw [G1 a ha]
      exact sub_nonneg.2 (hm a ha)
    · exact (G0 a ha).ge
  have χn : ∀ a, 0 ≤ χ a := fun a ↦ by
    rw [hχ]
    dsimp only
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have h : ∀ a b, F a * G b ≤ χ (a ⊓ b) * (F (a ⊔ b) * G (a ⊔ b)) := by
    intro a b
    by_cases ha : a ∈ P
    · by_cases hb : b ∈ P
      · have hab := hs a ha b hb
        rw [χ1 _ (hi a ha b hb), one_mul]
        refine mul_le_mul ?_ ?_ (Gn b) (Fn _)
        · rw [F1 a ha, F1 _ hab]
          exact sub_le_sub_left (hf a ha _ hab le_sup_left) M
        · rw [G1 b hb, G1 _ hab]
          exact sub_le_sub_right (hg b hb _ hab le_sup_right) m
      · rw [G0 b hb, mul_zero]
        exact mul_nonneg (χn _) (mul_nonneg (Fn _) (Gn _))
    · rw [F0 a ha, zero_mul]
      exact mul_nonneg (χn _) (mul_nonneg (Fn _) (Gn _))
  have k := four_functions_theorem F G χ (fun a ↦ F a * G a) Fn Gn χn
    (fun a ↦ mul_nonneg (Fn a) (Gn a)) h P P
  have k1 : ∑ a ∈ P ⊼ P, χ a ≤ #P := by
    refine (sum_le_sum_of_subset_of_nonneg (infs_subset_iff.2 hi) fun a _ _ ↦ χn a).trans
      (le_of_eq ?_)
    rw [sum_congr rfl χ1, sum_const, nsmul_one]
  have k2 : ∑ a ∈ P ⊻ P, F a * G a ≤ ∑ a ∈ P, F a * G a :=
    sum_le_sum_of_subset_of_nonneg (sups_subset_iff.2 hs) fun a _ _ ↦ mul_nonneg (Fn a) (Gn a)
  have k3 := k.trans (mul_le_mul k1 k2 (sum_nonneg fun a _ ↦ mul_nonneg (Fn a) (Gn a))
    (Nat.cast_nonneg _))
  have e1 : ∑ a ∈ P, F a = #P * M - ∑ a ∈ P, f a := by
    rw [sum_congr rfl F1, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have e2 : ∑ a ∈ P, G a = ∑ a ∈ P, g a - #P * m := by
    rw [sum_congr rfl G1, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have e3 : ∑ a ∈ P, F a * G a =
      M * ∑ a ∈ P, g a - #P * (M * m) - ∑ a ∈ P, f a * g a + m * ∑ a ∈ P, f a := by
    have e4 : ∀ a ∈ P, F a * G a = M * g a - M * m - f a * g a + m * f a := fun a ha ↦ by
      rw [F1 a ha, G1 a ha]
      ring
    rw [sum_congr rfl e4, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum P g M,
      ← mul_sum P f m, sum_const, nsmul_eq_mul]
  rw [e1, e2, e3] at k3
  linarith

/-! ### Arcs -/

section Arcs

variable {N : ℕ} {y z : ZMod N} {a b : ZMod N → ℤ}

/-- A closed path: heights on the ring with steps `1` and `-1`. -/
def IsLoop (h : ZMod N → ℤ) : Prop :=
  ∀ x, h (x + 1) = h x + 1 ∨ h (x + 1) = h x - 1

theorem IsLoop.step_left (ha : IsLoop a) (x : ZMod N) :
    a (x - 1) = a x + 1 ∨ a (x - 1) = a x - 1 := by
  have h := ha (x - 1)
  rw [sub_add_cancel] at h
  omega

theorem IsLoop.walk (ha : IsLoop a) (y : ZMod N) (n : ℕ) :
    a (y + n) ≤ a y + n ∧ a y - n ≤ a (y + n) ∧ (a (y + n) - a y - n) % 2 = 0 := by
  induction n with
  | zero =>
    have e : y + ((0 : ℕ) : ZMod N) = y := by rw [Nat.cast_zero, add_zero]
    rw [e]
    omega
  | succ n ih =>
    have h := ha (y + n)
    have e : y + ((n + 1 : ℕ) : ZMod N) = y + n + 1 := by push_cast; ring
    rw [e]
    omega

/-- A closed path with a maximum of height `1` at `y`, so with the height `0` at the two neighbours
of `y`. -/
structure IsArc (y : ZMod N) (h : ZMod N → ℤ) : Prop where
  step : IsLoop h
  top : h y = 1
  left : h (y - 1) = 0
  right : h (y + 1) = 0

theorem exists_walk [NeZero N] (x y : ZMod N) : ∃ n : ℕ, n < N ∧ y + (n : ZMod N) = x :=
  ⟨(x - y).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩

theorem IsArc.parity [NeZero N] (ha : IsArc y a) (hb : IsArc y b) (x : ZMod N) :
    (a x - b x) % 2 = 0 := by
  obtain ⟨n, -, rfl⟩ := exists_walk x y
  have h1 := (ha.step.walk y n).2.2
  have h2 := (hb.step.walk y n).2.2
  have h3 := ha.top.trans hb.top.symm
  omega

/-- Closed paths with a given height at one site are finitely many. -/
theorem finite_loops [NeZero N] (y : ZMod N) (v : ℤ) :
    {h : ZMod N → ℤ | IsLoop h ∧ h y = v}.Finite := by
  refine (Set.finite_Icc (fun _ : ZMod N ↦ v - N) fun _ ↦ v + N).subset fun h hh ↦ ?_
  have key : ∀ x, v - N ≤ h x ∧ h x ≤ v + N := fun x ↦ by
    obtain ⟨n, hn, rfl⟩ := exists_walk x y
    have h1 := IsLoop.walk hh.1 y n
    rw [hh.2] at h1
    omega
  exact Set.mem_Icc.2 ⟨fun x ↦ (key x).1, fun x ↦ (key x).2⟩

theorem finite_arcs [NeZero N] (y : ZMod N) : {h : ZMod N → ℤ | IsArc y h}.Finite :=
  (finite_loops y 1).subset fun _ hh ↦ ⟨IsArc.step hh, IsArc.top hh⟩

/-- All arcs at `y`. -/
noncomputable def arcs [NeZero N] (y : ZMod N) : Finset (ZMod N → ℤ) :=
  (finite_arcs y).toFinset

theorem mem_arcs [NeZero N] : a ∈ arcs y ↔ IsArc y a :=
  Set.Finite.mem_toFinset _

theorem IsArc.inf [NeZero N] (ha : IsArc y a) (hb : IsArc y b) : IsArc y (a ⊓ b) where
  step x := by
    have h1 := ha.step x
    have h2 := hb.step x
    have h3 := ha.parity hb x
    change min (a (x + 1)) (b (x + 1)) = min (a x) (b x) + 1 ∨
      min (a (x + 1)) (b (x + 1)) = min (a x) (b x) - 1
    omega
  top := by
    change min (a y) (b y) = 1
    rw [ha.top, hb.top, min_self]
  left := by
    change min (a (y - 1)) (b (y - 1)) = 0
    rw [ha.left, hb.left, min_self]
  right := by
    change min (a (y + 1)) (b (y + 1)) = 0
    rw [ha.right, hb.right, min_self]

theorem IsArc.sup [NeZero N] (ha : IsArc y a) (hb : IsArc y b) : IsArc y (a ⊔ b) where
  step x := by
    have h1 := ha.step x
    have h2 := hb.step x
    have h3 := ha.parity hb x
    change max (a (x + 1)) (b (x + 1)) = max (a x) (b x) + 1 ∨
      max (a (x + 1)) (b (x + 1)) = max (a x) (b x) - 1
    omega
  top := by
    change max (a y) (b y) = 1
    rw [ha.top, hb.top, max_self]
  left := by
    change max (a (y - 1)) (b (y - 1)) = 0
    rw [ha.left, hb.left, max_self]
  right := by
    change max (a (y + 1)) (b (y + 1)) = 0
    rw [ha.right, hb.right, max_self]

/-! ### One raised site at a time -/

/-- `z` is a site of the arc `a` at which it can be raised: not `y` and not next to `y`, and between
two higher neighbours. -/
structure CanRise (y z : ZMod N) (a : ZMod N → ℤ) : Prop where
  ne : z ≠ y
  ne_left : z ≠ y - 1
  ne_right : z ≠ y + 1
  left : a (z - 1) = a z + 1
  right : a (z + 1) = a z + 1

theorem IsArc.raise (ha : IsArc y a) (hz : CanRise y z a) : IsArc y (update a z (a z + 2)) where
  step x := by
    have h := ha.step x
    by_cases h1 : x = z
    · have h2 : z + 1 ≠ z := fun e ↦ by
        have h3 := hz.right
        rw [e] at h3
        omega
      rw [h1, update_of_ne h2, update_self, hz.right]
      omega
    · rw [update_of_ne h1]
      by_cases h2 : x + 1 = z
      · have h3 := hz.left
        rw [← h2, add_sub_cancel_right] at h3
        rw [← h2, update_self]
        omega
      · rw [update_of_ne h2]
        exact h
  top := by rw [update_of_ne hz.ne.symm, ha.top]
  left := by rw [update_of_ne hz.ne_left.symm, ha.left]
  right := by rw [update_of_ne hz.ne_right.symm, ha.right]

/-- Below a higher arc there is a site that can be raised: a lowest one among those at which the
arcs differ. -/
theorem IsArc.exists_canRise [NeZero N] (ha : IsArc y a) (hb : IsArc y b) (hab : a ≤ b)
    (hne : a ≠ b) : ∃ z, CanRise y z a ∧ a z + 2 ≤ b z := by
  have h0 : ({z | a z < b z} : Finset (ZMod N)).Nonempty := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hne
    exact ⟨z, mem_filter.2 ⟨mem_univ z, lt_of_le_of_ne (hab z) hz⟩⟩
  obtain ⟨z, hz, hmin⟩ := exists_min_image _ a h0
  have h1 : a z < b z := (mem_filter.1 hz).2
  have h2 := ha.parity hb z
  have h3 : ∀ w, a w < a z → a w = b w := fun w hw ↦ by
    by_contra h4
    have h5 := hmin w (mem_filter.2 ⟨mem_univ w, lt_of_le_of_ne (hab w) h4⟩)
    omega
  have h4 : ∀ w, a w = b w → z ≠ w := fun w hw e ↦ by
    rw [← e] at hw
    omega
  have r1 := ha.step z
  have r2 := hb.step z
  have r3 := h3 (z + 1)
  have l1 := ha.step.step_left z
  have l2 := hb.step.step_left z
  have l3 := h3 (z - 1)
  exact ⟨z, ⟨h4 y (ha.top.trans hb.top.symm), h4 (y - 1) (ha.left.trans hb.left.symm),
    h4 (y + 1) (ha.right.trans hb.right.symm), by omega, by omega⟩, by omega⟩

/-- A function that grows whenever one site is raised is increasing. -/
theorem mono_of_raise [NeZero N] {g : (ZMod N → ℤ) → ℝ}
    (hg : ∀ a z, IsArc y a → CanRise y z a → g a ≤ g (update a z (a z + 2))) (hb : IsArc y b) :
    ∀ a, IsArc y a → a ≤ b → g a ≤ g b := by
  have key : ∀ (n : ℕ) (a : ZMod N → ℤ), IsArc y a → a ≤ b → ∑ x, (b x - a x) ≤ n →
      g a ≤ g b := by
    intro n
    induction n with
    | zero =>
      intro a ha hab hn
      by_cases e : a = b
      · rw [e]
      · obtain ⟨z, -, hz⟩ := ha.exists_canRise hb hab e
        have h1 : 0 < ∑ x, (b x - a x) :=
          sum_pos' (fun x _ ↦ sub_nonneg.2 (hab x)) ⟨z, mem_univ z, by omega⟩
        rw [Nat.cast_zero] at hn
        omega
    | succ n ih =>
      intro a ha hab hn
      by_cases e : a = b
      · rw [e]
      · obtain ⟨z, hz, h2⟩ := ha.exists_canRise hb hab e
        have h3 : update a z (a z + 2) ≤ b := fun x ↦ by
          by_cases hx : x = z
          · rw [hx, update_self]
            exact h2
          · rw [update_of_ne hx]
            exact hab x
        have h4 : ∑ x, (b x - update a z (a z + 2) x) < ∑ x, (b x - a x) := by
          refine sum_lt_sum (fun x _ ↦ ?_) ⟨z, mem_univ z, ?_⟩
          · by_cases hx : x = z
            · rw [hx, update_self]
              omega
            · rw [update_of_ne hx]
          · rw [update_self]
            omega
        exact (hg a z ha hz).trans (ih _ (ha.raise hz) h3 (by omega))
  intro a ha hab
  refine key (∑ x, (b x - a x)).toNat a ha hab ?_
  rw [Int.toNat_of_nonneg (sum_nonneg fun x _ ↦ sub_nonneg.2 (hab x))]

/-! ### The influence of the site `y` -/

/-- The change of `u` if `y`, between two neighbours of height `0`, becomes a maximum instead of a
minimum. -/
def resp (y : ZMod N) (u : (ZMod N → ℤ) → ℝ) (a : ZMod N → ℤ) : ℝ :=
  u (update a y 1) - u (update a y (-1))

variable {c : ℝ} {u u' : (ZMod N → ℤ) → ℝ}

/-- Two states of another site `z` that differ by two. -/
theorem Valley.resp_le (hu : Valley c u) (h0 : z ≠ y) (h1 : z ≠ y - 1) (h2 : z ≠ y + 1) {h : ℤ}
    (e1 : a (y - 1) = 0) (e2 : a (y + 1) = 0) (e3 : a (z - 1) = h) (e4 : a (z + 1) = h) :
    resp y u (update a z (h - 1)) ≤ resp y u (update a z (h + 1)) := by
  have k := hu.mixed_nonneg h0 h2 (fun e ↦ h1 (by rw [e]; ring)) e1 e2 e3 e4
  unfold mixed at k
  unfold resp
  rw [upd_comm h0 (h - 1) 1 a, upd_comm h0 (h - 1) (-1) a, upd_comm h0 (h + 1) 1 a,
    upd_comm h0 (h + 1) (-1) a]
  rw [zero_add, zero_sub] at k
  linarith

theorem Valley.resp_mono [NeZero N] (hu : Valley c u) (hb : IsArc y b) (ha : IsArc y a)
    (hab : a ≤ b) : resp y u a ≤ resp y u b := by
  refine mono_of_raise (fun a z ha hz ↦ ?_) hb a ha hab
  have k := hu.resp_le hz.ne hz.ne_left hz.ne_right ha.left ha.right hz.left hz.right
  rwa [upd_same (f := a) (s := z) (v := a z + 1 - 1) (by ring),
    show a z + 1 + 1 = a z + 2 by ring] at k

theorem Valley.resp_opp_anti [NeZero N] (hu : Valley c u) (hb : IsArc y b) (ha : IsArc y a)
    (hab : a ≤ b) : resp y u (fun x ↦ -b x) ≤ resp y u fun x ↦ -a x := by
  have key : ∀ (a : ZMod N → ℤ) (z : ZMod N), IsArc y a → CanRise y z a →
      -resp y u (fun x ↦ -a x) ≤ -resp y u fun x ↦ -update a z (a z + 2) x := by
    intro a z ha hz
    have k := hu.resp_le (a := fun x ↦ -a x) (h := -(a z + 1)) hz.ne hz.ne_left hz.ne_right
      (show -a (y - 1) = 0 by rw [ha.left, neg_zero])
      (show -a (y + 1) = 0 by rw [ha.right, neg_zero])
      (show -a (z - 1) = -(a z + 1) by rw [hz.left])
      (show -a (z + 1) = -(a z + 1) by rw [hz.right])
    have e1 : update (fun x ↦ -a x) z (-(a z + 1) + 1) = fun x ↦ -a x :=
      upd_same (show -a z = -(a z + 1) + 1 by ring)
    have e2 : update (fun x ↦ -a x) z (-(a z + 1) - 1) = fun x ↦ -update a z (a z + 2) x := by
      funext x
      by_cases hx : x = z
      · rw [hx, update_self, update_self]
        ring
      · rw [update_of_ne hx, update_of_ne hx]
    rw [e1, e2] at k
    exact neg_le_neg k
  exact neg_le_neg_iff.1
    (mono_of_raise (g := fun a ↦ -resp y u fun x ↦ -a x) key hb a ha hab)

/-- **The influence of `y` upside down and its influence are negatively correlated.** -/
theorem sum_resp_mul_le [NeZero N] {c' : ℝ} (hu : Valley c u) (hu' : Valley c' u') (y : ZMod N) :
    (#(arcs y) : ℝ) * ∑ a ∈ arcs y, resp y u (fun x ↦ -a x) * resp y u' a ≤
      (∑ a ∈ arcs y, resp y u fun x ↦ -a x) * ∑ a ∈ arcs y, resp y u' a :=
  harris (f := fun a ↦ resp y u fun x ↦ -a x) (g := resp y u')
    (fun _ ha _ hb ↦ mem_arcs.2 ((mem_arcs.1 ha).inf (mem_arcs.1 hb)))
    (fun _ ha _ hb ↦ mem_arcs.2 ((mem_arcs.1 ha).sup (mem_arcs.1 hb)))
    (fun _ ha _ hb hab ↦ hu.resp_opp_anti (mem_arcs.1 hb) (mem_arcs.1 ha) hab)
    fun _ ha _ hb hab ↦ hu'.resp_mono (mem_arcs.1 hb) (mem_arcs.1 ha) hab

end Arcs

end FiniteRangeExclusion.Growth.Exact
