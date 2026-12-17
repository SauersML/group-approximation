/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.MarkovChain.Contraction
public import ColdIsingPlusStart.MarkovChain.Moves

/-!
# A Poincaré inequality by removing objects one at a time

A state of the system is a finite family of objects, with multiplicities: `n x a` is the number of
objects of kind `a` in the state `x`.  From each state every object may be removed.  Let `μ` be a
probability on the states, and let `r y a` be the rate at which an object of kind `a` has to be
added to `y`, if every object is removed at rate one and `μ` is in detailed balance.

* `variance_le_of_birthDeath`: suppose that an additional object of kind `b` changes the rates `r`
  only little, namely by at most `(1 - κ) * size b` in total, where a change of `r · a` counts
  `size a` times.  Then `κ * variance f` is at most the mean of the sum of `(f x - f y) ^ 2` over
  the objects of `x`, each counted with its multiplicity, where `y` is `x` without the object.
* `variance_le_of_family`: the same for families of finite sets, without multiplicities.

Examples are gases of polymers with a hard core at low density, such as the contours of the Ising
model at low temperature.  The proof lets two copies of the birth and death chain run together and
uses `variance_le_of_contraction`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteMarkov

variable {A : Type*} [DecidableEq A]

theorem cast_add_single {p q : A → ℕ} {a : A} (h : p = q + Pi.single a 1) (c : A) :
    (p c : ℝ) = q c + if c = a then 1 else 0 := by
  rw [h, Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp

variable [Fintype A]

/-! ## The distance of two families -/

/-- The sum of the sizes of the objects in which two families differ. -/
noncomputable def familyDist (size : A → ℝ) (p q : A → ℕ) : ℝ :=
  ∑ a, size a * |(p a : ℝ) - q a|

variable {size : A → ℝ}

omit [DecidableEq A] in
theorem familyDist_comm (p q : A → ℕ) : familyDist size p q = familyDist size q p :=
  sum_congr rfl fun a _ ↦ by rw [abs_sub_comm]

omit [DecidableEq A] in
theorem familyDist_self (p : A → ℕ) : familyDist size p p = 0 :=
  sum_eq_zero fun a _ ↦ by rw [sub_self, abs_zero, mul_zero]

/-- Removing an object that `p` has in excess brings `p` closer to `q`. -/
theorem familyDist_add {p p' q : A → ℕ} {a : A} (h : p = p' + Pi.single a 1) (hq : q a < p a) :
    familyDist size p q = familyDist size p' q + size a := by
  have e : ∀ c, size c * |(p c : ℝ) - q c| =
      size c * |(p' c : ℝ) - q c| + if c = a then size c else 0 := by
    intro c
    have h1 := cast_add_single h c
    by_cases hc : c = a
    · have h2 : (q c : ℝ) + 1 ≤ p c := by
        rw [hc]
        exact_mod_cast hq
      rw [ite_eq_left hc] at h1
      rw [ite_eq_left hc, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), h1]
      ring
    · rw [ite_eq_right hc, add_zero] at h1
      rw [ite_eq_right hc, h1, add_zero]
  rw [familyDist, sum_congr rfl fun c _ ↦ e c, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ a)]
  rfl

theorem familyDist_single {p q : A → ℕ} {a : A} (h : p = q + Pi.single a 1) :
    familyDist size p q = size a := by
  have h1 : q a < p a := by
    rw [h]
    simp
  rw [familyDist_add h h1, familyDist_self, zero_add]

theorem sum_add_single {p q : A → ℕ} {a : A} (h : p = q + Pi.single a 1) :
    ∑ c, p c = ∑ c, q c + 1 := by
  have h1 : ∀ c, p c = q c + if c = a then 1 else 0 := by
    intro c
    rw [h, Pi.add_apply, Pi.single_apply]
  rw [sum_congr rfl fun c _ ↦ h1 c, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ a)]

/-! ## The inequality -/

variable {Ω : Type*} {n : Ω → A → ℕ}

/-- A function that is Lipschitz for the removal of one object is Lipschitz. -/
theorem lipschitz_of_removal (hn : Function.Injective n)
    (hdown : ∀ x a, n x a ≠ 0 → ∃ y, n x = n y + Pi.single a 1) {f : Ω → ℝ} {M : ℝ}
    (hf : ∀ x y a, n x = n y + Pi.single a 1 → f x - f y ≤ M * size a ∧ f y - f x ≤ M * size a)
    (x y : Ω) : f x - f y ≤ M * familyDist size (n x) (n y) := by
  have key : ∀ N : ℕ, ∀ x y, ∑ a, n x a + ∑ a, n y a = N →
      f x - f y ≤ M * familyDist size (n x) (n y) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro x y hN
      by_cases hxy : n x = n y
      · rw [hn hxy, sub_self, familyDist_self, mul_zero]
      · obtain ⟨a, ha⟩ := Function.ne_iff.1 hxy
        rcases Nat.lt_or_gt_of_ne ha with h | h
        · obtain ⟨z, hz⟩ := hdown y a (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
          have h1 := ih (∑ a, n x a + ∑ a, n z a) (by have := sum_add_single hz; omega) x z rfl
          have h2 := (hf y z a hz).2
          rw [familyDist_comm, familyDist_add hz h, familyDist_comm, mul_add]
          linarith
        · obtain ⟨z, hz⟩ := hdown x a (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
          have h1 := ih (∑ a, n z a + ∑ a, n y a) (by have := sum_add_single hz; omega) z y rfl
          have h2 := (hf x z a hz).1
          rw [familyDist_add hz h, mul_add]
          linarith
  exact key _ x y rfl

variable [Fintype Ω]

/-- **A Poincaré inequality by removing objects one at a time.**  Here `n x a` is the number of
objects of kind `a` in the state `x`, and `r y a` is the rate at which such an object is added to
`y`, if each object is removed at rate one. -/
theorem variance_le_of_birthDeath (hn : Function.Injective n)
    (hdown : ∀ x a, n x a ≠ 0 → ∃ y, n x = n y + Pi.single a 1) {μ : Ω → ℝ}
    (hμ : IsProbability μ) (hpos : ∀ x, 0 < μ x) {r : Ω → A → ℝ}
    (hr : ∀ x y a, n x = n y + Pi.single a 1 → μ y * r y a = μ x * n x a)
    (hr0 : ∀ y a, (∀ x, n x ≠ n y + Pi.single a 1) → r y a = 0)
    (hsize : ∀ a, 0 < size a) {κ : ℝ}
    (hκ : ∀ x y b, n x = n y + Pi.single b 1 →
      ∑ a, size a * |r x a - r y a| ≤ (1 - κ) * size b) (f : Ω → ℝ) :
    κ * variance μ f ≤ ∑ x, ∑ a, ∑ y,
      if n x = n y + Pi.single a 1 then μ x * n x a * (f x - f y) ^ 2 else 0 := by
  classical
  -- `D x a` arises by removing an object, `U x a` by adding one
  obtain ⟨D, hD⟩ : ∃ D : Ω → A → Ω, ∀ x a, n x a ≠ 0 → n x = n (D x a) + Pi.single a 1 := by
    have h : ∀ x a, ∃ y, n x a ≠ 0 → n x = n y + Pi.single a 1 := by
      intro x a
      by_cases h : n x a = 0
      · exact ⟨x, fun h' ↦ absurd h h'⟩
      · obtain ⟨y, hy⟩ := hdown x a h
        exact ⟨y, fun _ ↦ hy⟩
    choose D hD using h
    exact ⟨D, hD⟩
  obtain ⟨U, hU⟩ : ∃ U : Ω → A → Ω, ∀ y a, r y a ≠ 0 → n (U y a) = n y + Pi.single a 1 := by
    have h : ∀ y a, ∃ x, r y a ≠ 0 → n x = n y + Pi.single a 1 := by
      intro y a
      by_cases h : ∃ x, n x = n y + Pi.single a 1
      · obtain ⟨x, hx⟩ := h
        exact ⟨x, fun _ ↦ hx⟩
      · exact ⟨y, fun h' ↦ absurd (hr0 y a fun x hx ↦ h ⟨x, hx⟩) h'⟩
    choose U hU using h
    exact ⟨U, hU⟩
  have hr1 : ∀ y a, 0 ≤ r y a := by
    intro y a
    by_cases h : r y a = 0
    · rw [h]
    · have h1 : 0 ≤ μ y * r y a := by
        rw [hr _ _ _ (hU y a h)]
        exact mul_nonneg (hμ.nonneg _) (Nat.cast_nonneg _)
      exact (mul_nonneg_iff_of_pos_left (hpos y)).1 h1
  -- the birth and death chain
  obtain ⟨c, hcl, hcr⟩ : ∃ c : Ω → A ⊕ A → ℝ,
      (∀ x a, c x (Sum.inl a) = n x a) ∧ ∀ x a, c x (Sum.inr a) = r x a :=
    ⟨fun x ↦ Sum.elim (fun a ↦ (n x a : ℝ)) (r x), fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  obtain ⟨T, hTl, hTr⟩ : ∃ T : Ω → A ⊕ A → Ω,
      (∀ x a, T x (Sum.inl a) = D x a) ∧ ∀ x a, T x (Sum.inr a) = U x a :=
    ⟨fun x ↦ Sum.elim (D x) (U x), fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  obtain ⟨σ, hσl, hσr⟩ : ∃ σ : A ⊕ A → A ⊕ A,
      (∀ a, σ (Sum.inl a) = Sum.inr a) ∧ ∀ a, σ (Sum.inr a) = Sum.inl a :=
    ⟨Sum.elim Sum.inr Sum.inl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hσ : Function.Involutive σ := by
    rintro (a | a)
    · rw [hσl, hσr]
    · rw [hσr, hσl]
  have hc0 : ∀ x i, 0 ≤ c x i := by
    rintro x (a | a)
    · rw [hcl]
      exact Nat.cast_nonneg _
    · rw [hcr]
      exact hr1 x a
  have hrev : Reversible μ (ofMoves c T) := by
    refine reversible_ofMoves hσ ?_
    rintro x (a | a) h
    · simp only [hcl] at h
      simp only [hcl, hcr, hTl, hTr, hσl]
      have h1 := hD x a fun h0 ↦ h (by rw [h0, Nat.cast_zero])
      have h2 := hr _ _ _ h1
      have h3 : r (D x a) a ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h2
        exact mul_ne_zero (hpos x).ne' h h2.symm
      exact ⟨hn ((hU _ a h3).trans h1.symm), h2.symm⟩
    · simp only [hcr] at h
      simp only [hcl, hcr, hTl, hTr, hσr]
      have h1 := hU x a h
      have h2 := hr _ _ _ h1
      have h3 : n (U x a) a ≠ 0 := by
        rw [h1]
        simp
      exact ⟨hn (add_right_cancel ((hD _ a h3).symm.trans h1)), h2⟩
  -- an additional object `b` disappears faster than it creates new differences
  have core : ∀ x y b, n x = n y + Pi.single b 1 → ∀ g : Ω → ℝ,
      (∀ u v, g u - g v ≤ familyDist size (n u) (n v)) → g x - g y = size b →
      ∑ u, ofMoves c T x u * g u - ∑ u, ofMoves c T y u * g u ≤ -(κ * size b) := by
    intro x y b hxy g hg hgb
    have hle : ∀ u v a, n u = n v + Pi.single a 1 → g u - g v ≤ size a ∧ g v - g u ≤ size a := by
      intro u v a h
      have h1 := hg u v
      have h2 := hg v u
      rw [familyDist_comm (n v) (n u)] at h2
      rw [familyDist_single h] at h1 h2
      exact ⟨h1, h2⟩
    have hdeath : ∀ a, (n x a : ℝ) * (g (D x a) - g x) - n y a * (g (D y a) - g y) ≤
        if a = b then -size b else 0 := by
      intro a
      have hxa := cast_add_single hxy a
      have hlast : a = b → g (D x a) - g x = -size b := by
        intro hab
        have h1 : n x a ≠ 0 := by
          rw [hxy, hab]
          simp
        have h2 := hD x a h1
        rw [hxy, hab] at h2
        have h3 : D x b = y := hn (add_right_cancel h2.symm)
        rw [hab, h3]
        linarith
      by_cases h0 : n y a = 0
      · by_cases hab : a = b
        · rw [ite_eq_left hab, hlast hab, hxa, ite_eq_left hab, h0]
          simp
        · rw [ite_eq_right hab, hxa, ite_eq_right hab, h0]
          simp
      · have h1 : n x a ≠ 0 := by
          intro h1
          rw [h1] at hxa
          have h2 : (0 : ℝ) < n y a := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
          have h3 : (0 : ℝ) ≤ if a = b then 1 else 0 := by
            split_ifs
            · exact zero_le_one
            · exact le_rfl
          rw [Nat.cast_zero] at hxa
          linarith
        have h4 : n (D x a) = n (D y a) + Pi.single b 1 := by
          refine add_right_cancel (b := Pi.single a 1) ?_
          rw [← hD x a h1, hxy, add_right_comm, ← hD y a h0]
        have h5 : g (D x a) - g x ≤ g (D y a) - g y := by
          linarith [(hle _ _ _ h4).1]
        have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (n y a))
        by_cases hab : a = b
        · have h7 := hlast hab
          rw [ite_eq_left hab, hxa, ite_eq_left hab, add_mul, one_mul]
          linarith
        · rw [ite_eq_right hab, hxa, ite_eq_right hab, add_zero]
          linarith
    have hbirth : ∀ a, r x a * (g (U x a) - g x) - r y a * (g (U y a) - g y) ≤
        size a * |r x a - r y a| := by
      intro a
      have hx0 := hr1 x a
      have hy0 := hr1 y a
      by_cases hx : r x a = 0
      · by_cases hy : r y a = 0
        · rw [hx, hy]
          simp
        · have h1 := mul_le_mul_of_nonneg_left (hle _ _ _ (hU y a hy)).2 hy0
          rw [hx, zero_mul, zero_sub, zero_sub, abs_neg, abs_of_nonneg hy0]
          linarith
      · by_cases hy : r y a = 0
        · have h1 := mul_le_mul_of_nonneg_left (hle _ _ _ (hU x a hx)).1 hx0
          rw [hy, zero_mul, sub_zero, sub_zero, abs_of_nonneg hx0]
          linarith
        · have h1 := (hle _ _ _ (hU x a hx)).1
          have h2 := (hle _ _ _ (hU y a hy)).2
          have h3 : n (U x a) = n (U y a) + Pi.single b 1 := by
            rw [hU x a hx, hU y a hy, hxy, add_right_comm]
          have h4 : g (U x a) - g x ≤ g (U y a) - g y := by
            linarith [(hle _ _ _ h3).1]
          rcases le_total (r y a) (r x a) with h5 | h5
          · rw [abs_of_nonneg (sub_nonneg.2 h5)]
            have h6 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h5)
            have h7 := mul_le_mul_of_nonneg_left h4 hy0
            linarith
          · rw [abs_of_nonpos (sub_nonpos.2 h5)]
            have h6 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h5)
            have h7 := mul_le_mul_of_nonneg_left h4 hx0
            linarith
    have h1 := sum_le_sum fun a (_ : a ∈ univ) ↦ hdeath a
    have h2 := sum_le_sum fun a (_ : a ∈ univ) ↦ hbirth a
    have h3 := hκ x y b hxy
    rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ b)] at h1
    rw [sum_sub_distrib] at h2
    rw [sum_ofMoves_mul, sum_ofMoves_mul, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [hcl, hcr, hTl, hTr]
    linarith
  -- the energy of the chain
  have henergy : energy μ (ofMoves c T) f = ∑ x, ∑ a, ∑ y,
      if n x = n y + Pi.single a 1 then μ x * n x a * (f x - f y) ^ 2 else 0 := by
    have h1 : ∑ x, ∑ a, μ x * n x a * (f x - f (D x a)) ^ 2 = ∑ x, ∑ a, ∑ y,
        if n x = n y + Pi.single a 1 then μ x * n x a * (f x - f y) ^ 2 else 0 := by
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun a _ ↦ ?_
      by_cases h : n x a = 0
      · rw [h]
        simp
      · rw [sum_eq_single (D x a)]
        · rw [ite_eq_left (hD x a h)]
        · intro y _ hy
          rw [ite_eq_right]
          intro h'
          exact hy (hn (add_right_cancel (h'.symm.trans (hD x a h))))
        · intro h'
          exact absurd (mem_univ _) h'
    have h2 : ∑ y, ∑ a, μ y * r y a * (f y - f (U y a)) ^ 2 = ∑ x, ∑ a, ∑ y,
        if n x = n y + Pi.single a 1 then μ x * n x a * (f x - f y) ^ 2 else 0 := by
      calc ∑ y, ∑ a, μ y * r y a * (f y - f (U y a)) ^ 2
          = ∑ y, ∑ a, ∑ x,
              if n x = n y + Pi.single a 1 then μ x * n x a * (f x - f y) ^ 2 else 0 := by
            refine sum_congr rfl fun y _ ↦ sum_congr rfl fun a _ ↦ ?_
            by_cases h : r y a = 0
            · rw [h, mul_zero, zero_mul]
              refine (sum_eq_zero fun x _ ↦ ?_).symm
              split_ifs with h'
              · rw [← hr x y a h', h, mul_zero, zero_mul]
              · rfl
            · rw [sum_eq_single (U y a)]
              · rw [ite_eq_left (hU y a h), ← hr _ _ _ (hU y a h)]
                ring
              · intro x _ hx
                rw [ite_eq_right]
                intro h'
                exact hx (hn (h'.trans (hU y a h).symm))
              · intro h'
                exact absurd (mem_univ _) h'
        _ = ∑ a, ∑ y, ∑ x,
              if n x = n y + Pi.single a 1 then μ x * n x a * (f x - f y) ^ 2 else 0 := sum_comm
        _ = ∑ a, ∑ x, ∑ y,
              if n x = n y + Pi.single a 1 then μ x * n x a * (f x - f y) ^ 2 else 0 :=
            sum_congr rfl fun a _ ↦ sum_comm
        _ = ∑ x, ∑ a, ∑ y,
              if n x = n y + Pi.single a 1 then μ x * n x a * (f x - f y) ^ 2 else 0 := sum_comm
    rw [energy_ofMoves]
    simp only [Fintype.sum_sum_type, hcl, hcr, hTl, hTr]
    rw [sum_add_distrib, h1, h2]
    ring
  rw [← henergy]
  refine variance_le_of_contraction hμ hpos (isGenerator_ofMoves hc0 T) hrev
    (d := fun x y ↦ familyDist size (n x) (n y))
    (Λ := fun x y ↦ ∃ b, n x = n y + Pi.single b 1 ∨ n y = n x + Pi.single b 1) ?_ ?_ ?_ f
  · rintro x y ⟨b, h | h⟩
    · have h1 : 0 < familyDist size (n x) (n y) := by
        rw [familyDist_single h]
        exact hsize b
      exact h1
    · have h1 : 0 < familyDist size (n x) (n y) := by
        rw [familyDist_comm, familyDist_single h]
        exact hsize b
      exact h1
  · intro g M _ hg x y
    refine lipschitz_of_removal hn hdown (fun u v a h ↦ ?_) x y
    have h1 : g u - g v ≤ M * familyDist size (n u) (n v) := hg u v ⟨a, Or.inl h⟩
    have h2 : g v - g u ≤ M * familyDist size (n v) (n u) := hg v u ⟨a, Or.inr h⟩
    rw [familyDist_comm (n v) (n u)] at h2
    rw [familyDist_single h] at h1 h2
    exact ⟨h1, h2⟩
  · rintro x y ⟨b, h | h⟩ g hg hgxy
    · have h1 : g x - g y = familyDist size (n x) (n y) := hgxy
      have h2 : κ * familyDist size (n x) (n y) = κ * size b := by
        rw [familyDist_single h]
      rw [familyDist_single h] at h1
      have h3 := core x y b h g hg h1
      rw [← h2] at h3
      exact h3
    · have h1 : g x - g y = familyDist size (n x) (n y) := hgxy
      have h2 : κ * familyDist size (n x) (n y) = κ * size b := by
        rw [familyDist_comm, familyDist_single h]
      rw [familyDist_comm, familyDist_single h] at h1
      have h3 : ∀ u v, -g u - -g v ≤ familyDist size (n u) (n v) := by
        intro u v
        have h4 : g v - g u ≤ familyDist size (n v) (n u) := hg v u
        rw [familyDist_comm] at h4
        linarith
      have h5 : -g y - -g x = size b := by linarith
      have h6 := core y x b h (fun u ↦ -g u) h3 h5
      simp only [mul_neg, sum_neg_distrib] at h6
      have h7 : ∑ u, ofMoves c T x u * g u - ∑ u, ofMoves c T y u * g u ≤
          -(κ * familyDist size (n x) (n y)) := by
        rw [h2]
        linarith
      exact h7

/-! ## Families of finite sets -/

omit [Fintype A] in
/-- The numbers of the objects of a finite set. -/
def ind (S : Finset A) (a : A) : ℕ :=
  if a ∈ S then 1 else 0

omit [Fintype A] in
theorem ind_eq_iff {P R : Finset A} {a : A} :
    ind P = ind R + Pi.single a 1 ↔ a ∉ R ∧ P = insert a R := by
  constructor
  · intro h
    have h1 : ∀ c, (if c ∈ P then 1 else 0) =
        (if c ∈ R then 1 else 0) + if c = a then 1 else 0 := by
      intro c
      have h2 := congrFun h c
      rw [Pi.add_apply, Pi.single_apply] at h2
      exact h2
    refine ⟨fun ha ↦ ?_, ?_⟩
    · have h2 := h1 a
      rw [ite_eq_left ha, ite_eq_left rfl] at h2
      split_ifs at h2
      omega
    · ext c
      have h2 := h1 c
      rw [mem_insert]
      constructor
      · intro hP
        by_contra hcon
        rw [not_or] at hcon
        rw [ite_eq_left hP, ite_eq_right hcon.1, ite_eq_right hcon.2] at h2
        omega
      · rintro (hc | hR)
        · by_contra hP
          rw [ite_eq_right hP, ite_eq_left hc] at h2
          omega
        · by_contra hP
          rw [ite_eq_right hP, ite_eq_left hR] at h2
          omega
  · rintro ⟨ha, rfl⟩
    funext c
    rw [Pi.add_apply, Pi.single_apply]
    change (if c ∈ insert a R then 1 else 0) =
      (if c ∈ R then 1 else 0) + if c = a then 1 else 0
    by_cases hc : c = a
    · simp [hc, ha]
    · by_cases hR : c ∈ R <;> simp [hc, hR]

omit [Fintype A] in
theorem ind_injective : Function.Injective (ind : Finset A → A → ℕ) := by
  intro P R h
  ext c
  have h1 : (if c ∈ P then 1 else 0) = if c ∈ R then 1 else 0 := congrFun h c
  by_cases hP : c ∈ P <;> by_cases hR : c ∈ R
  · exact ⟨fun _ ↦ hR, fun _ ↦ hP⟩
  · rw [ite_eq_left hP, ite_eq_right hR] at h1
    exact absurd h1 one_ne_zero
  · rw [ite_eq_right hP, ite_eq_left hR] at h1
    exact absurd h1.symm one_ne_zero
  · exact ⟨fun h2 ↦ absurd h2 hP, fun h2 ↦ absurd h2 hR⟩

/-- A sum over the members of a finite set, written with the type of the members. -/
theorem sum_members {B : Type*} (F : Finset B) [Fintype {S // S ∈ F}] (f : B → ℝ) :
    ∑ S : {S // S ∈ F}, f S.1 = ∑ S ∈ F, f S :=
  (Finset.sum_subtype F (fun _ ↦ Iff.rfl) f).symm

omit [Fintype A] in
/-- The rate at which `a` is added to `S`, if the sets of `F` have the weights `w` and every element
is removed at rate one. -/
noncomputable def birthRate (F : Finset (Finset A)) (w : Finset A → ℝ) (S : Finset A) (a : A) : ℝ :=
  if a ∉ S ∧ insert a S ∈ F then w (insert a S) / w S else 0

/-- **Removing the elements of a random set one at a time.**  `F` is a family of finite sets that
contains with a set all its subsets, and `w` a probability on `F`.  If an additional element `b`
changes the rates, its own included, only little, then the variance is at most `κ⁻¹` times the mean
of the sum of `(f S - f (S.erase a)) ^ 2` over the elements `a` of `S`.  The own rate of `b` falls
to zero, since an element is present at most once. -/
theorem variance_le_of_family {F : Finset (Finset A)}
    (hF : ∀ S ∈ F, ∀ a ∈ S, S.erase a ∈ F) {w : Finset A → ℝ} (hw : ∀ S ∈ F, 0 < w S)
    (hw1 : ∑ S ∈ F, w S = 1) (hsize : ∀ a, 0 < size a) {κ : ℝ}
    (hκ : ∀ S ∈ F, ∀ b, b ∉ S → insert b S ∈ F →
      ∑ a, size a * |birthRate F w (insert b S) a - birthRate F w S a| ≤ (1 - κ) * size b)
    (f : Finset A → ℝ) :
    κ * ∑ S ∈ F, w S * (f S - ∑ R ∈ F, w R * f R) ^ 2 ≤
      ∑ S ∈ F, ∑ a ∈ S, w S * (f S - f (S.erase a)) ^ 2 := by
  have h : κ * variance (fun S : {S // S ∈ F} ↦ w S.1) (fun S ↦ f S.1) ≤
      ∑ S : {S // S ∈ F}, ∑ a : A, ∑ R : {S // S ∈ F},
        if ind S.1 = ind R.1 + Pi.single a 1 then
          w S.1 * (ind S.1 a : ℝ) * (f S.1 - f R.1) ^ 2 else 0 :=
    variance_le_of_birthDeath (Ω := {S // S ∈ F}) (n := fun S ↦ ind S.1)
    (μ := fun S ↦ w S.1) (r := fun S ↦ birthRate F w S.1) (size := size) (κ := κ)
    (fun S R h ↦ Subtype.ext (ind_injective h))
    (by
      intro S a ha
      have ha' : a ∈ S.1 := by
        by_contra h0
        exact ha (ite_eq_right h0)
      exact ⟨⟨S.1.erase a, hF S.1 S.2 a ha'⟩,
        ind_eq_iff.2 ⟨notMem_erase a S.1, (insert_erase ha').symm⟩⟩)
    ⟨fun S ↦ (hw S.1 S.2).le, (sum_members F w).trans hw1⟩ (fun S ↦ hw S.1 S.2)
    (by
      intro S R a hSR
      obtain ⟨ha, hS⟩ := ind_eq_iff.1 hSR
      have h1 : ind S.1 a = 1 := ite_eq_left (by rw [hS]; exact mem_insert_self a R.1)
      have h2 : birthRate F w R.1 a = w S.1 / w R.1 := by
        rw [birthRate, ← hS, ite_eq_left ⟨ha, S.2⟩]
      have h3 := (hw R.1 R.2).ne'
      have h4 : w R.1 * birthRate F w R.1 a = w S.1 * (ind S.1 a : ℝ) := by
        rw [h1, h2, Nat.cast_one, mul_one]
        field_simp
      exact h4)
    (by
      intro R a hR
      refine ite_eq_right fun h1 ↦ ?_
      exact hR ⟨insert a R.1, h1.2⟩ (ind_eq_iff.2 ⟨h1.1, rfl⟩))
    hsize
    (by
      intro S R b hSR
      obtain ⟨hb, hS⟩ := ind_eq_iff.1 hSR
      have h1 := hκ R.1 R.2 b hb (by rw [← hS]; exact S.2)
      rw [← hS] at h1
      exact h1)
    fun S ↦ f S.1
  have hmean : mean (fun S : {S // S ∈ F} ↦ w S.1) (fun S ↦ f S.1) = ∑ R ∈ F, w R * f R :=
    sum_members F fun R ↦ w R * f R
  have hvar : variance (fun S : {S // S ∈ F} ↦ w S.1) (fun S ↦ f S.1) =
      ∑ S ∈ F, w S * (f S - ∑ R ∈ F, w R * f R) ^ 2 := by
    rw [variance, hmean]
    exact sum_members F fun S ↦ w S * (f S - ∑ R ∈ F, w R * f R) ^ 2
  rw [hvar] at h
  refine h.trans (le_of_eq ?_)
  rw [← sum_members F fun S ↦ ∑ a ∈ S, w S * (f S - f (S.erase a)) ^ 2]
  refine sum_congr rfl fun S _ ↦ ?_
  have h1 : ∑ a ∈ S.1, w S.1 * (f S.1 - f (S.1.erase a)) ^ 2 =
      ∑ a, if a ∈ S.1 then w S.1 * (f S.1 - f (S.1.erase a)) ^ 2 else 0 := by
    rw [sum_ite_mem, univ_inter]
  rw [h1]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ S.1
  · have h2 : ind S.1 a = 1 := ite_eq_left ha
    rw [ite_eq_left ha, sum_eq_single (⟨S.1.erase a, hF S.1 S.2 a ha⟩ : {S // S ∈ F})]
    · rw [ite_eq_left (ind_eq_iff.2 ⟨notMem_erase a S.1, (insert_erase ha).symm⟩), h2, Nat.cast_one,
        mul_one]
    · intro R _ hR
      refine ite_eq_right fun h3 ↦ ?_
      obtain ⟨h4, h5⟩ := ind_eq_iff.1 h3
      have h6 : R.1 = S.1.erase a := by
        rw [h5, erase_insert h4]
      exact hR (Subtype.ext h6)
    · intro h3
      exact absurd (mem_univ _) h3
  · rw [ite_eq_right ha]
    refine sum_eq_zero fun R _ ↦ ite_eq_right fun h3 ↦ ?_
    obtain ⟨_, h5⟩ := ind_eq_iff.1 h3
    exact ha (by rw [h5]; exact mem_insert_self a R.1)

end FiniteMarkov
