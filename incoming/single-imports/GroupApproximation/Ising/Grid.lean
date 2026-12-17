import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed functions on the edges of `ℤ^d` have potentials

The bond `(u, i)` leads from the site `u` to `u + eᵢ`.  The gradient of a function `f` on the sites,
with values in an abelian group, is `grad f (u, i) = f (u + eᵢ) - f u`.  A function `g` on the bonds
is *closed* if its sums along the two ways around each unit square are equal.

* `exists_potential`: if `d ≥ 2`, a closed function with finite support is the gradient of a
  function with finite support.
* `eq_of_grad`: a function with finite support is determined by its gradient.
* `zero_outside`: the potential is zero at each site from which a line leads to infinity along which
  it does not change.
-/

set_option autoImplicit false

namespace Contours

/-- The sites of the lattice. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- The bond from `b.1` to its neighbour in the direction `b.2`. -/
abbrev Bond (d : ℕ) : Type := Site d × Fin d

variable {d : ℕ}

/-! ## 1. Sites and lines -/

section Lines

theorem add_single_same (x : Site d) (k : Fin d) (n : ℤ) :
    (x + (Pi.single k n : Site d)) k = x k + n := by
  rw [Pi.add_apply, Pi.single_eq_same]

theorem add_single_ne (x : Site d) {j k : Fin d} (h : j ≠ k) (n : ℤ) :
    (x + (Pi.single k n : Site d)) j = x j := by
  rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

theorem add_single_add (x : Site d) (k : Fin d) (n : ℤ) :
    x + (Pi.single k n : Site d) + (Pi.single k 1 : Site d) =
      x + (Pi.single k (n + 1) : Site d) := by
  rw [add_assoc, ← Pi.single_add]

/-- A function that does not change along a straight line. -/
theorem const_line {α : Type*} {φ : Site d → α} {k : Fin d} {x : Site d}
    (h : ∀ n : ℕ, φ (x + (Pi.single k (n : ℤ) : Site d)) =
      φ (x + (Pi.single k (n : ℤ) : Site d) + (Pi.single k 1 : Site d))) (n : ℕ) :
    φ x = φ (x + (Pi.single k (n : ℤ) : Site d)) := by
  induction n with
  | zero => rw [Nat.cast_zero, Pi.single_zero, add_zero]
  | succ n ih => rw [ih, h n, add_single_add, Nat.cast_add, Nat.cast_one]

theorem exists_bound (S : Finset (Site d)) : ∃ R : ℤ, 0 ≤ R ∧ ∀ x ∈ S, ∀ j, |x j| ≤ R := by
  have hnn : ∀ x : Site d, 0 ≤ ∑ j, |x j| := fun x ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  refine ⟨∑ x ∈ S, ∑ j, |x j|, Finset.sum_nonneg fun x _ ↦ hnn x, fun x hx j ↦ ?_⟩
  have h₁ : |x j| ≤ ∑ j, |x j| :=
    Finset.single_le_sum (f := fun j ↦ |x j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have h₂ : ∑ j, |x j| ≤ ∑ x ∈ S, ∑ j, |x j| :=
    Finset.single_le_sum (f := fun x : Site d ↦ ∑ j, |x j|) (fun x _ ↦ hnn x) hx
  exact h₁.trans h₂

theorem exists_large (R a : ℤ) : ∃ n : ℕ, R < a + (n : ℤ) := by
  refine ⟨(R - a + 1).toNat, ?_⟩
  have := Int.self_le_toNat (R - a + 1)
  linarith

/-- The bonds that touch `V`. -/
def touching (V : Finset (Site d)) : Finset (Bond d) :=
  V.biUnion fun v ↦ Finset.univ.biUnion fun i ↦
    ({(v, i), (v - (Pi.single i 1 : Site d), i)} : Finset (Bond d))

theorem mem_touching {V : Finset (Site d)} {b : Bond d} :
    b ∈ touching V ↔ b.1 ∈ V ∨ b.1 + (Pi.single b.2 1 : Site d) ∈ V := by
  unfold touching
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.1 h
    rcases Finset.mem_insert.1 h with e | e
    · rw [e]
      exact Or.inl hv
    · rw [Finset.mem_singleton.1 e]
      refine Or.inr ?_
      change v - (Pi.single i 1 : Site d) + (Pi.single i 1 : Site d) ∈ V
      rw [sub_add_cancel]
      exact hv
  · rintro (h | h)
    · exact ⟨b.1, h, Finset.mem_biUnion.2 ⟨b.2, Finset.mem_univ _, Finset.mem_insert_self _ _⟩⟩
    · refine ⟨_, h, Finset.mem_biUnion.2 ⟨b.2, Finset.mem_univ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton.2 ?_)⟩⟩
      rw [add_sub_cancel_right]

/-- From each site outside `U` a straight line leads to infinity outside `U`, and the boundary
condition `η` does not change on this line. -/
def Escapes {α : Type*} (η : Site d → α) (U : Finset (Site d)) : Prop :=
  ∀ x ∉ U, ∃ i : Fin d,
    (∀ n : ℕ, x + (Pi.single i (n : ℤ) : Site d) ∉ U ∧
      η (x + (Pi.single i (n : ℤ) : Site d)) = η x) ∨
    ∀ n : ℕ, x + (Pi.single i (-(n : ℤ)) : Site d) ∉ U ∧
      η (x + (Pi.single i (-(n : ℤ)) : Site d)) = η x

/-- With a constant boundary condition, each box has this property. -/
theorem escapes_box {α : Type*} (c : α) (a b : ℤ) :
    Escapes (fun _ : Site d ↦ c) (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc a b) := by
  intro x hx
  rw [Fintype.mem_piFinset, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  refine ⟨i, ?_⟩
  rcases hi with hi | hi
  · refine Or.inr fun n ↦ ⟨fun hmem ↦ ?_, rfl⟩
    have h := (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hmem i)).1
    rw [add_single_same] at h
    omega
  · refine Or.inl fun n ↦ ⟨fun hmem ↦ ?_, rfl⟩
    have h := (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hmem i)).2
    rw [add_single_same] at h
    omega

/-- A function `p` with finite support is zero outside `U`, if `U` has the property `Escapes` and
`p` does not change on the bonds outside `U` on which `η` does not change. -/
theorem zero_outside {α β : Type*} [Zero β] {η : Site d → α} {U : Finset (Site d)}
    (hU : Escapes η U) {p : Site d → β} {S : Finset (Site d)} (hS : ∀ x ∉ S, p x = 0)
    (h : ∀ (y : Site d) (i : Fin d), y ∉ U → y + (Pi.single i 1 : Site d) ∉ U →
      η y = η (y + (Pi.single i 1 : Site d)) → p y = p (y + (Pi.single i 1 : Site d)))
    {x : Site d} (hx : x ∉ U) : p x = 0 := by
  obtain ⟨R, _, hR⟩ := exists_bound S
  have hzero : ∀ y : Site d, (∃ i, R < |y i|) → p y = 0 := by
    rintro y ⟨i, hi⟩
    exact hS y fun hy ↦ absurd (hR y hy i) (not_le.2 hi)
  obtain ⟨i, hi | hi⟩ := hU x hx
  · obtain ⟨n, hn⟩ := exists_large R (x i)
    have hi' : ∀ m : ℕ, x + (Pi.single i (m : ℤ) : Site d) + (Pi.single i 1 : Site d) ∉ U ∧
        η (x + (Pi.single i (m : ℤ) : Site d) + (Pi.single i 1 : Site d)) = η x := by
      intro m
      have h₂ := hi (m + 1)
      rw [Nat.cast_add, Nat.cast_one] at h₂
      rw [add_single_add]
      exact h₂
    have h₁ : p x = p (x + (Pi.single i (n : ℤ) : Site d)) :=
      const_line (φ := p) (k := i) (x := x)
        (fun m ↦ h _ i (hi m).1 (hi' m).1 ((hi m).2.trans (hi' m).2.symm)) n
    rw [h₁]
    refine hzero _ ⟨i, ?_⟩
    rw [add_single_same]
    exact hn.trans_le (le_abs_self _)
  · have h₁ : ∀ n : ℕ, p x = p (x + (Pi.single i (-(n : ℤ)) : Site d)) := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero, neg_zero, Pi.single_zero, add_zero]
      | succ n ih =>
        have e : x + (Pi.single i (-((n + 1 : ℕ) : ℤ)) : Site d) + (Pi.single i 1 : Site d) =
            x + (Pi.single i (-(n : ℤ)) : Site d) := by
          have e' : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by
            rw [Nat.cast_add, Nat.cast_one]
            ring
          rw [add_single_add, e']
        have h₂ := h (x + (Pi.single i (-((n + 1 : ℕ) : ℤ)) : Site d)) i (hi (n + 1)).1
          (by rw [e]; exact (hi n).1) (by rw [e]; exact (hi (n + 1)).2.trans (hi n).2.symm)
        rw [e] at h₂
        exact ih.trans h₂.symm
    obtain ⟨n, hn⟩ := exists_large R (-x i)
    rw [h₁ n]
    refine hzero _ ⟨i, ?_⟩
    rw [add_single_same]
    refine hn.trans_le ((le_of_eq ?_).trans (neg_le_abs _))
    ring

end Lines

/-! ## 2. Gradients and potentials -/

section Potential

variable {N : Type*} [AddCommGroup N]

/-- The gradient of a function on the sites. -/
def grad (f : Site d → N) (b : Bond d) : N :=
  f (b.1 + (Pi.single b.2 1 : Site d)) - f b.1

/-- A function on the bonds is closed if the two ways around each unit square give the same sum. -/
def Closed (g : Bond d → N) : Prop :=
  ∀ (u : Site d) (i j : Fin d), g (u, i) + g (u + (Pi.single i 1 : Site d), j) =
    g (u, j) + g (u + (Pi.single j 1 : Site d), i)

theorem closed_grad (f : Site d → N) : Closed (grad f) := by
  intro u i j
  have e : u + (Pi.single j 1 : Site d) + (Pi.single i 1 : Site d) =
      u + (Pi.single i 1 : Site d) + (Pi.single j 1 : Site d) := add_right_comm _ _ _
  change f (u + (Pi.single i 1 : Site d)) - f u +
      (f (u + (Pi.single i 1 : Site d) + (Pi.single j 1 : Site d)) -
        f (u + (Pi.single i 1 : Site d))) =
    f (u + (Pi.single j 1 : Site d)) - f u +
      (f (u + (Pi.single j 1 : Site d) + (Pi.single i 1 : Site d)) -
        f (u + (Pi.single j 1 : Site d)))
  rw [e]
  abel

/-- A function with finite support and gradient zero is zero. -/
theorem eq_zero_of_grad (hd : 1 ≤ d) {f : Site d → N} {S : Finset (Site d)}
    (hS : ∀ x ∉ S, f x = 0) (h : ∀ b, grad f b = 0) (x : Site d) : f x = 0 := by
  have k : Fin d := ⟨0, hd⟩
  obtain ⟨R, _, hR⟩ := exists_bound S
  obtain ⟨n, hn⟩ := exists_large R (x k)
  have h₁ : f x = f (x + (Pi.single k (n : ℤ) : Site d)) :=
    const_line (φ := f) (k := k) (x := x)
      (fun m ↦ (sub_eq_zero.1 (h (x + (Pi.single k (m : ℤ) : Site d), k))).symm) n
  rw [h₁]
  refine hS _ fun hmem ↦ ?_
  have h₂ := (le_abs_self _).trans (hR _ hmem k)
  rw [add_single_same] at h₂
  exact absurd hn (not_lt.2 h₂)

/-- **A function with finite support is determined by its gradient.** -/
theorem eq_of_grad (hd : 1 ≤ d) {p p' : Site d →₀ N} (h : ∀ b, grad p b = grad p' b) : p = p' := by
  classical
  refine Finsupp.ext fun x ↦ sub_eq_zero.1 ?_
  refine eq_zero_of_grad hd (f := fun x ↦ p x - p' x) (S := p.support ∪ p'.support)
    (fun y hy ↦ ?_) (fun b ↦ ?_) x
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hy
    rw [hy.1, hy.2, sub_zero]
  · have h₁ : p (b.1 + (Pi.single b.2 1 : Site d)) - p b.1 =
        p' (b.1 + (Pi.single b.2 1 : Site d)) - p' b.1 := h b
    change p (b.1 + (Pi.single b.2 1 : Site d)) - p' (b.1 + (Pi.single b.2 1 : Site d)) -
      (p b.1 - p' b.1) = 0
    rw [sub_sub_sub_comm, h₁, sub_self]

/-- The sum of `g` over the bonds of a finite set `B` that a line in the direction `k` meets after
`x`. -/
def tail (B : Finset (Bond d)) (g : Bond d → N) (k : Fin d) (x : Site d) : N :=
  ∑ b ∈ B, if b.2 = k ∧ (∀ j, j ≠ k → b.1 j = x j) ∧ x k ≤ b.1 k then g b else 0

theorem tail_eq_zero {B : Finset (Bond d)} {g : Bond d → N} {k : Fin d} {x : Site d} {R : ℤ}
    (hR : ∀ b ∈ B, ∀ j, |b.1 j| ≤ R) (h : R < x k ∨ ∃ j, j ≠ k ∧ R < |x j|) :
    tail B g k x = 0 := by
  refine Finset.sum_eq_zero fun b hb ↦ if_neg ?_
  rintro ⟨_, h₁, h₂⟩
  rcases h with h | ⟨j, hj, h⟩
  · exact absurd (((le_abs_self _).trans (hR b hb k)).trans_lt h) (not_lt.2 h₂)
  · rw [← h₁ j hj] at h
    exact absurd (hR b hb j) (not_le.2 h)

/-- One step in the direction `k` passes one bond. -/
theorem tail_step {B : Finset (Bond d)} {g : Bond d → N} (hg : ∀ b ∉ B, g b = 0) (k : Fin d)
    (x : Site d) : tail B g k x = tail B g k (x + (Pi.single k 1 : Site d)) + g (x, k) := by
  have h : ∀ b ∈ B, (if b.2 = k ∧ (∀ j, j ≠ k → b.1 j = x j) ∧ x k ≤ b.1 k then g b else 0) =
      (if b.2 = k ∧ (∀ j, j ≠ k → b.1 j = (x + (Pi.single k 1 : Site d)) j) ∧
        (x + (Pi.single k 1 : Site d)) k ≤ b.1 k then g b else 0) +
          if b = (x, k) then g b else 0 := by
    intro b _
    by_cases hb : b = (x, k)
    · have h₁ : b.2 = k ∧ (∀ j, j ≠ k → b.1 j = x j) ∧ x k ≤ b.1 k := by
        rw [hb]
        exact ⟨rfl, fun _ _ ↦ rfl, le_rfl⟩
      have h₂ : ¬ (b.2 = k ∧ (∀ j, j ≠ k → b.1 j = (x + (Pi.single k 1 : Site d)) j) ∧
          (x + (Pi.single k 1 : Site d)) k ≤ b.1 k) := by
        rintro ⟨_, _, h₃⟩
        rw [add_single_same, hb] at h₃
        exact absurd h₃ (not_le.2 (lt_add_one (x k)))
      rw [if_pos hb, if_pos h₁, if_neg h₂, zero_add]
    · rw [if_neg hb, add_zero]
      refine if_congr ?_ rfl rfl
      rw [add_single_same]
      constructor
      · rintro ⟨h₀, h₁, h₂⟩
        refine ⟨h₀, fun j hj ↦ ?_, Int.add_one_le_iff.2 (lt_of_le_of_ne h₂ fun e ↦ hb ?_)⟩
        · rw [h₁ j hj, add_single_ne x hj]
        · refine Prod.ext (funext fun j ↦ ?_) h₀
          by_cases hj : j = k
          · rw [hj]
            exact e.symm
          · exact h₁ j hj
      · rintro ⟨h₀, h₁, h₂⟩
        refine ⟨h₀, fun j hj ↦ ?_, (lt_add_one (x k)).le.trans h₂⟩
        rw [h₁ j hj, add_single_ne x hj]
  unfold tail
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases hx : (x, k) ∈ B
  · rw [if_pos hx]
  · rw [if_neg hx, hg _ hx]

/-- For a closed function the same holds in every direction. -/
theorem tail_step' {B : Finset (Bond d)} {g : Bond d → N} (hB : ∀ b ∉ B, g b = 0) (hg : Closed g)
    (k i : Fin d) (x : Site d) :
    tail B g k x = tail B g k (x + (Pi.single i 1 : Site d)) + g (x, i) := by
  by_cases hik : i = k
  · rw [hik]
    exact tail_step hB k x
  -- the difference of the two sides does not change along lines in the direction `k`
  obtain ⟨φ, hφ⟩ : ∃ φ : Site d → N, ∀ y, φ y =
    tail B g k y - tail B g k (y + (Pi.single i 1 : Site d)) - g (y, i) := ⟨_, fun _ ↦ rfl⟩
  have hstep : ∀ y, φ y = φ (y + (Pi.single k 1 : Site d)) := by
    intro y
    have h₁ := tail_step hB k y
    have h₂ := tail_step hB k (y + (Pi.single i 1 : Site d))
    have h₃ := eq_sub_of_add_eq (hg y i k)
    have e : y + (Pi.single k 1 : Site d) + (Pi.single i 1 : Site d) =
        y + (Pi.single i 1 : Site d) + (Pi.single k 1 : Site d) := add_right_comm _ _ _
    rw [hφ, hφ, e, h₁, h₂, h₃]
    abel
  -- far away it is zero
  obtain ⟨R, _, hR⟩ := exists_bound (B.image Prod.fst)
  have hR' : ∀ b ∈ B, ∀ j, |b.1 j| ≤ R := fun b hb ↦ hR b.1 (Finset.mem_image_of_mem _ hb)
  obtain ⟨n, hn⟩ := exists_large R (x k)
  have hfar : φ (x + (Pi.single k (n : ℤ) : Site d)) = 0 := by
    have h₁ : tail B g k (x + (Pi.single k (n : ℤ) : Site d)) = 0 := by
      refine tail_eq_zero hR' (Or.inl ?_)
      rw [add_single_same]
      exact hn
    have h₂ : tail B g k (x + (Pi.single k (n : ℤ) : Site d) + (Pi.single i 1 : Site d)) = 0 := by
      refine tail_eq_zero hR' (Or.inl ?_)
      rw [add_single_ne _ (Ne.symm hik), add_single_same]
      exact hn
    have h₃ : g (x + (Pi.single k (n : ℤ) : Site d), i) = 0 := by
      refine hB _ fun hmem ↦ ?_
      have h := (le_abs_self _).trans (hR' _ hmem k)
      change (x + (Pi.single k (n : ℤ) : Site d)) k ≤ R at h
      rw [add_single_same] at h
      exact absurd hn (not_lt.2 h)
    rw [hφ, h₁, h₂, h₃, sub_zero, sub_zero]
  have h₀ : φ x = 0 :=
    (const_line (φ := φ) (k := k) (x := x) (fun m ↦ hstep _) n).trans hfar
  rw [hφ] at h₀
  exact sub_eq_iff_eq_add'.1 (sub_eq_zero.1 h₀)

/-- **Potentials.**  In dimension `d ≥ 2` a closed function with finite support is the gradient of a
function with finite support. -/
theorem exists_potential (hd : 2 ≤ d) {B : Finset (Bond d)} {g : Bond d → N}
    (hB : ∀ b ∉ B, g b = 0) (hg : Closed g) : ∃ p : Site d →₀ N, ∀ b, grad p b = g b := by
  obtain ⟨i, k, hik⟩ : ∃ i k : Fin d, i ≠ k :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)⟩
  obtain ⟨R, _, hR⟩ := exists_bound (B.image Prod.fst)
  have hR' : ∀ b ∈ B, ∀ j, |b.1 j| ≤ R := fun b hb ↦ hR b.1 (Finset.mem_image_of_mem _ hb)
  have hstep := tail_step' hB hg k
  have hsupp : ∀ x, -tail B g k x ≠ 0 →
      x ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-R) R := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc, ← abs_le]
    by_contra hj
    rw [not_le] at hj
    refine hx (neg_eq_zero.2 ?_)
    by_cases hjk : j = k
    · rw [hjk] at hj
      rcases lt_abs.1 hj with h | _
      · exact tail_eq_zero hR' (Or.inl h)
      · -- below all bonds of `B`: go sideways
        obtain ⟨n, hn⟩ := exists_large R (x i)
        have h₁ : tail B g k x = tail B g k (x + (Pi.single i (n : ℤ) : Site d)) := by
          refine const_line (φ := tail B g k) (k := i) (x := x) (fun m ↦ ?_) n
          have h₃ : g (x + (Pi.single i (m : ℤ) : Site d), i) = 0 := by
            refine hB _ fun hmem ↦ ?_
            have h₄ := hR' _ hmem k
            change |(x + (Pi.single i (m : ℤ) : Site d)) k| ≤ R at h₄
            rw [add_single_ne x (Ne.symm hik)] at h₄
            exact absurd hj (not_lt.2 h₄)
          have h₂ := hstep i (x + (Pi.single i (m : ℤ) : Site d))
          rwa [h₃, add_zero] at h₂
        rw [h₁]
        refine tail_eq_zero hR' (Or.inr ⟨i, hik, ?_⟩)
        rw [add_single_same]
        exact hn.trans_le (le_abs_self _)
    · exact tail_eq_zero hR' (Or.inr ⟨j, hjk, hj⟩)
  refine ⟨Finsupp.onFinset _ (fun x ↦ -tail B g k x) hsupp, fun b ↦ ?_⟩
  obtain ⟨x, j⟩ := b
  change -tail B g k (x + (Pi.single j 1 : Site d)) - -tail B g k x = g (x, j)
  rw [hstep j x]
  abel

end Potential

end Contours
