/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Bubbles
public import ColdIsingPlusStart.Ising.Frame.Paths

/-!
# A flat interface relaxes: the inequalities for given numbers

The variance of a function `f` of the spins is the mean of its conditional variance, given the
interface, plus the variance of its conditional mean.  The first part is bounded in `Ising/Bubbles`.
The second part is led from the true law to the long cylinder, and from there to a weight in which
groups of walls can be removed one at a time.

* `vari_le_of_close`: if two laws agree up to a factor on a set of large probability, then a
  variance under one of them is bounded by a variance under the other.
* `vari_le_cut`: a function may be changed on a set of small probability.
* `escapes_cylinder`: outside a cylinder a vertical line leads away from the level.
* `vari_le_interfaces`: the variance is split as above.
* `LawsAgree`: what is known about the laws of the interface.
* `vari_le_of_pieces`: the variance of `f`, if the conditional mean relaxes.
* `vari_capped_le`: the conditional mean relaxes, if there is a class of typical interfaces with
  paths that remove a group.

Here all numbers are given.  They are chosen in `Ising/FlatInterface`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Flat

open Contours Bubbles Frame

/-! ## 1. Finite laws -/

section Laws

variable {Ω : Type*} {F S T : Finset Ω} {p w g q : Ω → ℝ} {a b : ℝ}

/-- The variance is at most the mean square distance from any number `t`. -/
theorem vari_le (hw : 0 < ∑ x ∈ F, w x) (g : Ω → ℝ) (t : ℝ) :
    vari F w g ≤ (∑ x ∈ F, w x * (g x - t) ^ 2) / ∑ x ∈ F, w x := by
  have h := div_le_div_of_nonneg_right (sum_sub_mean_le F w g hw t) hw.le
  exact h

theorem vari_nonneg (hw : ∀ x ∈ F, 0 ≤ w x) (g : Ω → ℝ) : 0 ≤ vari F w g := by
  have h : 0 ≤ (∑ x ∈ F, w x * (g x - avg F w g) ^ 2) / ∑ x ∈ F, w x :=
    div_nonneg (Finset.sum_nonneg fun x hx ↦ mul_nonneg (hw x hx) (sq_nonneg _))
      (Finset.sum_nonneg hw)
  exact h

theorem sum_sq_avg (hw : 0 < ∑ x ∈ F, w x) (g : Ω → ℝ) :
    ∑ x ∈ F, w x * (g x - avg F w g) ^ 2 = (∑ x ∈ F, w x) * vari F w g := by
  have h : vari F w g = (∑ x ∈ F, w x * (g x - avg F w g) ^ 2) / ∑ x ∈ F, w x := rfl
  rw [h, mul_div_assoc', mul_div_cancel_left₀ _ hw.ne']

theorem avg_mem (hF : ∀ x ∈ F, 0 ≤ w x) (hw : 0 < ∑ x ∈ F, w x)
    (hg : ∀ x ∈ F, a ≤ g x ∧ g x ≤ b) : a ≤ avg F w g ∧ avg F w g ≤ b := by
  unfold avg
  rw [le_div_iff₀ hw, div_le_iff₀ hw, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (hg x hx).1 (hF x hx)
  · refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (hg x hx).2 (hF x hx)

/-- The weight outside of `S`. -/
theorem sum_sdiff_eq [DecidableEq Ω] (hS : S ⊆ F) (hp : 0 < ∑ x ∈ F, p x) :
    ∑ x ∈ F \ S, p x = chance F p (fun x ↦ x ∉ S) * ∑ x ∈ F, p x := by
  have key : ∀ f : Ω → ℝ, (∀ x ∈ F \ S, f x = p x) → (∀ x ∈ S, f x = 0) →
      ∑ x ∈ F, f x = ∑ x ∈ F \ S, p x := by
    intro f h h'
    rw [← Finset.sum_sdiff hS, Finset.sum_congr rfl h, Finset.sum_eq_zero h', add_zero]
  unfold chance avg
  rw [div_mul_cancel₀ _ hp.ne']
  refine (key _ (fun x hx ↦ ?_) fun x hx ↦ ?_).symm
  · have h := (Finset.mem_sdiff.1 hx).2
    simp [h]
  · simp [hx]

/-- **Two laws that are close on a large set.**  The law `p` on `F` and the weight `w` on the subset
`S` agree on `S` up to a constant `A` and a factor `B`. -/
theorem vari_le_of_close (hS : S ⊆ F) (hp : ∀ x ∈ F, 0 ≤ p x) (hp₁ : ∑ x ∈ F, p x = 1)
    (hw : ∀ x ∈ S, 0 < w x) {A B : ℝ} (hB : 0 < B) (h₁ : ∀ x ∈ S, A * w x ≤ B * p x)
    (h₂ : ∀ x ∈ S, p x ≤ A * w x * B) (hab : a ≤ b) (hg : ∀ x ∈ F, a ≤ g x ∧ g x ≤ b) :
    vari F p g ≤ B ^ 2 * vari S w g + chance F p (fun x ↦ x ∉ S) * (b - a) ^ 2 := by
  classical
  have hp₀ : 0 < ∑ x ∈ F, p x := by
    rw [hp₁]
    exact one_pos
  obtain ⟨t, hta, htb, ht⟩ : ∃ t, a ≤ t ∧ t ≤ b ∧
      ∑ x ∈ S, w x * (g x - t) ^ 2 = (∑ x ∈ S, w x) * vari S w g := by
    rcases S.eq_empty_or_nonempty with h | h
    · refine ⟨a, le_rfl, hab, ?_⟩
      rw [h, Finset.sum_empty, Finset.sum_empty, zero_mul]
    · have h₃ : 0 < ∑ x ∈ S, w x := Finset.sum_pos hw h
      have h₄ := avg_mem (fun x hx ↦ (hw x hx).le) h₃ fun x hx ↦ hg x (hS hx)
      exact ⟨avg S w g, h₄.1, h₄.2, sum_sq_avg h₃ g⟩
  have h₅ : vari F p g ≤ ∑ x ∈ F, p x * (g x - t) ^ 2 := by
    have h := vari_le hp₀ g t
    rwa [hp₁, div_one] at h
  -- on the set `S`
  have h₆ : ∑ x ∈ S, p x * (g x - t) ^ 2 ≤ B ^ 2 * vari S w g := by
    have hV : 0 ≤ vari S w g := vari_nonneg (fun x hx ↦ (hw x hx).le) g
    have h₇ : A * ∑ x ∈ S, w x ≤ B := by
      calc A * ∑ x ∈ S, w x = ∑ x ∈ S, A * w x := Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ S, B * p x := Finset.sum_le_sum h₁
        _ = B * ∑ x ∈ S, p x := (Finset.mul_sum _ _ _).symm
        _ ≤ B * ∑ x ∈ F, p x := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hS fun x hx _ ↦ hp x hx) hB.le
        _ = B := by rw [hp₁, mul_one]
    calc ∑ x ∈ S, p x * (g x - t) ^ 2
        ≤ ∑ x ∈ S, A * B * (w x * (g x - t) ^ 2) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have h := mul_le_mul_of_nonneg_right (h₂ x hx) (sq_nonneg (g x - t))
          calc p x * (g x - t) ^ 2 ≤ A * w x * B * (g x - t) ^ 2 := h
            _ = A * B * (w x * (g x - t) ^ 2) := by ring
      _ = B * (A * ∑ x ∈ S, w x) * vari S w g := by
          rw [← Finset.mul_sum, ht]
          ring
      _ ≤ B * B * vari S w g :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₇ hB.le) hV
      _ = B ^ 2 * vari S w g := by ring
  -- outside of it
  have h₈ : ∑ x ∈ F \ S, p x * (g x - t) ^ 2 ≤
      chance F p (fun x ↦ x ∉ S) * (b - a) ^ 2 := by
    have e := sum_sdiff_eq hS hp₀
    rw [hp₁, mul_one] at e
    rw [← e, Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hx' := (Finset.mem_sdiff.1 hx).1
    obtain ⟨h, h'⟩ := hg x hx'
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) (by linarith)) (hp x hx')
  have h₉ := Finset.sum_sdiff (f := fun x ↦ p x * (g x - t) ^ 2) hS
  linarith

/-- **A function may be changed on a set of small probability.**  The functions `g` and `q` agree on
`T`. -/
theorem vari_le_cut (hT : T ⊆ S) (hw : ∀ x ∈ S, 0 ≤ w x) (hW : 0 < ∑ x ∈ S, w x)
    (hg : ∀ x ∈ S, a ≤ g x ∧ g x ≤ b) (hq : ∀ x ∈ S, a ≤ q x ∧ q x ≤ b)
    (hgq : ∀ x ∈ T, q x = g x) :
    vari S w g ≤ 2 * vari S w q + 2 * chance S w (fun x ↦ x ∉ T) * (b - a) ^ 2 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = avg S w q := ⟨_, rfl⟩
  have h₁ : ∑ x ∈ S, w x * (g x - m) ^ 2 ≤
      2 * ∑ x ∈ S, w x * (q x - m) ^ 2 + 2 * ∑ x ∈ S, w x * (g x - q x) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have h : (g x - m) ^ 2 ≤ 2 * (q x - m) ^ 2 + 2 * (g x - q x) ^ 2 := by
      nlinarith [sq_nonneg (q x - m - (g x - q x))]
    have h' := mul_le_mul_of_nonneg_left h (hw x hx)
    linarith
  have h₂ : ∑ x ∈ S, w x * (g x - q x) ^ 2 ≤
      chance S w (fun x ↦ x ∉ T) * (∑ x ∈ S, w x) * (b - a) ^ 2 := by
    have h₃ : ∑ x ∈ T, w x * (g x - q x) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [hgq x hx, sub_self]
      ring
    rw [← Finset.sum_sdiff (f := fun x ↦ w x * (g x - q x) ^ 2) hT, h₃, add_zero,
      ← sum_sdiff_eq hT hW, Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hx' := (Finset.mem_sdiff.1 hx).1
    obtain ⟨h₄, h₅⟩ := hg x hx'
    obtain ⟨h₆, h₇⟩ := hq x hx'
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) (by linarith)) (hw x hx')
  have h₃ := sum_sq_avg hW q
  rw [← hm] at h₃
  refine (vari_le hW g m).trans ((div_le_iff₀ hW).2 ?_)
  linarith

end Laws

/-! ## 2. Cylinders and interfaces -/

section Interface

variable {k : ℕ} {β : ℝ} {D : Finset (Site (k + 1))} {a b : ℝ}

theorem mem_cylinder {Q : Finset (Site k)} {p q : ℕ} {x : Site (k + 1)} :
    x ∈ cylinder Q p q ↔ (-(p : ℤ) ≤ x 0 ∧ x 0 < q) ∧ (Fin.tail x : Site k) ∈ Q := by
  unfold cylinder
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h := Finset.mem_product.1 hy
    exact ⟨Finset.mem_Ico.1 h.1, h.2⟩
  · rintro ⟨h, h'⟩
    exact ⟨(x 0, Fin.tail x), Finset.mem_product.2 ⟨Finset.mem_Ico.2 h, h'⟩,
      Fin.cons_self_tail x⟩

/-- From each site outside a cylinder the vertical line that leads away from the level stays outside
the cylinder, and the ground state does not change on it. -/
theorem escapes_cylinder (Q : Finset (Site k)) (p q : ℕ) :
    Escapes (ground k) (cylinder Q p q) := by
  intro x hx
  refine ⟨0, ?_⟩
  have ht : ∀ n : ℤ, (Fin.tail (x + (Pi.single 0 n : Site (k + 1))) : Site k) = Fin.tail x := by
    intro n
    funext i
    exact add_single_ne x (Fin.succ_ne_zero i) n
  rcases lt_or_ge (x 0) 0 with h | h
  · right
    intro n
    have e := add_single_same x 0 (-(n : ℤ))
    constructor
    · intro hy
      have h' := mem_cylinder.1 hy
      rw [e, ht] at h'
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h'
      exact hx (mem_cylinder.2 ⟨⟨by omega, by omega⟩, h₃⟩)
    · have h₁ : x 0 + -(n : ℤ) < 0 := by omega
      unfold ground
      rw [e, ite_eq_left h₁, ite_eq_left h]
  · left
    intro n
    have e := add_single_same x 0 (n : ℤ)
    constructor
    · intro hy
      have h' := mem_cylinder.1 hy
      rw [e, ht] at h'
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h'
      exact hx (mem_cylinder.2 ⟨⟨by omega, by omega⟩, h₃⟩)
    · have h₁ : ¬ x 0 + (n : ℤ) < 0 := by omega
      have h₂ : ¬ x 0 < 0 := by omega
      unfold ground
      rw [e, ite_eq_right h₁, ite_eq_right h₂]

open scoped Classical in
theorem mem_flatInterfaces {U : Finset (Site (k + 1))} :
    U ∈ flatInterfaces D ↔ U ⊆ D ∧ NoBubble (bd (spins (ground k) U)) := by
  unfold flatInterfaces
  rw [Finset.mem_filter, Finset.mem_powerset]

theorem sum_massOf (hk : 1 ≤ k) (hD : Escapes (ground k) D) :
    ∑ U ∈ flatInterfaces D, massOf β (ground k) D U = 1 := by
  have hd : 2 ≤ k + 1 := by omega
  exact (sum_split hd hD (prob β (ground k) D)).symm.trans sum_prob

/-- **The variance is the mean of the conditional variance, given the interface, plus the variance
of the conditional mean.** -/
theorem vari_le_interfaces (hk : 1 ≤ k) (hD : Escapes (ground k) D)
    (f : Finset (Site (k + 1)) → ℝ) :
    vari D.powerset (prob β (ground k) D) f ≤
      ∑ U ∈ flatInterfaces D, varOf β (ground k) D f U +
        vari (flatInterfaces D) (massOf β (ground k) D) (meanOf β (ground k) D f) := by
  have hd : 2 ≤ k + 1 := by omega
  have hsplit : ∀ G : Finset (Site (k + 1)) → ℝ, ∑ W ∈ D.powerset, G W =
      ∑ U ∈ flatInterfaces D, ∑ V ∈ farSets (ground k) D U, G (symmDiff U V) :=
    fun G ↦ sum_split hd hD G
  have h₁ := sum_massOf (β := β) hk hD
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = avg (flatInterfaces D) (massOf β (ground k) D)
    (meanOf β (ground k) D f) := ⟨_, rfl⟩
  have h₂ : vari D.powerset (prob β (ground k) D) f ≤
      ∑ W ∈ D.powerset, prob β (ground k) D W * (f W - t) ^ 2 := by
    have h := vari_le (F := D.powerset) (w := prob β (ground k) D)
      (by rw [sum_prob]; exact one_pos) f t
    rwa [sum_prob, div_one] at h
  have h₃ : vari (flatInterfaces D) (massOf β (ground k) D) (meanOf β (ground k) D f) =
      ∑ U ∈ flatInterfaces D, massOf β (ground k) D U * (meanOf β (ground k) D f U - t) ^ 2 := by
    have h := sum_sq_avg (F := flatInterfaces D) (w := massOf β (ground k) D)
      (by rw [h₁]; exact one_pos) (meanOf β (ground k) D f)
    rw [h₁, one_mul, ← ht] at h
    exact h.symm
  rw [h₃, ← Finset.sum_add_distrib]
  refine h₂.trans (le_of_eq ?_)
  rw [hsplit]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  -- one interface `U`
  have hM := massOf_pos (β := β) (η := ground k) (Λ := D) U
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = meanOf β (ground k) D f U := ⟨_, rfl⟩
  have h₄ : ∑ V ∈ farSets (ground k) D U,
      prob β (ground k) D (symmDiff U V) * f (symmDiff U V) = m * massOf β (ground k) D U := by
    rw [hm]
    unfold meanOf
    rw [div_mul_cancel₀ _ hM.ne']
  have h₅ : ∑ V ∈ farSets (ground k) D U,
      prob β (ground k) D (symmDiff U V) * (f (symmDiff U V) - t) ^ 2 =
        ∑ V ∈ farSets (ground k) D U,
          prob β (ground k) D (symmDiff U V) * (f (symmDiff U V) - m) ^ 2 +
        (2 * (m - t) * ∑ V ∈ farSets (ground k) D U,
          prob β (ground k) D (symmDiff U V) * f (symmDiff U V) -
          (m ^ 2 - t ^ 2) * ∑ V ∈ farSets (ground k) D U,
            prob β (ground k) D (symmDiff U V)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun V _ ↦ by ring
  have h₆ : ∑ V ∈ farSets (ground k) D U, prob β (ground k) D (symmDiff U V) =
      massOf β (ground k) D U := rfl
  have h₇ : varOf β (ground k) D f U = ∑ V ∈ farSets (ground k) D U,
      prob β (ground k) D (symmDiff U V) * (f (symmDiff U V) - m) ^ 2 := by
    unfold varOf
    rw [← hm]
  rw [h₅, h₄, h₆, h₇, ← hm]
  ring

theorem meanOf_mem {f : Finset (Site (k + 1)) → ℝ} (hf : Within f a b) :
    Within (meanOf β (ground k) D f) a b := by
  intro U
  have hM := massOf_pos (β := β) (η := ground k) (Λ := D) U
  unfold meanOf
  rw [le_div_iff₀ hM, div_le_iff₀ hM]
  unfold massOf
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun V _ ↦ ?_
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (hf _).1 (prob_pos _).le
  · refine Finset.sum_le_sum fun V _ ↦ ?_
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (hf _).2 (prob_pos _).le

theorem cutOff_mem {g : Finset (Site (k + 1)) → ℝ} (hg : Within g a b) (r : ℝ) :
    Within (cutOff r g) a b := by
  intro U
  unfold cutOff
  split_ifs
  · exact hg U
  · exact hg ∅

/-! ## 3. The pieces together -/

/-- **What is known about the laws of the interface**, for given numbers.
`close`: in the long cylinder the law and the weight `surfaceWeight` agree on `capped L` up to a
constant `A` and a factor `B ≤ 3`.
`rare`: other interfaces are rare.
`agree` and `vari_le`: from the long cylinder to the true law in the region `D`. -/
structure LawsAgree (β : ℝ) (L H : ℕ) (r δ : ℝ) (Q : Finset (Site k))
    (D : Finset (Site (k + 1))) : Prop where
  close : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ B ^ 2 ≤ 9 ∧ ∀ U ∈ capped L (cylinder Q H H),
    A * surfaceWeight β Q H U ≤ B * massOf β (ground k) (cylinder Q H H) U ∧
      massOf β (ground k) (cylinder Q H H) U ≤ A * surfaceWeight β Q H U * B
  rare : chance (flatInterfaces (cylinder Q H H)) (massOf β (ground k) (cylinder Q H H))
    (fun U ↦ U ∉ capped L (cylinder Q H H)) ≤ δ
  agree : ∀ U ∈ flatInterfaces D, InSlab r U →
    massOf β (ground k) (cylinder Q H H) U ≤ 2 * massOf β (ground k) D U
  vari_le : ∀ (g : Finset (Site (k + 1)) → ℝ) (a b : ℝ), Within g a b →
    vari (flatInterfaces D) (massOf β (ground k) D) g ≤
      2 * vari (flatInterfaces (cylinder Q H H)) (massOf β (ground k) (cylinder Q H H))
        (cutOff r g) + δ * (b - a) ^ 2

theorem capped_subset (L : ℕ) (Λ : Finset (Site (k + 1))) : capped L Λ ⊆ flatInterfaces Λ :=
  Finset.filter_subset _ _

theorem surfaceWeight_pos (β : ℝ) (Q : Finset (Site k)) (H : ℕ) (U : Finset (Site (k + 1))) :
    0 < surfaceWeight β Q H U :=
  Real.exp_pos _

/-- The first condition of `LawsAgree`, from the statements `MassForm` and `Removal`. -/
theorem close_of_mass (hβ₀ : 0 ≤ β) {Q : Finset (Site k)} {L H : ℕ}
    (hA : ∃ A : ℝ, 0 < A ∧ ∀ U ∈ flatInterfaces (cylinder Q H H), InSlab ((H : ℝ) / 2 + 1) U →
      A * surfaceWeight β Q H U * Real.exp (-Real.exp (-(β * H / 8))) ≤
          massOf β (ground k) (cylinder Q H H) U ∧
        massOf β (ground k) (cylinder Q H H) U ≤
          A * surfaceWeight β Q H U * Real.exp (Real.exp (-(β * H / 8))))
    (hcap : ∀ U ∈ capped L (cylinder Q H H), InSlab ((H : ℝ) / 2 + 1) U) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ B ^ 2 ≤ 9 ∧ ∀ U ∈ capped L (cylinder Q H H),
      A * surfaceWeight β Q H U ≤ B * massOf β (ground k) (cylinder Q H H) U ∧
        massOf β (ground k) (cylinder Q H H) U ≤ A * surfaceWeight β Q H U * B := by
  obtain ⟨A, hA₀, hA⟩ := hA
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (-(β * H / 8)) := ⟨_, rfl⟩
  rw [← hx] at hA
  have hx₁ : x ≤ 1 := by
    rw [hx]
    refine Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)
    exact div_nonneg (mul_nonneg hβ₀ (Nat.cast_nonneg _)) (by norm_num)
  have hB : 0 < Real.exp x := Real.exp_pos x
  have hB₃ : Real.exp x ≤ 3 := by
    have h := Real.exp_le_exp.2 hx₁
    have h' := Real.exp_one_lt_d9
    linarith
  have hB₉ : Real.exp x ^ 2 ≤ 9 := by
    calc Real.exp x ^ 2 = Real.exp x * Real.exp x := sq _
      _ ≤ 3 * 3 := mul_le_mul hB₃ hB₃ hB.le (by norm_num)
      _ = 9 := by norm_num
  refine ⟨A, Real.exp x, hA₀, hB, hB₉, fun U hU ↦ ?_⟩
  have h₁ := hA U (capped_subset L _ hU) (hcap U hU)
  refine ⟨?_, h₁.2⟩
  have h₂ := mul_le_mul_of_nonneg_left h₁.1 hB.le
  have e : Real.exp x * (A * surfaceWeight β Q H U * Real.exp (-x)) =
      A * surfaceWeight β Q H U := by
    calc Real.exp x * (A * surfaceWeight β Q H U * Real.exp (-x))
        = A * surfaceWeight β Q H U * (Real.exp x * Real.exp (-x)) := by ring
      _ = A * surfaceWeight β Q H U := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rwa [e] at h₂

/-- **The variance of `f`**, if the conditional mean relaxes; this is the hypothesis `h₄`. -/
theorem vari_le_of_pieces (hk : 1 ≤ k) (hβ : coldFrom (k + 1) ≤ β) {Q : Finset (Site k)}
    {L H : ℕ} {r α δ ε : ℝ} (hD : Escapes (ground k) D) (h : LawsAgree β L H r δ Q D)
    {f : Finset (Site (k + 1)) → ℝ} (hf : Within f a b)
    (h₄ : vari (capped L (cylinder Q H H)) (surfaceWeight β Q H)
      (cutOff r (meanOf β (ground k) D f)) ≤
        α * flipEnergy β (ground k) D f + ε * (b - a) ^ 2) (n : ℕ) :
    vari D.powerset (prob β (ground k) D) f ≤
      ((D.card : ℝ) ^ 2 * Real.exp (3 * β * n) + 18 * α) * flipEnergy β (ground k) D f +
        (D.card * Real.exp (-(β - coldFrom (k + 1)) * n) + 18 * ε + 3 * δ) * (b - a) ^ 2 := by
  have hd : 2 ≤ k + 1 := by omega
  have hab : a ≤ b := (hf ∅).1.trans (hf ∅).2
  have h₁ := vari_le_interfaces (β := β) hk hD f
  have h₂ : ∑ U ∈ flatInterfaces D, varOf β (ground k) D f U ≤
      (D.card : ℝ) ^ 2 * Real.exp (3 * β * n) * flipEnergy β (ground k) D f +
        D.card * Real.exp (-(β - coldFrom (k + 1)) * n) * (b - a) ^ 2 :=
    sum_varOf_interfaces_le hd hβ hD (fun W _ ↦ hf W) n
  have h₃ := h.vari_le _ a b (meanOf_mem (β := β) (D := D) hf)
  obtain ⟨g, hg⟩ : ∃ g, g = cutOff r (meanOf β (ground k) D f) := ⟨_, rfl⟩
  have hgab : Within g a b := by
    rw [hg]
    exact cutOff_mem (meanOf_mem hf) r
  rw [← hg] at h₃ h₄
  obtain ⟨A, B, -, hB, hB₉, hAB⟩ := h.close
  have hw := surfaceWeight_pos β Q H
  have h₅ := vari_le_of_close (g := g) (capped_subset L (cylinder Q H H))
    (fun U _ ↦ (massOf_pos (β := β) U).le) (sum_massOf hk (escapes_cylinder Q H H))
    (fun U _ ↦ hw U) hB (A := A) (fun U hU ↦ (hAB U hU).1) (fun U hU ↦ (hAB U hU).2) hab
    fun U _ ↦ hgab U
  have hV : 0 ≤ vari (capped L (cylinder Q H H)) (surfaceWeight β Q H) g :=
    vari_nonneg (fun U _ ↦ (hw U).le) g
  have h₆ := mul_le_mul_of_nonneg_right hB₉ hV
  have h₇ := mul_le_mul_of_nonneg_right h.rare (sq_nonneg (b - a))
  linarith

/-- **The conditional mean relaxes**, if there is a class `T` of typical interfaces with paths that
remove a group.  The groups relax one at a time (`hrelax`); outside of `T` the function is replaced
by a constant; and inside of `T` the paths compare the conditional means before and after a group is
removed. -/
theorem vari_capped_le (hk : 1 ≤ k) (hβ : coldFrom (k + 1) ≤ β) {Q : Finset (Site k)}
    {L H K N n : ℕ} {r R δ ε : ℝ} (h : LawsAgree β L H r δ Q D) (hδ : δ ≤ 1 / 2)
    (hD : IsRegion Q H R D) (hrR : r ≤ R)
    (hrelax : ∀ g : Finset (Site (k + 1)) → ℝ,
      vari (capped L (cylinder Q H H)) (surfaceWeight β Q H) g ≤
        2 * avg (capped L (cylinder Q H H)) (surfaceWeight β Q H)
          fun U ↦ ∑ G ∈ groupsOf U, (g U - g (remove U G)) ^ 2)
    {T : Finset (Finset (Site (k + 1)))} (hTS : T ⊆ capped L (cylinder Q H H))
    (hT₁ : ∀ U ∈ T, ∀ G ∈ groupsOf U, remove U G ∈ T) (hT₂ : ∀ U ∈ T, InSlab r U)
    (hT₃ : chance (capped L (cylinder Q H H)) (surfaceWeight β Q H) (fun U ↦ U ∉ T) ≤ ε)
    (hN : ∀ U ∈ capped L (cylinder Q H H), (groupsOf U).card ≤ N) {Lab : Type}
    {len : Pairs k → ℕ} {W : Pairs k → ℕ → Finset (Site (k + 1))}
    {v : Pairs k → ℕ → Site (k + 1)} {label : Pairs k → ℕ → Lab}
    (hpath : LabelledPaths β D T K len W v label) {f : Finset (Site (k + 1)) → ℝ}
    (hf : Within f a b) (hn : 2 * (k + 1) ≤ n) :
    vari (capped L (cylinder Q H H)) (surfaceWeight β Q H)
        (cutOff r (meanOf β (ground k) D f)) ≤
      5184 * (K : ℝ) ^ 5 * (D.card : ℝ) ^ 3 * Real.exp (3 * β * n) *
          flipEnergy β (ground k) D f +
        (1728 * (K : ℝ) ^ 5 * (D.card : ℝ) ^ 2 * Real.exp (-(β - coldFrom (k + 1)) * n) +
          (4 * N + 2) * ε) * (b - a) ^ 2 := by
  classical
  have hsum := hpath.sum_le hk hβ hD.escapes hf hn
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 6 * (K : ℝ) ^ 5 *
      (6 * (D.card : ℝ) ^ 3 * Real.exp (3 * β * n) * flipEnergy β (ground k) D f +
        2 * (D.card : ℝ) ^ 2 * Real.exp (-(β - coldFrom (k + 1)) * n) * (b - a) ^ 2) := ⟨_, rfl⟩
  rw [← hP] at hsum
  obtain ⟨A, B, hA, hB, hB₉, hAB⟩ := h.close
  have hrare := h.rare
  have hSF := capped_subset L (cylinder Q H H)
  have hw := surfaceWeight_pos β Q H
  obtain ⟨S, hS⟩ : ∃ S, S = capped L (cylinder Q H H) := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w, w = surfaceWeight β Q H := ⟨_, rfl⟩
  rw [← hS] at hrelax hTS hT₃ hN hAB hrare hSF ⊢
  rw [← hw'] at hrelax hT₃ hAB hw ⊢
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = meanOf β (ground k) D f := ⟨_, rfl⟩
  have hg₀ab : Within g₀ a b := by
    rw [hg₀]
    exact meanOf_mem hf
  rw [← hg₀] at hsum ⊢
  have ho : 0 ≤ (b - a) ^ 2 := sq_nonneg _
  -- the total weight
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∑ U ∈ S, w U := ⟨_, rfl⟩
  have hZ₁ : 1 ≤ 2 * (A * B * Z) := by
    have h₁ := sum_massOf (β := β) hk (escapes_cylinder Q H H)
    have h₂ := sum_sdiff_eq (p := massOf β (ground k) (cylinder Q H H)) hSF
      (by rw [h₁]; exact one_pos)
    have h₃ := Finset.sum_sdiff (f := massOf β (ground k) (cylinder Q H H)) hSF
    rw [h₁, mul_one] at h₂
    rw [h₁, h₂] at h₃
    have h₄ : ∑ U ∈ S, massOf β (ground k) (cylinder Q H H) U ≤ A * B * Z := by
      rw [hZ, Finset.mul_sum]
      refine Finset.sum_le_sum fun U hU ↦ (hAB U hU).2.trans (le_of_eq ?_)
      ring
    linarith
  have hZ₀ : 0 < Z := by
    by_contra hcon
    have h₁ : A * B * Z ≤ A * B * 0 :=
      mul_le_mul_of_nonneg_left (not_lt.1 hcon) (mul_pos hA hB).le
    linarith
  have hW : 0 < ∑ U ∈ S, w U := by
    rw [← hZ]
    exact hZ₀
  -- the weight of a typical interface under the true law
  have hTD : ∀ U ∈ T, w U ≤ 36 * Z * massOf β (ground k) D U := by
    intro U hU
    have hUS := hTS hU
    have hUF := mem_flatInterfaces.1 (hSF hUS)
    have hUD : U ∈ flatInterfaces D := by
      refine mem_flatInterfaces.2 ⟨fun x hx ↦ ?_, hUF.2⟩
      have h₁ := hT₂ U hU x hx
      exact hD.free x (hUF.1 hx) (by linarith [h₁.1]) (by linarith [h₁.2])
    have h₂ := h.agree U hUD (hT₂ U hU)
    have hm := massOf_pos (β := β) (η := ground k) (Λ := D) U
    obtain ⟨m, hm'⟩ : ∃ m : ℝ, m = massOf β (ground k) D U := ⟨_, rfl⟩
    rw [← hm'] at h₂ hm ⊢
    have h₃ : 0 ≤ B * (2 * m) := mul_nonneg hB.le (by linarith)
    have h₄ := mul_le_mul_of_nonneg_right hB₉ (mul_pos hZ₀ hm).le
    have h₅ : A * w U ≤ A * (36 * Z * m) := by
      calc A * w U ≤ B * massOf β (ground k) (cylinder Q H H) U := (hAB U hUS).1
        _ ≤ B * (2 * m) := mul_le_mul_of_nonneg_left h₂ hB.le
        _ ≤ B * (2 * m) * (2 * (A * B * Z)) := le_mul_of_one_le_right h₃ hZ₁
        _ = A * (4 * (B ^ 2 * (Z * m))) := by ring
        _ ≤ A * (36 * Z * m) := mul_le_mul_of_nonneg_left (by linarith) hA.le
    exact le_of_mul_le_mul_left h₅ hA
  -- outside of `T` the function is replaced by a constant
  obtain ⟨g, hg⟩ : ∃ g, g = cutOff r g₀ := ⟨_, rfl⟩
  have hgab : Within g a b := by
    rw [hg]
    exact cutOff_mem hg₀ab r
  have hgT : ∀ U ∈ T, g U = g₀ U := by
    intro U hU
    rw [hg]
    unfold cutOff
    exact ite_eq_left (hT₂ U hU)
  rw [← hg]
  obtain ⟨q, hq⟩ : ∃ q : Finset (Site (k + 1)) → ℝ, ∀ U, q U = if U ∈ T then g₀ U else a :=
    ⟨_, fun _ ↦ rfl⟩
  have hqT : ∀ U ∈ T, q U = g₀ U := fun U hU ↦ (hq U).trans (ite_eq_left hU)
  have hqab : Within q a b := by
    intro U
    by_cases hU : U ∈ T
    · rw [hqT U hU]
      exact hg₀ab U
    · rw [hq U, ite_eq_right hU]
      exact ⟨le_rfl, (hf ∅).1.trans (hf ∅).2⟩
  have hcut := vari_le_cut (g := g) (q := q) hTS (fun U _ ↦ (hw U).le) hW
    (fun U _ ↦ hgab U) (fun U _ ↦ hqab U) fun U hU ↦ (hqT U hU).trans (hgT U hU).symm
  -- the groups relax
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Finset (Site (k + 1)) → ℝ, ∀ U,
      Φ U = ∑ G ∈ groupsOf U, (q U - q (remove U G)) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have hrel : vari S w q ≤ 2 * ((∑ U ∈ S, w U * Φ U) / Z) := by
    have e : (fun U ↦ ∑ G ∈ groupsOf U, (q U - q (remove U G)) ^ 2) = Φ :=
      funext fun U ↦ (hΦ U).symm
    have h₁ := hrelax q
    rw [e] at h₁
    rw [hZ]
    exact h₁
  have h₁ : ∑ U ∈ S \ T, w U * Φ U ≤ ε * Z * (N * (b - a) ^ 2) := by
    have h₂ : ∀ U ∈ S \ T, w U * Φ U ≤ w U * (N * (b - a) ^ 2) := by
      intro U hU
      refine mul_le_mul_of_nonneg_left ?_ (hw U).le
      rw [hΦ U]
      calc ∑ G ∈ groupsOf U, (q U - q (remove U G)) ^ 2
          ≤ ∑ _G ∈ groupsOf U, (b - a) ^ 2 := by
            refine Finset.sum_le_sum fun G _ ↦ ?_
            have h₃ := hqab U
            have h₄ := hqab (remove U G)
            exact sq_le_sq' (by linarith [h₃.1, h₄.2]) (by linarith [h₃.2, h₄.1])
        _ = (groupsOf U).card * (b - a) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ N * (b - a) ^ 2 := mul_le_mul_of_nonneg_right
            (Nat.cast_le.2 (hN U (Finset.mem_sdiff.1 hU).1)) ho
    refine (Finset.sum_le_sum h₂).trans ?_
    rw [← Finset.sum_mul, sum_sdiff_eq hTS hW, ← hZ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT₃ hZ₀.le)
      (mul_nonneg (Nat.cast_nonneg _) ho)
  have hpairs : ∑ i ∈ T.sigma groupsOf,
      massOf β (ground k) D i.1 * (g₀ i.1 - g₀ (remove i.1 i.2)) ^ 2 =
        ∑ U ∈ T, ∑ G ∈ groupsOf U, massOf β (ground k) D U * (g₀ U - g₀ (remove U G)) ^ 2 :=
    Finset.sum_sigma _ _ _
  have h₂ : ∑ U ∈ T, w U * Φ U ≤ 36 * Z * P := by
    calc ∑ U ∈ T, w U * Φ U
        ≤ ∑ U ∈ T, 36 * Z * ∑ G ∈ groupsOf U,
            massOf β (ground k) D U * (g₀ U - g₀ (remove U G)) ^ 2 := by
          refine Finset.sum_le_sum fun U hU ↦ ?_
          have e : Φ U = ∑ G ∈ groupsOf U, (g₀ U - g₀ (remove U G)) ^ 2 := by
            rw [hΦ U]
            exact Finset.sum_congr rfl fun G hG ↦ by rw [hqT U hU, hqT _ (hT₁ U hU G hG)]
          rw [e, ← Finset.mul_sum, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hTD U hU) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = 36 * Z * ∑ i ∈ T.sigma groupsOf,
            massOf β (ground k) D i.1 * (g₀ i.1 - g₀ (remove i.1 i.2)) ^ 2 := by
          rw [hpairs, Finset.mul_sum]
      _ ≤ 36 * Z * P := mul_le_mul_of_nonneg_left hsum (by linarith)
  have h₃ : (∑ U ∈ S, w U * Φ U) / Z ≤ ε * (N * (b - a) ^ 2) + 36 * P := by
    rw [div_le_iff₀ hZ₀, ← Finset.sum_sdiff (f := fun U ↦ w U * Φ U) hTS]
    linarith
  have h₄ := mul_le_mul_of_nonneg_right hT₃ ho
  have h₅ : vari S w g ≤ 144 * P + (4 * N + 2) * ε * (b - a) ^ 2 := by linarith
  refine h₅.trans (le_of_eq ?_)
  rw [hP]
  ring

end Interface

end ColdIsing.Flat
