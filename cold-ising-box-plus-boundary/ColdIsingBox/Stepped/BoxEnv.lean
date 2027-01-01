/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Decorated
public import ColdIsingBox.Stepped.Field
public import ColdIsingBox.Stepped.Cut
public import ColdIsingBox.Stepped.Glue

/-!
# Environments with a two-valued step (P7 L12)

The heights `g x = 0 ↔ h (x 0) ≤ x 1`, where `h` takes one value for `x 0 ≤ 0` and one for
`x 0 > 0`, are those of the far field of a block with straight tails.  They are tame, and escape
every square which contains the step.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site Escapes)
open ColdIsing.Frame (Sizes)

variable {τ c₁ c₂ : ℤ} {K H L M Rm : ℕ}

/-- The two-valued step. -/
def stepG (τ c₁ c₂ : ℤ) (x : Cell 2) : ℤ := if (if x 0 ≤ τ then c₁ else c₂) ≤ x 1 then 0 else 1

theorem stepG_cases (τ c₁ c₂ : ℤ) (x : Cell 2) :
    stepG τ c₁ c₂ x = 0 ∨ stepG τ c₁ c₂ x = 1 := by
  unfold stepG
  split_ifs <;> simp

/-- **The step is tame.** -/
theorem tame_stepG (τ c₁ c₂ : ℤ) : Tame (stepG τ c₁ c₂) := by
  intro a ha
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = 0 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ → ℤ, ∀ t, σ t = t + 2 * (if t < 0 then c₁ else c₂) :=
    ⟨_, fun _ ↦ rfl⟩
  have line_eq : ∀ (c : ℤ) (x : Cell 2),
      line s 0 (2 * c) x = flat (if c ≤ x 1 then 0 else 1) := by
    intro c x
    change flat (if lineP 0 (2 * c) (tm s x) < sm x then 0 else 1) = _
    have key : lineP 0 (2 * c) (tm s x) < sm x ↔ c ≤ x 1 := by
      unfold lineP tm sm
      omega
    rw [if_congr key rfl rfl]
  have diag_eq : ∀ x : Cell 2, diag s σ x =
      flat (if (if tm s x < 0 then c₁ else c₂) ≤ x 1 then 0 else 1) := by
    intro x
    change flat (if σ (tm s x) < sm x then 0 else 1) = _
    have key : σ (tm s x) < sm x ↔ (if tm s x < 0 then c₁ else c₂) ≤ x 1 := by
      rw [hσ]
      split_ifs <;> (unfold tm sm; omega)
    rw [if_congr key rfl rfl]
  have differ : {x : Cell 2 | flat (stepG τ c₁ c₂ x) ≠ diag s σ x}.Finite := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = |τ| + |c₁| + |c₂| + 2 := ⟨_, rfl⟩
    have a1 := abs_le.1 (le_refl |c₁|)
    have a2 := abs_le.1 (le_refl |c₂|)
    have a3 := abs_le.1 (le_refl |τ|)
    refine (((Finset.Icc (-m) m) ×ˢ (Finset.Icc (-m) m)).image
      fun p : ℤ × ℤ ↦ (![p.1, p.2] : Cell 2)).finite_toSet.subset fun x hx ↦ ?_
    refine mem_coe.2 (mem_image.2 ⟨(x 0, x 1), ?_, ?_⟩)
    swap
    · funext i
      have two : i = 0 ∨ i = 1 :=
        (Fin.forall_fin_two (p := fun k : Fin 2 ↦ k = 0 ∨ k = 1)).2
          ⟨Or.inl rfl, Or.inr rfl⟩ i
      rcases two with rfl | rfl <;> rfl
    have hx' : ¬((if x 0 ≤ τ then c₁ else c₂) ≤ x 1 ↔
        (if tm s x < 0 then c₁ else c₂) ≤ x 1) := fun q ↦ by
      refine hx ?_
      rw [diag_eq]
      unfold stepG
      rw [if_congr q rfl rfl]
    unfold tm at hx'
    rw [mem_product, Finset.mem_Icc, Finset.mem_Icc]
    split_ifs at hx' <;> omega
  have near : NearPath s σ a := by
    refine ⟨ha.column, (ha.finite.union differ).subset fun x hx ↦ ?_⟩
    by_cases e : a x = flat (stepG τ c₁ c₂ x)
    · exact Or.inr fun q ↦ hx (e.trans q)
    · exact Or.inl e
  refine few_of_tail near ?_
  obtain ⟨N, hN⟩ := (near.finite.image fun x ↦ |tm s x|).bddAbove
  refine ⟨N.toNat + 2, fun t ht ↦ ?_⟩
  have out : ∀ x : Cell 2, t ≤ tm s x → tm s x ≤ t + 1 → a x = diag s σ x := by
    intro x l u
    by_contra ne
    have := hN ⟨x, ne, rfl⟩
    have b := abs_le.1 this
    rcases le_abs.1 ht with h | h <;> omega
  have side : ∀ c : ℤ, (∀ x : Cell 2, t ≤ tm s x → tm s x ≤ t + 1 →
      (if tm s x < 0 then c₁ else c₂) = c) → texc s a t = 0 := by
    intro c hc
    have e : texc s a t = texc s (line s 0 (2 * c)) t := by
      refine texc_congr fun x l u ↦ ?_
      rw [out x l u, diag_eq, line_eq, hc x l u]
    rw [e]
    exact texc_line (by omega) t
  rcases le_abs.1 ht with h | h
  · exact side c₂ fun x l u ↦ if_neg (by omega)
  · exact side c₁ fun x l u ↦ if_pos (by omega)

/-- The square of half side `K` is escaped by the step. -/
theorem escapes_stepG (h₁ : |c₁| ≤ K) (h₂ : |c₂| ≤ K) :
    Escapes (fun x ↦ (stepG τ c₁ c₂ x : ZMod 2)) (Groups.cube (0 : Cell 2) K) := by
  intro x hx
  have a1 := abs_le.1 h₁
  have a2 := abs_le.1 h₂
  have out : ¬∀ i : Fin 2, (x i).natAbs ≤ K := fun q ↦ by
    refine hx (Groups.mem_cube.2 (Groups.gap_le_iff.2 fun i ↦ ?_))
    have := q i
    simp only [Pi.zero_apply]
    omega
  have two : ¬(x 0).natAbs ≤ K ∨ ¬(x 1).natAbs ≤ K := by
    by_contra q
    refine out fun i ↦ ?_
    have t : i = 0 ∨ i = 1 :=
        (Fin.forall_fin_two (p := fun k : Fin 2 ↦ k = 0 ∨ k = 1)).2
          ⟨Or.inl rfl, Or.inr rfl⟩ i
    rcases t with rfl | rfl <;> omega
  have outside : ∀ y : Cell 2, (¬(y 0).natAbs ≤ K ∨ ¬(y 1).natAbs ≤ K) →
      y ∉ Groups.cube (0 : Cell 2) K := by
    intro y hy mem
    have g := Groups.mem_cube.1 mem
    have a := Groups.natAbs_le_gap (0 : Cell 2) y 0
    have b := Groups.natAbs_le_gap (0 : Cell 2) y 1
    simp only [Pi.zero_apply] at a b
    omega
  have co : ∀ v : ℤ, (x + Pi.single 1 v : Cell 2) 0 = x 0 ∧
      (x + Pi.single 1 v : Cell 2) 1 = x 1 + v := by
    intro v
    simp [Pi.add_apply]
  refine ⟨1, ?_⟩
  by_cases z : (if x 0 ≤ τ then c₁ else c₂) ≤ x 1
  · refine Or.inl fun n ↦ ⟨outside _ ?_, ?_⟩
    · obtain ⟨e0, e1⟩ := co n
      rw [e0, e1]
      split_ifs at z <;> omega
    · obtain ⟨e0, e1⟩ := co n
      have a : stepG τ c₁ c₂ (x + Pi.single 1 (n : ℤ)) = stepG τ c₁ c₂ x := by
        unfold stepG
        rw [e0, e1, if_pos z, if_pos (le_trans z (by omega))]
      exact congrArg (fun k : ℤ ↦ (k : ZMod 2)) a
  · refine Or.inr fun n ↦ ⟨outside _ ?_, ?_⟩
    · obtain ⟨e0, e1⟩ := co (-n)
      rw [e0, e1]
      split_ifs at z <;> omega
    · obtain ⟨e0, e1⟩ := co (-n)
      have a : stepG τ c₁ c₂ (x + Pi.single 1 (-(n : ℤ))) = stepG τ c₁ c₂ x := by
        unfold stepG
        rw [e0, e1, if_neg z, if_neg (fun q ↦ z (le_trans q (by omega)))]
      exact congrArg (fun k : ℤ ↦ (k : ZMod 2)) a

theorem stepData_stepG (h₁ : |c₁| ≤ K) (h₂ : |c₂| ≤ K) (hH : 8 ≤ H) :
    StepData (stepG τ c₁ c₂) (Groups.cube (0 : Cell 2) K) H :=
  ⟨tame_stepG τ c₁ c₂, stepG_cases τ c₁ c₂, escapes_stepG h₁ h₂, hH⟩

/-- **A field which is the step outside the box, in one group and low, gives an environment.** -/
theorem env_step {g : Cell 2 → ℤ} {Q : Finset (Contours.Site 2)} {a : Cell 2 → Col}
    (data : StepData g Q H) (sizes : Sizes 2 L H M Q) (room : Room H Rm)
    (ha : IsConfig g a) (hi : IsInterface a) (hout : ∀ x, x ∉ Q → a x = flat (g x))
    (low : Low g Rm a) (std : OneGroup a) : Env g Q H L M Rm (rest a) (family a) := by
  have high : Low g H a := by
    intro x z hz
    have := room.room
    exact low x z (by omega)
  refine ⟨data, sizes, room, special_of_field le_rfl data ha hi hout high std, ?_⟩
  rw [compose_field le_rfl data ha]
  exact low

end ColdIsing.Stepped
