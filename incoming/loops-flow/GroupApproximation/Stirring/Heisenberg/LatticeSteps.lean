import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic

/-!
# Nearest-neighbour steps and paths in `ℤ^d`

Taken from OpenAI's Lean proof, <https://github.com/openai/math>, file
`lean/OAI/MathematicalPhysics/Heisenberg/CycleWeights.lean`,
commit `d8a83e95f2784780115951f4e26343f0de305676`, Apache License, Version 2.0.
Changed here: imports; last part of CycleWeights.lean, namespace Geometry; names adjusted to Mathlib v4.32.  The mathematics is in
OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet* (2026), Sections 5 and 6.
-/

set_option autoImplicit false

namespace OAI

noncomputable section

open scoped Classical
namespace Heisenberg.Geometry
abbrev Site (d : ℕ) := Fin d → ℤ

def Step {d : ℕ} (x y : Site d) : Prop :=
  ∃ j, (y j = x j + 1 ∨ x j = y j + 1) ∧ ∀ k, k ≠ j → y k = x k

def Box {d : ℕ} (r : ℤ) : Set (Site d) := {x | ∀ j, |x j| ≤ r}
def Shell {d : ℕ} (r : ℤ) : Set (Site d) := {x | x ∈ Box r ∧ ∃ j, |x j| = r}

def Reach {d : ℕ} (U : Set (Site d)) (x y : Site d) : Prop :=
  Relation.ReflTransGen (fun a b => Step a b ∧ a ∈ U ∧ b ∈ U) x y

lemma step_symm {d : ℕ} {x y : Site d} (h : Step x y) : Step y x := by
  obtain ⟨j, h, hj⟩ := h
  exact ⟨j, h.symm, fun k hk => (hj k hk).symm⟩

lemma reach_refl {d : ℕ} (U : Set (Site d)) (x : Site d) : Reach U x x :=
  Relation.ReflTransGen.refl

lemma reach_trans {d : ℕ} {U : Set (Site d)} {x y z : Site d}
    (hxy : Reach U x y) (hyz : Reach U y z) : Reach U x z := hxy.trans hyz

lemma reach_symm {d : ℕ} {U : Set (Site d)} {x y : Site d}
    (hxy : Reach U x y) : Reach U y x := by
  induction hxy with
  | refl => exact reach_refl U x
  | @tail b c hab hbc ih =>
    exact (Relation.ReflTransGen.single ⟨step_symm hbc.1, hbc.2.2, hbc.2.1⟩).trans ih

lemma reach_mono {d : ℕ} {U W : Set (Site d)} {x y : Site d}
    (hUW : U ⊆ W) (hxy : Reach U x y) : Reach W x y :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, hUW h.2.1, hUW h.2.2⟩) x y hxy

lemma step_update_succ {d : ℕ} (x : Site d) (j : Fin d) (a : ℤ) :
    Step (Function.update x j a) (Function.update x j (a + 1)) := by
  refine ⟨j, Or.inl ?_, ?_⟩
  · simp
  · intro k hk
    simp [Function.update_of_ne hk]

lemma reach_axis_nat {d : ℕ} (U : Set (Site d)) (x : Site d) (j : Fin d)
    (a : ℤ) (n : ℕ) (hU : ∀ k : ℕ, k ≤ n → Function.update x j (a + k) ∈ U) :
    Reach U (Function.update x j a) (Function.update x j (a + n)) := by
  induction n with
  | zero => simpa using reach_refl U (Function.update x j a)
  | succ n ih =>
    apply reach_trans (ih (fun k hk => hU k (by omega)))
    apply Relation.ReflTransGen.single
    refine ⟨?_, hU n (by omega), hU (n + 1) le_rfl⟩
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using step_update_succ x j (a + n)

lemma reach_axis {d : ℕ} (U : Set (Site d)) (x : Site d) (j : Fin d)
    (a b : ℤ) (hU : ∀ t, min a b ≤ t → t ≤ max a b → Function.update x j t ∈ U) :
    Reach U (Function.update x j a) (Function.update x j b) := by
  wlog hab : a ≤ b generalizing a b
  · exact reach_symm (this b a (by simpa [min_comm, max_comm] using hU) (by omega))
  have he : a + ((b - a).toNat : ℤ) = b := by omega
  rw [← he]
  apply reach_axis_nat
  intro k hk
  apply hU
  · simp only [min_eq_left hab]; omega
  · simp only [max_eq_right hab]; omega

end Heisenberg.Geometry

end

end OAI
