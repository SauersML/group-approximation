/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.BlockLow
public import ColdIsingBox.Stepped.Mirror

/-!
# The environment of the mirror image of a translated block (P7 L12)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site Escapes)
open ColdIsing.Frame (Sizes)

variable {s τ c₁ c₂ : ℤ} {r N₀ : ℕ} {B : Block r N₀ s} {K H : ℕ}

/-- A set of walls is finite when it is finite for the image under a symmetry. -/
theorem few_of_map (σ : CellSym 2) {a : Cell 2 → Col} (h : FewWalls (σ.map a)) : FewWalls a := by
  have inj : Function.Injective fun w : Set (Piece 2) ↦ σ.π '' w :=
    Set.image_injective.2 σ.π.injective
  refine Set.Finite.of_finite_image (f := fun w ↦ σ.π '' w) (Set.Finite.subset h ?_)
    inj.injOn
  rintro _ ⟨w, ⟨hw, fin⟩, rfl⟩
  refine ⟨?_, fin.image _⟩
  rw [σ.bad_map]
  exact σ.isWall_image hw

/-- The heights of the mirror image. -/
def mirG (g : Cell 2 → ℤ) (x : Cell 2) : ℤ := 1 - g (mirrorCell x)

theorem mir_flat_mirG (g : Cell 2 → ℤ) (x : Cell 2) :
    mirrorCol 1 (flat (mirG g x)) = flat (g (mirrorCell x)) := by
  rw [mirrorCol_flat]
  exact congrArg flat (sub_sub_cancel _ _)

theorem isConfig_mir_of {g : Cell 2 → ℤ} {a : Cell 2 → Col} (h : IsConfig (mirG g) a) :
    IsConfig g (mir.map a) :=
  mir.isConfig_map (g := mirG g) (g' := g) (fun x ↦ mir_flat_mirG g x) h

theorem tame_mirG {g : Cell 2 → ℤ} (h : Tame g) : Tame (mirG g) := fun _ ha ↦
  few_of_map mir (h _ (isConfig_mir_of ha))

theorem mirG_cases {g : Cell 2 → ℤ} (h : ∀ x, g x = 0 ∨ g x = 1) (x : Cell 2) :
    mirG g x = 0 ∨ mirG g x = 1 := by
  unfold mirG
  rcases h (mirrorCell x) with e | e <;> omega

theorem escapes_mirG (h₁ : |c₁| ≤ K) (h₂ : |c₂| ≤ K) :
    Escapes (fun x ↦ (mirG (stepG τ c₁ c₂) x : ZMod 2)) (Groups.cube (0 : Cell 2) K) := by
  intro x hx
  have a1 := abs_le.1 h₁
  have a2 := abs_le.1 h₂
  have m0 : ∀ y : Cell 2, mirrorCell y 0 = -y 1 - 1 := fun y ↦ by
    rw [mirrorCell_apply]
    rfl
  have m1 : ∀ y : Cell 2, mirrorCell y 1 = -y 0 - 1 := fun y ↦ by
    rw [mirrorCell_apply]
    rfl
  have val : ∀ y : Cell 2, mirG (stepG τ c₁ c₂) y =
      if (if -y 1 - 1 ≤ τ then c₁ else c₂) ≤ -y 0 - 1 then 1 else 0 := by
    intro y
    unfold mirG stepG
    rw [m0, m1]
    split_ifs <;> omega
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
  have co : ∀ v : ℤ, (x + Pi.single 0 v : Cell 2) 0 = x 0 + v ∧
      (x + Pi.single 0 v : Cell 2) 1 = x 1 := by
    intro v
    simp [Pi.add_apply]
  refine ⟨0, ?_⟩
  by_cases z : (if -x 1 - 1 ≤ τ then c₁ else c₂) ≤ -x 0 - 1
  · refine Or.inr fun n ↦ ⟨outside _ ?_, ?_⟩
    · obtain ⟨e0, e1⟩ := co (-n)
      rw [e0, e1]
      split_ifs at z <;> omega
    · obtain ⟨e0, e1⟩ := co (-n)
      have a : mirG (stepG τ c₁ c₂) (x + Pi.single 0 (-(n : ℤ))) =
          mirG (stepG τ c₁ c₂) x := by
        rw [val, val, e0, e1, if_pos z, if_pos (le_trans z (by omega))]
      exact congrArg (fun k : ℤ ↦ (k : ZMod 2)) a
  · refine Or.inl fun n ↦ ⟨outside _ ?_, ?_⟩
    · obtain ⟨e0, e1⟩ := co n
      rw [e0, e1]
      split_ifs at z <;> omega
    · obtain ⟨e0, e1⟩ := co n
      have a : mirG (stepG τ c₁ c₂) (x + Pi.single 0 (n : ℤ)) = mirG (stepG τ c₁ c₂) x := by
        rw [val, val, e0, e1, if_neg z, if_neg (fun q ↦ z (le_trans q (by omega)))]
      exact congrArg (fun k : ℤ ↦ (k : ZMod 2)) a

theorem stepData_mirG (h₁ : |c₁| ≤ K) (h₂ : |c₂| ≤ K) (hH : 8 ≤ H) :
    StepData (mirG (stepG τ c₁ c₂)) (Groups.cube (0 : Cell 2) K) H :=
  ⟨tame_mirG (tame_stepG τ c₁ c₂), mirG_cases (stepG_cases τ c₁ c₂), escapes_mirG h₁ h₂, hH⟩

/-- **The environment of the mirror image of a translated normal block.** -/
theorem Block.env_mir (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E) (w : Cell 2)
    {H L M Rm : ℕ} (hK : B.side E + |w 0| + |w 1| + 1 ≤ K) (hH : 8 ≤ H)
    (low : 2 * E + 4 ≤ Rm) (room : Room H Rm)
    (sizes : Sizes 2 L H M (Groups.cube (0 : Cell 2) K)) :
    Env (mirG (stepG (-w 0) (B.c₁ - w 1) (B.c₂ - w 1))) (Groups.cube (0 : Cell 2) K) H L M Rm
      (rest (mir.map fun x ↦ B.b (x + w))) (family (mir.map fun x ↦ B.b (x + w))) := by
  obtain ⟨K', hK'⟩ : ∃ K' : ℕ, K = K' + 1 := by
    have nn : (0 : ℤ) ≤ B.side E := by
      unfold Block.side Block.bd
      positivity
    have := abs_nonneg (w 0)
    have := abs_nonneg (w 1)
    exact ⟨K - 1, by omega⟩
  have side : B.side E + |w 0| + |w 1| ≤ K' := by omega
  obtain ⟨c1, c2, out, col⟩ := B.translate h hE w side
  have e : (fun x ↦ B.b (x + w)) = (tr (-w)).map B.b := by
    funext x
    rw [tr_apply, sub_neg_eq_add]
  have good := good_mir (B.good.tr (-w))
  rw [← e] at good
  have outm : ∀ x : Cell 2, x ∉ Groups.cube (0 : Cell 2) K →
      mir.map (fun x ↦ B.b (x + w)) x =
        flat (mirG (stepG (-w 0) (B.c₁ - w 1) (B.c₂ - w 1)) x) := by
    intro x hx
    have far : mirrorCell x ∉ Groups.cube (0 : Cell 2) K' := by
      intro mem
      refine hx (Groups.mem_cube.2 (Groups.gap_le_iff.2 fun i ↦ ?_))
      have g := Groups.gap_le_iff.1 (Groups.mem_cube.1 mem) i.rev
      rw [mirrorCell_apply, Fin.rev_rev] at g
      simp only [Pi.zero_apply] at g ⊢
      omega
    rw [mir_apply, out _ far, mirrorCol_flat]
    rfl
  have config : IsConfig (mirG (stepG (-w 0) (B.c₁ - w 1) (B.c₂ - w 1)))
      (mir.map fun x ↦ B.b (x + w)) := by
    refine ⟨good.near.column, (Groups.cube (0 : Cell 2) K).finite_toSet.subset fun x hx ↦ ?_⟩
    by_contra c
    exact hx (outm x c)
  have c1' : |B.c₁ - w 1| ≤ (K : ℤ) := le_trans c1 (by omega)
  have c2' : |B.c₂ - w 1| ≤ (K : ℤ) := le_trans c2 (by omega)
  refine env_step (stepData_mirG c1' c2' hH) sizes room config good.interface outm ?_ good.group
  intro x z hz
  have far : ((2 * E + 3 : ℕ) : ℤ) ≤ -z ∨ -z < -((2 * E + 3 : ℕ) : ℤ) := by
    rcases hz with q | q
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have v := col (mirrorCell x) (-z) far _
    (stepG_cases (-w 0) (B.c₁ - w 1) (B.c₂ - w 1) (mirrorCell x))
  have two : mir.map (fun x ↦ B.b (x + w)) x z =
      mirrorCol 1 (flat (stepG (-w 0) (B.c₁ - w 1) (B.c₂ - w 1) (mirrorCell x))) z := by
    rw [mir_apply, mirrorCol_apply, mirrorCol_apply, sub_self, zero_sub, v]
  rw [two, mirrorCol_flat]
  rfl

end ColdIsing.Stepped
