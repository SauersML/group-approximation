/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Words.Window
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finite.Prod

/-!
# How many paths and flips a window has

A path with given surroundings is determined by its first `m` steps from the left end of the window.
So there are at most `2 ^ m` of them, and at most `m * 2 ^ m` flips.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Words

variable {V : Type*} [AddCommGroupWithOne V] [DecidableEq V]

/-- The paths that agree with `o` outside `W`. -/
def pathClass (W : Finset V) (o : V → ℤ) : Set (V → ℤ) :=
  {f | IsPath f ∧ ∀ z, z ∉ W → f z = o z}

/-- The first `m` steps of a profile from the site `x` on. -/
def firstSteps (x : V) (m : ℕ) (f : V → ℤ) : Fin m → Bool :=
  fun i => decide (f (x + ((i.val + 1 : ℕ) : V)) = f (x + (i.val : V)) + 1)

theorem firstSteps_injOn {x : V} {m : ℕ} (hV : Fits V m) (o : V → ℤ) :
    Set.InjOn (firstSteps x m) (pathClass (window x m) o) := by
  intro f hf g hg hfg
  obtain ⟨hfp, hfo⟩ := hf
  obtain ⟨hgp, hgo⟩ := hg
  have key : ∀ k : ℕ, k ≤ m → f (x + (k : V)) = g (x + (k : V)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, add_zero, hfo x (left_not_mem_window hV x),
        hgo x (left_not_mem_window hV x)]
    | succ k ih =>
      intro hk
      have h0 := ih (by omega)
      have h1 := hfp.pathOn x m k (by omega)
      have h2 := hgp.pathOn x m k (by omega)
      have h3 : (f (x + ((k + 1 : ℕ) : V)) = f (x + (k : V)) + 1) ↔
          (g (x + ((k + 1 : ℕ) : V)) = g (x + (k : V)) + 1) :=
        decide_eq_decide.1 (congrFun hfg ⟨k, by omega⟩)
      omega
  funext z
  by_cases hz : z ∈ window x m
  · obtain ⟨k, hk, e⟩ := mem_window.1 hz
    rw [e]
    exact key (k + 1) (by omega)
  · rw [hfo z hz, hgo z hz]

theorem pathClass_finite {x : V} {m : ℕ} (hV : Fits V m) (o : V → ℤ) :
    (pathClass (window x m) o).Finite :=
  Set.Finite.of_injOn (Set.mapsTo_univ _ _) (firstSteps_injOn hV o) Set.finite_univ

theorem pathClass_ncard_le {x : V} {m : ℕ} (hV : Fits V m) (o : V → ℤ) :
    (pathClass (window x m) o).ncard ≤ 2 ^ m := by
  have h := Set.ncard_le_ncard_of_injOn (firstSteps x m) (fun _ _ => Set.mem_univ _)
    (firstSteps_injOn hV o) Set.finite_univ
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h
  exact h

/-- Every flip is given by its lower path and its place. -/
theorem flips_subset (x : V) (m : ℕ) (o : V → ℤ) :
    flips (window x m) o ⊆
      (fun p : ℕ × (V → ℤ) => (p.2, Function.update p.2 (x + ((p.1 + 1 : ℕ) : V))
        (p.2 (x + ((p.1 + 1 : ℕ) : V)) + 2))) ''
        ((Finset.range m : Set ℕ) ×ˢ pathClass (window x m) o) := by
  rintro ⟨a, b⟩ ⟨ha, hao, y, hy, hf⟩
  obtain ⟨k, hk, e⟩ := mem_window.1 hy
  refine ⟨(k, a), ⟨Finset.mem_coe.2 (Finset.mem_range.2 hk), ha, hao⟩, ?_⟩
  change (a, Function.update a (x + ((k + 1 : ℕ) : V)) (a (x + ((k + 1 : ℕ) : V)) + 2)) = (a, b)
  rw [← e]
  exact Prod.ext rfl hf.2.symm

theorem flips_finite {x : V} {m : ℕ} (hV : Fits V m) (o : V → ℤ) :
    (flips (window x m) o).Finite :=
  (((Finset.finite_toSet _).prod (pathClass_finite hV o)).image _).subset (flips_subset x m o)

theorem flips_ncard_le {x : V} {m : ℕ} (hV : Fits V m) (o : V → ℤ) :
    (flips (window x m) o).ncard ≤ m * 2 ^ m := by
  have hfin := (Finset.finite_toSet (Finset.range m)).prod (pathClass_finite (x := x) hV o)
  refine (Set.ncard_le_ncard (flips_subset x m o) (hfin.image _)).trans ?_
  refine (Set.ncard_image_le hfin).trans ?_
  rw [Set.ncard_prod, Set.ncard_coe_finset, Finset.card_range]
  exact Nat.mul_le_mul_left m (pathClass_ncard_le hV o)

end FiniteRangeExclusion.Growth.Words
