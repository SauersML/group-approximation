/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Chains.Rips

/-!
# Chain maps of the full simplex which agree on points are homotopic

The homotopy is built by coning from the first vertex, so it is natural for every relabelling of
the points which intertwines the two chain maps.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

namespace RankOneMERigidity.Lib.Chains

open Finsupp Finset

variable {S : Type*}

/-- Commutes with the boundaries. -/
def IsChainMap (f : (j : ℕ) → Ch S j →ₗ[ℝ] Ch S j) : Prop :=
  ∀ (j : ℕ) (z : Ch S (j + 1)), bd j (f (j + 1) z) = f j (bd j z)

variable (f g : (j : ℕ) → Ch S j →ₗ[ℝ] Ch S j)

/-- The homotopy from `f` to `g`. -/
noncomputable def hmt : (j : ℕ) → Ch S j →ₗ[ℝ] Ch S (j + 1)
  | 0 => 0
  | j + 1 => linearCombination ℝ fun x =>
      cone (x 0) (j + 1) (g (j + 1) (single x 1) - f (j + 1) (single x 1) -
        hmt j (bd j (single x 1)))

theorem hmt_single {j : ℕ} (x : Fin (j + 1) → S) :
    hmt f g (j + 1) (single x 1) = cone (x 0) (j + 1)
      (g (j + 1) (single x 1) - f (j + 1) (single x 1) - hmt f g j (bd j (single x 1))) := by
  rw [hmt, linearCombination_single, one_smul]

variable {f g}

/-- **The homotopy identity.** -/
theorem bd_hmt (hf : IsChainMap f) (hg : IsChainMap g) (h0 : f 0 = g 0) :
    ∀ (j : ℕ) (z : Ch S (j + 1)),
      bd (j + 1) (hmt f g (j + 1) z) + hmt f g j (bd j z) = g (j + 1) z - f (j + 1) z := by
  have key : ∀ (j : ℕ) (x : Fin (j + 1) → S),
      bd j (g (j + 1) (single x 1) - f (j + 1) (single x 1) -
        hmt f g j (bd j (single x 1))) = 0 →
      bd (j + 1) (hmt f g (j + 1) (single x 1)) + hmt f g j (bd j (single x 1)) =
        g (j + 1) (single x 1) - f (j + 1) (single x 1) := by
    intro j x h
    rw [hmt_single, bd_cone, h, map_zero, sub_zero, sub_add_cancel]
  have lin : ∀ j : ℕ, (∀ x : Fin (j + 1) → S,
      bd (j + 1) (hmt f g (j + 1) (single x 1)) + hmt f g j (bd j (single x 1)) =
        g (j + 1) (single x 1) - f (j + 1) (single x 1)) → ∀ z : Ch S (j + 1),
      bd (j + 1) (hmt f g (j + 1) z) + hmt f g j (bd j z) = g (j + 1) z - f (j + 1) z := by
    intro j h z
    have e : (bd (j + 1)).comp (hmt f g (j + 1)) + (hmt f g j).comp (bd j) =
        g (j + 1) - f (j + 1) := by
      refine lhom_ext' fun x => LinearMap.ext_ring ?_
      exact h x
    exact LinearMap.congr_fun e z
  intro j
  induction j with
  | zero =>
    refine lin 0 fun x => key 0 x ?_
    rw [map_sub, map_sub, hg, hf, h0]
    change g 0 _ - g 0 _ - bd 0 (0 : Ch S 1) = 0
    rw [sub_self, map_zero, sub_zero]
  | succ j ih =>
    refine lin (j + 1) fun x => key (j + 1) x ?_
    have h := ih (bd (j + 1) (single x 1))
    rw [bd_bd, map_zero, add_zero] at h
    rw [map_sub, map_sub, hg, hf, h, sub_self]

/-- The homotopy is natural. -/
theorem hmt_natural {T : Type*} {f' g' : (j : ℕ) → Ch T j →ₗ[ℝ] Ch T j} (s : S → T)
    (hf : ∀ j z, f' j (push s j z) = push s j (f j z))
    (hg : ∀ j z, g' j (push s j z) = push s j (g j z)) :
    ∀ (j : ℕ) (z : Ch S j), hmt f' g' j (push s j z) = push s (j + 1) (hmt f g j z) := by
  intro j
  induction j with
  | zero =>
    intro z
    simp [hmt]
  | succ j ih =>
    intro z
    have e : (hmt f' g' (j + 1)).comp (push s (j + 1)) =
        (push s (j + 2)).comp (hmt f g (j + 1)) := by
      refine lhom_ext' fun x => LinearMap.ext_ring ?_
      change hmt f' g' (j + 1) (push s (j + 1) (single x 1)) =
        push s (j + 2) (hmt f g (j + 1) (single x 1))
      have hb : bd j (push s (j + 1) (single x 1)) = push s j (bd j (single x 1)) :=
        bd_push s _
      have h1 : push s (j + 1) (single x 1) = single (s ∘ x) 1 := push_single _ _ _
      rw [h1, hmt_single, hmt_single, push_cone]
      refine congrArg (cone (s (x 0)) (j + 1)) ?_
      rw [map_sub, map_sub, ← hg, ← hf, ← ih, ← hb, h1]
    exact LinearMap.congr_fun e z

end RankOneMERigidity.Lib.Chains
