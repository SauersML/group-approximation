/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanComposeA
public import K1Injectivity.CharClass.CartanMidFourChainMap

/-! # The middle-four interchange is natural -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory
open K1Injectivity.Singular

noncomputable section

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

/-! ## 1. Pushing indices forward -/

/-- Push both simplices of a pair index forward; the two degrees do not move. -/
def pairPush {k : ℕ} (u : TensorIdx (singFreeCx X) (singFreeCx X) k) :
    TensorIdx (singFreeCx Y) (singFreeCx Y) k :=
  ⟨u.1, (pushSimplex f u.1.val.1 u.2.1, pushSimplex f u.1.val.2 u.2.2)⟩

/-- Push all four simplices of a fourfold index forward. -/
def fourPush {k : ℕ} (W : TensorIdx (pairFreeCx X) (pairFreeCx X) k) :
    TensorIdx (pairFreeCx Y) (pairFreeCx Y) k :=
  ⟨W.1, (pairPush f W.2.1, pairPush f W.2.2)⟩

/-- **The index-level naturality.**  Regrouping and pushing forward commute on
the nose, because the pushforward does not move a degree. -/
theorem midIdx_fourPush {k : ℕ} (W : TensorIdx (pairFreeCx X) (pairFreeCx X) k) :
    midIdx (singFreeCx Y) (singFreeCx Y) (singFreeCx Y) (singFreeCx Y) (fourPush f W)
      = fourPush f
          (midIdx (singFreeCx X) (singFreeCx X) (singFreeCx X) (singFreeCx X) W) := rfl

/-! ## 2. The pushforward on a basis element -/

theorem singHom_single (a : ℕ) (x : (singFreeCx X).ι a) :
    (singHom f).f a (Finsupp.single x (1 : ZMod 2))
      = Finsupp.single (pushSimplex f a x) 1 := Finsupp.mapDomain_single

theorem pairHom_single (m : ℕ) (u : TensorIdx (singFreeCx X) (singFreeCx X) m) :
    (pairHom f).f m (Finsupp.single u (1 : ZMod 2))
      = Finsupp.single (pairPush f u) 1 := by
  obtain ⟨pu, x1, x2⟩ := u
  show tenHom (singHom f) (singHom f) m
      (Finsupp.single (⟨pu, (x1, x2)⟩ :
        TensorIdx (singFreeCx X) (singFreeCx X) m) 1) = _
  rw [tenHom_single, one_smul]
  show tenElt (singFreeCx Y) (singFreeCx Y) pu
      ((singHom f).f pu.val.1 (Finsupp.single x1 1))
      ((singHom f).f pu.val.2 (Finsupp.single x2 1)) = _
  rw [singHom_single, singHom_single, tenElt_single_single]
  rfl

theorem tenHomGen_pairHom (k : ℕ) (W : TensorIdx (pairFreeCx X) (pairFreeCx X) k) :
    tenHomGen (pairHom f) (pairHom f) k W = Finsupp.single (fourPush f W) 1 := by
  obtain ⟨p, u, v⟩ := W
  show tenElt (pairFreeCx Y) (pairFreeCx Y) p
      ((pairHom f).f p.val.1 (Finsupp.single u 1))
      ((pairHom f).f p.val.2 (Finsupp.single v 1)) = _
  rw [pairHom_single, pairHom_single, tenElt_single_single]
  rfl

/-! ## 3. Naturality on chains -/

/-- **The interchange is natural.** -/
theorem midSwap_pairHom (k : ℕ)
    (z : TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2) :
    tenHom (pairHom f) (pairHom f) k
        (midSwap (singFreeCx X) (singFreeCx X) (singFreeCx X) (singFreeCx X) k z)
      = midSwap (singFreeCx Y) (singFreeCx Y) (singFreeCx Y) (singFreeCx Y) k
          (tenHom (pairHom f) (pairHom f) k z) := by
  induction z using Finsupp.induction_linear with
  | zero => rfl
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | single W c =>
      rw [midSwap_single, tenHom_single, tenHom_single, map_smul,
        tenHomGen_pairHom, tenHomGen_pairHom, midSwap_single, midIdx_fourPush]

end

end K1Injectivity.CharClass
