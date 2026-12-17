/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.HigherHomotopy

/-!
# Simply connected spaces with vanishing higher homotopy groups: all degrees

`HigherHomotopyTrivial X` speaks about the homotopy groups in degree at least two.  If `X` is also
simply connected, then the homotopy groups vanish in degrees zero and one as well
(`HigherHomotopyTrivial.subsingleton_homotopyGroup`).  Whether all maps of a cube are null-homotopic
depends only on the number of coordinates (`homotopic_const_of_equiv`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- Whether all maps of a cube are null-homotopic depends only on the number of coordinates. -/
theorem homotopic_const_of_equiv {M N : Type*} (e : M ≃ N) {x : X}
    (h : ∀ g : GenLoop M X x, GenLoop.Homotopic g GenLoop.const) (f : GenLoop N X x) :
    GenLoop.Homotopic f GenLoop.const := by
  have hc : Continuous fun (y : M → I) (n : N) ↦ y (e.symm n) :=
    continuous_pi fun n ↦ continuous_apply (e.symm n)
  have hd : Continuous fun (z : N → I) (m : M) ↦ z (e m) :=
    continuous_pi fun m ↦ continuous_apply (e m)
  have hb : ∀ y ∈ Cube.boundary M, f (fun n ↦ y (e.symm n)) = x := by
    rintro y ⟨m, hm⟩
    have hm' : y (e.symm (e m)) = 0 ∨ y (e.symm (e m)) = 1 := by
      rw [e.symm_apply_apply]
      exact hm
    exact f.2 (fun n ↦ y (e.symm n)) ⟨e m, hm'⟩
  have hbz : ∀ z ∈ Cube.boundary N, (fun m ↦ z (e m)) ∈ Cube.boundary M := by
    rintro z ⟨n, hn⟩
    have hn' : z (e (e.symm n)) = 0 ∨ z (e (e.symm n)) = 1 := by
      rw [e.apply_symm_apply]
      exact hn
    exact ⟨e.symm n, hn'⟩
  have he : ∀ z : N → I, (fun n ↦ z (e (e.symm n))) = z := fun z ↦
    funext fun n ↦ congrArg z (e.apply_symm_apply n)
  obtain ⟨K⟩ : (⟨fun y ↦ f fun n ↦ y (e.symm n), f.1.continuous.comp hc⟩ :
      C(M → I, X)).HomotopicRel (ContinuousMap.const _ x) (Cube.boundary M) :=
    h ⟨⟨fun y ↦ f fun n ↦ y (e.symm n), f.1.continuous.comp hc⟩, hb⟩
  have h0 : ∀ z : N → I, K (0, fun m ↦ z (e m)) = f z := fun z ↦
    (K.apply_zero fun m ↦ z (e m)).trans (congrArg (fun w : N → I ↦ f w) (he z))
  have h1 : ∀ z : N → I, K (1, fun m ↦ z (e m)) = x := fun z ↦ K.apply_one fun m ↦ z (e m)
  have h2 : ∀ t : I, ∀ z ∈ Cube.boundary N, K (t, fun m ↦ z (e m)) = f z := fun t z hz ↦
    (K.eq_fst t (hbz z hz)).trans (congrArg (fun w : N → I ↦ f w) (he z))
  exact homotopicRel_mk (fun p ↦ K (p.1, fun m ↦ p.2 (e m)))
    (K.continuous.comp (continuous_fst.prodMk (hd.comp continuous_snd))) h0 h1 h2

/-- Degree zero: a point can be joined to the base point. -/
theorem homotopic_const_zero [PathConnectedSpace X] {x : X} (f : GenLoop (Fin 0) X x) :
    GenLoop.Homotopic f GenLoop.const := by
  obtain ⟨γ⟩ : Nonempty (Path (f 0) x) := ⟨PathConnectedSpace.somePath (f 0) x⟩
  have h0 : ∀ y : Fin 0 → I, γ 0 = f y := fun y ↦
    γ.source.trans (congrArg (fun w : Fin 0 → I ↦ f w) (Subsingleton.elim 0 y))
  have h2 : ∀ t : I, ∀ y ∈ Cube.boundary (Fin 0), γ t = f y := by
    rintro _ _ ⟨i, -⟩
    exact i.elim0
  exact homotopicRel_mk (fun p ↦ γ p.1) (γ.continuous.comp continuous_fst) h0
    (fun _ ↦ γ.target) h2

/-- Degree one: a loop is null-homotopic. -/
theorem homotopic_const_one [SimplyConnectedSpace X] {x : X} (f : GenLoop (Fin 1) X x) :
    GenLoop.Homotopic f GenLoop.const := by
  have hc : Continuous fun (t : I) (_ : Fin 1) ↦ t := continuous_pi fun _ ↦ continuous_id
  have b0 : (fun _ : Fin 1 ↦ (0 : I)) ∈ Cube.boundary (Fin 1) := ⟨0, Or.inl rfl⟩
  have b1 : (fun _ : Fin 1 ↦ (1 : I)) ∈ Cube.boundary (Fin 1) := ⟨0, Or.inr rfl⟩
  have hy : ∀ y : Fin 1 → I, (fun _ : Fin 1 ↦ y 0) = y := fun y ↦
    funext fun i ↦ congrArg y (Subsingleton.elim 0 i)
  let γ : Path x x :=
    { toFun := fun t ↦ f fun _ ↦ t
      continuous_toFun := f.1.continuous.comp hc
      source' := f.2 _ b0
      target' := f.2 _ b1 }
  obtain ⟨H⟩ : γ.Homotopic (Path.refl x) :=
    SimplyConnectedSpace.paths_homotopic γ (Path.refl x)
  have h0 : ∀ y : Fin 1 → I, H (0, y 0) = f y := fun y ↦
    (H.apply_zero (y 0)).trans (congrArg (fun w : Fin 1 → I ↦ f w) (hy y))
  have h1 : ∀ y : Fin 1 → I, H (1, y 0) = x := fun y ↦ H.apply_one (y 0)
  have h2 : ∀ t : I, ∀ y ∈ Cube.boundary (Fin 1), H (t, y 0) = f y := by
    intro t y hyb
    have h3 : f y = x := f.2 y hyb
    obtain ⟨i, hi⟩ := hyb
    rw [Subsingleton.elim i 0] at hi
    rcases hi with hi | hi
    · rw [hi]
      exact (H.source t).trans h3.symm
    · rw [hi]
      exact (H.target t).trans h3.symm
  exact homotopicRel_mk (fun p ↦ H (p.1, p.2 0))
    (H.continuous.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))) h0 h1 h2

/-- In a simply connected space with vanishing higher homotopy groups, all maps of cubes are
null-homotopic, in every degree. -/
theorem homotopic_const_of_simplyConnected [SimplyConnectedSpace X] (h : HigherHomotopyTrivial X)
    (k : ℕ) {x : X} (f : GenLoop (Fin k) X x) : GenLoop.Homotopic f GenLoop.const := by
  match k, f with
  | 0, f => exact homotopic_const_zero f
  | 1, f => exact homotopic_const_one f
  | k + 2, f => exact subsingleton_homotopyGroup_iff.1 (h (k + 2) (Nat.le_add_left 2 k) x) f

end AsphericalHopfQuestion.Aspherical
