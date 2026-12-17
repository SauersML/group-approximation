/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.Group
public import BorsukMutualDomination.Construction.Relabel

/-!
# Two presentations of one group have homotopy equivalent complexes after adding spheres

Let `P` and `P'` be finite presentations of isomorphic groups.

* `tietzeEquivalence`: the complex of `P` with a sphere for each element of `P'.R ⊕ P.S` is homotopy
  equivalent to the complex of `P'` with a sphere for each element of `P.R ⊕ P'.S`.

Both are compared with the complex on the letters of both presentations, with the relators of both
and with one relator for each letter that expresses it in the letters of the other presentation.
There are three moves.

* `PC.renameEquiv`: other names for the letters and relators.
* `PC.changeEquiv`: some relators are replaced by words that are homotopic to them in the complex of
  the other relators.  By `wordPath_homotopic_refl` a word whose value in the group is `1` can be
  replaced by the empty word, whose disc is a sphere.
* `PC.addLettersEquiv`: new letters `t`, each with a relator `t u` for a word `u` in the old
  letters.

In the last move a homotopy from a loop to the new letter is needed that fits to a given disc.  It
exists because multiplication by a fixed loop is a homotopy equivalence of the space of loops, so it
is bijective on homotopy classes of paths (`exists_path_trans`).
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.Construction

open Topology ContinuousMap
open scoped unitInterval

noncomputable section

/-! ## Multiplication by a fixed path -/

section MulRight

variable {Y : Type*} [TopologicalSpace Y] {x y z : Y}

/-- Paths followed by a fixed path. -/
def mulRight (c : Path y z) : C(Path x y, Path x z) where
  toFun p := p.trans c
  continuous_toFun := Path.continuous_trans.comp (continuous_id.prodMk continuous_const)

/-- Homotopic paths give homotopic maps. -/
theorem mulRight_homotopic {c c' : Path y z} (h : c.Homotopic c') :
    (mulRight c : C(Path x y, Path x z)).Homotopic (mulRight c') := by
  obtain ⟨H⟩ := h
  exact ⟨{ toFun := fun q ↦ q.2.trans (pathOfHomotopy H q.1)
           continuous_toFun := Path.continuous_trans.comp
            (continuous_snd.prodMk ((pathOfHomotopy H).continuous.comp continuous_fst))
           map_zero_left := fun p ↦ congrArg p.trans (pathOfHomotopy H).source
           map_one_left := fun p ↦ congrArg p.trans (pathOfHomotopy H).target }⟩

/-- A fixed change of the parameter of all paths. -/
def reparamMap (f : I → I) (hf : Continuous f) (h₀ : f 0 = 0) (h₁ : f 1 = 1) :
    C(Path x y, Path x y) where
  toFun p := p.reparam f hf h₀ h₁
  continuous_toFun := Path.continuous_uncurry_iff.mp
    ((continuous_uncurry_path (g := fun p : Path x y ↦ p) continuous_id).comp
      (continuous_fst.prodMk (hf.comp continuous_snd)))

/-- A fixed change of the parameter is homotopic to the identity on the space of paths. -/
theorem reparamMap_homotopic (f : I → I) (hf : Continuous f) (h₀ : f 0 = 0) (h₁ : f 1 = 1) :
    (reparamMap f hf h₀ h₁ : C(Path x y, Path x y)).Homotopic (.id _) := by
  let ψ : I × I → I := fun a ↦ ⟨(σ a.1 : ℝ) * (a.2 : ℝ) + (a.1 : ℝ) * (f a.2 : ℝ), by
    have h2 := a.1.2
    have h3 := a.2.2
    have h4 := (f a.2).2
    rw [unitInterval.coe_symm_eq]
    constructor
    · have h5 : 0 ≤ (1 - (a.1 : ℝ)) * (a.2 : ℝ) := mul_nonneg (by linarith [h2.2]) h3.1
      have h6 : 0 ≤ (a.1 : ℝ) * (f a.2 : ℝ) := mul_nonneg h2.1 h4.1
      linarith
    · have h5 : (1 - (a.1 : ℝ)) * (a.2 : ℝ) ≤ (1 - (a.1 : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left h3.2 (by linarith [h2.2])
      have h6 : (a.1 : ℝ) * (f a.2 : ℝ) ≤ (a.1 : ℝ) * 1 := mul_le_mul_of_nonneg_left h4.2 h2.1
      linarith⟩
  have hψ : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hψ₀ : ∀ t, ψ (0, t) = t := fun t ↦ Subtype.ext (by simp [ψ])
  have hψ₁ : ∀ t, ψ (1, t) = f t := fun t ↦ Subtype.ext (by simp [ψ])
  have hs : ∀ u, ψ (u, 0) = 0 := fun u ↦ Subtype.ext (by simp [ψ, h₀])
  have ht : ∀ u, ψ (u, 1) = 1 := fun u ↦ Subtype.ext (by simp [ψ, h₁])
  have hu : ∀ u : I, Continuous fun t ↦ ψ (u, t) := fun u ↦
    hψ.comp (continuous_const.prodMk continuous_id)
  refine ContinuousMap.Homotopic.symm
    ⟨{ toFun := fun q ↦ q.2.reparam (fun t ↦ ψ (q.1, t)) (hu q.1) (hs q.1) (ht q.1)
       continuous_toFun := ?_
       map_zero_left := fun p ↦ Path.ext (funext fun t ↦ congrArg p (hψ₀ t))
       map_one_left := fun p ↦ Path.ext (funext fun t ↦ congrArg p (hψ₁ t)) }⟩
  refine Path.continuous_uncurry_iff.mp ?_
  exact (continuous_uncurry_path (g := fun q : I × Path x y ↦ q.2) continuous_snd).comp
    (continuous_fst.prodMk (hψ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

/-- The change of parameter between the two ways to compose three paths. -/
def assocParam (t : I) : I :=
  ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩

theorem continuous_assocParam : Continuous assocParam := by
  unfold assocParam
  fun_prop

/-- The change of parameter that leaves out a constant path at the end. -/
def reflParam (t : I) : I :=
  ⟨Path.Homotopy.transReflReparamAux t, Path.Homotopy.transReflReparamAux_mem_I t⟩

theorem continuous_reflParam : Continuous reflParam := by
  unfold reflParam
  fun_prop

/-- Going along `c` and back is homotopic to doing nothing, for all paths at once. -/
theorem mulRight_symm_comp (c : Path y z) :
    ((mulRight c.symm).comp (mulRight c)).Homotopic (.id (Path x y)) := by
  have h₁ : (mulRight c.symm).comp (mulRight c) =
      (reparamMap assocParam continuous_assocParam
        (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
        (Subtype.ext Path.Homotopy.transAssocReparamAux_one)).comp
        (mulRight (x := x) (c.trans c.symm)) :=
    ContinuousMap.ext fun p ↦ Path.Homotopy.trans_assoc_reparam p c c.symm
  have h₂ : mulRight (x := x) (Path.refl y) =
      reparamMap reflParam continuous_reflParam
        (Subtype.ext Path.Homotopy.transReflReparamAux_zero)
        (Subtype.ext Path.Homotopy.transReflReparamAux_one) :=
    ContinuousMap.ext fun p ↦ Path.Homotopy.trans_refl_reparam p
  have h₃ : (mulRight (x := x) (c.trans c.symm)).Homotopic (.id (Path x y)) := by
    refine (mulRight_homotopic ⟨(Path.Homotopy.reflTransSymm c).symm⟩).trans ?_
    rw [h₂]
    exact reparamMap_homotopic _ _ _ _
  rw [h₁]
  exact ((reparamMap_homotopic _ _ _ _).comp (.refl _)).trans h₃

/-- Multiplication by a fixed path is a homotopy equivalence. -/
def mulRightEquiv (c : Path y z) : Path x y ≃ₕ Path x z where
  toFun := mulRight c
  invFun := mulRight c.symm
  left_inv := mulRight_symm_comp c
  right_inv := by
    have h := mulRight_symm_comp (x := x) c.symm
    rwa [Path.symm_symm] at h

/-- Under a homotopy equivalence every path between images is, up to homotopy, an image. -/
theorem exists_path_map_homotopic {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (h : A ≃ₕ B) {a b : A} (θ : Path (h.toFun a) (h.toFun b)) :
    ∃ κ : Path a b, (κ.map h.toFun.continuous).Homotopic θ := by
  let e : FundamentalGroupoid A ≌ FundamentalGroupoid B :=
    FundamentalGroupoidFunctor.equivOfHomotopyEquiv h
  obtain ⟨k, hk⟩ := e.fullyFaithfulFunctor.map_surjective
    (X := FundamentalGroupoid.mk a) (Y := FundamentalGroupoid.mk b)
    (Path.Homotopic.Quotient.mk θ)
  obtain ⟨κ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective k
  exact ⟨κ, Path.Homotopic.Quotient.exact hk⟩

theorem homotopic_trans_of_homotopic {Z : Type*} [TopologicalSpace Z] {a b c : Z} {K : Path a b}
    {D : Path a c} {δ : Path b c} (h : K.Homotopic (D.trans δ.symm)) :
    D.Homotopic (K.trans δ) := by
  have h₂ := Path.Homotopic.Quotient.eq.mpr h
  refine Path.Homotopic.Quotient.eq.mp ?_
  rw [Path.Homotopic.Quotient.mk_trans, h₂, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

/-- Let `D` and `δ` be paths of paths that start at `a` and at `b`, both followed by the same path.
Then there is a path `κ` from `a` to `b` such that `D` is `κ` followed by `δ`. -/
theorem exists_path_trans {a b : Path x y} {c₀ c₁ : Path y z} {q : Path x z} (hc : c₀ = c₁)
    (D : Path (a.trans c₀) q) (δ : Path (b.trans c₁) q) :
    ∃ κ : Path a b, ∀ W : Path c₀ c₁, (∀ v, W v = c₁) →
      D.Homotopic (((κ.prod W).map Path.continuous_trans).trans δ) := by
  subst hc
  obtain ⟨κ, hκ⟩ := exists_path_map_homotopic (mulRightEquiv (x := x) c₀) (a := a) (b := b)
    (D.trans δ.symm)
  refine ⟨κ, fun W hW ↦ homotopic_trans_of_homotopic ?_⟩
  have h₁ : (κ.prod W).map Path.continuous_trans = κ.map (mulRightEquiv c₀).toFun.continuous :=
    Path.ext (funext fun v ↦ congrArg (κ v).trans (hW v))
  rw [h₁]
  exact hκ

end MulRight

/-! ## Paths up to homotopy -/

section Paths

variable {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]

theorem trans_symm_trans_homotopic {a b c : Z} (P : Path a b) (δ : Path a c) :
    (P.trans (P.symm.trans δ)).Homotopic δ := by
  refine Path.Homotopic.Quotient.eq.mp ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- A constant path in front can be left out. -/
theorem homotopic_const_trans {a b c : Z} (P : Path a b) (hP : ∀ v, P v = b) (Q : Path b c)
    (D : Path a c) (hD : ∀ v, D v = Q v) : D.Homotopic (P.trans Q) := by
  have hab : a = b := P.source.symm.trans (hP 0)
  subst hab
  have h₁ : P = Path.refl a := Path.ext (funext hP)
  have h₂ : D = Q := Path.ext (funext hD)
  rw [h₁, h₂]
  exact ⟨(Path.Homotopy.reflTrans Q).symm⟩

/-- A map takes a composition of paths of loops to the composition of the images. -/
theorem apply_trans_apply {y : Z} {z : W} (Φ : Z → W) {a b c : Path y y} {a' b' c' : Path z z}
    (A : Path a b) (B : Path b c) (A' : Path a' b') (B' : Path b' c')
    (hA : ∀ u t, Φ (A u t) = A' u t) (hB : ∀ u t, Φ (B u t) = B' u t) (u t : I) :
    Φ ((A.trans B) u t) = (A'.trans B') u t := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hA _ _
  · exact hB _ _

end Paths

/-! ## Words in other letters -/

/-- A word with other names for its letters. -/
def mapWord {S S' : Type*} (f : S → S') (w : List (S × Bool)) : List (S' × Bool) :=
  w.map fun x ↦ (f x.1, x.2)

theorem mapWord_mapWord {S S' S'' : Type*} (f : S → S') (g : S' → S'') (w : List (S × Bool)) :
    mapWord g (mapWord f w) = mapWord (fun s ↦ g (f s)) w := by
  rw [mapWord, mapWord, List.map_map]
  rfl

theorem mapWord_id {S : Type*} (f : S → S) (hf : ∀ s, f s = s) (w : List (S × Bool)) :
    mapWord f w = w := by
  have h : (fun x : S × Bool ↦ (f x.1, x.2)) = _root_.id := funext fun x ↦ Prod.ext (hf x.1) rfl
  rw [mapWord, h, List.map_id]

theorem wordPath_mapWord {S S' Y : Type*} [TopologicalSpace Y] {y : Y} (f : S → S')
    (g : S' → Path y y) (w : List (S × Bool)) :
    wordPath g (mapWord f w) = wordPath (fun s ↦ g (f s)) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨s, b⟩ := a
    have h : letterPath g (f s, b) = letterPath (fun s ↦ g (f s)) (s, b) := by cases b <;> rfl
    change (letterPath g (f s, b)).trans (wordPath g (mapWord f w)) =
      (letterPath (fun s ↦ g (f s)) (s, b)).trans (wordPath (fun s ↦ g (f s)) w)
    rw [h, ih]

/-! ## Words that are trivial in the group -/

section Trivial

variable {S : Type*} {Y : Type*} [TopologicalSpace Y] {y : Y}

/-- The class of a loop, in the group in which the product is composition in the usual order. -/
def loopClass (p : Path y y) : (FundamentalGroup Y y)ᵐᵒᵖ :=
  MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))

theorem loopClass_refl : loopClass (Path.refl y) = 1 := rfl

theorem loopClass_trans (p q : Path y y) : loopClass (p.trans q) = loopClass p * loopClass q := rfl

theorem loopClass_symm (p : Path y y) : loopClass p.symm = (loopClass p)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← loopClass_trans, ← loopClass_refl]
  exact congrArg (fun a ↦ MulOpposite.op (FundamentalGroup.fromPath a))
    (Path.Homotopic.Quotient.symm_trans (Path.Homotopic.Quotient.mk p))

theorem homotopic_of_loopClass_eq {p q : Path y y} (h : loopClass p = loopClass q) :
    p.Homotopic q := by
  have h' : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q :=
    congrArg FundamentalGroup.toPath (MulOpposite.op_injective h)
  exact Path.Homotopic.Quotient.exact h'

theorem loopClass_eq_of_homotopic {p q : Path y y} (h : p.Homotopic q) :
    loopClass p = loopClass q :=
  congrArg (fun a ↦ MulOpposite.op (FundamentalGroup.fromPath a))
    (Path.Homotopic.Quotient.eq.mpr h)

/-- The class of the loop of a word is the value of the word. -/
theorem lift_loopClass (g : S → Path y y) (w : List (S × Bool)) :
    FreeGroup.lift (fun s ↦ loopClass (g s)) (FreeGroup.mk w) = loopClass (wordPath g w) := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, ih, wordPath_cons, loopClass_trans]
    obtain ⟨s, _ | _⟩ := a
    · exact congrArg (· * _) (loopClass_symm (g s)).symm
    · rfl

/-- A word whose value in the group of the relators is `1` gives a loop in the complex that is
homotopic to the constant loop. -/
theorem wordPath_homotopic_refl {R : Type*} (rel : R → List (S × Bool)) (w : List (S × Bool))
    (h : FreeGroup.mk w ∈ Subgroup.normalClosure (Set.range fun r ↦ FreeGroup.mk (rel r))) :
    (wordPath (PC.loop rel) w).Homotopic (Path.refl (PC.pt rel)) := by
  have h₁ : Subgroup.normalClosure (Set.range fun r ↦ FreeGroup.mk (rel r)) ≤
      (FreeGroup.lift fun s ↦ loopClass (PC.loop rel s)).ker := by
    refine Subgroup.normalClosure_le_normal (Set.range_subset_iff.mpr fun r ↦ ?_)
    refine MonoidHom.mem_ker.mpr ((lift_loopClass (PC.loop rel) (rel r)).trans ?_)
    exact (loopClass_eq_of_homotopic (homotopic_of_path (PC.disc rel r))).trans loopClass_refl
  refine homotopic_of_loopClass_eq ?_
  rw [← lift_loopClass, loopClass_refl]
  exact MonoidHom.mem_ker.mp (h₁ h)

end Trivial

namespace PC

/-! ## First move: other names -/

section Rename

variable {S R S' R' : Type*} {rel : R → List (S × Bool)} {rel' : R' → List (S' × Bool)}

/-- The map of complexes given by a map of the letters and a map of the relators. -/
def rename (f : S → S') (τ : R → R') (h : ∀ r, rel' (τ r) = mapWord f (rel r)) :
    C(PC rel, PC rel') :=
  out (fun s ↦ loop rel' (f s)) fun r ↦
    (disc rel' (τ r)).cast (by rw [h r, wordPath_mapWord]) rfl

/-- Complexes that differ only in the names of the letters and relators are equivalent. -/
def renameEquiv (f : S ≃ S') (τ : R ≃ R') (h : ∀ r, rel' (τ r) = mapWord f (rel r)) :
    PC rel ≃ₕ PC rel' :=
  have h' : ∀ r', rel (τ.symm r') = mapWord f.symm (rel' r') := by
    intro r'
    have h₁ := h (τ.symm r')
    rw [τ.apply_symm_apply] at h₁
    rw [h₁, mapWord_mapWord, mapWord_id _ f.symm_apply_apply]
  { toFun := rename f τ h
    invFun := rename f.symm τ.symm h'
    left_inv := homotopic_of_eq (hom_ext rfl
      (fun s t ↦ congrArg (fun s ↦ loop rel s t) (f.symm_apply_apply s))
      fun r u t ↦ congrArg (fun r ↦ disc rel r u t) (τ.symm_apply_apply r))
    right_inv := homotopic_of_eq (hom_ext rfl
      (fun s t ↦ congrArg (fun s ↦ loop rel' s t) (f.apply_symm_apply s))
      fun r u t ↦ congrArg (fun r ↦ disc rel' r u t) (τ.apply_symm_apply r)) }

end Rename

/-! ## Second move: relators that are homotopic to other words -/

section Change

variable {S R J : Type*} (rel : R → List (S × Bool)) (v v' : J → List (S × Bool))

/-- The complex of some of the relators, in the whole complex. -/
def incl : C(PC rel, PC (Sum.elim rel v)) :=
  out (loop (Sum.elim rel v)) fun r ↦ disc (Sum.elim rel v) (Sum.inl r)

/-- A path between the loops of two words, moved from the smaller complex to the larger one. -/
def push {w w' : List (S × Bool)} (H : Path (wordPath (loop rel) w) (wordPath (loop rel) w')) :
    Path (wordPath (loop (Sum.elim rel v)) w) (wordPath (loop (Sum.elim rel v)) w') where
  toFun u := (H u).map (incl rel v).continuous
  continuous_toFun := Path.continuous_uncurry_iff.mp
    ((incl rel v).continuous.comp (continuous_uncurry_path H.continuous))
  source' := Path.ext (funext fun t ↦ by
    change incl rel v (H 0 t) = _
    rw [H.source]
    exact wordPath_map (f := incl rel v) rfl (fun _ _ ↦ rfl) w t)
  target' := Path.ext (funext fun t ↦ by
    change incl rel v (H 1 t) = _
    rw [H.target]
    exact wordPath_map (f := incl rel v) rfl (fun _ _ ↦ rfl) w' t)

variable {v v'}
variable (H : ∀ j, Path (wordPath (loop rel) (v j)) (wordPath (loop rel) (v' j)))

/-- The discs of the map `change`. -/
def changeDisc : ∀ x : R ⊕ J, Path (wordPath (loop (Sum.elim rel v')) (Sum.elim rel v x))
    (Path.refl (pt (Sum.elim rel v')))
  | Sum.inl r => disc (Sum.elim rel v') (Sum.inl r)
  | Sum.inr j => (push rel v' (H j)).trans (disc (Sum.elim rel v') (Sum.inr j))

/-- Replace the relators `v j` by the relators `v' j`, along homotopies in the complex of the other
relators. -/
def change : C(PC (Sum.elim rel v), PC (Sum.elim rel v')) :=
  out (loop (Sum.elim rel v')) (changeDisc rel H)

theorem change_comp_incl : (change rel H).comp (incl rel v) = incl rel v' :=
  hom_ext rfl (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl

/-- The discs of the composition of `change` with its inverse. -/
def changeDiscBack : ∀ x : R ⊕ J, Path (wordPath (loop (Sum.elim rel v)) (Sum.elim rel v x))
    (Path.refl (pt (Sum.elim rel v)))
  | Sum.inl r => disc (Sum.elim rel v) (Sum.inl r)
  | Sum.inr j => (push rel v (H j)).trans
      ((push rel v (H j)).symm.trans (disc (Sum.elim rel v) (Sum.inr j)))

theorem change_comp_change :
    ((change rel fun j ↦ (H j).symm).comp (change rel H)).Homotopic (.id _) := by
  have h₁ : (change rel fun j ↦ (H j).symm).comp (change rel H) =
      out (loop (Sum.elim rel v)) (changeDiscBack rel H) := by
    refine hom_ext rfl (fun _ _ ↦ rfl) ?_
    rintro (r | j) u t
    · rfl
    · exact apply_trans_apply (change rel fun j ↦ (H j).symm) (push rel v' (H j))
        (disc (Sum.elim rel v') (Sum.inr j)) (push rel v (H j))
        ((push rel v (H j)).symm.trans (disc (Sum.elim rel v) (Sum.inr j)))
        (fun u t ↦ DFunLike.congr_fun (change_comp_incl rel fun j ↦ (H j).symm) (H j u t))
        (fun _ _ ↦ rfl) u t
  rw [h₁, ← out_loop_disc]
  refine homotopic_out_of_discs ?_
  rintro (r | j)
  · exact Path.Homotopic.refl _
  · exact trans_symm_trans_homotopic _ _

/-- Relators can be replaced by words that are homotopic to them in the complex of the other
relators. -/
def changeEquiv : PC (Sum.elim rel v) ≃ₕ PC (Sum.elim rel v') where
  toFun := change rel H
  invFun := change rel fun j ↦ (H j).symm
  left_inv := change_comp_change rel H
  right_inv := by
    have h := change_comp_change rel fun j ↦ (H j).symm
    simp only [Path.symm_symm] at h
    exact h

end Change

/-! ## Third move: new letters -/

section AddLetters

variable {S R T : Type*} (rel : R → List (S × Bool)) (u : T → List (S × Bool))

/-- The relators `rel`, and for each new letter `t` the relator `t u`, for a word `u` in the old
letters. -/
def addRel : R ⊕ T → List ((S ⊕ T) × Bool) :=
  Sum.elim (fun r ↦ mapWord Sum.inl (rel r)) fun t ↦ (Sum.inr t, true) :: mapWord Sum.inl (u t)

/-- The old complex in the new one. -/
def oldIncl : C(PC rel, PC (addRel rel u)) :=
  rename Sum.inl Sum.inl fun _ ↦ rfl

/-- The loops of the retraction: a new letter `t` goes to the inverse of `u`. -/
def retractLoop : S ⊕ T → Path (pt rel) (pt rel) :=
  Sum.elim (loop rel) fun t ↦ (wordPath (loop rel) (u t)).symm

/-- The discs of the retraction. -/
def retractDisc : ∀ x : R ⊕ T,
    Path (wordPath (retractLoop rel u) (addRel rel u x)) (Path.refl (pt rel))
  | Sum.inl r => (disc rel r).cast (wordPath_mapWord Sum.inl (retractLoop rel u) (rel r)) rfl
  | Sum.inr t => (pathOfHomotopy
      (Path.Homotopy.reflSymmTrans (wordPath (loop rel) (u t))).symm).cast
      (congrArg (wordPath (loop rel) (u t)).symm.trans
        (wordPath_mapWord Sum.inl (retractLoop rel u) (u t))) rfl

/-- The retraction of the new complex to the old one. -/
def retract : C(PC (addRel rel u), PC rel) :=
  out (retractLoop rel u) (retractDisc rel u)

theorem retract_comp_oldIncl : (retract rel u).comp (oldIncl rel u) = .id _ :=
  hom_ext rfl (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl

theorem oldIncl_comp_retract : ((oldIncl rel u).comp (retract rel u)).Homotopic (.id _) := by
  let i := oldIncl rel u
  let g : S ⊕ T → Path (pt (addRel rel u)) (pt (addRel rel u)) := fun s ↦
    (retractLoop rel u s).map i.continuous
  let d : ∀ x, Path (wordPath g (addRel rel u x)) (Path.refl (pt (addRel rel u))) := fun x ↦
    mapDisc i (retractDisc rel u x)
  have hc : ∀ w : List (S × Bool),
      wordPath g (mapWord Sum.inl w) = wordPath (loop (addRel rel u)) (mapWord Sum.inl w) :=
    fun w ↦ (wordPath_mapWord Sum.inl g w).trans
      (wordPath_mapWord Sum.inl (loop (addRel rel u)) w).symm
  -- the homotopy from the image of the new letter to the new letter
  choose κ hκ using fun t : T ↦ exists_path_trans (a := g (Sum.inr t))
    (b := loop (addRel rel u) (Sum.inr t)) (hc (u t)) (d (Sum.inr t))
    (disc (addRel rel u) (Sum.inr t))
  let K : ∀ s : S ⊕ T, Path (g s) (loop (addRel rel u) s) := fun s ↦
    match s with
    | Sum.inl s => Path.refl (loop (addRel rel u) (Sum.inl s))
    | Sum.inr t => κ t
  have hK : ∀ (w : List (S × Bool)) (v : I),
      wordHomotopy K (mapWord Sum.inl w) v =
        wordPath (loop (addRel rel u)) (mapWord Sum.inl w) :=
    fun w v ↦ (wordHomotopy_apply K (mapWord Sum.inl w) v).trans
      ((wordPath_mapWord Sum.inl (fun s ↦ K s v) w).trans
        (wordPath_mapWord Sum.inl (loop (addRel rel u)) w).symm)
  have h : (out g d).Homotopic (out (loop (addRel rel u)) (disc (addRel rel u))) := by
    refine homotopic_out K ?_
    rintro (r | t)
    · exact homotopic_const_trans (wordHomotopy K (mapWord Sum.inl (rel r))) (hK (rel r))
        (disc (addRel rel u) (Sum.inl r)) (d (Sum.inl r)) fun _ ↦ rfl
    · exact hκ t (wordHomotopy K (mapWord Sum.inl (u t))) (hK (u t))
  rw [out_loop_disc] at h
  exact (homotopic_of_eq (comp_out i (retractLoop rel u) (retractDisc rel u))).trans h

/-- New letters, each with a relator that expresses it in the old letters, do not change the
homotopy type. -/
def addLettersEquiv : PC rel ≃ₕ PC (addRel rel u) where
  toFun := oldIncl rel u
  invFun := retract rel u
  left_inv := homotopic_of_eq (retract_comp_oldIncl rel u)
  right_inv := oldIncl_comp_retract rel u

end AddLetters

end PC

/-! ## The comparison -/

/-- `(A ⊕ B) ⊕ C ≃ (A ⊕ C) ⊕ B`. -/
def sumRightComm (A B C : Type*) : (A ⊕ B) ⊕ C ≃ (A ⊕ C) ⊕ B where
  toFun := Sum.elim (Sum.elim (fun a ↦ .inl (.inl a)) .inr) fun c ↦ .inl (.inr c)
  invFun := Sum.elim (Sum.elim (fun a ↦ .inl (.inl a)) .inr) fun b ↦ .inl (.inr b)
  left_inv := by rintro ((_ | _) | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

namespace PresData

variable (P P' : PresData)

/-- Words of `P'` and definitions of the letters of `P`, as relators on the letters of both. -/
def otherRel (u' : P.S → List (P'.S × Bool)) : P'.R ⊕ P.S → List ((P.S ⊕ P'.S) × Bool) :=
  Sum.elim (fun r ↦ mapWord Sum.inr (P'.rel r)) fun s ↦
    (Sum.inl s, true) :: mapWord Sum.inr (u' s)

variable {P P'}

/-- The relators of `P'` and the definitions of the letters of `P` follow from the relators of `P`
and the definitions of the letters of `P'`. -/
theorem otherRel_mem (e : P.group ≃* P'.group) (u : P'.S → List (P.S × Bool))
    (u' : P.S → List (P'.S × Bool))
    (hu : ∀ s, P.proj (FreeGroup.mk (u s)) = (e.symm (P'.letter s))⁻¹)
    (hu' : ∀ s, P'.proj (FreeGroup.mk (u' s)) = (e (P.letter s))⁻¹) (j : P'.R ⊕ P.S) :
    FreeGroup.mk (otherRel P P' u' j) ∈ Subgroup.normalClosure
      (Set.range fun r ↦ FreeGroup.mk (PC.addRel P.rel u r)) := by
  let Z : PresData := { S := P.S ⊕ P'.S, R := P.R ⊕ P'.S, rel := PC.addRel P.rel u }
  -- the group of `P` maps to the group of `Z`
  let a : P.group →* Z.group := P.toGroup (fun s ↦ Z.letter (Sum.inl s)) fun r ↦
    (lift_letter (P := Z) (Sum.inl : P.S → Z.S) _).trans (Z.proj_rel (Sum.inl r))
  have ha : ∀ s, a (P.letter s) = Z.letter (Sum.inl s) := fun s ↦
    toGroup_letter (P := P) _ _ s
  have ha' : ∀ w, Z.proj (FreeGroup.map Sum.inl w) = a (P.proj w) := by
    have h : Z.proj.comp (FreeGroup.map Sum.inl) = a.comp P.proj :=
      FreeGroup.ext_hom _ _ fun s ↦ (congrArg Z.proj FreeGroup.map.of).trans (ha s).symm
    exact DFunLike.congr_fun h
  -- so does the group of `P'`, and a letter of `P'` goes to the same letter of `Z`
  have hb : ∀ s, a (e.symm (P'.letter s)) = Z.letter (Sum.inr s) := by
    intro s
    have h₁ : Z.letter (Sum.inr s) * Z.proj (FreeGroup.map Sum.inl (FreeGroup.mk (u s))) = 1 :=
      (map_mul Z.proj _ _).symm.trans (Z.proj_rel (Sum.inr s))
    rw [ha', hu, map_inv, mul_inv_eq_one] at h₁
    exact h₁.symm
  have hb' : ∀ w, Z.proj (FreeGroup.map Sum.inr w) = a (e.symm (P'.proj w)) := by
    have h : Z.proj.comp (FreeGroup.map Sum.inr) = (a.comp e.symm.toMonoidHom).comp P'.proj :=
      FreeGroup.ext_hom _ _ fun s ↦ (congrArg Z.proj FreeGroup.map.of).trans (hb s).symm
    exact DFunLike.congr_fun h
  refine (PresentedGroup.mk_eq_one_iff (rels := Set.range fun r ↦ FreeGroup.mk (Z.rel r))).mp ?_
  change Z.proj (FreeGroup.mk (otherRel P P' u' j)) = 1
  rcases j with r | s
  · refine (hb' (FreeGroup.mk (P'.rel r))).trans ?_
    rw [P'.proj_rel, map_one, map_one]
  · refine (map_mul Z.proj (FreeGroup.of (Sum.inl s))
      (FreeGroup.map Sum.inr (FreeGroup.mk (u' s)))).trans ?_
    rw [hb', hu', map_inv, map_inv, e.symm_apply_apply, ha]
    exact mul_inv_cancel (Z.letter (Sum.inl s))

/-- One half of the comparison: the complex of `P` with a sphere for each relator of `P'` and each
letter of `P` is equivalent to the common complex. -/
theorem homotopyEquiv_common (e : P.group ≃* P'.group) (u : P'.S → List (P.S × Bool))
    (u' : P.S → List (P'.S × Bool))
    (hu : ∀ s, P.proj (FreeGroup.mk (u s)) = (e.symm (P'.letter s))⁻¹)
    (hu' : ∀ s, P'.proj (FreeGroup.mk (u' s)) = (e (P.letter s))⁻¹) :
    Nonempty (PC (PC.sph P.rel (P'.R ⊕ P.S)) ≃ₕ
      PC (Sum.elim (PC.addRel P.rel u) (otherRel P P' u'))) := by
  have h : ∀ j, (wordPath (PC.loop (PC.addRel P.rel u)) []).Homotopic
      (wordPath (PC.loop (PC.addRel P.rel u)) (otherRel P P' u' j)) := fun j ↦
    (wordPath_homotopic_refl _ _ (otherRel_mem e u u' hu hu' j)).symm
  refine ⟨((PC.addLettersEquiv (PC.sph P.rel (P'.R ⊕ P.S)) u).trans
    (PC.renameEquiv (rel' := PC.sph (PC.addRel P.rel u) (P'.R ⊕ P.S)) (Equiv.refl (P.S ⊕ P'.S))
      (sumRightComm P.R (P'.R ⊕ P.S) P'.S) ?_)).trans
        (PC.changeEquiv (PC.addRel P.rel u) (v := fun _ ↦ []) (v' := otherRel P P' u')
          fun j ↦ pathOfHomotopy (h j).some)⟩
  rintro ((r | j) | s)
  · exact (mapWord_id (Equiv.refl (P.S ⊕ P'.S)) (fun _ ↦ rfl) _).symm
  · rfl
  · exact (mapWord_id (Equiv.refl (P.S ⊕ P'.S)) (fun _ ↦ rfl) _).symm

theorem exists_word (P : PresData) (g : P.group) : ∃ w, P.proj (FreeGroup.mk w) = g := by
  obtain ⟨x, hx⟩ := PresentedGroup.mk_surjective _ g
  obtain ⟨w, rfl⟩ := Quot.exists_rep x
  exact ⟨w, hx⟩

/-- **Two finite presentations of one group have homotopy equivalent complexes after adding
spheres**: one for each relator of `P'` and each letter of `P` to the complex of `P`, and one for
each relator of `P` and each letter of `P'` to the complex of `P'`. -/
theorem tietzeEquivalence (P P' : PresData) (h : Nonempty (P.group ≃* P'.group)) :
    Nonempty (PC (PC.sph P.rel (P'.R ⊕ P.S)) ≃ₕ PC (PC.sph P'.rel (P.R ⊕ P'.S))) := by
  obtain ⟨e⟩ := h
  choose u hu using fun s ↦ P.exists_word (e.symm (P'.letter s))⁻¹
  choose u' hu' using fun s ↦ P'.exists_word (e (P.letter s))⁻¹
  obtain ⟨E₁⟩ := homotopyEquiv_common e u u' hu hu'
  obtain ⟨E₂⟩ := homotopyEquiv_common e.symm u' u hu' hu
  refine ⟨E₁.trans ((PC.renameEquiv (Equiv.sumComm P.S P'.S)
    (Equiv.sumComm (P.R ⊕ P'.S) (P'.R ⊕ P.S)) ?_).trans E₂.symm)⟩
  rintro ((r | s) | (r | s))
  · exact (mapWord_mapWord Sum.inl (Equiv.sumComm P.S P'.S) (P.rel r)).symm
  · exact congrArg ((Sum.inl s, true) :: ·)
      (mapWord_mapWord Sum.inl (Equiv.sumComm P.S P'.S) (u s)).symm
  · exact (mapWord_mapWord Sum.inr (Equiv.sumComm P.S P'.S) (P'.rel r)).symm
  · exact congrArg ((Sum.inr s, true) :: ·)
      (mapWord_mapWord Sum.inr (Equiv.sumComm P.S P'.S) (u' s)).symm

end PresData

end

end BorsukMutualDomination.Construction
