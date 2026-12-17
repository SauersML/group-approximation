import GroupApproximation.HopfDegreeOne.LoopSpace
import GroupApproximation.Aspherical.BalancedComplex

/-!
# Paths over a base

Let `a, b : B → M` be maps.  A point of `PathsOver a b` is a point `β` of `B` with a path in `M`
from `a β` to `b β`.  This file needs no fibration theorem, because all homotopies are written down.

* `slide`: a family of points of `PathsOver a b` is moved along paths in `B`.  The path that starts
  at the point `β` is put in front of the path over `β`, and behind it.  The added pieces have a
  length, and nothing happens where this length is `0`.
* `exists_loop_of_null`: a loop in `PathsOver a b` whose image in `B` is contractible is homotopic
  to a loop over one point of `B`.
* `loopClass_comm`: two such loops commute.  Indeed the loops over one point are loops in a space of
  paths, and there the fundamental group is commutative.
* `homotopic_around_square`: a square gives a homotopy between the two ways around it.
-/

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace GroupApproximation.Aspherical

open CategoryTheory Topology
open GroupApproximation.HopfDegreeOne
open scoped unitInterval

noncomputable section

/-! ## 1. Squares and commuting loops -/

/-- The two ways around a square are homotopic. -/
theorem homotopic_around_square {P : Type} [TopologicalSpace P] {p p' q q' : P} (X : Path p q)
    (C' : Path q q') (C : Path p p') (X' : Path p' q') (F : C(I × I, P)) (h₀ : ∀ t, F (0, t) = X t)
    (h₁ : ∀ t, F (1, t) = X' t) (h₂ : ∀ v, F (v, 0) = C v) (h₃ : ∀ v, F (v, 1) = C' v) :
    (X.trans C').Homotopic (C.trans X') := by
  let F' : C(ℝ × ℝ, P) := ⟨fun x => F (clamp x.1, clamp x.2), F.continuous.comp
    ((clamp.continuous.comp continuous_fst).prodMk (clamp.continuous.comp continuous_snd))⟩
  let j : Path (0 : ℝ) 1 := wholePath.map continuous_subtype_val
  let u₀ : Path ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := (Path.refl (0 : ℝ)).prod j
  let u₁ : Path ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (1 : ℝ)) := j.prod (Path.refl (1 : ℝ))
  let u₂ : Path ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) := j.prod (Path.refl (0 : ℝ))
  let u₃ : Path ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) := (Path.refl (1 : ℝ)).prod j
  have e₀ : ∀ t, F' (u₀ t) = X t := fun t => by
    show F (clamp (0 : ℝ), clamp (t : ℝ)) = X t
    rw [clamp_of_nonpos le_rfl, clamp_coe]
    exact h₀ t
  have e₁ : ∀ t, F' (u₁ t) = C' t := fun t => by
    show F (clamp (t : ℝ), clamp (1 : ℝ)) = C' t
    rw [clamp_of_one_le le_rfl, clamp_coe]
    exact h₃ t
  have e₂ : ∀ t, F' (u₂ t) = C t := fun t => by
    show F (clamp (t : ℝ), clamp (0 : ℝ)) = C t
    rw [clamp_of_nonpos le_rfl, clamp_coe]
    exact h₂ t
  have e₃ : ∀ t, F' (u₃ t) = X' t := fun t => by
    show F (clamp (1 : ℝ), clamp (t : ℝ)) = X' t
    rw [clamp_of_one_le le_rfl, clamp_coe]
    exact h₁ t
  have h := (SimplyConnectedSpace.paths_homotopic (u₀.trans u₁) (u₂.trans u₃)).map F'
  exact homotopic_congr h (fun t => (apply_trans (fun x => F' x) e₀ e₁ t).symm)
    fun t => (apply_trans (fun x => F' x) e₂ e₃ t).symm

theorem homotopic_of_trans {P : Type} [TopologicalSpace P] {a b c : P} {X : Path a b} {C : Path b c}
    {D : Path a c} (h : (X.trans C).Homotopic D) : X.Homotopic (D.trans C.symm) := by
  have h' := Path.Homotopic.Quotient.eq.mpr h
  refine Path.Homotopic.Quotient.eq.mp ?_
  rw [Path.Homotopic.Quotient.mk_trans D C.symm, ← h', Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

theorem homotopic_out_and_back {P : Type} [TopologicalSpace P] {a c : P} (C : Path a c) :
    ((C.trans (Path.refl c)).trans C.symm).Homotopic (Path.refl a) := by
  have h₁ : (C.trans (Path.refl c)).Homotopic C := ⟨Path.Homotopy.transRefl C⟩
  have h₂ : (C.trans C.symm).Homotopic (Path.refl a) := ⟨(Path.Homotopy.reflTransSymm C).symm⟩
  exact (h₁.hcomp (Path.Homotopic.refl C.symm)).trans h₂

/-- A homotopy equivalence is injective on paths up to homotopy. -/
theorem homotopic_of_map_equiv {A A' : Type} [TopologicalSpace A] [TopologicalSpace A']
    (h : ContinuousMap.HomotopyEquiv A A') {p q : A} {κ κ' : Path p q}
    (hκ : (κ.map h.toFun.continuous).Homotopic (κ'.map h.toFun.continuous)) : κ.Homotopic κ' := by
  have h' : (FundamentalGroupoidFunctor.equivOfHomotopyEquiv h).functor.map
      (X := FundamentalGroupoid.mk p) (Y := FundamentalGroupoid.mk q)
      (Path.Homotopic.Quotient.mk κ) =
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv h).functor.map
      (X := FundamentalGroupoid.mk p) (Y := FundamentalGroupoid.mk q)
      (Path.Homotopic.Quotient.mk κ') := Path.Homotopic.Quotient.eq.mpr hκ
  exact Path.Homotopic.Quotient.exact
    ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv h).functor.map_injective h')

/-- Loops in a space of paths commute. -/
theorem homotopic_swap_loops {Z : Type} [TopologicalSpace Z] {x y : Z} {p : Path x y}
    (q q' : Path p p) : (q.trans q').Homotopic (q'.trans q) := by
  refine homotopic_of_map_equiv (mulRightEquiv (x := x) p.symm) ?_
  let k : Path (Path.refl x) (mulRight (x := x) p.symm p) :=
    pathOfHomotopy (Path.Homotopy.reflTransSymm p)
  let g : Path (mulRight (x := x) p.symm p) (mulRight (x := x) p.symm p) :=
    q.map (mulRight (x := x) p.symm).continuous
  let g' : Path (mulRight (x := x) p.symm p) (mulRight (x := x) p.symm p) :=
    q'.map (mulRight (x := x) p.symm).continuous
  have h : (g.trans g').Homotopic (g'.trans g) := by
    refine homotopic_of_loopClass_eq ?_
    rw [loopClass_trans, loopClass_trans]
    exact MulOpposite.unop_injective (mul_comm_loops_of_path k _ _)
  rw [Path.map_trans, Path.map_trans]
  exact h

/-! ## 2. The space -/

variable {B M : Type} [TopologicalSpace B] [TopologicalSpace M]

/-- A point `β` of `B` with a path from `a β` to `b β`. -/
abbrev PathsOver (a b : C(B, M)) : Type := {q : B × C(I, M) // q.2 0 = a q.1 ∧ q.2 1 = b q.1}

namespace PathsOver

variable {a b : C(B, M)} {X : Type} [TopologicalSpace X]

variable (a b) in
/-- The base point. -/
def proj : C(PathsOver a b, B) := ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The path. -/
def run (q : PathsOver a b) (t : I) : M := q.1.2 t

theorem continuous_run : Continuous fun x : PathsOver a b × I => run x.1 x.2 := by
  have h : Continuous fun x : PathsOver a b × I => x.1.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  exact h.eval continuous_snd

theorem ext {q q' : PathsOver a b} (h : proj a b q = proj a b q') (h' : ∀ t, run q t = run q' t) :
    q = q' :=
  Subtype.ext (Prod.ext h (ContinuousMap.ext h'))

/-- A continuous family of points and paths. -/
def family (β : C(X, B)) (P : X × I → M) (hP : Continuous P) (h₀ : ∀ x, P (x, 0) = a (β x))
    (h₁ : ∀ x, P (x, 1) = b (β x)) : C(X, PathsOver a b) where
  toFun x := ⟨(β x, ⟨fun t => P (x, t), hP.comp (continuous_const.prodMk continuous_id)⟩),
    h₀ x, h₁ x⟩
  continuous_toFun := by
    let p : X → C(I, M) := fun x =>
      ⟨fun t => P (x, t), hP.comp (continuous_const.prodMk continuous_id)⟩
    have hp : Continuous p := ContinuousMap.continuous_of_continuous_uncurry p hP
    exact (β.continuous.prodMk hp).subtype_mk fun x => ⟨h₀ x, h₁ x⟩

/-- The paths over one point. -/
def fibre (β : B) : C(Path (a β) (b β), PathsOver a b) where
  toFun p := ⟨(β, p.toContinuousMap), p.source, p.target⟩
  continuous_toFun := (continuous_const.prodMk continuous_induced_dom).subtype_mk
    fun p => ⟨p.source, p.target⟩

theorem exists_eq_fibre (q : PathsOver a b) : ∃ (β : B) (p : Path (a β) (b β)), q = fibre β p :=
  ⟨q.1.1, ⟨q.1.2, q.2.1, q.2.2⟩, rfl⟩

/-! ## 3. Moving along paths in the base -/

/-- The parameter runs from `-w` to `1 + w`. -/
def slideTime (w s : ℝ) : ℝ := -w + s * (1 + 2 * w)

/-- The path over `q`, with the path `γ` before it and after it for the time `w`. -/
def slideVal (q : PathsOver a b) (γ : ℝ → B) (w : ℝ) (s : I) : M :=
  if slideTime w s ≤ 0 then a (γ (-slideTime w s))
  else if slideTime w s ≤ 1 then run q (clamp (slideTime w s)) else b (γ (slideTime w s - 1))

theorem slideVal_zero (q : PathsOver a b) (γ : ℝ → B) {w : ℝ} (hw : 0 ≤ w) :
    slideVal q γ w 0 = a (γ w) := by
  have h : slideTime w ((0 : I) : ℝ) = -w := by
    show -w + 0 * (1 + 2 * w) = -w
    ring
  unfold slideVal
  rw [h, if_pos (neg_nonpos.2 hw), neg_neg]

theorem slideVal_one (q : PathsOver a b) (γ : ℝ → B) {w : ℝ} (hw : 0 ≤ w)
    (h₀ : γ 0 = proj a b q) : slideVal q γ w 1 = b (γ w) := by
  have h : slideTime w ((1 : I) : ℝ) = 1 + w := by
    show -w + 1 * (1 + 2 * w) = 1 + w
    ring
  have h' : ¬ (1 + w ≤ 0) := by linarith
  unfold slideVal
  rw [h, if_neg h']
  rcases hw.eq_or_lt with hw' | hw'
  · rw [← hw', if_pos (add_zero (1 : ℝ)).le, add_zero, clamp_of_one_le le_rfl, h₀]
    exact q.2.2
  · have h'' : ¬ (1 + w ≤ 1) := by linarith
    rw [if_neg h'', add_sub_cancel_left]

/-- Nothing happens in no time. -/
theorem slideVal_rest (q : PathsOver a b) (γ : ℝ → B) (h₀ : γ 0 = proj a b q) (s : I) :
    slideVal q γ 0 s = run q s := by
  have h : slideTime 0 (s : ℝ) = s := by
    unfold slideTime
    ring
  unfold slideVal
  rw [h]
  by_cases h₁ : (s : ℝ) ≤ 0
  · have h₂ : s = 0 := Subtype.ext (le_antisymm h₁ s.2.1)
    rw [if_pos h₁, h₂]
    show a (γ (-(0 : ℝ))) = run q 0
    rw [neg_zero, h₀]
    exact q.2.1.symm
  · rw [if_neg h₁, if_pos s.2.2, clamp_coe]

theorem continuous_slideVal (e : C(X, PathsOver a b)) (Γ : C(X × ℝ, B)) (w : C(X, ℝ))
    (h : ∀ x, Γ (x, 0) = proj a b (e x)) :
    Continuous fun y : X × I => slideVal (e y.1) (fun v => Γ (y.1, v)) (w y.1) y.2 := by
  have cw : Continuous fun y : X × I => w y.1 := w.continuous.comp continuous_fst
  have ct : Continuous fun y : X × I => slideTime (w y.1) y.2 :=
    cw.neg.add ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_const.add (continuous_const.mul cw)))
  have c₁ : Continuous fun y : X × I => a (Γ (y.1, -slideTime (w y.1) y.2)) :=
    a.continuous.comp (Γ.continuous.comp (continuous_fst.prodMk ct.neg))
  have c₂ : Continuous fun y : X × I => run (e y.1) (clamp (slideTime (w y.1) y.2)) :=
    continuous_run.comp ((e.continuous.comp continuous_fst).prodMk (clamp.continuous.comp ct))
  have c₃ : Continuous fun y : X × I => b (Γ (y.1, slideTime (w y.1) y.2 - 1)) :=
    b.continuous.comp (Γ.continuous.comp (continuous_fst.prodMk (ct.sub continuous_const)))
  have h₁ : ∀ y : X × I, slideTime (w y.1) y.2 = 1 → run (e y.1) (clamp (slideTime (w y.1) y.2)) =
      b (Γ (y.1, slideTime (w y.1) y.2 - 1)) := by
    intro y hy
    rw [hy, clamp_of_one_le le_rfl, sub_self, h]
    exact (e y.1).2.2
  have h₀ : ∀ y : X × I, slideTime (w y.1) y.2 = 0 → a (Γ (y.1, -slideTime (w y.1) y.2)) =
      if slideTime (w y.1) y.2 ≤ 1 then run (e y.1) (clamp (slideTime (w y.1) y.2))
      else b (Γ (y.1, slideTime (w y.1) y.2 - 1)) := by
    intro y hy
    rw [hy, neg_zero, if_pos (zero_le_one' ℝ), clamp_of_nonpos le_rfl, h]
    exact (e y.1).2.1.symm
  exact Continuous.if_le c₁ (Continuous.if_le c₂ c₃ ct continuous_const h₁) ct continuous_const h₀

/-- **Moving a family along paths in the base.**  The point `e x` moves along `Γ (x, ·)` for the
time `w x`. -/
def slide (e : C(X, PathsOver a b)) (Γ : C(X × ℝ, B)) (w : C(X, ℝ)) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x, Γ (x, 0) = proj a b (e x)) : C(X, PathsOver a b) :=
  family ⟨fun x => Γ (x, w x), Γ.continuous.comp (continuous_id.prodMk w.continuous)⟩
    (fun y => slideVal (e y.1) (fun v => Γ (y.1, v)) (w y.1) y.2) (continuous_slideVal e Γ w h)
    (fun x => slideVal_zero (e x) (fun v => Γ (x, v)) (hw x))
    fun x => slideVal_one (e x) (fun v => Γ (x, v)) (hw x) (h x)

section Slide

variable {e : C(X, PathsOver a b)} {Γ : C(X × ℝ, B)} {w : C(X, ℝ)} {hw : ∀ x, 0 ≤ w x}
  {h : ∀ x, Γ (x, 0) = proj a b (e x)}

theorem proj_slide (x : X) : proj a b (slide e Γ w hw h x) = Γ (x, w x) := rfl

theorem slide_rest {x : X} (hx : w x = 0) : slide e Γ w hw h x = e x := by
  refine ext ?_ fun s => ?_
  · rw [proj_slide, hx]
    exact h x
  · show slideVal (e x) (fun v => Γ (x, v)) (w x) s = run (e x) s
    rw [hx]
    exact slideVal_rest _ _ (h x) s

theorem slide_congr {x x' : X} (h₁ : e x = e x') (h₂ : ∀ v, Γ (x, v) = Γ (x', v))
    (h₃ : w x = w x') : slide e Γ w hw h x = slide e Γ w hw h x' := by
  refine ext ?_ fun s => ?_
  · rw [proj_slide, proj_slide, h₂, h₃]
  · have h₄ : (fun v => Γ (x, v)) = fun v => Γ (x', v) := funext h₂
    show slideVal (e x) (fun v => Γ (x, v)) (w x) s = slideVal (e x') (fun v => Γ (x', v)) (w x') s
    rw [h₁, h₃, h₄]

end Slide

/-! ## 4. Loops with contractible image -/

variable {β : B} {p : Path (a β) (b β)}

/-- A loop that stays over one point is a loop in the space of paths. -/
theorem exists_loop_fibre (L : Path (fibre β p) (fibre β p)) (h : ∀ t, proj a b (L t) = β) :
    ∃ q : Path p p, L = q.map (fibre (a := a) (b := b) β).continuous := by
  let q : Path p p :=
    { toFun := fun t =>
        { toFun := fun s => run (L t) s
          continuous_toFun := (L t).1.2.continuous
          source' := (L t).2.1.trans (congrArg a (h t))
          target' := (L t).2.2.trans (congrArg b (h t)) }
      continuous_toFun := Path.continuous_uncurry_iff.mp
        (continuous_run.comp ((L.continuous.comp continuous_fst).prodMk continuous_snd))
      source' := Path.ext (funext fun s => congrArg (fun e => run e s) L.source)
      target' := Path.ext (funext fun s => congrArg (fun e => run e s) L.target) }
  exact ⟨q, Path.ext (funext fun t => ext (h t) fun _ => rfl)⟩

/-- **A loop with contractible image in the base is homotopic to a loop over one point.** -/
theorem exists_loop_of_null (ℓ : Path (fibre β p) (fibre β p))
    (h : (ℓ.map (proj a b).continuous).Homotopic (Path.refl β)) :
    ∃ q : Path p p, ℓ.Homotopic (q.map (fibre (a := a) (b := b) β).continuous) := by
  obtain ⟨H⟩ := h
  let e : C(I × I, PathsOver a b) := ⟨fun x => ℓ x.2, ℓ.continuous.comp continuous_snd⟩
  let Γ : C((I × I) × ℝ, B) := ⟨fun y => H (clamp y.2, y.1.2), (map_continuous H).comp
    ((clamp.continuous.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst))⟩
  let w : C(I × I, ℝ) := ⟨fun x => (x.1 : ℝ), continuous_subtype_val.comp continuous_fst⟩
  have hΓ : ∀ x, Γ (x, 0) = proj a b (e x) := fun x => by
    show H (clamp (0 : ℝ), x.2) = proj a b (ℓ x.2)
    rw [clamp_of_nonpos le_rfl]
    exact ContinuousMap.HomotopyWith.apply_zero H x.2
  let F : C(I × I, PathsOver a b) := slide e Γ w (fun x => x.1.2.1) hΓ
  have hF : ∀ v t, proj a b (F (v, t)) = H (v, t) := fun v t => by
    show H (clamp (v : ℝ), t) = H (v, t)
    rw [clamp_coe]
  have h₀ : ∀ t, F (0, t) = ℓ t := fun t => slide_rest (x := ((0, t) : I × I)) rfl
  have h₁ : ∀ v, F (v, 0) = F (v, 1) := fun v =>
    slide_congr (x := ((v, 0) : I × I)) (x' := ((v, 1) : I × I)) (ℓ.source.trans ℓ.target.symm)
      (fun s => (Path.Homotopy.source H _).trans (Path.Homotopy.target H _).symm) rfl
  let δ : Path (fibre β p) (F (1, 0)) :=
    { toFun := fun v => F (v, 0)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
      source' := (h₀ 0).trans ℓ.source
      target' := rfl }
  let q' : Path (F (1, 0)) (F (1, 0)) :=
    { toFun := fun t => F (1, t)
      continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := (h₁ 1).symm }
  have hs : (ℓ.trans δ).Homotopic (δ.trans q') :=
    homotopic_around_square ℓ δ δ q' F h₀ (fun _ => rfl) (fun _ => rfl) fun v => (h₁ v).symm
  have hδ : ∀ v, proj a b (δ v) = β := fun v => (hF v 0).trans (Path.Homotopy.source H v)
  have hq' : ∀ t, proj a b (q' t) = β := fun t =>
    (hF 1 t).trans (ContinuousMap.HomotopyWith.apply_one H t)
  have hL : ∀ t, proj a b (((δ.trans q').trans δ.symm) t) = β := by
    intro t
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply]
      split_ifs
      · exact hδ _
      · exact hq' _
    · exact hδ _
  obtain ⟨q, hq⟩ := exists_loop_fibre ((δ.trans q').trans δ.symm) hL
  refine ⟨q, ?_⟩
  rw [← hq]
  exact homotopic_of_trans hs

/-- **Two loops with contractible images in the base commute.** -/
theorem loopClass_comm {ℓ ℓ' : Path (fibre β p) (fibre β p)}
    (h : (ℓ.map (proj a b).continuous).Homotopic (Path.refl β))
    (h' : (ℓ'.map (proj a b).continuous).Homotopic (Path.refl β)) :
    loopClass ℓ * loopClass ℓ' = loopClass ℓ' * loopClass ℓ := by
  obtain ⟨q, hq⟩ := exists_loop_of_null ℓ h
  obtain ⟨q', hq'⟩ := exists_loop_of_null ℓ' h'
  rw [loopClass_eq_of_homotopic hq, loopClass_eq_of_homotopic hq', ← loopClass_trans,
    ← loopClass_trans, ← Path.map_trans, ← Path.map_trans]
  exact loopClass_eq_of_homotopic ((homotopic_swap_loops q q').map (fibre (a := a) (b := b) β))

/-- The classes of the loops with contractible image. -/
def nullLoops (q : PathsOver a b) : Subgroup (FundamentalGroup (PathsOver a b) q)ᵐᵒᵖ :=
  (MonoidHom.op (FundamentalGroup.map (proj a b) q)).ker

theorem loopClass_mem_nullLoops {q : PathsOver a b} {ℓ : Path q q} :
    loopClass ℓ ∈ nullLoops q ↔
      (ℓ.map (proj a b).continuous).Homotopic (Path.refl (proj a b q)) := by
  have h : MonoidHom.op (FundamentalGroup.map (proj a b) q) (loopClass ℓ) =
      loopClass (ℓ.map (proj a b).continuous) := rfl
  refine MonoidHom.mem_ker.trans ?_
  rw [h, ← loopClass_refl]
  exact ⟨homotopic_of_loopClass_eq, loopClass_eq_of_homotopic⟩

instance (q : PathsOver a b) : (nullLoops q).Normal := by
  unfold nullLoops
  infer_instance

theorem nullLoops_comm (q : PathsOver a b) :
    ∀ u ∈ nullLoops q, ∀ v ∈ nullLoops q, u * v = v * u := by
  obtain ⟨β, p, rfl⟩ := exists_eq_fibre q
  intro u hu v hv
  obtain ⟨ℓ, rfl⟩ := LoopSpace.exists_loopClass u
  obtain ⟨ℓ', rfl⟩ := LoopSpace.exists_loopClass v
  exact loopClass_comm (loopClass_mem_nullLoops.1 hu) (loopClass_mem_nullLoops.1 hv)

end PathsOver

end

end GroupApproximation.Aspherical
