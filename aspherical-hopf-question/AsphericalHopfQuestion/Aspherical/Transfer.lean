/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Hang

/-!
# Full and faithful transports along homotopy equivalences

* `injectiveOnLoops_of_homotopy`: if `X` is path connected and `g ∘ f` is homotopic to the identity
  of `X`, then `f` is injective on loops.
* `Transport.Full.comap`, `Transport.Faithful.comap`: a space `X` deforms to a retract `Y`.  If a
  transport on `Y` is full and faithful, then so is the transport that it gives on `X`.
* `Transport.Full.of_gauge`, `Transport.Faithful.of_gauge`: a change of coordinates does not matter.
* `IsFold.full`, `IsFold.faithful`: the same for a graph that folds onto another one.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology Set
open scoped unitInterval

noncomputable section

/-- **A map from a path connected space with a homotopy inverse on one side is injective on
loops.** -/
theorem injectiveOnLoops_of_homotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (f : C(X, Y)) (g : C(Y, X))
    (h : (ContinuousMap.id X).Homotopy (g.comp f)) : InjectiveOnLoops f := by
  intro x p hp
  obtain ⟨T, hT⟩ : ∃ T : Transport X (FundamentalGroup X x)ᵐᵒᵖ, T.Faithful :=
    ⟨_, loopTransport_faithful fun y ↦ PathConnectedSpace.somePath x y⟩
  refine hT x p ?_
  let K : C(I × I, X) := ⟨fun z ↦ h (z.2, p z.1), (map_continuous h).comp
    (continuous_snd.prodMk (p.continuous.comp continuous_fst))⟩
  have h₀ : row K 0 = p.toContinuousMap := ContinuousMap.ext fun s ↦ h.apply_zero (p s)
  have h₁ : row K 1 = ((p.map f.continuous).map g.continuous).toContinuousMap :=
    ContinuousMap.ext fun s ↦ h.apply_one (p s)
  have h₂ : col K 1 = col K 0 := ContinuousMap.ext fun t ↦
    congrArg (fun y ↦ h (t, y)) (p.target.trans p.source.symm)
  have e₁ : T.ev (row K 1) = 1 := by
    rw [h₁, ← T.hol_eq_ev, T.hol_congr (hp.map g)]
    exact T.hol_refl (g (f x))
  have e := T.square K
  rw [h₀, h₂, e₁, mul_one] at e
  rw [T.hol_eq_ev]
  exact mul_right_cancel (e.trans (one_mul _).symm)

namespace Transport

variable {X Y Γ : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group Γ]

/-- **Full transports carry over to a space that deforms to a retract.** -/
theorem Full.comap {T : Transport Y Γ} (hT : T.Full) (f : C(X, Y)) (g : C(Y, X))
    (hfg : ∀ y, f (g y) = y) (h : (ContinuousMap.id X).Homotopy (g.comp f)) :
    (T.comap f).Full := by
  intro x y c
  let u : Path x (g (f x)) := h.evalAt x
  let v : Path y (g (f y)) := h.evalAt y
  obtain ⟨q, hq⟩ := hT (f x) (f y) (((T.comap f).hol u)⁻¹ * c * (T.comap f).hol v)
  have e : (T.comap f).hol (q.map g.continuous) = T.hol q := by
    change T.hol ((q.map g.continuous).map f.continuous) = T.hol q
    rw [T.hol_eq_ev, T.hol_eq_ev q]
    exact congrArg T.ev (ContinuousMap.ext fun t ↦ hfg (q t))
  refine ⟨(u.trans (q.map g.continuous)).trans v.symm, ?_⟩
  rw [Transport.hol_trans, Transport.hol_trans, Transport.hol_symm, e, hq]
  group

/-- **Faithful transports carry over to a space that deforms to a retract.** -/
theorem Faithful.comap {T : Transport Y Γ} (hT' : T.Faithful) (hT : T.Full) (f : C(X, Y))
    (g : C(Y, X)) (hfg : ∀ y, f (g y) = y) (h : (ContinuousMap.id X).Homotopy (g.comp f)) :
    (T.comap f).Faithful := by
  intro x p hp
  have : PathConnectedSpace X :=
    ⟨⟨x⟩, fun a b ↦ (hT.comap f g hfg h a b 1).elim fun q _ ↦ ⟨q⟩⟩
  exact injectiveOnLoops_of_homotopy f g h x p (hT' _ _ hp)

theorem Full.of_gauge {T : Transport X Γ} {g : X → Γ} (h : (T.gauge g).Full) : T.Full := by
  intro x y c
  obtain ⟨p, hp⟩ := h x y (g x * c * (g y)⁻¹)
  exact ⟨p, mul_left_cancel (mul_right_cancel hp)⟩

theorem Faithful.of_gauge {T : Transport X Γ} {g : X → Γ} (h : (T.gauge g).Faithful) :
    T.Faithful := by
  intro x p hp
  refine h x p ?_
  change g x * T.hol p * (g x)⁻¹ = 1
  rw [hp, mul_one, mul_inv_cancel]

end Transport

/-! ## Folds -/

namespace IsFold

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] {H : SimpleGraph U}
  {G : SimpleGraph V} {ι : V → U} {r : U → V} {Γ : Type} [Group Γ]

/-- **Full transports carry over along a fold.** -/
theorem full (h : IsFold H G ι r) {γ : Voltage G Γ} (hγ : γ.transport.Full) :
    (γ.pull h.back).transport.Full := by
  refine Transport.Full.of_gauge (g := γ.shift h.back) ?_
  rw [← γ.transport_push h.back]
  exact hγ.comap (pushMap r h.back) (pushMap ι h.incl) h.push_push h.homotopy

/-- **Full and faithful transports carry over along a fold.** -/
theorem faithful (h : IsFold H G ι r) {γ : Voltage G Γ} (hγ : γ.transport.Full)
    (hγ' : γ.transport.Faithful) : (γ.pull h.back).transport.Faithful := by
  refine Transport.Faithful.of_gauge (g := γ.shift h.back) ?_
  rw [← γ.transport_push h.back]
  exact hγ'.comap hγ (pushMap r h.back) (pushMap ι h.incl) h.push_push h.homotopy

end IsFold

end

end AsphericalHopfQuestion.Aspherical
