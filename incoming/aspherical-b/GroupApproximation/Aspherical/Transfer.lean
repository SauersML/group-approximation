import GroupApproximation.Aspherical.Hang

/-!
# Full and faithful transports along folds

* `injectiveOnLoops_of_homotopy`: if `g ∘ f` is homotopic to the identity, then `f` is injective on
  loops.
* `IsFold.full`, `IsFold.faithful`: if `H` folds onto `G`, and the transport of `G` is full and
  faithful, then so is the transport of `H` for the pulled back group elements.

*Not here:* that asphericity carries over along a fold.
-/

namespace GroupApproximation.Aspherical

open Topology Set
open scoped unitInterval

noncomputable section

/-- **A map with a homotopy inverse on one side is injective on loops.** -/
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

/-! ## Folds -/

theorem Voltage.ext_g {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] {γ γ' : Voltage G Γ}
    (h : ∀ v w, γ.g v w = γ'.g v w) : γ = γ' := by
  obtain ⟨g, _, _, _⟩ := γ
  obtain ⟨g', _, _, _⟩ := γ'
  obtain rfl : g = g' := funext fun v ↦ funext fun w ↦ h v w
  rfl

namespace IsFold

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] {H : SimpleGraph U}
  {G : SimpleGraph V} {ι : V → U} {r : U → V} {Γ : Type} [Group Γ]

omit [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] in
theorem pull_pull (h : IsFold H G ι r) (γ : Voltage G Γ) :
    (γ.pull h.back).pull h.incl = γ := by
  refine Voltage.ext_g fun v w ↦ ?_
  change γ.g (r (ι v)) (r (ι w)) = γ.g v w
  rw [h.retract, h.retract]

/-- **Full transports carry over along a fold.** -/
theorem full (h : IsFold H G ι r) {γ : Voltage G Γ} (hγ : γ.transport.Full) :
    (γ.pull h.back).transport.Full := by
  intro x y c
  have e := (γ.pull h.back).transport_push h.incl
  rw [h.pull_pull] at e
  obtain ⟨q, hq⟩ := hγ (pushMap r h.back x) (pushMap r h.back y)
    (((γ.pull h.back).shift h.incl (pushMap r h.back x))⁻¹ *
      ((γ.pull h.back).transport.hol (straight (h.near_push x)))⁻¹ * c *
      (γ.pull h.back).transport.hol (straight (h.near_push y)) *
      (γ.pull h.back).shift h.incl (pushMap r h.back y))
  have e' : (γ.pull h.back).transport.hol (q.map (pushMap ι h.incl).continuous) =
      (γ.pull h.back).shift h.incl (pushMap r h.back x) * γ.transport.hol q *
        ((γ.pull h.back).shift h.incl (pushMap r h.back y))⁻¹ :=
    congrArg (fun T : Transport (Realization G) Γ ↦ T.hol q) e
  refine ⟨((straight (h.near_push x)).trans (q.map (pushMap ι h.incl).continuous)).trans
    (straight (h.near_push y)).symm, ?_⟩
  rw [Transport.hol_trans, Transport.hol_trans, Transport.hol_symm, e', hq]
  group

/-- **Full and faithful transports carry over along a fold.** -/
theorem faithful (h : IsFold H G ι r) {γ : Voltage G Γ} (hγ : γ.transport.Full)
    (hγ' : γ.transport.Faithful) : (γ.pull h.back).transport.Faithful := by
  intro x p hp
  have : PathConnectedSpace (Realization H) :=
    ⟨⟨x⟩, fun a b ↦ (h.full hγ a b 1).elim fun q _ ↦ ⟨q⟩⟩
  refine injectiveOnLoops_of_homotopy (pushMap r h.back) (pushMap ι h.incl) h.homotopy x p
    (hγ' _ _ ?_)
  have e : γ.transport.hol (p.map (pushMap r h.back).continuous) =
      γ.shift h.back x * (γ.pull h.back).transport.hol p * (γ.shift h.back x)⁻¹ :=
    congrArg (fun T : Transport (Realization H) Γ ↦ T.hol p) (γ.transport_push h.back)
  rw [e, hp, mul_one, mul_inv_cancel]

end IsFold

end

end GroupApproximation.Aspherical
