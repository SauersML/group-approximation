/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Interface
public import AsphericalHopfQuestion.Aspherical.MirrorTorus

/-!
# The covering of `W`

`statementWCover`: the statement `StatementWCover` of `Interface.lean` holds. The covering of `W` is the part of the covering
`E` of `Theta` where the height of `phase` is `0` (`CyclicFibre.lean`, `ThetaHeight.lean`). Its properties come from those
of `E`:

* it is a deformation retract of `E` along the flow, and the flow keeps the mirrors. So the lifts of the mirrors of `W` are
  retracts of those in `E`, which are contractible (`MirrorTorus.lean`);
* the copy of a part of the complex over which `l` is trivial has height `0`: its phase is `1`, every point is joined by a
  segment to a vertex, and there the height is known;
* `beta` is the time `-1` of the flow.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology

noncomputable section

/-! ## 1. Parts of the covering complex -/

namespace Voltage

variable {V Γ : Type} {G : SimpleGraph V} [Group Γ] (γ : Voltage G Γ) {P : Subgroup Γ} {V₁ : Set V}

theorem spread_vtx (a : P × V₁) : spread (vtx (γ.cover P V₁) a).1 = (γ.pt (a.1 : Γ) (a.2 : V)).1 := by
  funext b
  by_cases h : b = up a
  · rw [h, spread_up, vtx_self]
    exact (γ.pt_self _ _).symm
  · have h2 : (γ.pt (a.1 : Γ) (a.2 : V)).1 b = 0 := γ.pt_of_ne h
    rw [h2]
    by_contra h0
    obtain ⟨c, hc, h1⟩ := exists_up h0
    exact h (hc.symm.trans (congrArg up (eq_of_vtx h1)))

theorem exists_of_push {x : P × V₁ → ℝ} {y : V} (h : push x y ≠ 0) : ∃ a : P × V₁, (a.2 : V) = y ∧ x a ≠ 0 := by
  by_contra h1
  exact h (push_off fun a ha ↦ not_not.1 fun h2 ↦ h1 ⟨a, ha, h2⟩)

theorem push_nonneg {x : P × V₁ → ℝ} (h : ∀ a, 0 ≤ x a) (y : V) : 0 ≤ push x y := finsum_nonneg fun a ↦ h a.1

/-- Extending by `0` commutes with the action of `P`. -/
theorem spread_act (a : P) {x x' : P × V₁ → ℝ} (h : ∀ b : P × V₁, x' (a * b.1, b.2) = x b)
    (b : (⊤ : Subgroup Γ) × (Set.univ : Set V)) :
    spread x' (⟨(a : Γ) * b.1, Subgroup.mem_top _⟩, b.2) = spread x b := by
  by_cases h1 : ∃ c : P × V₁, up c = b
  · obtain ⟨c, rfl⟩ := h1
    have e : ((⟨(a : Γ) * (up c).1, Subgroup.mem_top _⟩, (up c).2) : (⊤ : Subgroup Γ) × (Set.univ : Set V)) =
        up (a * c.1, c.2) := rfl
    exact (congrArg (spread x') e).trans ((spread_up x' _).trans ((h c).trans (spread_up x c).symm))
  · rw [spread_off x h1]
    refine spread_off x' fun ⟨c, hc⟩ ↦ h1 ⟨(a⁻¹ * c.1, c.2), ?_⟩
    have h2 : (c.1 : Γ) = a * b.1 := congrArg (fun d : (⊤ : Subgroup Γ) × (Set.univ : Set V) ↦ (d.1 : Γ)) hc
    have h3 : (c.2 : V) = b.2 := congrArg (fun d : (⊤ : Subgroup Γ) × (Set.univ : Set V) ↦ (d.2 : V)) hc
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext h3)
    change (a : Γ)⁻¹ * (c.1 : Γ) = b.1
    rw [h2, inv_mul_cancel_left]

/-- If the part on `V₁` has the group `P` (`IsSub`) and `l` is trivial on `P`, then the integers of the edges in `V₁` are
`0`. -/
theorem zeta_sub {l : Γ →* Multiplicative ℤ} (hl : ∀ a ∈ P, l a = 1) (h : γ.IsSub P V₁) {y z : V} (hy : y ∈ V₁)
    (hz : z ∈ V₁) (hyz : G.Adj y z) : γ.zeta l y z = 0 := by
  obtain ⟨κ, hκ, -⟩ := h.sub
  have h1 : (κ.g ⟨y, hy⟩ ⟨z, hz⟩ : Γ) = γ.g y z := hκ ⟨y, hy⟩ ⟨z, hz⟩ hyz
  have h2 : l (γ.g y z) = 1 := hl _ (by
    rw [← h1]
    exact SetLike.coe_mem _)
  exact congrArg Multiplicative.toAdd h2

end Voltage

theorem single_swap {V : Type} [DecidableEq V] (y z : V) : (Pi.single y 1 : V → ℤ) z = (Pi.single z 1 : V → ℤ) y := by
  by_cases h : z = y
  · rw [h]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h)]

namespace Sphere

variable {V J : Type} {G : SimpleGraph V} (S : Sphere G J) [Fintype V]

/-! ## 2. The flow on `Theta` -/

/-- The flow, as a map of `Theta`. -/
def flowT (s : ℝ) (x : S.Theta) : S.Theta := ⟨S.flow s x.1, S.flow_mem_Theta x.2 s⟩

theorem actsOn_flow : ActsOn S.flowT Set.univ where
  cont := by
    refine Continuous.continuousOn ?_
    change Continuous fun q : ℝ × S.Theta ↦ (⟨S.flow q.1 q.2.1, S.flow_mem_Theta q.2.2 q.1⟩ : S.Theta)
    refine Continuous.subtype_mk ?_ _
    exact S.continuous_tw (f := fun (q : ℝ × S.Theta) y ↦ turn (q.1 * S.nwt y q.2.1)) (g := fun q ↦ q.2.1)
      (fun y ↦ continuous_turn.comp (continuous_fst.mul ((S.continuousOn_nwt y).comp_continuous
        (continuous_subtypeVal.comp continuous_snd) fun q ↦ q.2.2))) (continuous_subtypeVal.comp continuous_snd)
  maps _ _ _ := Set.mem_univ _
  zero x _ := Subtype.ext (S.flow_zero x.1)
  add a b x _ := Subtype.ext (S.flow_flow a b x.1)

section Phase

variable {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

theorem phase_flowT (s : ℝ) (x : S.Theta) : S.phase γ l (S.flowT s x) = turn s * S.phase γ l x := by
  have h : ∑ y, s * S.nwt y x.1 = s := by rw [← Finset.mul_sum, S.sum_nwt x.2, mul_one]
  have h1 : S.phase γ l (S.flowT s x) = turn (∑ y, s * S.nwt y x.1) * S.phase γ l x :=
    S.phase_rot γ l (x := x) (x' := S.flowT s x) (a := fun y ↦ s * S.nwt y x.1) rfl
  rwa [h] at h1

/-- `W` is the fibre of `phase` over `1`. -/
def fibreHomeo : {x : S.Theta // S.phase γ l x = 1} ≃ₜ S.W γ l where
  toFun x := ⟨x.1.1, (S.mem_W_iff_phase γ l x.1).2 x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, (S.mem_W_iff_phase γ l ⟨x.1, x.2.1⟩).1 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

end Phase

variable [Nonempty V]

/-- The flow keeps the mirrors. -/
theorem mir_flowT {r : HalfCube.Cell S.U} {x : S.Theta} (h : S.mir r x.1 = 0) (s : ℝ) (r' : HalfCube.Cell S.U) :
    S.mir r' (S.flowT s x).1 = S.mir r' x.1 := by
  have h1 : ‖x.1‖ = 1 := ((HalfCube.mir_eq_zero_iff (S.norm_le_one x.2.1) r).1 h).1
  exact S.mir_flow x.2 (by rw [h1]; norm_num) s r'

/-! ## 3. The lifts of the mirrors -/

section Cover

variable {Γ : Type} [Group Γ] {γ : Voltage G Γ} {l : Γ →* Multiplicative ℤ} {E : Type} [TopologicalSpace E]
  {p : E → S.Theta} {k : E → ℝ} {Φ : ℝ → E → E}

/-- The projection of the covering of `W`. -/
def coverW (hkh : ∀ e, turn (k e) = S.phase γ l (p e)) (e : Fib k) : S.W γ l :=
  ⟨(p e.1).1, (S.mem_W_iff_phase γ l (p e.1)).2 (by rw [← hkh, e.2, turn_zero])⟩

variable {r : HalfCube.Cell S.U}

omit [Fintype V] in
/-- A component of the lift of a mirror in the covering of `W` lies in one in the covering of `Theta`. -/
theorem component_val {x z : Fib k} (hx : p x.1 ∈ S.Face {r})
    (hz : z ∈ connectedComponentIn {z : Fib k | S.mir r (p z.1).1 = 0} x) :
    z.1 ∈ connectedComponentIn (p ⁻¹' S.Face {r}) x.1 := by
  haveI : PreconnectedSpace (connectedComponentIn {z : Fib k | S.mir r (p z.1).1 = 0} x) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  have hx' : S.mir r (p x.1).1 = 0 := hx r (Finset.mem_singleton_self r)
  have key : ∀ w : connectedComponentIn {z : Fib k | S.mir r (p z.1).1 = 0} x,
      w.1.1 ∈ p ⁻¹' S.Face {r} := fun w r' hr' ↦ by
    have h1 : w.1 ∈ {z : Fib k | S.mir r (p z.1).1 = 0} := connectedComponentIn_subset _ _ w.2
    rw [Finset.mem_singleton.1 hr']
    exact h1
  exact mem_component (F := p ⁻¹' S.Face {r})
    (f := fun w : connectedComponentIn {z : Fib k | S.mir r (p z.1).1 = 0} x ↦ w.1.1)
    (continuous_subtypeVal.comp continuous_subtypeVal) key
    (b₀ := ⟨x, mem_connectedComponentIn hx'⟩) (mem_connectedComponentIn hx) ⟨z, hz⟩

variable (hk : Continuous k) (hΦ : IsFlowLift p S.flowT Set.univ Φ) (hs : ∀ s e, k (Φ s e) = k e + s)

include hΦ in
theorem mir_toFib {z : E} (hz : S.mir r (p z).1 = 0) (r' : HalfCube.Cell S.U) :
    S.mir r' (p (toFib hs z).1).1 = S.mir r' (p z).1 := by
  change S.mir r' (p (Φ (-k z) z)).1 = _
  rw [hΦ.proj _ _ (Set.mem_univ _)]
  exact S.mir_flowT hz _ r'

include hk hΦ in
/-- The flow moves a component of the lift of a mirror in the covering of `Theta` to one in the covering of `W`. -/
theorem component_fib {x : Fib k} (hx : p x.1 ∈ S.Face {r}) {z : E}
    (hz : z ∈ connectedComponentIn (p ⁻¹' S.Face {r}) x.1) :
    toFib hs z ∈ connectedComponentIn {z : Fib k | S.mir r (p z.1).1 = 0} x := by
  haveI : PreconnectedSpace (connectedComponentIn (p ⁻¹' S.Face {r}) x.1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  have hx' : S.mir r (p x.1).1 = 0 := hx r (Finset.mem_singleton_self r)
  refine mem_component (F := {z : Fib k | S.mir r (p z.1).1 = 0})
    (f := fun w : connectedComponentIn (p ⁻¹' S.Face {r}) x.1 ↦ toFib hs w.1)
    ((continuous_toFib hk hΦ hs).comp continuous_subtypeVal) (fun w ↦ ?_)
    (b₀ := ⟨x.1, mem_connectedComponentIn hx⟩) ?_ ⟨z, hz⟩
  · have h1 : w.1 ∈ p ⁻¹' S.Face {r} := connectedComponentIn_subset _ _ w.2
    have h2 : S.mir r (p w.1).1 = 0 := h1 r (Finset.mem_singleton_self r)
    exact (S.mir_toFib hΦ hs h2 r).trans h2
  · change toFib hs x.1 ∈ _
    rw [toFib_val hΦ hs x]
    exact mem_connectedComponentIn hx'

include hk hΦ hs in
/-- **The lifts of the mirrors in the covering of `W` are contractible**, as retracts of those in the covering of `Theta`. -/
theorem contractible_fib [DecidableEq V] [MulAction γ.Cgrp E] (hf : γ.transport.Full) (hE : IsThetaCover S γ p)
    {σ : Finset (HalfCube.Cell S.U)} (h : HalfCube.Stack σ r) {x : Fib k} (hx : p x.1 ∈ S.Face {r}) :
    ContractibleSpace {z : Fib k | z ∈ connectedComponentIn {z : Fib k | S.mir r (p z.1).1 = 0} x ∧
      p z.1 ∈ S.Face σ} := by
  haveI := S.contractible_Face hf hE h hx
  let i : C({z : Fib k | z ∈ connectedComponentIn {z : Fib k | S.mir r (p z.1).1 = 0} x ∧ p z.1 ∈ S.Face σ},
      {z : E | z ∈ connectedComponentIn (p ⁻¹' S.Face {r}) x.1 ∧ p z ∈ S.Face σ}) :=
    ⟨fun z ↦ ⟨z.1.1, S.component_val hx z.2.1, z.2.2⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  let j : C({z : E | z ∈ connectedComponentIn (p ⁻¹' S.Face {r}) x.1 ∧ p z ∈ S.Face σ},
      {z : Fib k | z ∈ connectedComponentIn {z : Fib k | S.mir r (p z.1).1 = 0} x ∧ p z.1 ∈ S.Face σ}) :=
    ⟨fun z ↦ ⟨toFib hs z.1, S.component_fib hk hΦ hs hx z.2.1, fun r' hr' ↦
      (S.mir_toFib hΦ hs (z.2.2 r h.mem) r').trans (z.2.2 r' hr')⟩,
      ((continuous_toFib hk hΦ hs).comp continuous_subtypeVal).subtype_mk _⟩
  exact contractible_of_retract i j fun z ↦ Subtype.ext (toFib_val hΦ hs z.1)

end Cover

/-! ## 4. The covering of `W` -/

/-- `beta`: a homeomorphism of `W` that keeps every mirror and the complement of every mirror.  For
each `t` with `χ t = 1` it lifts to a homeomorphism of the covering that acts on the group as
conjugation by `t`. -/
def HasBeta {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)
    (χ : γ.Cgrp →* Multiplicative ℤ) {E : Type} [TopologicalSpace E] [MulAction χ.ker E]
    (p : E → S.W γ l) : Prop :=
  ∃ β : S.W γ l ≃ₜ S.W γ l,
    (∀ (r : S.Mirror γ l) (x : S.W γ l), S.mir r.1 x = 0 ↔ S.mir r.1 (β x) = 0) ∧
      ∀ (t : γ.Cgrp) (_ : χ t = Multiplicative.ofAdd 1), ∃ β' : E ≃ₜ E, (∀ x, p (β' x) = β (p x)) ∧
        ∀ (n n' : χ.ker) (x : E), (n' : γ.Cgrp) = t * n * t⁻¹ → β' (n • x) = n' • β' x

/-- **The covering of `W`, with the lifts of its mirrors, the copies of parts of the complex, and the lifts of `beta`.** -/
theorem exists_W_cover [DecidableEq V] {Γ : Type} [Group Γ] {γ : Voltage G Γ} {l : Γ →* Multiplicative ℤ}
    {χ : γ.Cgrp →* Multiplicative ℤ} (hf : γ.transport.Full) (hχ : γ.IsChi l χ) {E : Type} [TopologicalSpace E]
    [MulAction γ.Cgrp E] {p : E → S.Theta} (hE : IsThetaCover S γ p) :
    ∃ (E' : Type) (_ : TopologicalSpace E') (_ : MulAction χ.ker E') (p' : E' → S.W γ l),
      IsWCover S γ l χ p' ∧ S.HasBeta γ l χ p' := by
  obtain ⟨k, χ₀, hk, hkh, hkc₀, hG, hT, q, hq, hqa, hqv⟩ := S.exists_level γ l (S.circ_phase γ l) hf hE
  have hχχ : χ₀ = χ := γ.hom_ext (fun a ↦ (hG a).trans (hχ.onG a).symm) fun y ↦ (hT y).trans (hχ.onT y).symm
  have hkc : ∀ c e, k (c • e) = k e + (Multiplicative.toAdd (χ c) : ℤ) := fun c e ↦ by rw [hkc₀, hχχ]
  have cov := hE.covering.isCoveringMap
  obtain ⟨Φ, hΦ⟩ := exists_lift cov S.actsOn_flow
  have hs : ∀ s e, k (Φ s e) = k e + s := height_flow hk hkh hΦ (S.phase_flowT γ l)
  letI := fibAction hkc
  have hb : S.HasBeta γ l χ (S.coverW hkh) := by
    obtain ⟨β, hβ⟩ := exists_base_beta S.actsOn_flow (S.phase_flowT γ l)
    refine ⟨(S.fibreHomeo γ l).symm.trans (β.trans (S.fibreHomeo γ l)), fun r x ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 : ∀ z : {x : S.Theta // S.phase γ l x = 1},
          S.mir r.1 z.1.1 = 0 ↔ S.mir r.1 (β z).1.1 = 0 := fun z ↦ by
        rw [hβ]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [S.mir_flowT h]
          exact h
        · have h1 := S.mir_flowT h 1 r.1
          have h2 : S.flowT 1 (S.flowT (-1) z.1) = z.1 := by
            rw [S.actsOn_flow.add 1 (-1) z.1 (Set.mem_univ _), add_neg_cancel,
              S.actsOn_flow.zero z.1 (Set.mem_univ _)]
          rw [h2] at h1
          exact h1.trans h
      exact h0 ((S.fibreHomeo γ l).symm x)
    · obtain ⟨β', h1, h2⟩ := exists_beta hE.covering hkc S.actsOn_flow hΦ hs ht
      refine ⟨β', fun x ↦ Subtype.ext ?_, h2⟩
      exact (congrArg Subtype.val (h1 x)).trans (congrArg Subtype.val (hβ (fibProj hkh x))).symm
  refine ⟨Fib k, instTopologicalSpaceSubtype, fibAction hkc, S.coverW hkh, ?_, hb⟩
  refine { covering := ?_, point := ?_, lifts := ?_, comparable := ?_, stab := ?_, base := ?_, beta := ?_ }
  · exact (fib_covering hE.covering hk hkh hkc ⟨γ.t (Classical.arbitrary V), hχ.onT _⟩).homeomorph_comp
      (S.fibreHomeo γ l)
  · exact fib_weakPoint hk hΦ hs hE.point
  · intro r s hrs hch x hx
    classical
    let σ : Finset (HalfCube.Cell S.U) := insert r.1 (s.image fun r' ↦ r'.1)
    have hσ : ∀ r', r' ∈ σ ↔ r' = r.1 ∨ ∃ r'' ∈ s, r''.1 = r' := fun r' ↦
      Finset.mem_insert.trans (or_congr Iff.rfl Finset.mem_image)
    have hle : ∀ r' ∈ σ, r' ≤ r.1 := fun r' hr' ↦ by
      rcases (hσ r').1 hr' with e | ⟨a, ha, e⟩
      · rw [e]
      · rw [← e]
        exact hrs a ha
    have hst : HalfCube.Stack σ r.1 := by
      refine ⟨(hσ _).2 (Or.inl rfl), hle, fun r' hr' r'' hr'' ↦ ?_⟩
      rcases (hσ r').1 hr' with e | ⟨a, ha, e⟩
      · rw [e]
        exact Or.inr (hle r'' hr'')
      · rcases (hσ r'').1 hr'' with e' | ⟨b, hb, e'⟩
        · rw [e']
          exact Or.inl (hle r' hr')
        · rw [← e, ← e']
          exact hch a ha b hb
    have hx' : p x.1 ∈ S.Face {r.1} := fun r' hr' ↦ by
      rw [Finset.mem_singleton.1 hr']
      exact hx
    have h1 := S.contractible_fib hk hΦ hs hf hE hst hx'
    have h2 : {z : Fib k | z ∈ connectedComponentIn {z : Fib k | S.mir r.1 (p z.1).1 = 0} x ∧ p z.1 ∈ S.Face σ} =
        {z : Fib k | z ∈ connectedComponentIn {z : Fib k | S.mir r.1 (p z.1).1 = 0} x ∧
          ∀ r' ∈ s, S.mir r'.1 (p z.1).1 = 0} := by
      ext z
      refine and_congr_right fun hz ↦ ⟨fun h r' hr' ↦ h r'.1 ((hσ _).2 (Or.inr ⟨r', hr', rfl⟩)), fun h r' hr' ↦ ?_⟩
      rcases (hσ r').1 hr' with e | ⟨a, ha, e⟩
      · have h3 : z ∈ {z : Fib k | S.mir r.1 (p z.1).1 = 0} := connectedComponentIn_subset _ _ hz
        rw [e]
        exact h3
      · rw [← e]
        exact h a ha
    rw [h2] at h1
    exact @IsWeakPoint.of_contractible _ _ h1
  · exact fun r r' x h h' ↦ HalfCube.comparable x.2.1.1.1.1 (S.norm_le_one x.2.1.1) h h'
  · intro e he r x n hx hn hen
    obtain ⟨A, m, h1, h2, h3, h4, h5⟩ := S.exists_angles hf hE
    have h6 : ∀ y, m y = (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : V ↦ ℤ) y)).comp e := by
      intro y
      refine γ.hom_ext (fun a ↦ ?_) fun z ↦ ?_
      · rw [h4, MonoidHom.comp_apply, he.onG, map_one]
      · rw [h5, MonoidHom.comp_apply, he.onT]
        exact congrArg Multiplicative.ofAdd (single_swap y z)
    have hx' : p x.1 ∈ S.Face {r.1} := fun r' hr' ↦ by
      rw [Finset.mem_singleton.1 hr']
      exact hx
    refine Subtype.ext (S.eq_one_of_Face hE h1 h2 h3 (r := r.1) (x := x.1) (c := (n : γ.Cgrp)) hx'
      (S.component_val hx' hn) fun y ↦ ?_)
    rw [h6, MonoidHom.comp_apply, hen, map_one]
  · intro P V₁ hsub hP
    have hl : ∀ a ∈ P, l a = 1 := fun a ha ↦ (hχ.onG a).symm.trans (MonoidHom.mem_ker.1 (hP a ha))
    let Q : Realization (γ.cover P V₁) → E := fun ξ ↦ q ⟨Voltage.spread ξ.1, γ.spread_mem ξ.2⟩
    have hQ : Continuous Q :=
      q.continuous.comp ((Voltage.continuous_spread.comp continuous_subtypeVal).subtype_mk _)
    have hQp : ∀ ξ, (p (Q ξ)).1 = S.lam (Voltage.push ξ.1) := fun ξ ↦
      (hq _).trans (congrArg S.lam (funext fun y ↦ Voltage.push_spread ξ.1 y))
    have hQ1 : ∀ ξ, turn (k (Q ξ)) = 1 := fun ξ ↦ by
      rw [hkh]
      refine S.phase_sub γ l (hQp ξ) (Voltage.push_nonneg ξ.2.1.1) (V₁ := V₁) (fun w hw ↦ ?_)
        fun y hy z hz hyz ↦ γ.zeta_sub hl hsub hy hz hyz
      obtain ⟨a, ha, -⟩ := Voltage.exists_of_push hw
      rw [← ha]
      exact a.2.2
    have hQv : ∀ a : P × V₁, k (Q (vtx (γ.cover P V₁) a)) = 0 := fun a ↦ by
      have h1 : (⟨Voltage.spread (vtx (γ.cover P V₁) a).1, γ.spread_mem (vtx (γ.cover P V₁) a).2⟩ :
          Realization (γ.cover ⊤ Set.univ)) = γ.pt (a.1 : Γ) (a.2 : V) := Subtype.ext (γ.spread_vtx a)
      have h2 : k (Q (vtx (γ.cover P V₁) a)) = k (q (γ.pt (a.1 : Γ) (a.2 : V))) := congrArg (fun ξ ↦ k (q ξ)) h1
      rw [h2, hqv, hl _ a.1.2, toAdd_one, Int.cast_zero]
    have hQ0 : ∀ ξ, k (Q ξ) = 0 := fun ξ ↦ by
      have hn : Near ξ (vtx (γ.cover P V₁) (base ξ)) := fun v w hv hw ↦ by
        rw [eq_of_vtx hw]
        exact close_of_ne_zero ξ.2.1 hv (base_spec ξ)
      have h1 : k (Q (straight hn 0)) = k (Q (straight hn 1)) :=
        eq_of_turn_eq_one ((hk.comp hQ).comp (straight hn).continuous) (fun s ↦ hQ1 _) 0 1
      rw [(straight hn).source, (straight hn).target, hQv] at h1
      exact h1
    refine ⟨⟨fun ξ ↦ ⟨Q ξ, hQ0 ξ⟩, hQ.subtype_mk _⟩, hQp, fun a ξ ξ' h ↦ Subtype.ext ?_⟩
    exact hqa a _ _ fun b ↦ Voltage.spread_act a h b
  · obtain ⟨β, h1, h2⟩ := hb
    exact ⟨β, fun r x ↦ (h1 r x).1, h2⟩

end Sphere

end

end AsphericalHopfQuestion.Aspherical
