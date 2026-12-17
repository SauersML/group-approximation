/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Construction.Degree
public import AsphericalHopfQuestion.Construction.Filling
public import AsphericalHopfQuestion.Construction.Loops
public import AsphericalHopfQuestion.Construction.StepSpace
public import AsphericalHopfQuestion.Construction.Transport
public import AsphericalHopfQuestion.Topology.Paths
public import AsphericalHopfQuestion.Construction.ZeroUnion

/-!
# The covering that belongs to a map to the classifying space

The space `Cls Q` of the file `Construction.StepSpace` is covered by the contractible space
`StepFun Q`, with group `Q`.  So a map `c : X → Cls Q` gives a covering of `X` with group `Q`: the
pairs of a point `x` and an `f` in `StepFun Q` over `c x`.

* `Pull c` is this space, `Pull.down` its projection to `X`, and
  `Pull.isQuotientCoveringMap_down` says that it is a covering with group `Q`.
* `Pull.isQuotientCoveringMap_lift`: let `p : E → X` be a covering with group `N`, let `φ : N → Q`
  be onto, and let `F : E → StepFun Q` lie over `c` with `F (n • e) = φ n • F e`.  Then `E` is a
  covering of `Pull c` with group `ker φ`.  So `Pull c` is the quotient of `E` by `ker φ`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology Set
open AsphericalHopfQuestion.Construction.Detect (StepFun Cls proj proj_smul isQuotientCoveringMap_proj)

noncomputable section

variable {X Q : Type} [TopologicalSpace X] [Group Q]

/-- The covering of `X` that belongs to a map `c : X → Cls Q`. -/
def Pull (c : C(X, Cls Q)) : Type := {z : X × StepFun Q // c z.1 = proj z.2}

namespace Pull

variable {c : C(X, Cls Q)}

instance : TopologicalSpace (Pull c) := instTopologicalSpaceSubtype

/-- The point of `X`. -/
def down (z : Pull c) : X := z.1.1

/-- The function over it. -/
def up (z : Pull c) : StepFun Q := z.1.2

theorem over_eq (z : Pull c) : c z.down = proj z.up := z.2

theorem ext {z z' : Pull c} (h : z.down = z'.down) (h' : z.up = z'.up) : z = z' :=
  Subtype.ext (Prod.ext h h')

theorem continuous_down : Continuous (down : Pull c → X) :=
  continuous_fst.comp continuous_subtypeVal

theorem continuous_up : Continuous (up : Pull c → StepFun Q) :=
  continuous_snd.comp continuous_subtypeVal

/-- A pair, as a point of the covering. -/
def mk (x : X) (f : StepFun Q) (h : c x = proj f) : Pull c := ⟨(x, f), h⟩

/-- A map to the covering is continuous if its two parts are. -/
theorem continuous_mk {Y : Type} [TopologicalSpace Y] {g : Y → X} {F : Y → StepFun Q}
    (hg : Continuous g) (hF : Continuous F) (h : ∀ y, c (g y) = proj (F y)) :
    Continuous fun y ↦ (mk (g y) (F y) (h y) : Pull c) :=
  (hg.prodMk hF).subtype_mk _

instance : MulAction Q (Pull c) where
  smul q z := mk z.down (q • z.up) (z.over_eq.trans (proj_smul q z.up).symm)
  one_smul z := ext rfl (one_smul Q z.up)
  mul_smul q q' z := ext rfl (mul_smul q q' z.up)

/-! ## It is a covering with group `Q` -/

theorem surjective_down : Function.Surjective (down : Pull c → X) := fun x ↦ by
  obtain ⟨f, hf⟩ := isQuotientCoveringMap_proj.surjective (c x)
  exact ⟨mk x f hf.symm, rfl⟩

theorem isOpenMap_down : IsOpenMap (down : Pull c → X) := by
  intro O hO
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have h0 : O' ∈ 𝓝 (z.down, z.up) := hO'.mem_nhds hz
  obtain ⟨u, v, hu, hzu, hv, hzv, huv⟩ := mem_nhds_prod_iff'.1 h0
  have h1 : proj '' v ∈ 𝓝 (c z.down) :=
    (isQuotientCoveringMap_proj.isCoveringMap.isOpenMap v hv).mem_nhds ⟨z.up, hzv, z.over_eq.symm⟩
  filter_upwards [hu.mem_nhds hzu, c.continuous.continuousAt.preimage_mem_nhds h1]
    with x hx hx'
  obtain ⟨f, hf, hfx⟩ := hx'
  exact ⟨mk x f hfx.symm, huv ⟨hx, hf⟩, rfl⟩

/-- **The covering of `X` with group `Q`.** -/
theorem isQuotientCoveringMap_down : IsQuotientCoveringMap (down : Pull c → X) Q where
  toIsQuotientMap := isOpenMap_down.isQuotientMap continuous_down surjective_down
  continuous_const_smul q :=
    continuous_mk continuous_down ((continuous_const_smul q).comp continuous_up)
      fun z ↦ z.over_eq.trans (proj_smul q z.up).symm
  apply_eq_iff_mem_orbit {z z'} := by
    constructor
    · intro h
      have h1 : proj z.up = proj z'.up := z.over_eq.symm.trans ((congrArg c h).trans z'.over_eq)
      obtain ⟨q, hq⟩ := isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.1 h1
      exact ⟨q, ext h.symm hq⟩
    · rintro ⟨q, rfl⟩
      rfl
  disjoint z := by
    obtain ⟨U, hU, h⟩ := isQuotientCoveringMap_proj.disjoint z.up
    refine ⟨up ⁻¹' U, continuous_up.continuousAt.preimage_mem_nhds hU, fun q hq ↦ h q ?_⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := hq
    exact ⟨_, ⟨w.up, hw, rfl⟩, hw'⟩

instance : ContinuousConstSMul Q (Pull c) := isQuotientCoveringMap_down.toContinuousConstSMul

/-! ## The covering `E` of `X` covers it -/

section Lift

variable {E N : Type} [TopologicalSpace E] [Group N] [MulAction N E] {p : E → X} {φ : N →* Q}
  {F : C(E, StepFun Q)}

/-- The map from a covering `E` of `X` to `Pull c`, given by a map `F` over `c`. -/
def lift (p : E → X) (F : C(E, StepFun Q)) (hc : ∀ e, c (p e) = proj (F e)) (e : E) : Pull c :=
  mk (p e) (F e) (hc e)

theorem lift_smul (hp : IsQuotientCoveringMap p N) (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e)
    (hc : ∀ e, c (p e) = proj (F e)) (n : N) (e : E) : lift p F hc (n • e) = φ n • lift p F hc e :=
  ext (hp.map_smul n) (hF n e)

theorem continuous_lift (hp : IsQuotientCoveringMap p N) (hc : ∀ e, c (p e) = proj (F e)) :
    Continuous (lift p F hc) :=
  continuous_mk hp.isCoveringMap.continuous F.continuous hc

/-- **`Pull c` is the quotient of `E` by `ker φ`.** -/
theorem isQuotientCoveringMap_lift (hp : IsQuotientCoveringMap p N) (hφ : Function.Surjective φ)
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e)) :
    IsQuotientCoveringMap (lift p F hc) φ.ker := by
  haveI := hp.toContinuousConstSMul
  have hcont := continuous_lift hp hc
  have hsurj : Function.Surjective (lift p F hc) := fun z ↦ by
    obtain ⟨e, he⟩ := hp.surjective z.down
    have h1 : proj z.up = proj (F e) := by rw [← z.over_eq, ← hc, he]
    obtain ⟨q, hq⟩ := isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.1 h1
    obtain ⟨n, rfl⟩ := hφ q
    exact ⟨n • e, ext ((hp.map_smul n).trans he) ((hF n e).trans hq)⟩
  have hopen : IsOpenMap (lift p F hc) := by
    have h1 : IsLocalHomeomorph ((down : Pull c → X) ∘ lift p F hc) :=
      hp.isCoveringMap.isLocalHomeomorph
    exact (h1.of_comp isQuotientCoveringMap_down.isCoveringMap.isLocalHomeomorph hcont).isOpenMap
  have hfree := (isQuotientCoveringMap_proj (Q := Q)).isCancelSMul
  exact
    { toIsQuotientMap := hopen.isQuotientMap hcont hsurj
      continuous_const_smul := fun n ↦ continuous_const_smul (n : N)
      apply_eq_iff_mem_orbit := fun {e e'} ↦ by
        constructor
        · intro h
          have h1 : p e = p e' := congrArg down h
          have h2 : F e = F e' := congrArg up h
          obtain ⟨n, hn⟩ := hp.apply_eq_iff_mem_orbit.1 h1
          have hn' : n • e' = e := hn
          have h3 : φ n • F e' = (1 : Q) • F e' := by rw [← hF, hn', h2, one_smul]
          exact ⟨⟨n, MonoidHom.mem_ker.2 (IsCancelSMul.right_cancel _ _ _ h3)⟩, hn⟩
        · rintro ⟨n, rfl⟩
          have h1 : φ (n : N) = 1 := MonoidHom.mem_ker.1 n.2
          have h2 := lift_smul hp hF hc (n : N) e'
          rw [h1, one_smul] at h2
          exact h2
      disjoint := fun e ↦ by
        obtain ⟨U, hU, h⟩ := hp.disjoint e
        exact ⟨U, hU, fun n hn ↦ Subtype.ext (h (n : N) hn)⟩ }

end Lift

end Pull

end

end AsphericalHopfQuestion.Aspherical
