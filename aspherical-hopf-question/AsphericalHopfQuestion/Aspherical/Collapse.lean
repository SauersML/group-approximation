/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.ClsPullback
public import AsphericalHopfQuestion.Aspherical.Exchange
public import AsphericalHopfQuestion.Aspherical.Extension

/-!
# Maps into a space whose covering is weakly contractible, and pushing maps away from a closed set

Let `c : Y → Cls Q` be a map, and let `Pull c` be the covering of `Y` that belongs to it, with group
`Q`.

* `homotopic_refl_of_closed_lift`: if `Pull c` is simply connected, then a loop of `Y` that lifts to
  a closed path is contractible.
* `homotopic_refl_of_homotopy`: if one of two homotopic maps to `Y` makes a loop contractible, then
  so does the other one.
* `exists_collapse`: let `p : E → W` be a covering with group `N`, and let `φ : N → Q` be a
  homomorphism.  Let `W` be compact and a neighbourhood retract of some `ℝ^ι`, and let a part of `W`
  be mapped to `Y`, compatible with the maps to `Cls Q`.  If `Pull c` is weakly contractible, then
  the map extends to `W`, and it is covered by a map from `E` to `Pull c` that is compatible with
  `φ`.
* `exists_push_homotopy`: if every point outside of the open set `P` can be pushed into `P` by a
  homotopy near this point, then so can the whole space, and a given closed set that
  lies in `P` stays where it is.
* `mem_closure_of_push`: a point that can be pushed into `P` in this way lies in the closure of `P`.
* `exists_pushed`: apply such a homotopy to a map, on a closed part of its domain only.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology Construction.Detect
open scoped unitInterval

noncomputable section

/-! ## 1. A map on an open part of a space -/

/-- A map that is given on an open part of `Y`, as a function on `Y`. -/
theorem exists_continuousOn_range {P Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    [TopologicalSpace Z] {j : P → Y} (hj : IsOpenEmbedding j) {k : P → Z} (hk : Continuous k)
    (z₀ : Z) : ∃ g : Y → Z, ContinuousOn g (range j) ∧ ∀ x, g (j x) = k x := by
  have h1 : ∀ x, Function.extend j k (fun _ ↦ z₀) (j x) = k x := fun x ↦
    hj.injective.extend_apply k _ x
  refine ⟨Function.extend j k fun _ ↦ z₀, ?_, h1⟩
  rintro _ ⟨x, rfl⟩
  refine ContinuousAt.continuousWithinAt (hj.continuousAt_iff.1 ?_)
  have h2 : Function.extend j k (fun _ ↦ z₀) ∘ j = k := funext h1
  rw [h2]
  exact hk.continuousAt

/-! ## 2. Loops and closed lifts -/

section Loops

variable {Y Q : Type} [TopologicalSpace Y] [Group Q]

/-- **A loop that lifts to a closed path is contractible**, if the covering is simply connected. -/
theorem homotopic_refl_of_closed_lift {c : C(Y, Cls Q)} [SimplyConnectedSpace (Pull c)] {y : Y}
    (l : Path y y) {z : Pull c} (Λ : Path z z) (h : ∀ t, (Λ t).down = l t) :
    l.Homotopic (Path.refl y) := by
  have h0 : z.down = y := by
    have h1 := h 0
    rwa [Λ.source, l.source] at h1
  subst h0
  have h1 : (Λ.map Pull.continuous_down).Homotopic ((Path.refl z).map Pull.continuous_down) :=
    (SimplyConnectedSpace.paths_homotopic Λ (Path.refl z)).map
      (⟨Pull.down, Pull.continuous_down⟩ : C(Pull c, Y))
  have e1 : Λ.map Pull.continuous_down = l := Path.ext (funext h)
  have e2 : (Path.refl z).map Pull.continuous_down = Path.refl z.down :=
    Path.ext (funext fun _ ↦ rfl)
  rwa [e1, e2] at h1

/-- **Homotopic maps make the same loops contractible.**  The base point may move. -/
theorem homotopic_refl_of_homotopy (c : C(Y, Cls Q)) [SimplyConnectedSpace (Pull c)] {X : Type*}
    [TopologicalSpace X] {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) {x : X} (l : Path x x)
    (h : (l.map f₀.continuous).Homotopic (Path.refl (f₀ x))) :
    (l.map f₁.continuous).Homotopic (Path.refl (f₁ x)) := by
  have hq : IsCoveringMap (Pull.down : Pull c → Y) := Pull.isQuotientCoveringMap_down.isCoveringMap
  obtain ⟨z, hz⟩ := Pull.surjective_down (c := c) (f₀ x)
  obtain ⟨Λ, hΛ, -⟩ := hq.exists_path_lifts (f₀.comp l.toContinuousMap) z
    ((congrArg f₀ l.source).trans hz.symm)
  have h1 : ∀ s, (Λ s).down = f₀ (l s) := fun s ↦ congrFun hΛ s
  have h2 : Λ 0 = Λ 1 := eq_of_lift_of_homotopic_refl hq (⟨Λ, rfl, rfl⟩ : Path (Λ 0) (Λ 1))
    (l.map f₀.continuous) h1 h
  let G : C(I × I, Y) := ⟨fun q ↦ H (q.1, l q.2), (map_continuous H).comp
    (continuous_fst.prodMk (l.continuous.comp continuous_snd))⟩
  have hG : ∀ s, G (0, s) = (Λ s).down := fun s ↦ (H.apply_zero (l s)).trans (h1 s).symm
  obtain ⟨K, hK⟩ : ∃ K, K = hq.liftHomotopy G Λ hG := ⟨_, rfl⟩
  have K0 : ∀ s, K (0, s) = Λ s := fun s ↦ by
    rw [hK]
    exact hq.liftHomotopy_zero G Λ hG s
  have K1 : ∀ t s, (K (t, s)).down = H (t, l s) := fun t s ↦ by
    rw [hK]
    exact congrFun (hq.liftHomotopy_lifts G Λ hG) (t, s)
  -- the two ends of the loop move along the same path
  have h3 : (fun t ↦ K (t, 0)) = fun t ↦ K (t, 1) := by
    refine hq.eq_of_comp_eq (K.continuous.comp (continuous_id.prodMk continuous_const))
      (K.continuous.comp (continuous_id.prodMk continuous_const)) (funext fun t ↦ ?_) 0 ?_
    · change (K (t, 0)).down = (K (t, 1)).down
      rw [K1, K1, l.source, l.target]
    · rw [K0, K0, h2]
  have h4 : K (1, 1) = K (1, 0) := (congrFun h3 1).symm
  let M : Path (K (1, 0)) (K (1, 0)) := ⟨⟨fun s ↦ K (1, s),
    K.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, h4⟩
  exact homotopic_refl_of_closed_lift (l.map f₁.continuous) M fun s ↦
    (K1 1 s).trans (H.apply_one (l s))

end Loops

/-! ## 3. The extension -/

/-- **Extension of a map from a part of `W` to `W`.**  Let `p : E → W` be a covering with group `N`,
let `c : W → Cls Q` be the map that belongs to `φ : N → Q`, and let `W` be compact and a
neighbourhood retract of some `ℝ^ι`.  On the open set `O` a map `j` to `Y` is given, with
`c' ∘ j = c`.  If the covering `Pull c'` of `Y` is weakly contractible, then there is a map from `W`
to `Y` that is `j` on the closed subset `A` of `O`.  It is covered by a map from `E` to `Pull c'`
that is compatible with `φ`. -/
theorem exists_collapse {W Y E N Q : Type} [TopologicalSpace W] [TopologicalSpace Y]
    [TopologicalSpace E] [Group N] [Group Q] [MulAction N E] [CompactSpace W]
    (hW : IsEuclideanRetract W) {p : E → W} (hp : IsQuotientCoveringMap p N) {φ : N →* Q}
    {F : C(E, StepFun Q)} {c : C(W, Cls Q)} (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e)
    (hc : ∀ e, c (p e) = proj (F e)) {c' : C(Y, Cls Q)}
    (hT : WeaklyContractible (univ : Set (Pull c'))) {A O : Set W} (hA : IsClosed A)
    (hO : IsOpen O) (hAO : A ⊆ O) {j : W → Y} (hj : ContinuousOn j O)
    (hcj : ∀ w ∈ O, c' (j w) = c w) :
    ∃ (r : C(W, Y)) (R : C(E, Pull c')), (∀ e, r (p e) = (R e).down) ∧
      (∀ (n : N) (e : E), R (n • e) = φ n • R e) ∧ ∀ w ∈ A, r w = j w := by
  classical
  letI : MulAction N (Pull c') := MulAction.compHom (Pull c') φ
  haveI : ContinuousConstSMul N (Pull c') :=
    ⟨fun n ↦ (continuous_const_smul (φ n) : Continuous fun z : Pull c' ↦ φ n • z)⟩
  obtain ⟨z₀, -⟩ := hT.1
  have hm : ∀ e, p e ∈ O → c' (j (p e)) = proj (F e) := fun e he ↦ (hcj _ he).trans (hc e)
  let f : E → Pull c' := fun e ↦
    if he : p e ∈ O then Pull.mk (j (p e)) (F e) (hm e he) else z₀
  have hfO : ∀ e (he : p e ∈ O), f e = Pull.mk (j (p e)) (F e) (hm e he) := fun e he ↦ dif_pos he
  have hf : ContinuousOn f (p ⁻¹' O) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun e : ↥(p ⁻¹' O) ↦ (Pull.mk (j (p e)) (F e) (hm e e.2) : Pull c') :=
      Pull.continuous_mk (g := fun e : ↥(p ⁻¹' O) ↦ j (p e)) (F := fun e : ↥(p ⁻¹' O) ↦ F e)
        (hj.comp_continuous (hp.isCoveringMap.continuous.comp continuous_subtypeVal) fun e ↦ e.2)
        (F.continuous.comp continuous_subtypeVal) fun e ↦ hm e e.2
    exact h1.congr fun e ↦ (hfO e.1 e.2).symm
  have hfm : ∀ e ∈ p ⁻¹' O, ∀ n : N, f (n • e) = n • f e := by
    intro e he n
    have he' : p (n • e) ∈ O := by
      rw [hp.map_smul]
      exact he
    have h1 : j (p (n • e)) = j (p e) := by rw [hp.map_smul]
    rw [hfO e he, hfO (n • e) he']
    exact Pull.ext h1 (hF n e)
  have hk : ∀ e ∈ p ⁻¹' A, j (p e) = (f e).down := by
    intro e he
    rw [hfO e (hAO he)]
    rfl
  exact WeaklyContractible.exists_extension_of_covering hW hp hT hA hO hAO hf hfm
    (q := Pull.down) Pull.continuous_down (fun _ _ ↦ rfl) (k := j) hk

/-! ## 4. Pushing away from a closed set -/

/-- **Pushing a compact space into an open subset `P`, by a homotopy.**  Suppose that for every
point `x` outside of `P` and every neighbourhood `A` of `x` there is a homotopy that begins with the
identity, that does not move the points outside of `A`, that moves points only to points of `P`, and
at whose end a neighbourhood of `x` is in `P`.  Then there is a homotopy that begins with the
identity, that does not move the points of a given closed set `C` that lies in `P`, and at whose end
the whole space is in `P`. -/
theorem exists_push_homotopy {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {P C : Set Y}
    (hP : IsOpen P) (hC : IsClosed C) (hCP : C ⊆ P)
    (h : ∀ x ∉ P, ∀ A ∈ 𝓝 x, ∃ H : C(I × Y, Y), (∀ y, H (0, y) = y) ∧
      (∀ t, ∀ y ∉ A, H (t, y) = y) ∧ (∀ t y, H (t, y) = y ∨ H (t, y) ∈ P) ∧
        ∀ᶠ y in 𝓝 x, H (1, y) ∈ P) :
    ∃ H : C(I × Y, Y), (∀ y, H (0, y) = y) ∧ (∀ t, ∀ y ∈ C, H (t, y) = y) ∧
      ∀ y, H (1, y) ∈ P := by
  let p : Set Y → Prop := fun s ↦ ∃ H : C(I × Y, Y), (∀ y, H (0, y) = y) ∧
    (∀ t, ∀ y ∈ C, H (t, y) = y) ∧ (∀ t y, H (t, y) = y ∨ H (t, y) ∈ P) ∧ ∀ y ∈ s, H (1, y) ∈ P
  obtain ⟨H, h0, h1, h2, h3⟩ : p Pᶜ := by
    refine hP.isClosed_compl.isCompact.induction_on (p := p) ?_ ?_ ?_ ?_
    · exact ⟨⟨fun q ↦ q.2, continuous_snd⟩, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ Or.inl rfl,
        fun y hy ↦ absurd hy (notMem_empty y)⟩
    · rintro s s' hs ⟨H, h0, h1, h2, h3⟩
      exact ⟨H, h0, h1, h2, fun y hy ↦ h3 y (hs hy)⟩
    · rintro s s' ⟨H, h0, h1, h2, h3⟩ ⟨H', k0, k1, k2, k3⟩
      -- a point that is in `P` after the first homotopy stays there
      have key : ∀ t y, H (t, y) ∈ P → H' (t, H (t, y)) ∈ P := by
        intro t y hy
        rcases k2 t (H (t, y)) with h4 | h4
        · rw [h4]
          exact hy
        · exact h4
      refine ⟨⟨fun q ↦ H' (q.1, H q), H'.continuous.comp (continuous_fst.prodMk H.continuous)⟩,
        fun y ↦ ?_, fun t y hy ↦ ?_, fun t y ↦ ?_, fun y hy ↦ ?_⟩
      · change H' (0, H (0, y)) = y
        rw [h0, k0]
      · change H' (t, H (t, y)) = y
        rw [h1 t y hy]
        exact k1 t y hy
      · change H' (t, H (t, y)) = y ∨ H' (t, H (t, y)) ∈ P
        rcases h2 t y with h4 | h4
        · rw [h4]
          exact k2 t y
        · exact Or.inr (key t y h4)
      · change H' (1, H (1, y)) ∈ P
        rcases hy with hy | hy
        · exact key 1 y (h3 y hy)
        · rcases h2 1 y with h4 | h4
          · rw [h4]
            exact k3 y hy
          · exact key 1 y h4
    · intro x hx
      obtain ⟨H, h0, h1, h2, h3⟩ := h x hx Cᶜ (hC.isOpen_compl.mem_nhds fun h' ↦ hx (hCP h'))
      exact ⟨{y | H (1, y) ∈ P}, mem_nhdsWithin_of_mem_nhds h3, H, h0,
        fun t y hy ↦ h1 t y fun h' ↦ h' hy, h2, fun _ hy ↦ hy⟩
  refine ⟨H, h0, h1, fun y ↦ ?_⟩
  by_cases hy : y ∈ P
  · rcases h2 1 y with h4 | h4
    · rw [h4]
      exact hy
    · exact h4
  · exact h3 y hy

/-- A point `y` that moves only to points of `P`, and that is in `P` at the end, lies in the closure
of `P`: otherwise the times at which it is at `y` would be an open and closed part of the interval.
-/
theorem mem_closure_of_push {Y : Type*} [TopologicalSpace Y] [T1Space Y] {P : Set Y} {y : Y}
    (H : C(I × Y, Y)) (h0 : H (0, y) = y) (h : ∀ t, H (t, y) = y ∨ H (t, y) ∈ P)
    (h1 : H (1, y) ∈ P) : y ∈ closure P := by
  by_contra hy
  have hc : Continuous fun t : I ↦ H (t, y) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  have e : {t : I | H (t, y) = y} = {t : I | H (t, y) ∈ (closure P)ᶜ} := by
    ext t
    constructor
    · intro ht
      change H (t, y) ∈ (closure P)ᶜ
      rw [show H (t, y) = y from ht]
      exact hy
    · exact fun ht ↦ (h t).resolve_right fun h' ↦ ht (subset_closure h')
  have h2 : IsClopen {t : I | H (t, y) = y} := by
    refine ⟨isClosed_singleton.preimage hc, ?_⟩
    rw [e]
    exact isClosed_closure.isOpen_compl.preimage hc
  have h3 : (1 : I) ∈ {t : I | H (t, y) = y} := by
    rw [h2.eq_univ ⟨0, h0⟩]
    exact mem_univ _
  rw [show H (1, y) = y from h3] at h1
  exact hy (subset_closure h1)

/-- **Pushing the values of a map on a part of its domain.**  Let `Y` be the union of the closed
sets `G` and `B`, and let `H` be a homotopy of `Z` that begins with the identity and does not move
the values of `f₀` on `G ∩ B`.  Then `f₀` is homotopic to a map that is `f₀` on `G`, and `f₀`
followed by the end of `H` on `B`. -/
theorem exists_pushed {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (f₀ : C(Y, Z))
    (H : C(I × Z, Z)) (H0 : ∀ z, H (0, z) = z) {G B : Set Y} (hG : IsClosed G) (hB : IsClosed B)
    (hGB : G ∪ B = univ) (hH : ∀ t, ∀ y ∈ G ∩ B, H (t, f₀ y) = f₀ y) :
    ∃ f : C(Y, Z), Nonempty (f₀.Homotopy f) ∧ (∀ y ∈ G, f y = f₀ y) ∧
      ∀ y ∈ B, f y = H (1, f₀ y) := by
  classical
  let K : I × Y → Z := fun q ↦ if q.2 ∈ B then H (q.1, f₀ q.2) else f₀ q.2
  have KB : ∀ q : I × Y, q.2 ∈ B → K q = H (q.1, f₀ q.2) := fun q hq ↦ if_pos hq
  have KG : ∀ q : I × Y, q.2 ∈ G → K q = f₀ q.2 := by
    intro q hq
    by_cases h : q.2 ∈ B
    · rw [KB q h]
      exact hH q.1 q.2 ⟨hq, h⟩
    · exact if_neg h
  have hK : Continuous K := by
    have c1 : ContinuousOn K (Prod.snd ⁻¹' G) :=
      (f₀.continuous.comp continuous_snd).continuousOn.congr fun q hq ↦ KG q hq
    have c2 : ContinuousOn K (Prod.snd ⁻¹' B) := (H.continuous.comp (continuous_fst.prodMk
      (f₀.continuous.comp continuous_snd))).continuousOn.congr fun q hq ↦ KB q hq
    have c3 := ContinuousOn.union_of_isClosed c1 c2 (hG.preimage continuous_snd)
      (hB.preimage continuous_snd)
    rw [← preimage_union, hGB, preimage_univ] at c3
    exact continuousOn_univ.1 c3
  have K0 : ∀ y, K (0, y) = f₀ y := by
    intro y
    by_cases h : y ∈ B
    · exact (KB (0, y) h).trans (H0 _)
    · exact if_neg h
  exact ⟨⟨fun y ↦ K (1, y), hK.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨{ toFun := K
       continuous_toFun := hK
       map_zero_left := K0
       map_one_left := fun _ ↦ rfl }⟩, fun y hy ↦ KG (1, y) hy, fun y hy ↦ KB (1, y) hy⟩

end

end AsphericalHopfQuestion.Aspherical
