/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.ConicalMirrors
public import AsphericalHopfQuestion.Aspherical.CyclicQuotient
public import AsphericalHopfQuestion.Aspherical.MirrorAnswer
public import AsphericalHopfQuestion.Aspherical.MirrorSelfMap
public import AsphericalHopfQuestion.Aspherical.ReflectedExchange

/-!
# From a space with mirrors and a conical neighbourhood to the answer

Let `W` be a compact space with corners and mirrors, and let the conical space `O` be an open part of `W`
that meets no mirror, and also an open part of `Circle × S`.  Take the core of `O` out of `W`, and glue in
the complement of the core in `Circle × S`.  This file puts the parts together that are proved elsewhere:
the classifying map of the new space, its covering, the lifts of its mirrors, its corner coordinates, its
self-map, and the top homology of the reflected space.

* `isQuotientCoveringMap_of_unroll`: the infinite cyclic covering of an open part of `Circle × S`.
* `IsConical.exists_loop_outside`: near the core, but outside of it, there is a loop that goes to an
  element other than `1`.  This is the loop that the self-map forgets.
* `exists_lift_on_core`, `IsConical.exists_lift_of_core`: if a self-map of the covering of `W` shifts the
  group of the core to elements that go to `1`, then the classifying map lifts over the image of `O`.
* `IsConical.exists_exchange_cover`: the new space has a classifying map whose covering is simply connected
  and acyclic.  `IsConical.ontoAnswerIn_of_cover`: such a classifying map gives the answer.
* `ontoAnswerIn_of_exchange`: the result.  All its hypotheses are about `W` with its covering, its mirrors and
  its homeomorphism `β`, about the core and its two embeddings, and about `Circle × S`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory.Limits Set Topology
open AsphericalHopfQuestion.Construction AsphericalHopfQuestion.ManifoldDegree
open AsphericalHopfQuestion.Construction.Detect (StepFun Cls proj proj_smul isCoveringMap_proj
  isQuotientCoveringMap_proj)
open scoped unitInterval NNReal

noncomputable section

/-! ## 1. The infinite cyclic covering of an open part of `Circle × S` -/

/-- **The infinite cyclic covering of an open part of `Circle × S`**, given by an open embedding `k`. -/
theorem isQuotientCoveringMap_of_unroll {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    {M : Set (Circle × S)} {k : Y → Circle × S} (hk : IsOpenEmbedding k) (hM : range k = M)
    {f : unroll M → Y} (hf : ∀ z, k (f z) = (Circle.exp z.1.1, z.1.2)) :
    IsQuotientCoveringMap f (Multiplicative ℤ) := by
  subst hM
  have hc : Continuous f := by
    refine hk.isEmbedding.continuous_iff.2 ?_
    have e : k ∘ f = fun z ↦ (Circle.exp z.1.1, z.1.2) := funext hf
    rw [e]
    exact continuous_unroll.comp continuous_subtypeVal
  have hU : IsOpen (unroll (range k)) := hk.isOpen_range.preimage continuous_unroll
  have hl : IsLocalHomeomorph f := by
    refine IsLocalHomeomorph.of_comp (g := k) ?_ hk.isLocalHomeomorph hc
    have e : k ∘ f = (fun z : ℝ × S ↦ (Circle.exp z.1, z.2)) ∘ Subtype.val := funext hf
    rw [e]
    exact isLocalHomeomorph_exp_prod.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hs : Function.Surjective f := by
    intro y
    have h1 : Circle.exp (Complex.arg ((k y).1 : ℂ)) = (k y).1 := Circle.exp_arg (k y).1
    have h2 : ((Complex.arg ((k y).1 : ℂ), (k y).2) : ℝ × S) ∈ unroll (range k) :=
      ⟨y, Prod.ext h1.symm rfl⟩
    exact ⟨⟨_, h2⟩, hk.injective ((hf ⟨_, h2⟩).trans (Prod.ext h1 rfl))⟩
  refine { hl.isOpenMap.isQuotientMap hc hs with
    continuous_const_smul := fun n ↦ continuous_const_smul n
    apply_eq_iff_mem_orbit := fun {e₁ e₂} ↦ ⟨fun h ↦ ?_, ?_⟩
    disjoint := fun e ↦ ?_ }
  · have h1 := (hf e₁).symm.trans ((congrArg k h).trans (hf e₂))
    obtain ⟨m, hm⟩ := exists_smul_eq e₁ e₂ (Prod.ext_iff.1 h1).1 (Prod.ext_iff.1 h1).2
    exact ⟨m, hm⟩
  · rintro ⟨m, rfl⟩
    refine hk.injective ((hf _).trans (Eq.trans ?_ (hf e₂).symm))
    exact Prod.ext (exp_smul m e₂) rfl
  · have hd : Continuous fun z : unroll (range k) ↦ |z.1.1 - e.1.1| :=
      ((continuous_fst.comp continuous_subtypeVal).sub continuous_const).abs
    refine ⟨{z | |z.1.1 - e.1.1| < 1}, (isOpen_lt hd continuous_const).mem_nhds ?_, ?_⟩
    · show |e.1.1 - e.1.1| < 1
      rw [sub_self, abs_zero]
      exact one_pos
    · rintro n ⟨_, ⟨z, hz, rfl⟩, hz'⟩
      have h1 : |z.1.1 - e.1.1| < 1 := hz
      have h2 : |z.1.1 + ((Multiplicative.toAdd n : ℤ) : ℝ) * (2 * Real.pi) - e.1.1| < 1 := hz'
      have h3 := abs_lt.1 h1
      have h4 := abs_lt.1 h2
      have hπ := Real.pi_gt_three
      have h5 : Multiplicative.toAdd n = 0 := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with h | h
        · have h6 : ((Multiplicative.toAdd n : ℤ) : ℝ) ≤ -1 := by
            exact_mod_cast (show Multiplicative.toAdd n ≤ -1 by omega)
          have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 2 * Real.pi by linarith)
          linarith [h3.1, h3.2, h4.1, h4.2]
        · have h6 : (1 : ℝ) ≤ ((Multiplicative.toAdd n : ℤ) : ℝ) := by
            exact_mod_cast (show 1 ≤ Multiplicative.toAdd n by omega)
          have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 2 * Real.pi by linarith)
          linarith [h3.1, h3.2, h4.1, h4.2]
      exact Multiplicative.toAdd.injective h5

/-! ## 2. Loops and lifts -/

section Lifts

variable {E W N Q : Type} [TopologicalSpace E] [TopologicalSpace W] [Group N] [Group Q] [MulAction N E]
  {p : E → W} {φ : N →* Q} {F : C(E, StepFun Q)} {c : C(W, Cls Q)}

/-- Let `c ∘ k` have a lift `G`, and let a path from `v` to `v'` lift to a path from `e₀` to `n • e₀`.  If
`G v' = g • G v` and `φ n = 1`, then `g = 1`. -/
theorem eq_one_of_open_lift {V : Type} [TopologicalSpace V]
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e)) {k : V → W}
    {G : C(V, StepFun Q)} (hG : ∀ v, c (k v) = proj (G v)) {v v' : V} (γ : Path v v') {g : Q}
    (hg : G v' = g • G v) {e₀ : E} {n : N} (Γ : Path e₀ (n • e₀)) (h : ∀ t, p (Γ t) = k (γ t))
    (hn : φ n = 1) : g = 1 := by
  have hfree := (isQuotientCoveringMap_proj (Q := Q)).isCancelSMul
  have h1 : ∀ t, proj (F (Γ t)) = proj (G (γ t)) := fun t ↦ by rw [← hc, h, hG]
  obtain ⟨q, hq⟩ := MulAction.mem_orbit_iff.1
    (isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.1 (h1 0))
  have h2 : (fun t ↦ F (Γ t)) = fun t ↦ q • G (γ t) :=
    isCoveringMap_proj.eq_of_comp_eq (F.continuous.comp Γ.continuous)
      ((G.continuous.comp γ.continuous).const_smul q)
      (funext fun t ↦ (h1 t).trans (proj_smul q _).symm) 0 hq.symm
  have h3 : F (Γ 1) = q • G (γ 1) := congrFun h2 1
  rw [Γ.target, hF, hn, one_smul, γ.target, hg] at h3
  rw [Γ.source, γ.source] at hq
  have h4 : g • G v = G v := smul_left_cancel q (h3.symm.trans hq.symm)
  exact IsCancelSMul.right_cancel _ _ (G v) (h4.trans (one_smul Q (G v)).symm)

/-- **A map of the covering that shifts the group of the core to elements that go to `1`** gives a map of
the core itself to `StepFun Q`. -/
theorem exists_lift_on_core {X L A : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace L] [Group A] [MulAction A L] {u : C(X, Circle)}
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) {π : C(L, unroll (graphOver u))}
    (hπ : IsQuotientMap π) {κ : A →* Multiplicative ℤ} (hκ : Function.Surjective κ)
    (hπA : ∀ (a : A) (z : L), π (a • z) = κ a • π z)
    (hπ' : ∀ z z', π z = π z' → ∃ a, κ a = 1 ∧ a • z' = z) {α : A →* N} {l : C(L, E)}
    (hlA : ∀ (a : A) (z : L), l (a • z) = α a • l z) (b : C(E, E)) {τ : N → N}
    (hb : ∀ (n : N) (e : E), b (n • e) = τ n • b e) (hτ : ∀ a, φ (τ (α a)) = 1) :
    ∃ G : C(X, StepFun Q), ∀ z, G (π z).1.2 = F (b (l z)) := by
  let ϖ : C(L, X) := (⟨pullProj u, continuous_pullProj u⟩ : C(unroll (graphOver u), X)).comp π
  have hϖ : IsQuotientMap ϖ := (isQuotientMap_pullProj u).comp hπ
  have hfac : Function.FactorsThrough ((F.comp b).comp l) ϖ := by
    intro z z' e
    obtain ⟨m, hm⟩ := MulAction.mem_orbit_iff.1
      ((isQuotientCoveringMap_pullProj u).apply_eq_iff_mem_orbit.1 e)
    obtain ⟨a, rfl⟩ := hκ m
    obtain ⟨a', -, h2⟩ := hπ' z (a • z') (hm.symm.trans (hπA a z').symm)
    show F (b (l z)) = F (b (l z'))
    rw [← h2, ← mul_smul, hlA, hb, hF, hτ, one_smul]
  exact ⟨hϖ.lift ((F.comp b).comp l) hfac, fun z ↦
    DFunLike.congr_fun (hϖ.lift_comp ((F.comp b).comp l) hfac) z⟩

end Lifts

namespace IsConical

variable {O : Type} [TopologicalSpace O] [MulAction ℝ≥0 O] {ρ : O → ℝ≥0}

/-- **A lift over the core is continued along the rays.** -/
theorem exists_lift_of_core {X Q : Type} [TopologicalSpace X] [Group Q] (h : IsConical ρ) {j : C(X, O)}
    {r : C(O, X)} (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x) (g : C(O, Cls Q)) {G : C(X, StepFun Q)}
    (hG : ∀ ξ, g (j ξ) = proj (G ξ)) : ∃ G' : C(O, StepFun Q), ∀ x, g x = proj (G' x) := by
  let H : C(I × O, Cls Q) := ⟨fun z ↦ g (unitInterval.toNNReal z.1 • z.2),
    g.continuous.comp (h.continuous_act.comp ((unitInterval.toNNReal_continuous.comp
      continuous_fst).prodMk continuous_snd))⟩
  have H0 : ∀ x, H (0, x) = proj ((G.comp r) x) := fun x ↦ by
    show g (unitInterval.toNNReal 0 • x) = proj (G (r x))
    rw [unitInterval.toNNReal_zero, ← hjr, hG]
  refine ⟨(isCoveringMap_proj.liftHomotopy H (G.comp r) H0).comp
    ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _)), fun x ↦ ?_⟩
  refine Eq.trans ?_ (congrFun (isCoveringMap_proj.liftHomotopy_lifts H (G.comp r) H0) (1, x)).symm
  show g x = g (unitInterval.toNNReal 1 • x)
  rw [unitInterval.toNNReal_one, one_smul]

/-- **Outside of the core there is a loop that does not go to `1`**, if the classifying map lifts to the
infinite cyclic covering of `O` (`Φ`), compatible with an injective homomorphism `μ : ℤ → Q`, and the thin
part of this covering is path connected. -/
theorem exists_loop_outside {S E W N Q : Type} [TopologicalSpace S] [TopologicalSpace E]
    [TopologicalSpace W] [Group N] [Group Q] [MulAction N E] {p : E → W} {φ : N →* Q}
    {F : C(E, StepFun Q)} {c : C(W, Cls Q)} (hp : IsQuotientCoveringMap p N)
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e)) {i : O → W}
    {i' : O → Circle × S} (h : IsConical ρ) (hi : Continuous i) (hi' : Continuous i')
    [PathConnectedSpace (h.Thin hi')] {Φ : C(h.Cover hi', StepFun Q)} {μ : Multiplicative ℤ →* Q}
    (hμ : Function.Injective μ) (hΦ : ∀ (m : Multiplicative ℤ) (v : h.Cover hi'), Φ (m • v) = μ m • Φ v)
    (hΦc : ∀ v : h.Cover hi', c (i v.1.2) = proj (Φ v)) :
    ∃ (e : E) (n : N) (Γ : Path e (n • e)), (∀ t, p (Γ t) ∈ i '' {x | ρ x ≠ 0}) ∧ φ n ≠ 1 := by
  obtain ⟨w⟩ : Nonempty (h.Thin hi') := inferInstance
  obtain ⟨m, hm⟩ : ∃ m : Multiplicative ℤ, m ≠ 1 :=
    ⟨Multiplicative.ofAdd 1, fun e ↦ one_ne_zero (ofAdd_eq_one.1 e)⟩
  let P : Path w (m • w) := PathConnectedSpace.somePath w (m • w)
  let ι : C(h.Thin hi', h.Cover hi') :=
    ⟨fun w ↦ ⟨w.1, (h.thin_spec hi' w).1⟩, continuous_subtypeVal.subtype_mk _⟩
  -- the loop in `W`, and its lift
  let ω : C(I, W) := ⟨fun t ↦ i (P t).1.2,
    hi.comp (continuous_snd.comp (continuous_subtypeVal.comp P.continuous))⟩
  have hω0 : ω 0 = i w.1.2 := congrArg (fun z : h.Thin hi' ↦ i z.1.2) P.source
  have hω1' := congrArg (fun z : h.Thin hi' ↦ i z.1.2) P.target
  have hω1 : ω 1 = i w.1.2 := hω1'
  obtain ⟨e, he⟩ := hp.surjective (i w.1.2)
  obtain ⟨Γ, hΓ, hΓ0⟩ := hp.isCoveringMap.exists_path_lifts ω e (hω0.trans he.symm)
  have h1 : ∀ t, p (Γ t) = i (P t).1.2 := fun t ↦ congrFun hΓ t
  obtain ⟨n, hn⟩ := MulAction.mem_orbit_iff.1
    (hp.apply_eq_iff_mem_orbit.1 (((h1 1).trans hω1).trans he.symm))
  refine ⟨e, n, ⟨Γ, hΓ0, hn.symm⟩, fun t ↦ ?_, fun hφ ↦ hm (hμ ?_)⟩
  · exact ⟨(P t).1.2, (h.thin_spec hi' (P t)).2.1, (h1 t).symm⟩
  · rw [map_one]
    exact eq_one_of_open_lift (k := fun v : h.Cover hi' ↦ i v.1.2) hF hc hΦc (P.map ι.continuous)
      (g := μ m) (hΦ m (ι w)) (n := n) ⟨Γ, hΓ0, hn.symm⟩ h1 hφ

end IsConical

/-! ## 3. The parts of the assembly

The letters and the hypotheses are those of `ontoAnswerIn_of_exchange` below, and its comment explains them.
Each lemma of this section needs only some of them; its own comment names only the main ones.  Three letters
are new: `c : W → Cls Q` is the classifying map of `φ`, `F : E → StepFun Q` is a lift of it, compatible with
`φ`, and `c'` is a classifying map of the new space that agrees with `c` away from the piece. -/

namespace IsConical

section Parts

variable {O W S E N Q X L A : Type} [TopologicalSpace O] [MulAction ℝ≥0 O] [TopologicalSpace W]
  [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace L] [Group N] [Group Q]
  [Group A] [MulAction N E] [MulAction A L] {p : E → W} {φ : N →* Q} {F : C(E, StepFun Q)}
  {c : C(W, Cls Q)} {ρ : O → ℝ≥0} {i : O → W} {i' : O → Circle × S} {j : C(X, O)} {r : C(O, X)}
  {u : C(X, Circle)} {π : C(L, unroll (graphOver u))} {κ : A →* Multiplicative ℤ} {α : A →* N}
  {l : C(L, E)}

/-- **The conical space is path connected, and it has a loop outside of its core that does not go to `1`.** -/
theorem exists_loop_of_core [T2Space S] [SimplyConnectedSpace (ℝ × S)] [PathConnectedSpace L]
    [PathConnectedSpace (NewCover i' ρ)] (hp : IsQuotientCoveringMap p N)
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e))
    (h : IsConical ρ) (hi : Continuous i) (hi' : IsOpenEmbedding i')
    (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x) (hrj : ∀ ξ, r (j ξ) = ξ) (hju : ∀ ξ, (i' (j ξ)).1 = u ξ)
    (hπ : IsQuotientMap π) (hκ : Function.Surjective κ) (hπA : ∀ (a : A) (z : L), π (a • z) = κ a • π z)
    (hπ' : ∀ z z', π z = π z' → ∃ a, κ a = 1 ∧ a • z' = z) (hα : ∀ a, φ (α a) = 1 ↔ κ a = 1)
    (hl : ∀ z, p (l z) = i (j (π z).1.2)) (hlA : ∀ (a : A) (z : L), l (a • z) = α a • l z)
    (hX : ∀ i : ℕ, 0 < i → IsZero (Homology i (unroll (graphOver u)))) :
    PathConnectedSpace O ∧ ∃ (e : E) (n : N) (Γ : Path e (n • e)),
      (∀ t, p (Γ t) ∈ i '' {x | ρ x ≠ 0}) ∧ φ n ≠ 1 := by
  haveI : PathConnectedSpace (unroll (graphOver u)) := hπ.surjective.pathConnectedSpace π.continuous
  obtain ⟨hCov, -⟩ := h.acyclic_cover hi'.continuous hjr hju hrj hX
  haveI := hCov
  obtain ⟨δ, hδ⟩ := h.exists_shift hi'.continuous
  haveI := h.pathConnectedSpace_thin hi' hδ
  obtain ⟨Ψ, μ₁, hμ₁, hΨ, hΨc⟩ :=
    exists_core_lift (w := fun ξ ↦ i (j ξ)) hF hc hπ hκ hπA hπ' hα hl hlA
  obtain ⟨Φ, hΦ, hΦc⟩ := h.exists_cover_lift hi hi'.continuous hjr hju hΨ hΨc
  refine ⟨?_, h.exists_loop_outside hp hF hc hi hi'.continuous hμ₁ hΦ hΦc⟩
  have h1 : Function.Surjective fun v : h.Cover hi'.continuous ↦ v.1.2 := fun x ↦
    ⟨⟨(Complex.arg (h.angle hi'.continuous x : ℂ), x), Circle.exp_arg (h.angle hi'.continuous x)⟩, rfl⟩
  exact h1.pathConnectedSpace (continuous_snd.comp continuous_subtypeVal)

/-- **The homeomorphism `β` takes the loops of the conical space to loops that go to `1`**, if it shifts
the group of the core into the kernel of `φ`. -/
theorem exists_loop_image_of_core [CompactSpace X] [T2Space X] (hp : IsQuotientCoveringMap p N)
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e))
    (h : IsConical ρ) (hi : Continuous i) (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x) (hπ : IsQuotientMap π)
    (hκ : Function.Surjective κ) (hπA : ∀ (a : A) (z : L), π (a • z) = κ a • π z)
    (hπ' : ∀ z z', π z = π z' → ∃ a, κ a = 1 ∧ a • z' = z) (hl : ∀ z, p (l z) = i (j (π z).1.2))
    (hlA : ∀ (a : A) (z : L), l (a • z) = α a • l z) (β : W ≃ₜ W) (b : C(E, E))
    (hb : ∀ e, p (b e) = β (p e)) {τ : N → N} (hτ : ∀ (n : N) (e : E), b (n • e) = τ n • b e)
    (hτA : ∀ a, φ (τ (α a)) = 1) (x : O) (γ : Path x x) :
    ∃ (e : E) (n : N) (Γ : Path e (n • e)), (∀ t, p (Γ t) = β (i (γ t))) ∧ φ n = 1 := by
  obtain ⟨G₀, hG₀⟩ := exists_lift_on_core hF hπ hκ hπA hπ' hlA b hτ hτA
  let g : C(O, Cls Q) := ⟨fun x ↦ c (β (i x)), c.continuous.comp (β.continuous.comp hi)⟩
  have hg : ∀ ξ, g (j ξ) = proj (G₀ ξ) := fun ξ ↦ by
    obtain ⟨y, rfl⟩ := (isQuotientMap_pullProj u).surjective ξ
    obtain ⟨z, rfl⟩ := hπ.surjective y
    show c (β (i (j (π z).1.2))) = proj (G₀ (π z).1.2)
    rw [hG₀, ← hc, hb, hl]
  obtain ⟨G', hG'⟩ := h.exists_lift_of_core hjr g hg
  have hG'' : ∀ x, c (β (i x)) = proj (G' x) := hG'
  obtain ⟨e, he⟩ := hp.surjective (β (i x))
  let ω : C(I, W) := ⟨fun t ↦ β (i (γ t)), β.continuous.comp (hi.comp γ.continuous)⟩
  have hω0 : ω 0 = β (i x) := congrArg (fun y ↦ β (i y)) γ.source
  have hω1 : ω 1 = β (i x) := congrArg (fun y ↦ β (i y)) γ.target
  obtain ⟨Γ, hΓ, hΓ0⟩ := hp.isCoveringMap.exists_path_lifts ω e (hω0.trans he.symm)
  have h1 : ∀ t, p (Γ t) = β (i (γ t)) := fun t ↦ congrFun hΓ t
  obtain ⟨n, hn⟩ := MulAction.mem_orbit_iff.1
    (hp.apply_eq_iff_mem_orbit.1 (((h1 1).trans hω1).trans he.symm))
  exact ⟨e, n, ⟨Γ, hΓ0, hn.symm⟩, h1,
    eq_one_of_lift (k := fun x ↦ β (i x)) hF hc hG'' γ n ⟨Γ, hΓ0, hn.symm⟩ h1⟩

/-- **The new space has a classifying map whose covering is simply connected and has no homology in
positive degrees.** -/
theorem exists_exchange_cover [CompactSpace S] [T2Space S] [T2Space W] [SimplyConnectedSpace (ℝ × S)]
    [LocallyPathConnectedSpace (ℝ × S)] [PathConnectedSpace L] [SimplyConnectedSpace E]
    [SimplyConnectedSpace (NewCover i' ρ)] (hp : IsQuotientCoveringMap p N)
    (hE : ∀ i : ℕ, 0 < i → IsZero (Homology i E)) (hφ : Function.Surjective φ)
    (hker : IsAcyclicRep (Rep.trivial ℤ φ.ker ℤ))
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e))
    (h : IsConical ρ) (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i')
    (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x) (hrj : ∀ ξ, r (j ξ) = ξ) (hju : ∀ ξ, (i' (j ξ)).1 = u ξ)
    (hπ : IsQuotientMap π) (hκ : Function.Surjective κ) (hπA : ∀ (a : A) (z : L), π (a • z) = κ a • π z)
    (hπ' : ∀ z z', π z = π z' → ∃ a, κ a = 1 ∧ a • z' = z) (hα : ∀ a, φ (α a) = 1 ↔ κ a = 1)
    (hl : ∀ z, p (l z) = i (j (π z).1.2)) (hlA : ∀ (a : A) (z : L), l (a • z) = α a • l z)
    (hR : φ.ker = Subgroup.normalClosure (α '' {a | κ a = 1}))
    (hX : ∀ i : ℕ, 0 < i → IsZero (Homology i (unroll (graphOver u))))
    (hB' : ∀ i : ℕ, 0 < i → IsZero (Homology i (NewCover i' ρ))) :
    ∃ c' : C(h.Exchange hi.injective hi'.injective, Cls Q),
      (∀ w : Off i ρ, w.1 ∉ i '' {x | ρ x < 1} → c' (h.old hi.injective hi'.injective w) = c w.1) ∧
        SimplyConnectedSpace (Pull c') ∧ ∀ i : ℕ, 0 < i → IsZero (Homology i (Pull c')) := by
  haveI : PathConnectedSpace (unroll (graphOver u)) := hπ.surjective.pathConnectedSpace π.continuous
  -- the covering of `Circle × S`
  let s : unroll (univ : Set (Circle × S)) → Circle × S := fun z ↦ (Circle.exp z.1.1, z.1.2)
  have hs : IsQuotientCoveringMap s (Multiplicative ℤ) :=
    isQuotientCoveringMap_of_unroll IsOpenEmbedding.id range_id fun _ ↦ rfl
  have hso : IsOpen (unroll (univ : Set (Circle × S))) := isOpen_univ.preimage continuous_unroll
  haveI : LocallyPathConnectedSpace (unroll (univ : Set (Circle × S))) :=
    hso.locallyPathConnectedSpace
  have hV : IsPathConnected (s ⁻¹' range i') :=
    (h.isPathConnected_unroll_range hi' hjr hju hrj hX).preimage_coe fun _ _ ↦ mem_univ _
  -- the classifying map of the new space
  obtain ⟨z₀⟩ : Nonempty L := inferInstance
  obtain ⟨v₀, hv₀⟩ := hs.surjective (i' (j (π z₀).1.2))
  obtain ⟨e₀, he₀⟩ := hp.surjective (i (j (π z₀).1.2))
  obtain ⟨_, _, _, c', hc', -⟩ := h.exists_classifying_exchange hi hi' hp hF hc hs hV hv₀ he₀
    fun γ γ' n Γ h1 h2 ↦ h.eq_one_of_closed_lift hF hc hi.continuous hi' hjr hju hπ hκ hπA hπ' hα hl hlA
      (ω := γ) (γ'.map continuous_subtypeVal) h1 n Γ h2
  exact ⟨c', hc', h.exchange_cover hp hE hφ hker hF hc hi hi' hjr hrj hju hπ hκ hπA hπ' hα hl hlA hR
    hX hB' hc'⟩

/-- **What comes in has no homology in the degree `k ≥ 2`**, if its infinite cyclic covering has none in
positive degrees. -/
theorem isZero_homology_off [T2Space S] [PathConnectedSpace (NewCover i' ρ)] (h : IsConical ρ)
    (hi' : Continuous i') (hB' : ∀ i : ℕ, 0 < i → IsZero (Homology i (NewCover i' ρ))) {k : ℕ}
    (hk : 2 ≤ k) : IsZero (Homology k (Off i' ρ)) := by
  let f : NewCover i' ρ → Off i' ρ := fun z ↦ ⟨(Circle.exp z.1.1, z.1.2), z.2⟩
  have hr : range (Subtype.val : Off i' ρ → Circle × S) = (i' '' {x | ρ x = 0})ᶜ :=
    Set.ext fun z ↦ ⟨by rintro ⟨w, rfl⟩; exact w.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  have hf : IsQuotientCoveringMap f (Multiplicative ℤ) :=
    isQuotientCoveringMap_of_unroll (h.isOpenEmbedding_val hi') hr fun _ ↦ rfl
  exact isZero_homology_quotient_of_infinite_cyclic (MulEquiv.refl _) hf inferInstance hB' k hk

end Parts

section Mirrors

variable {O W S E N Q J : Type} [TopologicalSpace O] [MulAction ℝ≥0 O] [TopologicalSpace W]
  [TopologicalSpace S] [TopologicalSpace E] [Group N] [Group Q] [MulAction N E] {p : E → W} {φ : N →* Q}
  {F : C(E, StepFun Q)} {c : C(W, Cls Q)} {ρ : O → ℝ≥0} {i : O → W} {i' : O → Circle × S}
  {m : J → W → ℝ} {ε : ℝ}

/-- **The new space, reflected, has top homology**, if `W` reflected has it, and what comes in has no
homology in the degree `k`. -/
theorem not_isZero_exchange_of_corners [CompactSpace W] [T2Space W] [PathConnectedSpace W] [T2Space S]
    [Finite J] [Nonempty J] {k : ℕ} (hk : 2 ≤ k) (h : IsConical ρ) (hi : IsOpenEmbedding i)
    (hi' : IsOpenEmbedding i') (hm : ∀ q, Continuous (m q)) (hε : ∀ q x, ε ≤ m q (i x)) (h0 : 0 < ε)
    (hne : ∀ q, ∃ w, m q w = 0) (hcW : ∀ w, CornerAt (k + 1) (fun q ↦ {w | m q w = 0}) w)
    (htop : ¬ IsZero (Homology (k + 1) (Reflected fun q ↦ {w | m q w = 0}))) (hcore : ∃ x, ρ x = 0)
    (hz : IsZero (Homology k (Off i' ρ))) :
    ¬ IsZero (Homology (k + 1)
      (Reflected fun q ↦ {y | h.mirrorAfter hi.injective hi'.injective hm hε q y = 0})) := by
  obtain ⟨q₀⟩ : Nonempty J := inferInstance
  obtain ⟨w₀, hw₀⟩ := hne q₀
  have hout : ∃ w, w ∉ range i := by
    refine ⟨w₀, ?_⟩
    rintro ⟨x, rfl⟩
    exact (h0.trans_le (hε q₀ x)).ne' hw₀
  obtain ⟨hcR⟩ := nonempty_chartedSpace_reflected (F := fun q ↦ {w | m q w = 0})
    (H := EuclideanSpace ℝ (Fin (k + 1))) hcW
  haveI := hcR
  exact h.not_isZero_exchange hi hi' hm hε h0 hne (E := EuclideanSpace ℝ (Fin (k + 1)))
    (one_le_two.trans hk) finrank_euclideanSpace_fin (hasBalls_of_chartedSpace _ _) htop hcore hout hz

/-- **The answer from the new space.**  Here `c'` is a classifying map of the new space whose covering is
weakly contractible, and the reflected new space has top homology.  Two hypotheses are not in
`ontoAnswerIn_of_exchange`: in `O`, outside of the core, there is a loop that does not go to `1` (`hloop`), and
`β` takes the loops of `O` to loops that go to `1` (`hβ`). -/
theorem ontoAnswerIn_of_cover [CompactSpace W] [T2Space W] [CompactSpace S] [T2Space S] [PathConnectedSpace O]
    [Finite J] [PartialOrder J] [Nonempty J] {k : ℕ} (hk : 2 ≤ k) (hp : IsQuotientCoveringMap p N)
    (hφ : Function.Surjective φ) (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e)
    (hc : ∀ e, c (p e) = proj (F e)) (h : IsConical ρ) (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i')
    {c' : C(h.Exchange hi.injective hi'.injective, Cls Q)}
    (hc' : ∀ w : Off i ρ, w.1 ∉ i '' {x | ρ x < 1} →
      c' (h.old hi.injective hi'.injective w) = c w.1)
    [SimplyConnectedSpace (Pull c')] (hT : WeaklyContractible (univ : Set (Pull c')))
    (hm : ∀ q, Continuous (m q)) (hm0 : ∀ q w, 0 ≤ m q w) (hε : ∀ q x, ε ≤ m q (i x)) (h0 : 0 < ε)
    (hne : ∀ q, ∃ w, m q w = 0) (hcW : ∀ w, CornerAt (k + 1) (fun q ↦ {w | m q w = 0}) w)
    (hcM : ∀ x : Circle × S, ∃ e : OpenPartialHomeomorph (Circle × S) (EuclideanSpace ℝ (Fin (k + 1))),
      x ∈ e.source)
    (hord : ∀ q q' w, m q w = 0 → m q' w = 0 → q ≤ q' ∨ q' ≤ q)
    (hfree : ∀ (q : J) (n : N) (x : E), φ n = 1 → m q (p x) = 0 →
      n • x ∈ connectedComponentIn {z | m q (p z) = 0} x → n = 1)
    (hlift : ∀ (q : J) (s : Finset J), (∀ q' ∈ s, q' ≤ q) →
      (∀ q' ∈ s, ∀ q'' ∈ s, q' ≤ q'' ∨ q'' ≤ q') → ∀ x : E, m q (p x) = 0 →
        SimplyConnectedSpace {z : E | z ∈ connectedComponentIn {z | m q (p z) = 0} x ∧
          ∀ q' ∈ s, m q' (p z) = 0} ∧ ∀ i : ℕ, 0 < i → IsZero (Homology i
            {z : E | z ∈ connectedComponentIn {z | m q (p z) = 0} x ∧ ∀ q' ∈ s, m q' (p z) = 0}))
    (htop' : ¬ IsZero (Homology (k + 1)
      (Reflected fun q ↦ {y | h.mirrorAfter hi.injective hi'.injective hm hε q y = 0})))
    (hloop : ∃ (e : E) (n : N) (Γ : Path e (n • e)), (∀ t, p (Γ t) ∈ i '' {x | ρ x ≠ 0}) ∧ φ n ≠ 1)
    (β : W ≃ₜ W) (hβ : ∀ (x : O) (γ : Path x x), ∃ (e : E) (n : N) (Γ : Path e (n • e)),
      (∀ t, p (Γ t) = β (i (γ t))) ∧ φ n = 1)
    (hβm : ∀ q w, m q w = 0 → m q (β w) = 0) (hβi : ∀ q x, m q (β (i x)) ≠ 0) : OntoAnswerIn (k + 1) := by
  obtain ⟨q₀⟩ : Nonempty J := inferInstance
  obtain ⟨w₀, hw₀⟩ := hne q₀
  obtain ⟨f, hf1, hf2, U, hU, hUne, hU0, e, he⟩ := h.exists_mirrorMap_exchange hi hi' hm hm0 hε h0
    ⟨q₀, w₀, hw₀⟩ hcW hcM hp hF hc hc' hT hloop β hβ hβm hβi
  haveI := h.t2Space_exchange hi hi'
  haveI := h.compactSpace_exchange hi hi'
  have hloc : ∀ q, LocallyJoined {w | m q w = 0} :=
    locallyJoined_of_corners (F := fun q ↦ {w | m q w = 0}) fun x ↦ by
      obtain ⟨s, O', tO, c₁, hc₁, hO⟩ := hcW x
      exact ⟨s, O', tO, c₁, hc₁, locallyPathConnectedSpace_of_charts hO⟩
  have hne' : ∀ q, {y | h.mirrorAfter hi.injective hi'.injective hm hε q y = 0}.Nonempty := fun q ↦ by
    obtain ⟨w, hw⟩ := hne q
    have h1 : w ∉ i '' {x | ρ x = 0} := by
      rintro ⟨x, -, rfl⟩
      exact (h0.trans_le (hε q x)).ne' hw
    exact ⟨h.old hi.injective hi'.injective ⟨w, h1⟩,
      (h.mirrorAfter_old_eq_zero_iff hi.injective hi'.injective hm hε q h0 ⟨w, h1⟩).2 hw⟩
  exact ontoAnswerIn_of_mirrors (hk.trans k.le_succ)
    (F := fun q ↦ {y | h.mirrorAfter hi.injective hi'.injective hm hε q y = 0})
    (fun q ↦ isClosed_eq (h.mirrorAfter hi.injective hi'.injective hm hε q).continuous continuous_const)
    (h.cornerAt_exchange hi hi' hm hε h0 hcW hcM) (p := (Pull.down : Pull c' → _))
    Pull.isQuotientCoveringMap_down.isCoveringMap Pull.surjective_down hT hne'
    (h.meet_exchange hi.injective hi'.injective hm hε h0 hord)
    (fun q s hs1 hs2 x hx ↦ h.weaklyContractible_mirror hp hφ hF hc hi hi' hm hε h0 hc' (hloc q)
      (hfree q) (hlift q s hs1 hs2) hx)
    htop' f (fun q y hy ↦ hf1 q y hy) hf2
    ⟨U, hU, hUne, fun q x hx e' ↦ (hU0 q x hx).ne' e', e, he⟩

end Mirrors

end IsConical

/-! ## 4. The assembly -/

/-- **A space with mirrors and a conical neighbourhood gives the answer in dimension `k + 1`.**

*The spaces.*  `k ≥ 2`.  `W`, `S` and `X` are compact and Hausdorff, `ℝ × S` is simply connected and locally
path connected, and `Circle × S` has charts in `ℝ^(k+1)`.

*The covering of `W`.*  `p : E → W` is the universal covering, with group `N`, and `E` has no homology in
positive degrees.  The homomorphism `φ : N → Q` is onto, with an acyclic kernel.

*The conical space.*  `O` is an open part of `W` by `i`, and of `Circle × S` by `i'`.  Its core is `X`, with
the embedding `j` and the retraction `r`, and `u` is the angle on the core.

*The core.*  `L` is path connected, and `A` acts on it.  `π` is a quotient map from `L` to the infinite
cyclic covering of `X` that belongs to `u`.  It is compatible with `κ : A → ℤ`, which is onto, and two
points of `L` with the same image differ by an element of the kernel of `κ`.  The map `l : L → E` lies over
the core, compatible with `α : A → N`.  The elements `a` with `φ (α a) = 1` are those with `κ a = 1`, and
their images generate the kernel of `φ` as a normal subgroup.  The infinite cyclic covering of the core has
no homology in positive degrees.  That of the complement of the core in `Circle × S` is simply connected
and has none either.

*The mirrors* are the zeros of the functions `m q`, which are continuous and not negative, for `q` in the
finite ordered set `J`, which is not empty.  No mirror is empty, and they are the walls of corner
coordinates of `ℝ^(k+1)`.  On `O` all `m q` are at least a fixed `ε > 0`, so no mirror meets `O`.  Mirrors
that meet are comparable.  A lift of a mirror `q`, cut with finitely many mirrors `q' ≤ q` that are
comparable with each other, is not empty, simply connected, and has no homology in positive degrees.  An
element of the kernel of `φ` that maps a lift of a mirror to itself is `1`.  The reflected space has top
homology.

*The homeomorphism* `β` of `W` keeps the mirrors, and `β (O)` does not meet them.  It lifts to `b : E → E`,
compatible with `τ : N → N`, and `τ` maps the group of the core into the kernel of `φ`. -/
theorem ontoAnswerIn_of_exchange {k : ℕ} (hk : 2 ≤ k) {O W S E N Q X L A J : Type} [TopologicalSpace O]
    [MulAction ℝ≥0 O] [TopologicalSpace W] [TopologicalSpace S] [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace L] [Group N] [Group Q] [Group A] [MulAction N E]
    [MulAction A L] [CompactSpace W] [T2Space W] [CompactSpace S] [T2Space S]
    [SimplyConnectedSpace (ℝ × S)] [LocallyPathConnectedSpace (ℝ × S)] [CompactSpace X] [T2Space X]
    [PathConnectedSpace L] [SimplyConnectedSpace E] [Finite J] [PartialOrder J] [Nonempty J]
    -- the covering of `W`
    {p : E → W} {φ : N →* Q} (hp : IsQuotientCoveringMap p N)
    (hE : ∀ i : ℕ, 0 < i → IsZero (Homology i E)) (hφ : Function.Surjective φ)
    (hker : IsAcyclicRep (Rep.trivial ℤ φ.ker ℤ))
    -- the conical space
    {ρ : O → ℝ≥0} {i : O → W} {i' : O → Circle × S} (h : IsConical ρ) (hi : IsOpenEmbedding i)
    (hi' : IsOpenEmbedding i') {j : C(X, O)} {r : C(O, X)} {u : C(X, Circle)}
    (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x) (hrj : ∀ ξ, r (j ξ) = ξ) (hju : ∀ ξ, (i' (j ξ)).1 = u ξ)
    -- the core
    {π : C(L, unroll (graphOver u))} (hπ : IsQuotientMap π) {κ : A →* Multiplicative ℤ}
    (hκ : Function.Surjective κ) (hπA : ∀ (a : A) (z : L), π (a • z) = κ a • π z)
    (hπ' : ∀ z z', π z = π z' → ∃ a, κ a = 1 ∧ a • z' = z) {α : A →* N}
    (hα : ∀ a, φ (α a) = 1 ↔ κ a = 1) {l : C(L, E)} (hl : ∀ z, p (l z) = i (j (π z).1.2))
    (hlA : ∀ (a : A) (z : L), l (a • z) = α a • l z)
    (hR : φ.ker = Subgroup.normalClosure (α '' {a | κ a = 1}))
    (hX : ∀ i : ℕ, 0 < i → IsZero (Homology i (unroll (graphOver u))))
    [SimplyConnectedSpace (IsConical.NewCover i' ρ)]
    (hB' : ∀ i : ℕ, 0 < i → IsZero (Homology i (IsConical.NewCover i' ρ)))
    -- the mirrors
    {m : J → W → ℝ} {ε : ℝ} (hm : ∀ q, Continuous (m q)) (hm0 : ∀ q w, 0 ≤ m q w)
    (hε : ∀ q x, ε ≤ m q (i x)) (h0 : 0 < ε) (hne : ∀ q, ∃ w, m q w = 0)
    (hcW : ∀ w, CornerAt (k + 1) (fun q ↦ {w | m q w = 0}) w)
    (hcM : ∀ x : Circle × S, ∃ e : OpenPartialHomeomorph (Circle × S) (EuclideanSpace ℝ (Fin (k + 1))),
      x ∈ e.source)
    (hord : ∀ q q' w, m q w = 0 → m q' w = 0 → q ≤ q' ∨ q' ≤ q)
    (hfree : ∀ (q : J) (n : N) (x : E), φ n = 1 → m q (p x) = 0 →
      n • x ∈ connectedComponentIn {z | m q (p z) = 0} x → n = 1)
    (hlift : ∀ (q : J) (s : Finset J), (∀ q' ∈ s, q' ≤ q) →
      (∀ q' ∈ s, ∀ q'' ∈ s, q' ≤ q'' ∨ q'' ≤ q') → ∀ x : E, m q (p x) = 0 →
        SimplyConnectedSpace {z : E | z ∈ connectedComponentIn {z | m q (p z) = 0} x ∧
          ∀ q' ∈ s, m q' (p z) = 0} ∧ ∀ i : ℕ, 0 < i → IsZero (Homology i
            {z : E | z ∈ connectedComponentIn {z | m q (p z) = 0} x ∧ ∀ q' ∈ s, m q' (p z) = 0}))
    (htop : ¬ IsZero (Homology (k + 1) (Reflected fun q ↦ {w | m q w = 0})))
    -- the homeomorphism
    (β : W ≃ₜ W) (hβm : ∀ q w, m q w = 0 → m q (β w) = 0) (hβi : ∀ q x, m q (β (i x)) ≠ 0)
    (b : C(E, E)) (hb : ∀ e, p (b e) = β (p e)) {τ : N → N}
    (hτ : ∀ (n : N) (e : E), b (n • e) = τ n • b e) (hτA : ∀ a, φ (τ (α a)) = 1) :
    OntoAnswerIn (k + 1) := by
  obtain ⟨F, c, hF, hc⟩ := exists_classifying hp φ
  haveI : PathConnectedSpace W := hp.surjective.pathConnectedSpace hp.isCoveringMap.continuous
  obtain ⟨hO, hloop⟩ := h.exists_loop_of_core hp hF hc hi.continuous hi' hjr hrj hju hπ hκ hπA hπ' hα hl
    hlA hX
  haveI := hO
  obtain ⟨c', hc', hs1, hs2⟩ := h.exists_exchange_cover hp hE hφ hker hF hc hi hi' hjr hrj hju hπ hκ hπA
    hπ' hα hl hlA hR hX hB'
  haveI := hs1
  have hcore : ∃ x, ρ x = 0 := by
    obtain ⟨z₀⟩ : Nonempty L := inferInstance
    refine ⟨j (r (j (π z₀).1.2)), ?_⟩
    rw [hjr, h.smul, zero_mul]
  exact h.ontoAnswerIn_of_cover hk hp hφ hF hc hi hi' hc' (WeaklyContractible.of_acyclic hs2) hm hm0 hε h0 hne
    hcW hcM hord hfree hlift (h.not_isZero_exchange_of_corners hk hi hi' hm hε h0 hne hcW htop hcore
      (h.isZero_homology_off hi'.continuous hB' hk)) hloop β
    (h.exists_loop_image_of_core hp hF hc hi.continuous hjr hπ hκ hπA hπ' hl hlA β b hb hτ hτA) hβm hβi

end

end AsphericalHopfQuestion.Aspherical
