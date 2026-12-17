/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Inclusions

/-!
# The complement of a compact contractible set, doubled

**Theorem** (`inclIso_compl_prod_singleton`).  Let `B` be a compact contractible subset of a finite
dimensional real vector space `F`, and `b ∈ B`.  Then the inclusion of `F × F ∖ B × {b}` in
`F × F ∖ {(b, b)}` is an isomorphism on homology in every degree.

No duality is used, and `B` need not be triangulated.  Let `D` be a closed ball around `b` that
contains `B`, and let `c` be a contraction of `B` to `b`.

1. `F × F ∖ D × B → F × F ∖ {b} × B` is a homotopy equivalence: push away from `b` in the first
   coordinate (`inclIso_compl_ball_prod`).
2. The maps `(x, y) ↦ (x - s (y - b), y)` lead from this inclusion to a homeomorphism that takes the
   diagonal `{(x, x) | x ∈ B}` to `{b} × B`.  So `F × F ∖ D × B → F × F ∖ {(x, x) | x ∈ B}` is an
   isomorphism.
3. Extend `c` to `Φ : [0,1] × F → F`.  The maps `(x, y) ↦ (x, y - Φ t x + b)` take `F × F ∖ D × B`
   to `F × F ∖ B × {b}`.  At `t = 0` this is an isomorphism by 2, and at `t = 1` it is the inclusion
   followed by a homeomorphism.  So `F × F ∖ D × B → F × F ∖ B × {b}` is an isomorphism.
4. This map factors through `F × F ∖ D × {b}`, which has the homology of `F × F ∖ {(b, b)}` by 1.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits Topology
open AsphericalHopfQuestion.Construction
open scoped unitInterval

noncomputable section

/-! ## 1. Inclusions and homeomorphisms -/

section Twist

variable {X : Type} [TopologicalSpace X] {S T T' : Set X} {i : ℕ}

theorem twist_comp (hST : S ⊆ T) (e : X ≃ₜ X) (he : ∀ x, x ∈ T ↔ e x ∈ T')
    (hS : Set.MapsTo (⟨e, e.continuous⟩ : C(X, X)) S T') :
    (setMap i (⟨e, e.continuous⟩ : C(X, X)) (S := T) (T := T') fun x hx => (he x).1 hx).hom
      ∘ (setIncl i hST).hom = (setMap i (⟨e, e.continuous⟩ : C(X, X)) hS).hom :=
  funext fun x => setMap_setMap i (ContinuousMap.id X) (⟨e, e.continuous⟩ : C(X, X))
    (mapsTo_id_of_subset hST) (fun x hx => (he x).1 hx) x

/-- If a homeomorphism takes `T` onto `T'` and is an isomorphism `S → T'` on homology, then `S → T`
is an isomorphism. -/
theorem InclIso.of_twist (hST : S ⊆ T) (e : X ≃ₜ X) (he : ∀ x, x ∈ T ↔ e x ∈ T')
    (hS : Set.MapsTo (⟨e, e.continuous⟩ : C(X, X)) S T')
    (b : Function.Bijective (setMap i (⟨e, e.continuous⟩ : C(X, X)) hS).hom) : InclIso i S T :=
  ⟨hST, (Function.Bijective.of_comp_iff' (bijective_setMap_homeo i e he) _).1
    ((congrArg Function.Bijective (twist_comp hST e he hS)).mpr b)⟩

/-- The converse. -/
theorem InclIso.twist (h : InclIso i S T) (e : X ≃ₜ X) (he : ∀ x, x ∈ T ↔ e x ∈ T')
    (hS : Set.MapsTo (⟨e, e.continuous⟩ : C(X, X)) S T') :
    Function.Bijective (setMap i (⟨e, e.continuous⟩ : C(X, X)) hS).hom :=
  (congrArg Function.Bijective (twist_comp h.1 e he hS)).mp
    ((bijective_setMap_homeo i e he).comp h.2)

end Twist

/-! ## 2. A ball times a closed set -/

section Ball

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Type} [MetricSpace Y]

/-- The factor by which the push moves away from `b`. -/
def pushFactor (b : F) (ρ : ℝ) (B : Set Y) (t : ℝ) (p : F × Y) : ℝ :=
  1 + t * (ρ / (‖p.1 - b‖ + Metric.infDist p.2 B))

/-- Push away from `b` in the first coordinate. -/
def push (b : F) (ρ : ℝ) (B : Set Y) (t : ℝ) (p : F × Y) : F × Y :=
  (b + pushFactor b ρ B t p • (p.1 - b), p.2)

variable {b : F} {ρ : ℝ} {B : Set Y}

omit [NormedSpace ℝ F] in
theorem push_denominator_pos (hB : IsClosed B) (hne : B.Nonempty) {p : F × Y}
    (hp : p ∈ (({b} : Set F) ×ˢ B)ᶜ) : 0 < ‖p.1 - b‖ + Metric.infDist p.2 B := by
  by_cases h : p.1 = b
  · have h' : p.2 ∉ B := fun h' => hp ⟨h, h'⟩
    exact add_pos_of_nonneg_of_pos (norm_nonneg _) ((hB.notMem_iff_infDist_pos hne).1 h')
  · exact add_pos_of_pos_of_nonneg (norm_pos_iff.2 (sub_ne_zero.2 h)) Metric.infDist_nonneg

omit [NormedSpace ℝ F] in
theorem one_le_pushFactor (hρ : 0 < ρ) (hB : IsClosed B) (hne : B.Nonempty) {p : F × Y}
    (hp : p ∈ (({b} : Set F) ×ˢ B)ᶜ) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ pushFactor b ρ B t p :=
  le_add_of_nonneg_right (mul_nonneg ht (div_pos hρ (push_denominator_pos hB hne hp)).le)

theorem norm_push_sub {t : ℝ} {p : F × Y} (h : 1 ≤ pushFactor b ρ B t p) :
    ‖(push b ρ B t p).1 - b‖ = pushFactor b ρ B t p * ‖p.1 - b‖ := by
  show ‖b + pushFactor b ρ B t p • (p.1 - b) - b‖ = _
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (zero_le_one.trans h)]

theorem push_zero (p : F × Y) : push b ρ B 0 p = p := by
  refine Prod.ext ?_ rfl
  show b + (1 + 0 * (ρ / (‖p.1 - b‖ + Metric.infDist p.2 B))) • (p.1 - b) = p.1
  rw [zero_mul, add_zero, one_smul, add_sub_cancel]

omit [NormedSpace ℝ F] [MetricSpace Y] in
theorem compl_ball_prod_subset (hρ : 0 < ρ) :
    ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × Y)) ⊆ (({b} : Set F) ×ˢ B)ᶜ :=
  Set.compl_subset_compl.2 (Set.prod_mono
    (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self hρ.le)) (Set.Subset.refl B))

theorem push_mem_compl_ball (hρ : 0 < ρ) (hB : IsClosed B) (hne : B.Nonempty) {p : F × Y}
    (hp : p ∈ ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × Y))) {t : ℝ} (ht : 0 ≤ t) :
    push b ρ B t p ∈ ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × Y)) := by
  rintro ⟨h₁, h₂⟩
  have hc := one_le_pushFactor hρ hB hne (compl_ball_prod_subset hρ hp) ht
  refine hp ⟨mem_closedBall_iff_norm.2 ?_, h₂⟩
  have h := mem_closedBall_iff_norm.1 h₁
  rw [norm_push_sub hc] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) hc).trans h

theorem push_mem_compl_point (hρ : 0 < ρ) (hB : IsClosed B) (hne : B.Nonempty) {p : F × Y}
    (hp : p ∈ (({b} : Set F) ×ˢ B)ᶜ) {t : ℝ} (ht : 0 ≤ t) :
    push b ρ B t p ∈ (({b} : Set F) ×ˢ B)ᶜ := by
  rintro ⟨h₁, h₂⟩
  have hc := one_le_pushFactor hρ hB hne hp ht
  have h := norm_push_sub hc
  rw [show (push b ρ B t p).1 = b from h₁, sub_self, norm_zero] at h
  rcases mul_eq_zero.1 h.symm with h' | h'
  · rw [h'] at hc
    exact absurd hc (by norm_num)
  · exact hp ⟨sub_eq_zero.1 (norm_eq_zero.1 h'), h₂⟩

theorem push_one_mem (hρ : 0 < ρ) {p : F × Y} (hp : p ∈ (({b} : Set F) ×ˢ B)ᶜ) :
    push b ρ B 1 p ∈ ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × Y)) := by
  rintro ⟨h₁, h₂⟩
  have hn : 0 < ‖p.1 - b‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hp ⟨h, h₂⟩)
  have e : pushFactor b ρ B 1 p = 1 + ρ / ‖p.1 - b‖ := by
    unfold pushFactor
    rw [Metric.infDist_zero_of_mem (show p.2 ∈ B from h₂), add_zero, one_mul]
  have hc : 1 ≤ pushFactor b ρ B 1 p := by
    rw [e]
    exact le_add_of_nonneg_right (div_pos hρ hn).le
  have h := mem_closedBall_iff_norm.1 h₁
  rw [norm_push_sub hc, e, add_mul, one_mul, div_mul_cancel₀ _ hn.ne'] at h
  linarith

theorem continuous_push (hB : IsClosed B) (hne : B.Nonempty) {S : Set (F × Y)}
    (hS : S ⊆ (({b} : Set F) ×ˢ B)ᶜ) :
    Continuous fun q : I × S => push b ρ B (q.1 : ℝ) (q.2 : F × Y) := by
  have c₁ : Continuous fun q : I × S => (q.1 : ℝ) := continuous_subtypeVal.comp continuous_fst
  have c₂ : Continuous fun q : I × S => (q.2 : F × Y) :=
    continuous_subtypeVal.comp continuous_snd
  have c₃ : Continuous fun q : I × S => (q.2 : F × Y).1 - b :=
    (continuous_fst.comp c₂).sub continuous_const
  have c₄ : Continuous fun q : I × S => Metric.infDist (q.2 : F × Y).2 B :=
    (Metric.continuous_infDist_pt B).comp (continuous_snd.comp c₂)
  have c₅ : Continuous fun q : I × S =>
      ρ / (‖(q.2 : F × Y).1 - b‖ + Metric.infDist (q.2 : F × Y).2 B) :=
    continuous_const.div (c₃.norm.add c₄) fun q =>
      (push_denominator_pos hB hne (hS q.2.2)).ne'
  exact (continuous_const.add ((continuous_const.add (c₁.mul c₅)).smul c₃)).prodMk
    (continuous_snd.comp c₂)

/-- **A ball and its centre.**  For `B` closed and not empty, the inclusion of the complement of
`D × B` in the complement of `{b} × B` is an isomorphism on homology. -/
theorem inclIso_compl_ball_prod (i : ℕ) (hρ : 0 < ρ) (hB : IsClosed B) (hne : B.Nonempty) :
    InclIso i ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × Y)) (({b} : Set F) ×ˢ B)ᶜ := by
  have hsub : ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × Y)) ⊆ (({b} : Set F) ×ˢ B)ᶜ :=
    compl_ball_prod_subset hρ
  have hι : Continuous fun p : ↥((({b} : Set F) ×ˢ B)ᶜ) => ((1 : I), p) :=
    continuous_const.prodMk continuous_id
  let g : C(↥((({b} : Set F) ×ˢ B)ᶜ), ↥((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × Y))) :=
    ⟨fun p => ⟨push b ρ B ((1 : I) : ℝ) p, push_one_mem hρ p.2⟩,
      ((continuous_push hB hne (Set.Subset.refl _)).comp hι).subtype_mk _⟩
  have h₁ : (ContinuousMap.id ↥((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × Y))).Homotopic
      (g.comp (restrictMap (ContinuousMap.id (F × Y)) (mapsTo_id_of_subset hsub))) :=
    Nonempty.intro {
      toFun := fun q => ⟨push b ρ B (q.1 : ℝ) (q.2 : F × Y),
        push_mem_compl_ball hρ hB hne q.2.2 q.1.2.1⟩
      continuous_toFun := (continuous_push hB hne hsub).subtype_mk _
      map_zero_left := fun p => Subtype.ext (push_zero (p : F × Y))
      map_one_left := fun _ => rfl }
  have h₂ : (ContinuousMap.id ↥((({b} : Set F) ×ˢ B)ᶜ)).Homotopic
      ((restrictMap (ContinuousMap.id (F × Y)) (mapsTo_id_of_subset hsub)).comp g) :=
    Nonempty.intro {
      toFun := fun q => ⟨push b ρ B (q.1 : ℝ) (q.2 : F × Y),
        push_mem_compl_point hρ hB hne q.2.2 q.1.2.1⟩
      continuous_toFun := (continuous_push hB hne (Set.Subset.refl _)).subtype_mk _
      map_zero_left := fun p => Subtype.ext (push_zero (p : F × Y))
      map_one_left := fun _ => rfl }
  exact InclIso.of_isIso (h := hsub) (isIso_setMap i (ContinuousMap.id (F × Y))
    (mapsTo_id_of_subset hsub) g h₁.symm h₂.symm)

end Ball

/-! ## 3. The shear -/

section Shear

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `(x, y) ↦ (x - (y - b), y)`. -/
def slideHomeo (b : F) : F × F ≃ₜ F × F where
  toFun p := (p.1 - (p.2 - b), p.2)
  invFun p := (p.1 + (p.2 - b), p.2)
  left_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  right_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  continuous_toFun := (continuous_fst.sub (continuous_snd.sub continuous_const)).prodMk
    continuous_snd
  continuous_invFun := (continuous_fst.add (continuous_snd.sub continuous_const)).prodMk
    continuous_snd

/-- `(x, y) ↦ (x, y - ψ x + b)`. -/
def shearHomeo (b : F) (ψ : C(F, F)) : F × F ≃ₜ F × F where
  toFun p := (p.1, p.2 - ψ p.1 + b)
  invFun p := (p.1, p.2 - b + ψ p.1)
  left_inv p := Prod.ext rfl (by
    show p.2 - ψ p.1 + b - b + ψ p.1 = p.2
    rw [add_sub_cancel_right, sub_add_cancel])
  right_inv p := Prod.ext rfl (by
    show p.2 - b + ψ p.1 - ψ p.1 + b = p.2
    rw [add_sub_cancel_right, sub_add_cancel])
  continuous_toFun := continuous_fst.prodMk
    ((continuous_snd.sub (ψ.continuous.comp continuous_fst)).add continuous_const)
  continuous_invFun := continuous_fst.prodMk
    ((continuous_snd.sub continuous_const).add (ψ.continuous.comp continuous_fst))

/-- The diagonal over `B`. -/
def diagonalOver (B : Set F) : Set (F × F) := {p | p.1 = p.2 ∧ p.2 ∈ B}

variable {B : Set F} {b : F} {ρ : ℝ}

/-- Step 2: the complement of `D × B` and the complement of the diagonal over `B`. -/
theorem inclIso_compl_diagonal (i : ℕ) (hρ : 0 < ρ) (hB : IsClosed B) (hb : b ∈ B)
    (hBD : B ⊆ Metric.closedBall b ρ) :
    InclIso i ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × F)) (diagonalOver B)ᶜ := by
  have hsub : ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × F)) ⊆ (diagonalOver B)ᶜ := by
    rintro p hp ⟨h₁, h₂⟩
    refine hp ⟨?_, h₂⟩
    rw [h₁]
    exact hBD h₂
  have he : ∀ p : F × F, p ∈ (diagonalOver B)ᶜ ↔ slideHomeo b p ∈ (({b} : Set F) ×ˢ B)ᶜ := by
    intro p
    refine not_congr ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    · show p.1 - (p.2 - b) = b
      rw [h.1, sub_sub_cancel]
    · have h' : p.1 - (p.2 - b) = b := h.1
      have h'' : p.1 = b + (p.2 - b) := sub_eq_iff_eq_add.1 h'
      exact h''.trans (add_sub_cancel b p.2)
  -- the slide keeps the complement of `D × B` in the complement of `{b} × B`
  have hm : ∀ t : I, ∀ p ∈ ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × F)),
      (p.1 - (t : ℝ) • (p.2 - b), p.2) ∈ (({b} : Set F) ×ˢ B)ᶜ := by
    rintro t p hp ⟨h₁, h₂⟩
    refine hp ⟨mem_closedBall_iff_norm.2 ?_, h₂⟩
    have h₃ : p.1 - (t : ℝ) • (p.2 - b) = b := h₁
    have h₄ : p.1 - b = (t : ℝ) • (p.2 - b) := by
      rw [sub_eq_iff_eq_add.1 h₃, add_sub_cancel_left]
    have h₅ : ‖p.2 - b‖ ≤ ρ := mem_closedBall_iff_norm.1 (hBD h₂)
    rw [h₄, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans h₅
  have hS : Set.MapsTo (⟨slideHomeo b, (slideHomeo b).continuous⟩ : C(F × F, F × F))
      ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × F)) (({b} : Set F) ×ˢ B)ᶜ :=
    fun p hp => (he p).1 (hsub hp)
  refine InclIso.of_twist hsub (slideHomeo b) he hS ?_
  have R := inclIso_compl_ball_prod (b := b) (Y := F) i hρ hB ⟨b, hb⟩
  have e : setMap i (ContinuousMap.id (F × F)) (mapsTo_id_of_subset R.1)
      = setMap i (⟨slideHomeo b, (slideHomeo b).continuous⟩ : C(F × F, F × F)) hS := by
    refine setMap_eq_of_homotopy i _ _
      (fun q : I × (F × F) => (q.2.1 - (q.1 : ℝ) • (q.2.2 - b), q.2.2)) ?_ ?_ ?_ hm
    · have c₁ : Continuous fun q : I × (F × F) => (q.1 : ℝ) :=
        continuous_subtypeVal.comp continuous_fst
      have c₂ : Continuous fun q : I × (F × F) => q.2.1 := continuous_fst.comp continuous_snd
      have c₃ : Continuous fun q : I × (F × F) => q.2.2 := continuous_snd.comp continuous_snd
      exact (c₂.sub (c₁.smul (c₃.sub continuous_const))).prodMk c₃
    · intro p
      refine Prod.ext ?_ rfl
      show p.1 - (0 : ℝ) • (p.2 - b) = p.1
      rw [zero_smul, sub_zero]
    · intro p
      refine Prod.ext ?_ rfl
      show p.1 - (1 : ℝ) • (p.2 - b) = p.1 - (p.2 - b)
      rw [one_smul]
  rw [← e]
  exact R.2

variable [FiniteDimensional ℝ F]

/-- A contraction of `B`, extended to all of `F`. -/
theorem exists_extended_contraction (hB : IsCompact B) [ContractibleSpace B] (hb : b ∈ B) :
    ∃ Φ : C(I × F, F), (∀ x ∈ B, Φ (0, x) = x) ∧ (∀ x ∈ B, Φ (1, x) = b) ∧
      ∀ t, ∀ x ∈ B, Φ (t, x) ∈ B := by
  haveI : CompactSpace B := isCompact_iff_compactSpace.1 hB
  haveI : TietzeExtension.{0, 0} F := TietzeExtension.of_tvs ℝ
  obtain ⟨y, hy⟩ := (contractible_iff_id_nullhomotopic B).1 inferInstance
  have h₁ : (ContinuousMap.const B (⟨b, hb⟩ : B)).Homotopic (ContinuousMap.const B y) :=
    hy.comp (ContinuousMap.Homotopic.refl (ContinuousMap.const B (⟨b, hb⟩ : B)))
  obtain ⟨c⟩ := hy.trans h₁.symm
  have he : IsClosedEmbedding fun p : I × B => (p.1, (p.2 : F)) := by
    refine Continuous.isClosedEmbedding
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)) ?_
    intro p q h
    exact Prod.ext ((Prod.ext_iff.1 h).1) (Subtype.ext ((Prod.ext_iff.1 h).2))
  obtain ⟨Φ, hΦ⟩ := ContinuousMap.exists_extension he
    (⟨fun p => (c p : F), continuous_subtypeVal.comp (map_continuous c)⟩ : C(I × B, F))
  have h : ∀ (t : I) (x : F) (hx : x ∈ B), Φ (t, x) = c (t, ⟨x, hx⟩) := fun t x hx =>
    congrArg (fun g : C(I × B, F) => g (t, ⟨x, hx⟩)) hΦ
  refine ⟨Φ, fun x hx => ?_, fun x hx => ?_, fun t x hx => ?_⟩
  · exact (h 0 x hx).trans (congrArg Subtype.val (c.apply_zero ⟨x, hx⟩))
  · exact (h 1 x hx).trans (congrArg Subtype.val (c.apply_one ⟨x, hx⟩))
  · rw [h t x hx]
    exact (c (t, ⟨x, hx⟩)).2

/-- Step 3: the complement of `D × B` and the complement of `B × {b}`. -/
theorem inclIso_compl_shear (i : ℕ) (hρ : 0 < ρ) (hB : IsCompact B) [ContractibleSpace B]
    (hb : b ∈ B) (hBD : B ⊆ Metric.closedBall b ρ) :
    InclIso i ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × F)) (B ×ˢ ({b} : Set F))ᶜ := by
  obtain ⟨Φ, h₀, h₁, hΦ⟩ := exists_extended_contraction hB hb
  let ψ : I → C(F, F) := fun t =>
    ⟨fun x => Φ (t, x), Φ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hsub : ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × F)) ⊆ (B ×ˢ ({b} : Set F))ᶜ := by
    rintro p hp ⟨h, h'⟩
    refine hp ⟨hBD h, ?_⟩
    rw [show p.2 = b from h']
    exact hb
  -- the second coordinate of a point that is sheared to `b`
  have hval : ∀ (t : I) (p : F × F), p.2 - Φ (t, p.1) + b = b → p.2 = Φ (t, p.1) :=
    fun t p h => sub_eq_zero.1 (add_eq_right.1 h)
  have hm : ∀ t : I, ∀ p ∈ ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × F)),
      (p.1, p.2 - Φ (t, p.1) + b) ∈ (B ×ˢ ({b} : Set F))ᶜ := by
    rintro t p hp ⟨h, h'⟩
    refine hp ⟨hBD h, ?_⟩
    rw [hval t p h']
    exact hΦ t _ h
  have he₀ : ∀ p : F × F, p ∈ (diagonalOver B)ᶜ ↔
      shearHomeo b (ψ 0) p ∈ (B ×ˢ ({b} : Set F))ᶜ := by
    intro p
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · have hp : p.1 ∈ B := by
        rw [h.1]
        exact h.2
      refine ⟨hp, ?_⟩
      show p.2 - Φ (0, p.1) + b = b
      rw [h₀ _ hp, h.1, sub_self, zero_add]
    · have hp : p.1 ∈ B := h.1
      have h₂ : p.2 = p.1 := (hval 0 p h.2).trans (h₀ _ hp)
      refine ⟨h₂.symm, ?_⟩
      rw [h₂]
      exact hp
  have he₁ : ∀ p : F × F, p ∈ (B ×ˢ ({b} : Set F))ᶜ ↔
      shearHomeo b (ψ 1) p ∈ (B ×ˢ ({b} : Set F))ᶜ := by
    intro p
    refine not_congr ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
    · show p.2 - Φ (1, p.1) + b = b
      rw [h₁ _ h.1, show p.2 = b from h.2, sub_self, zero_add]
    · exact (hval 1 p h.2).trans (h₁ _ h.1)
  have hS₀ : Set.MapsTo (⟨shearHomeo b (ψ 0), (shearHomeo b (ψ 0)).continuous⟩ :
      C(F × F, F × F)) ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × F)) (B ×ˢ ({b} : Set F))ᶜ :=
    fun p hp => hm 0 p hp
  have hS₁ : Set.MapsTo (⟨shearHomeo b (ψ 1), (shearHomeo b (ψ 1)).continuous⟩ :
      C(F × F, F × F)) ((Metric.closedBall b ρ ×ˢ B)ᶜ : Set (F × F)) (B ×ˢ ({b} : Set F))ᶜ :=
    fun p hp => hm 1 p hp
  have e : setMap i (⟨shearHomeo b (ψ 0), (shearHomeo b (ψ 0)).continuous⟩ :
      C(F × F, F × F)) hS₀ = setMap i (⟨shearHomeo b (ψ 1), (shearHomeo b (ψ 1)).continuous⟩ :
      C(F × F, F × F)) hS₁ := by
    refine setMap_eq_of_homotopy i _ _
      (fun q : I × (F × F) => (q.2.1, q.2.2 - Φ (q.1, q.2.1) + b)) ?_ (fun _ => rfl)
      (fun _ => rfl) hm
    have c₁ : Continuous fun q : I × (F × F) => q.2.1 := continuous_fst.comp continuous_snd
    have c₂ : Continuous fun q : I × (F × F) => q.2.2 := continuous_snd.comp continuous_snd
    exact c₁.prodMk ((c₂.sub (Φ.continuous.comp (continuous_fst.prodMk c₁))).add
      continuous_const)
  refine InclIso.of_twist hsub (shearHomeo b (ψ 1)) he₁ hS₁ ?_
  rw [← e]
  exact (inclIso_compl_diagonal i hρ hB.isClosed hb hBD).twist (shearHomeo b (ψ 0)) he₀ hS₀

/-- **The complement of a compact contractible set, doubled.**  For `B ⊆ F` compact and contractible
and `b ∈ B`, the inclusion `F × F ∖ B × {b} → F × F ∖ {(b, b)}` is an isomorphism on homology. -/
theorem inclIso_compl_prod_singleton (i : ℕ) (hB : IsCompact B) [ContractibleSpace B]
    (hb : b ∈ B) :
    InclIso i ((B ×ˢ ({b} : Set F))ᶜ : Set (F × F)) (({b} : Set F) ×ˢ ({b} : Set F))ᶜ := by
  obtain ⟨ρ, hρ, hball⟩ := hB.isBounded.subset_ball_lt 0 b
  have hBD : B ⊆ Metric.closedBall b ρ := hball.trans Metric.ball_subset_closedBall
  refine InclIso.of_chain (S₁ := (Metric.closedBall b ρ ×ˢ B)ᶜ)
    (S₂ := (Metric.closedBall b ρ ×ˢ ({b} : Set F))ᶜ) ?_ ?_ ?_
    (inclIso_compl_shear i hρ hB hb hBD)
    (inclIso_compl_ball_prod i hρ isClosed_singleton (Set.singleton_nonempty b))
  · exact Set.compl_subset_compl.2 (Set.prod_mono (Set.Subset.refl _)
      (Set.singleton_subset_iff.2 hb))
  · exact Set.compl_subset_compl.2 (Set.prod_mono hBD (Set.Subset.refl _))
  · exact Set.compl_subset_compl.2 (Set.prod_mono (Set.singleton_subset_iff.2 hb)
      (Set.Subset.refl _))

end Shear

end

end AsphericalHopfQuestion.Aspherical
