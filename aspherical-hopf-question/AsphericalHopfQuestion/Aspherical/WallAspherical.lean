/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.LoopHomology
public import AsphericalHopfQuestion.Aspherical.WallTransport

/-!
# Gluing aspherical spaces along a wall

`asphericalOverWall`: if a wall and its complement are aspherical, and loops of the complement
inject into the space and loops of the wall into the complement, then the space is aspherical.

Let `q : E → X` be a covering in which all loops contract.  Over the complement of the wall, `E` is a
covering in which all loops contract, because loops inject.  So this part has no homology in positive
degrees.  Over a slab `W × A` of the strip, `A` an interval, `E` can be pushed to the part over one
copy of `W` (`isZero_homology_of_deformation`: a deformation of the base lifts to a covering).  This
part is a covering of `W` in which all loops contract, again because loops inject.  So the parts of
`E` over the strip and over its two halves have no homology in positive degrees either.
Mayer-Vietoris gives `H_i(E) = 0` for `i ≥ 2`, and `H_1(E) = 0` because all loops contract.

No trees and no universal coverings are used.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open Topology CategoryTheory CategoryTheory.Limits
open scoped unitInterval
open AsphericalHopfQuestion.Construction (Homology homologyMap isIso_homologyMap_of_homotopic
  homotopic_of_eq isZero_homology_union isZero_homology_congr isIso_homologyMap_val)

noncomputable section

/-! ## Maps that are injective on loops -/

section Injective

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem InjectiveOnLoops.comp {g : C(Y, Z)} {f : C(X, Y)} (hg : InjectiveOnLoops g)
    (hf : InjectiveOnLoops f) : InjectiveOnLoops (g.comp f) :=
  fun x p h ↦ hf x p (hg (f x) (p.map f.continuous) h)

theorem InjectiveOnLoops.of_comp {g : C(Y, Z)} {f : C(X, Y)} (h : InjectiveOnLoops (g.comp f)) :
    InjectiveOnLoops f :=
  fun x p hp ↦ h x p (hp.map g)

theorem LoopsContract.of_injective {f : C(X, Y)} (hf : InjectiveOnLoops f) (h : LoopsContract Y) :
    LoopsContract X :=
  fun x p ↦ hf x p (h (f x) (p.map f.continuous))

/-- A covering is injective on loops. -/
theorem injectiveOnLoops_of_isCoveringMap {q : X → Y} (hq : IsCoveringMap q) :
    InjectiveOnLoops (⟨q, hq.continuous⟩ : C(X, Y)) :=
  fun x p h ↦ (hq.homotopicRel_iff_comp (f₀ := p.toContinuousMap)
    (f₁ := (Path.refl x).toContinuousMap) (S := {0, 1}) ⟨0, .inl rfl, p.source⟩).mpr h

/-- A loop, carried along a homotopy of maps. -/
theorem homotopic_along {f g : C(Y, X)} (H : f.Homotopy g) {y : Y} (p : Path y y) :
    ((p.map f.continuous).trans (H.evalAt y)).Homotopic
      ((H.evalAt y).trans (p.map g.continuous)) := by
  let K : C(I × I, X) := ⟨fun z ↦ H (z.1, p z.2),
    H.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩
  let a : Path ((0 : I), (0 : I)) (0, 1) := ⟨⟨fun t ↦ (0, t), by fun_prop⟩, rfl, rfl⟩
  let b : Path ((0 : I), (1 : I)) (1, 1) := ⟨⟨fun t ↦ (t, 1), by fun_prop⟩, rfl, rfl⟩
  let c : Path ((0 : I), (0 : I)) (1, 0) := ⟨⟨fun t ↦ (t, 0), by fun_prop⟩, rfl, rfl⟩
  let d : Path ((1 : I), (0 : I)) (1, 1) := ⟨⟨fun t ↦ (1, t), by fun_prop⟩, rfl, rfl⟩
  have h := (homotopic_square (a.trans b) (c.trans d)).map K
  have e0 : f y = K (0, 0) := ((H.apply_zero (p 0)).trans (congrArg f p.source)).symm
  have e1 : g y = K (1, 1) := ((H.apply_one (p 1)).trans (congrArg g p.target)).symm
  have h1 : (p.map f.continuous).trans (H.evalAt y) =
      ((a.trans b).map K.continuous).cast e0 e1 := by
    refine Path.ext (funext fun t ↦ ?_)
    rw [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · exact (H.apply_zero _).symm
    · change H (_, y) = H (_, p 1)
      rw [p.target]
      rfl
  have h2 : (H.evalAt y).trans (p.map g.continuous) =
      ((c.trans d).map K.continuous).cast e0 e1 := by
    refine Path.ext (funext fun t ↦ ?_)
    rw [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · change H (_, y) = H (_, p 0)
      rw [p.source]
      rfl
    · exact (H.apply_one _).symm
  rw [h1, h2]
  exact h

/-- Being injective on loops does not change along a homotopy. -/
theorem InjectiveOnLoops.of_homotopy {f g : C(Y, X)} (H : f.Homotopy g)
    (hg : InjectiveOnLoops g) : InjectiveOnLoops f := by
  intro y p hp
  refine hg y p (Path.Homotopic.Quotient.eq.1 ?_)
  have h := Path.Homotopic.Quotient.eq.2 (homotopic_along H p)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq.2 hp, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans] at h
  have h3 : (Path.Homotopic.Quotient.mk (H.evalAt y)).symm.trans
      ((Path.Homotopic.Quotient.mk (H.evalAt y)).trans
        (Path.Homotopic.Quotient.mk (p.map g.continuous))) =
      Path.Homotopic.Quotient.mk (p.map g.continuous) := by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  rw [← h, Path.Homotopic.Quotient.symm_trans] at h3
  rw [Path.Homotopic.Quotient.mk_refl]
  exact h3.symm

end Injective

/-! ## Parts of a covering -/

section Parts

/-- The part of a covering over the image of an embedded space `Y`, as a covering of `Y`. -/
theorem exists_covering_over {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace Y] {q : E → X} (hq : IsCoveringMap q) {j : Y → X} (hj : IsEmbedding j) :
    ∃ c : q ⁻¹' Set.range j → Y, IsCoveringMap c ∧ ∀ e, j (c e) = q e := by
  refine ⟨hj.toHomeomorph.symm ∘ (Set.range j).restrictPreimage q,
    (hq.restrictPreimage _).homeomorph_comp hj.toHomeomorph.symm, fun e ↦ ?_⟩
  exact congrArg Subtype.val
    (hj.toHomeomorph.apply_symm_apply ((Set.range j).restrictPreimage q e))

/-- Let all loops of `E` contract.  If a covering `c : A → Y` fits into a square with `q : E → X` and
a map `m : Y → X` that is injective on loops, then all loops of `A` contract. -/
theorem loopsContract_of_square {A E X Y : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace Y] (hE : LoopsContract E) {q : C(E, X)} {c : A → Y}
    (hc : IsCoveringMap c) {k : C(A, E)} {m : C(Y, X)} (hm : InjectiveOnLoops m)
    (h : ∀ a, m (c a) = q (k a)) : LoopsContract A := by
  have h1 : InjectiveOnLoops (m.comp ⟨c, hc.continuous⟩) :=
    hm.comp (injectiveOnLoops_of_isCoveringMap hc)
  have h2 : m.comp ⟨c, hc.continuous⟩ = q.comp k := ContinuousMap.ext h
  rw [h2] at h1
  exact LoopsContract.of_injective h1.of_comp hE

/-- **A deformation of the base lifts to a covering.**  If `Y` is deformed into `S`, and `S` stays
fixed, then a covering of `Y` has the homology of its part over `S`.  Stated for vanishing. -/
theorem isZero_homology_of_deformation {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
    {p : E → Y} (hp : IsCoveringMap p) (H : C(I × Y, Y)) {S : Set Y} (h0 : ∀ y, H (0, y) = y)
    (h1 : ∀ y, H (1, y) ∈ S) (hS : ∀ t, ∀ y ∈ S, H (t, y) = y) {i : ℕ}
    (h : IsZero (Homology i (p ⁻¹' S))) : IsZero (Homology i E) := by
  let K : C(I × E, Y) := ⟨fun z ↦ H (z.1, p z.2),
    H.continuous.comp (continuous_fst.prodMk (hp.continuous.comp continuous_snd))⟩
  have K0 : ∀ e, K (0, e) = p (ContinuousMap.id E e) := fun e ↦ h0 (p e)
  obtain ⟨L, L0, Lp⟩ : ∃ L : C(I × E, E), (∀ e, L (0, e) = e) ∧ ∀ z, p (L z) = H (z.1, p z.2) :=
    ⟨hp.liftHomotopy K (ContinuousMap.id E) K0, hp.liftHomotopy_zero K (ContinuousMap.id E) K0,
      fun z ↦ congrFun (hp.liftHomotopy_lifts K (ContinuousMap.id E) K0) z⟩
  have LS : ∀ t e, p e ∈ S → L (t, e) = e := fun t e he ↦
    (hp.const_of_comp (g := fun s : I ↦ L (s, e))
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s s' ↦ (Lp (s, e)).trans ((hS s _ he).trans
        ((hS s' _ he).symm.trans (Lp (s', e)).symm))) t 0).trans (L0 e)
  have L1 : ∀ e, L (1, e) ∈ p ⁻¹' S := fun e ↦ by
    change p (L (1, e)) ∈ S
    rw [Lp]
    exact h1 _
  let f : C(p ⁻¹' S, E) := ⟨Subtype.val, continuous_subtypeVal⟩
  let g : C(E, p ⁻¹' S) := ⟨fun e ↦ ⟨L (1, e), L1 e⟩,
    (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have e₁ : (g.comp f).Homotopic (ContinuousMap.id (p ⁻¹' S)) :=
    homotopic_of_eq (ContinuousMap.ext fun e ↦ Subtype.ext (LS 1 e.1 e.2))
  have H₂ : (ContinuousMap.id E).Homotopy (f.comp g) :=
    { toContinuousMap := L
      map_zero_left := L0
      map_one_left := fun _ ↦ rfl }
  haveI := isIso_homologyMap_of_homotopic i f g e₁ (ContinuousMap.Homotopic.symm ⟨H₂⟩)
  exact h.of_iso (asIso (homologyMap i f)).symm

end Parts

/-! ## Slabs of the strip -/

namespace Wall

variable {X W : Type*} [TopologicalSpace X] [TopologicalSpace W] (w : Wall X W)

/-- The points of the strip with height in `A`. -/
def slab (A : Set ℝ) : Set X := Set.range (w.strip ∘ Prod.map id (Subtype.val : A → ℝ))

theorem isEmbedding_slab (A : Set ℝ) :
    IsEmbedding (w.strip ∘ Prod.map (id : W → W) (Subtype.val : A → ℝ)) :=
  w.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

theorem mem_slab {A : Set ℝ} {x : X} : x ∈ w.slab A ↔ ∃ z : W × ℝ, z.2 ∈ A ∧ w.strip z = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(y.1, (y.2 : ℝ)), y.2.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(z.1, ⟨z.2, hz⟩), rfl⟩

theorem isOpen_slab {A : Set ℝ} (hA : IsOpen A) : IsOpen (w.slab A) := by
  have h : w.slab A = w.strip '' {z | z.2 ∈ A} := by
    ext x
    exact w.mem_slab
  rw [h]
  exact w.isOpenEmbedding.isOpenMap _ (hA.preimage continuous_snd)

/-- The copy of `W` at height `s`, as a map into `X`. -/
def copy (s : ℝ) : C(W, X) := w.stripMap.comp (level s)

/-- The copies at different heights are homotopic. -/
def copyHomotopy (s : ℝ) : (w.copy s).Homotopy (w.incl.comp w.after) where
  toFun z := w.strip (z.2, s + (z.1 : ℝ) * (1 - s))
  continuous_toFun := w.isOpenEmbedding.continuous.comp (by fun_prop)
  map_zero_left v := by
    change w.strip (v, s + ((0 : I) : ℝ) * (1 - s)) = w.strip (v, s)
    rw [coe_zero_I, zero_mul, add_zero]
  map_one_left v := by
    change w.strip (v, s + ((1 : I) : ℝ) * (1 - s)) = w.strip (v, 1)
    rw [coe_one_I, one_mul, add_sub_cancel]

end Wall

/-- The deformation of `W × A` onto `W × {s}`, for an interval `A`. -/
def flatten {W : Type*} [TopologicalSpace W] {A : Set ℝ} (hA : Convex ℝ A) {s : ℝ} (hs : s ∈ A) :
    C(I × (W × A), W × A) where
  toFun z := (z.2.1, ⟨(z.2.2 : ℝ) + (z.1 : ℝ) • (s - (z.2.2 : ℝ)),
    hA.add_smul_sub_mem z.2.2.2 hs z.1.2⟩)
  continuous_toFun := continuous_snd.fst.prodMk (Continuous.subtype_mk (by fun_prop) _)

section Slabs

variable {E X W : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace W]
  (w : Wall X W) {q : E → X}

/-- The part of the covering over the complement of the wall has no homology. -/
theorem isZero_homology_rest (hR : IsAsph w.rest) (hi : InjectiveOnLoops w.incl)
    (hq : IsCoveringMap q) (hE : LoopsContract E) (i : ℕ) :
    IsZero (Homology (i + 1) (q ⁻¹' w.rest)) :=
  hR (q ⁻¹' w.rest) (w.rest.restrictPreimage q) (hq.restrictPreimage w.rest)
    (loopsContract_of_square hE (q := ⟨q, hq.continuous⟩) (hq.restrictPreimage w.rest)
      (k := ⟨Subtype.val, continuous_subtypeVal⟩) hi fun _ ↦ rfl) i

/-- The part of the covering over a slab has no homology. -/
theorem isZero_homology_slab (hW : IsAsph W) (hm : InjectiveOnLoops (w.incl.comp w.after))
    (hq : IsCoveringMap q) (hE : LoopsContract E) {A : Set ℝ} (hA : Convex ℝ A) {s : ℝ}
    (hs : s ∈ A) (i : ℕ) : IsZero (Homology (i + 1) (q ⁻¹' w.slab A)) := by
  obtain ⟨c, hc, hcq⟩ := exists_covering_over hq (w.isEmbedding_slab A)
  have hj : IsEmbedding fun v : W ↦ ((v, ⟨s, hs⟩) : W × A) :=
    Function.LeftInverse.isEmbedding (f := Prod.fst) (fun _ ↦ rfl) continuous_fst
      (continuous_id.prodMk continuous_const)
  obtain ⟨d, hd, hdc⟩ := exists_covering_over hc hj
  refine isZero_homology_of_deformation hc (flatten hA hs)
    (S := Set.range fun v : W ↦ ((v, ⟨s, hs⟩) : W × A)) (fun y ↦ ?_) (fun y ↦ ?_) ?_ ?_
  · refine Prod.ext rfl (Subtype.ext ?_)
    change (y.2 : ℝ) + ((0 : I) : ℝ) • (s - (y.2 : ℝ)) = y.2
    rw [coe_zero_I, zero_smul, add_zero]
  · refine ⟨y.1, Prod.ext rfl (Subtype.ext ?_)⟩
    change s = (y.2 : ℝ) + ((1 : I) : ℝ) • (s - (y.2 : ℝ))
    rw [coe_one_I, one_smul, add_sub_cancel]
  · rintro t _ ⟨v, rfl⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    change s + (t : ℝ) • (s - s) = s
    rw [sub_self, smul_zero, add_zero]
  · refine hW _ d hd (loopsContract_of_square hE (q := ⟨q, hq.continuous⟩) hd
      (k := ⟨fun a ↦ a.1.1, continuous_subtypeVal.comp continuous_subtypeVal⟩)
      (m := w.copy s) (hm.of_homotopy (w.copyHomotopy s)) fun a ↦ ?_) i
    exact (congrArg (w.strip ∘ Prod.map id (Subtype.val : A → ℝ)) (hdc a)).trans (hcq a.1)

end Slabs

/-- **The wall lemma.**  If a wall and its complement are aspherical, and loops of the complement
inject into `X` and loops of the wall into the complement, then `X` is aspherical. -/
theorem asphericalOverWall : AsphericalOverWall := by
  intro X W _ _ w hW hR hi ha E _ q hq hE i
  change IsZero (Homology (i + 1) E)
  have hm : InjectiveOnLoops (w.incl.comp w.after) := hi.comp ha
  rcases i with _ | k
  · exact isZero_homology_one hE
  have hU : IsOpen (q ⁻¹' w.rest) := w.isOpen_rest.preimage hq.continuous
  have hV : ∀ {A : Set ℝ}, IsOpen A → IsOpen (q ⁻¹' w.slab A) :=
    fun hA ↦ (w.isOpen_slab hA).preimage hq.continuous
  have e1 : q ⁻¹' w.rest ∪ q ⁻¹' w.slab Set.univ = Set.univ := by
    refine Set.eq_univ_of_forall fun e ↦ ?_
    rcases w.rest_or (q e) with h | ⟨z, -, h⟩
    · exact Or.inl h
    · exact Or.inr (w.mem_slab.2 ⟨z, Set.mem_univ _, h⟩)
  have e2 : q ⁻¹' w.slab (Set.Iio 0) ∪ q ⁻¹' w.slab (Set.Ioi 0) =
      q ⁻¹' w.rest ∩ q ⁻¹' w.slab Set.univ := by
    ext e
    constructor
    · rintro (h | h)
      · obtain ⟨z, hz, h⟩ := w.mem_slab.1 h
        refine ⟨?_, w.mem_slab.2 ⟨z, Set.mem_univ _, h⟩⟩
        change q e ∈ w.rest
        rw [← h]
        exact (w.strip_mem_rest_iff z).2 (ne_of_lt hz)
      · obtain ⟨z, hz, h⟩ := w.mem_slab.1 h
        refine ⟨?_, w.mem_slab.2 ⟨z, Set.mem_univ _, h⟩⟩
        change q e ∈ w.rest
        rw [← h]
        exact (w.strip_mem_rest_iff z).2 (ne_of_gt hz)
    · rintro ⟨hr, h⟩
      obtain ⟨z, -, h⟩ := w.mem_slab.1 h
      change q e ∈ w.rest at hr
      rw [← h] at hr
      rcases lt_or_gt_of_ne ((w.strip_mem_rest_iff z).1 hr) with hz | hz
      · exact Or.inl (w.mem_slab.2 ⟨z, hz, h⟩)
      · exact Or.inr (w.mem_slab.2 ⟨z, hz, h⟩)
  haveI e3 : IsEmpty ↥(q ⁻¹' w.slab (Set.Iio 0) ∩ q ⁻¹' w.slab (Set.Ioi 0)) := by
    refine ⟨fun e ↦ ?_⟩
    obtain ⟨z, hz, h⟩ := w.mem_slab.1 e.2.1
    obtain ⟨z', hz', h'⟩ := w.mem_slab.1 e.2.2
    have h2 : z = z' := w.isOpenEmbedding.injective (h.trans h'.symm)
    subst h2
    exact lt_asymm (show z.2 < 0 from hz) (show 0 < z.2 from hz')
  have hlow : (-1 : ℝ) ∈ Set.Iio (0 : ℝ) := by norm_num
  have hhigh : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have z1 := isZero_homology_union k (hV isOpen_Iio) (hV isOpen_Ioi)
    (isZero_homology_slab w hW hm hq hE (convex_Iio 0) hlow k)
    (isZero_homology_slab w hW hm hq hE (convex_Ioi 0) hhigh k) (isZero_homology_of_empty k)
  have z2 := isZero_homology_union (k + 1) hU (hV isOpen_univ)
    (isZero_homology_rest w hR hi hq hE (k + 1))
    (isZero_homology_slab w hW hm hq hE convex_univ (Set.mem_univ 0) (k + 1))
    (isZero_homology_congr e2 z1)
  haveI := isIso_homologyMap_val (k + 1 + 1) e1
  exact z2.of_iso (asIso (homologyMap (k + 1 + 1)
    (⟨Subtype.val, continuous_subtypeVal⟩ :
      C(↥(q ⁻¹' w.rest ∪ q ⁻¹' w.slab Set.univ), E)))).symm

end

end AsphericalHopfQuestion.Aspherical
