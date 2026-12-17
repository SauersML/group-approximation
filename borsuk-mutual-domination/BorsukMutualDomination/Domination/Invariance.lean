/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.Detect
public import BorsukMutualDomination.Construction.Filling
public import BorsukMutualDomination.Construction.Group

/-!
# Homotopy equivalent complexes of presentations have isomorphic groups

`mulEquiv_of_homotopyEquiv`: if `PC P.rel` and `PC P'.rel` are homotopy equivalent, then the groups
of `P` and `P'` are isomorphic.  The proof does not compute a fundamental group.  It uses maps to
the space `Cls Q` of the file `Detect`, which is covered by the contractible space `StepFun Q` with
group `Q`.

* `Mono F φ f`: the map `F` from the complex of `P` to `Cls Q` takes the loop of each letter `s` to
  a loop that lifts to a path from `f` to `φ s • f`.  Every map has such a homomorphism `φ`
  (`exists_mono`).  It does not change under homotopy (`mono_of_homotopic`), and two of them for the
  same map differ by an inner automorphism (`mono_unique`).
* `homotopic_of_mono`: two maps with the same `φ` and the same `f` are homotopic.  The reason is
  that two discs in `Cls Q` with the same boundary are homotopic (`homotopic_disc`): lift both, and
  join the lifts by `cut s f g`, which is constant where `f = g`.
* `pushCls ψ f`: a homomorphism `ψ : Q' → Q` gives a map `Cls Q' → Cls Q` through any given point.

So a homotopy equivalence gives homomorphisms `φ` and `ψ` between the groups for which `ψ ∘ φ` and
`φ ∘ ψ` are inner automorphisms.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

open Topology MeasureTheory Construction Construction.Detect
open scoped unitInterval ContinuousMap ENNReal NNReal

noncomputable section

namespace Invariance

/-! ## Cutting is continuous in all variables -/

theorem continuous_cut_all {Q : Type*} :
    Continuous fun p : I × (StepFun Q × StepFun Q) ↦ cut (p.1 : ℝ) p.2.1 p.2.2 := by
  refine LipschitzWith.continuous (K := 3) fun p q ↦ ?_
  have h1 : edist p.2.1 q.2.1 ≤ edist p q := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : edist p.2.2 q.2.2 ≤ edist p q := (le_max_right _ _).trans (le_max_right _ _)
  have h3 : edist (p.1 : ℝ) (q.1 : ℝ) ≤ edist p q := le_max_left (edist p.1 q.1) _
  calc edist (cut (p.1 : ℝ) p.2.1 p.2.2) (cut (q.1 : ℝ) q.2.1 q.2.2)
      ≤ edist p.2.1 q.2.1 + edist p.2.2 q.2.2 + edist (p.1 : ℝ) (q.1 : ℝ) :=
        edist_cut_le _ _ _ _ _ _
    _ ≤ edist p q + edist p q + edist p q := add_le_add (add_le_add h1 h2) h3
    _ = ((3 : ℝ≥0) : ℝ≥0∞) * edist p q := by
      rw [ENNReal.coe_ofNat]
      ring

theorem cut_self {Q : Type*} (t : ℝ) (f : StepFun Q) : cut t f f = f := by
  funext x
  rcases lt_or_ge (x : ℝ) t with h | h
  · exact cut_of_lt f f h
  · exact cut_of_le f f h

/-! ## Lifts -/

section Lifting

variable {Q : Type*} [Group Q]

theorem lift_unique {g g' : I → StepFun Q} (hg : Continuous g) (hg' : Continuous g')
    (h : ∀ t, proj (g t) = proj (g' t)) (h0 : g 0 = g' 0) (t : I) : g t = g' t :=
  congrFun (isCoveringMap_proj.eq_of_comp_eq hg hg' (funext h) 0 h0) t

theorem smul_free {q q' : Q} {f : StepFun Q} (h : q • f = q' • f) : q = q' := by
  have h1 : q * f ⟨0, le_rfl, one_pos⟩ = q' * f ⟨0, le_rfl, one_pos⟩ :=
    congrArg (fun f : StepFun Q ↦ f ⟨0, le_rfl, one_pos⟩) h
  exact mul_right_cancel h1

theorem exists_smul_of_proj {f f' : StepFun Q} (h : proj f = proj f') : ∃ c : Q, c • f = f' := by
  have h1 : f' ∈ MulAction.orbit Q f :=
    isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.mp h.symm
  exact MulAction.mem_orbit_iff.mp h1

/-- A path of loops at `y`, read as a square with two constant sides, is lifted to a square with two
constant sides. -/
theorem exists_lift_disc {y : Cls Q} {p q : Path y y} (P : Path p q) {f : StepFun Q}
    (hf : proj f = y) : ∃ K : C(I × I, StepFun Q), (∀ t u, proj (K (t, u)) = P u t) ∧
      (∀ t, proj (K (t, 0)) = p t) ∧ (∀ t, proj (K (t, 1)) = q t) ∧ (∀ u, K (0, u) = f) ∧
        ∀ u, K (1, u) = K (1, 0) := by
  let H : C(I × I, Cls Q) :=
    ⟨fun x ↦ P x.2 x.1, (continuous_uncurry_path P.continuous).comp continuous_swap⟩
  have H0 : ∀ u, H (0, u) = proj (ContinuousMap.const I f u) := fun u ↦
    (P u).source.trans hf.symm
  let K : C(I × I, StepFun Q) := isCoveringMap_proj.liftHomotopy H (ContinuousMap.const I f) H0
  have h1 : ∀ t u, proj (K (t, u)) = P u t := fun t u ↦
    congrFun (isCoveringMap_proj.liftHomotopy_lifts H (ContinuousMap.const I f) H0) (t, u)
  refine ⟨K, h1, fun t ↦ ?_, fun t ↦ ?_, fun u ↦
    isCoveringMap_proj.liftHomotopy_zero H (ContinuousMap.const I f) H0 u, fun u ↦ ?_⟩
  · rw [h1, P.source]
  · rw [h1, P.target]
  · refine lift_unique (g := fun u ↦ K (1, u)) (g' := fun _ ↦ K (1, 0))
      (K.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const (fun u ↦ ?_)
      rfl u
    exact (h1 1 u).trans ((P u).target.trans ((P 0).target.symm.trans (h1 1 0).symm))

/-- **Two discs in `Cls Q` with the same boundary are homotopic.** -/
theorem homotopic_disc {y : Cls Q} {p q : Path y y} (P P' : Path p q) {f : StepFun Q}
    (hf : proj f = y) : P.Homotopic P' := by
  obtain ⟨K, h1, h2, h3, h4, h5⟩ := exists_lift_disc P hf
  obtain ⟨K', h1', h2', h3', h4', h5'⟩ := exists_lift_disc P' hf
  have e0 : ∀ t, K' (t, 0) = K (t, 0) :=
    lift_unique (g := fun t ↦ K' (t, 0)) (g' := fun t ↦ K (t, 0))
      (K'.continuous.comp (continuous_id.prodMk continuous_const))
      (K.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t ↦ (h2' t).trans (h2 t).symm) ((h4' 0).trans (h4 0).symm)
  have e1 : ∀ t, K' (t, 1) = K (t, 1) :=
    lift_unique (g := fun t ↦ K' (t, 1)) (g' := fun t ↦ K (t, 1))
      (K'.continuous.comp (continuous_id.prodMk continuous_const))
      (K.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t ↦ (h3' t).trans (h3 t).symm) ((h4' 1).trans (h4 1).symm)
  have hc : Continuous fun z : (I × I) × I ↦
      (proj (cut (z.1.1 : ℝ) (K' (z.2, z.1.2)) (K (z.2, z.1.2))) : Cls Q) := by
    have hs : Continuous fun z : (I × I) × I ↦ (z.2, z.1.2) :=
      continuous_snd.prodMk (continuous_snd.comp continuous_fst)
    exact isCoveringMap_proj.continuous.comp (continuous_cut_all.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((K'.continuous.comp hs).prodMk (K.continuous.comp hs))))
  let Φ : I × I → Path y y := fun x ↦
    { toFun := fun t ↦ proj (cut (x.1 : ℝ) (K' (t, x.2)) (K (t, x.2)))
      continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
      source' := by
        rw [h4', h4, cut_self, hf]
      target' := by
        rw [h5', h5, e0, cut_self, h2]
        exact p.target }
  have hΦ : Continuous Φ := Path.continuous_uncurry_iff.mp hc
  exact ⟨{ toFun := Φ
           continuous_toFun := hΦ
           map_zero_left := fun u ↦ Path.ext (funext fun t ↦ by
            change proj (cut ((0 : I) : ℝ) (K' (t, u)) (K (t, u))) = P u t
            rw [Set.Icc.coe_zero, cut_zero, h1])
           map_one_left := fun u ↦ Path.ext (funext fun t ↦ by
            change proj (cut ((1 : I) : ℝ) (K' (t, u)) (K (t, u))) = P' u t
            rw [Set.Icc.coe_one, cut_one, h1'])
           prop' := by
            rintro s u (rfl | rfl)
            · refine Path.ext (funext fun t ↦ ?_)
              change proj (cut (s : ℝ) (K' (t, 0)) (K (t, 0))) = P 0 t
              rw [e0, cut_self, h1]
            · refine Path.ext (funext fun t ↦ ?_)
              change proj (cut (s : ℝ) (K' (t, 1)) (K (t, 1))) = P 1 t
              rw [e1, cut_self, h1] }⟩

/-! ## Lifts of words -/

variable {S : Type*} {y : Cls Q} {g : S → Path y y} {a : S → Q} {f : StepFun Q}

theorem exists_lift_letter (h : ∀ s, ∃ Γ : Path f (a s • f), ∀ t, proj (Γ t) = g s t)
    (l : S × Bool) (c : Q) :
    ∃ Γ : Path (c • f) ((c * letterVal a l) • f), ∀ t, proj (Γ t) = letterPath g l t := by
  obtain ⟨s, b⟩ := l
  obtain ⟨Γ, hΓ⟩ := h s
  cases b
  · have e1 : c • f = (c * (a s)⁻¹) • (a s • f) := by rw [← mul_smul, inv_mul_cancel_right]
    refine ⟨((Γ.map (continuous_const_smul (c * (a s)⁻¹))).symm).cast e1 rfl, fun t ↦ ?_⟩
    change proj ((c * (a s)⁻¹) • Γ (σ t)) = g s (σ t)
    rw [proj_smul, hΓ]
  · have e1 : (c * a s) • f = c • (a s • f) := mul_smul _ _ _
    refine ⟨(Γ.map (continuous_const_smul c)).cast rfl e1, fun t ↦ ?_⟩
    change proj (c • Γ t) = g s t
    rw [proj_smul, hΓ]

/-- The loop of a word lifts to a path from `c • f` to `c * q • f`, where `q` is the value of the
word. -/
theorem exists_lift_word (hf : proj f = y)
    (h : ∀ s, ∃ Γ : Path f (a s • f), ∀ t, proj (Γ t) = g s t) (w : List (S × Bool)) (c : Q) :
    ∃ Γ : Path (c • f) ((c * (w.map (letterVal a)).prod) • f),
      ∀ t, proj (Γ t) = wordPath g w t := by
  induction w generalizing c with
  | nil =>
    exact ⟨(Path.refl (c • f)).cast rfl (by rw [List.map_nil, List.prod_nil, mul_one]),
      fun _ ↦ (proj_smul c f).trans hf⟩
  | cons l w ih =>
    obtain ⟨Γ, hΓ⟩ := exists_lift_letter h l c
    obtain ⟨Γ', hΓ'⟩ := ih (c * letterVal a l)
    refine ⟨(Γ.trans Γ').cast rfl (by rw [List.map_cons, List.prod_cons, mul_assoc]), fun t ↦ ?_⟩
    change proj ((Γ.trans Γ') t) = ((letterPath g l).trans (wordPath g w)) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hΓ _
    · exact hΓ' _

/-- If the loop of a word bounds a disc, then the value of the word is `1`. -/
theorem val_eq_one (hf : proj f = y)
    (h : ∀ s, ∃ Γ : Path f (a s • f), ∀ t, proj (Γ t) = g s t) {w : List (S × Bool)}
    (d : Path (wordPath g w) (Path.refl y)) : FreeGroup.lift a (FreeGroup.mk w) = 1 := by
  obtain ⟨Γ, hΓ⟩ := exists_lift_word hf h w 1
  obtain ⟨K, -, h2, h3, h4, h5⟩ := exists_lift_disc d hf
  have h6 : Γ 1 = K (1, 0) :=
    lift_unique (g := fun t ↦ Γ t) (g' := fun t ↦ K (t, 0)) Γ.continuous
      (K.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t ↦ (hΓ t).trans (h2 t).symm) (Γ.source.trans ((one_smul Q f).trans (h4 0).symm)) 1
  have h7 : K (1, 1) = f :=
    lift_unique (g := fun t ↦ K (t, 1)) (g' := fun _ ↦ f)
      (K.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      (fun t ↦ (h3 t).trans hf.symm) (h4 1) 1
  have h8 : (1 * (w.map (letterVal a)).prod) • f = (1 : Q) • f := calc
    (1 * (w.map (letterVal a)).prod) • f = Γ 1 := Γ.target.symm
    _ = K (1, 0) := h6
    _ = K (1, 1) := (h5 1).symm
    _ = f := h7
    _ = (1 : Q) • f := (one_smul Q f).symm
  have h9 := smul_free h8
  rw [one_mul] at h9
  exact (lift_mk_eq a w).trans h9

end Lifting

/-! ## The homomorphism of a map to `Cls Q` -/

section Monodromy

variable {P : PresData} {Q : Type*} [Group Q]

/-- The point `f` lies over the image of the base point, and the image of the loop of each letter
`s` lifts to a path from `f` to `φ s • f`. -/
def Mono (F : C(PC P.rel, Cls Q)) (φ : P.group →* Q) (f : StepFun Q) : Prop :=
  proj f = F (PC.pt P.rel) ∧
    ∀ s, ∃ Γ : Path f (φ (P.letter s) • f), ∀ t, proj (Γ t) = F (PC.loop P.rel s t)

theorem exists_mono (F : C(PC P.rel, Cls Q)) {f : StepFun Q} (hf : proj f = F (PC.pt P.rel)) :
    ∃ φ, Mono F φ f := by
  have h1 : ∀ s, ∃ (q : Q) (Γ : Path f (q • f)), ∀ t, proj (Γ t) = F (PC.loop P.rel s t) := by
    intro s
    let γ : C(I, Cls Q) := F.comp (PC.loop P.rel s).toContinuousMap
    have h0 : γ 0 = proj f := (congrArg F (PC.loop P.rel s).source).trans hf.symm
    obtain ⟨Γ, hΓ, hΓ0⟩ := isCoveringMap_proj.exists_path_lifts γ f h0
    have h2 : ∀ t, proj (Γ t) = F (PC.loop P.rel s t) := fun t ↦ congrFun hΓ t
    have h3 : proj f = proj (Γ 1) :=
      hf.trans ((congrArg F (PC.loop P.rel s).target).symm.trans (h2 1).symm)
    obtain ⟨q, hq⟩ := exists_smul_of_proj h3
    exact ⟨q, ⟨Γ, hΓ0, hq.symm⟩, h2⟩
  choose a Γ hΓ using h1
  have hrel : ∀ r, FreeGroup.lift a (FreeGroup.mk (P.rel r)) = 1 := fun r ↦
    val_eq_one (g := fun s ↦ (PC.loop P.rel s).map F.continuous) hf (fun s ↦ ⟨Γ s, hΓ s⟩)
      (PC.mapDisc F (PC.disc P.rel r))
  exact ⟨P.toGroup a hrel, hf, fun s ↦
    ⟨(Γ s).cast rfl (by rw [PresData.toGroup_letter]), fun t ↦ hΓ s t⟩⟩

/-- Homotopic maps have the same homomorphisms, for other points `f`. -/
theorem mono_of_homotopic {F F' : C(PC P.rel, Cls Q)} (hF : F.Homotopic F') {φ : P.group →* Q}
    {f : StepFun Q} (h : Mono F φ f) : ∃ f', Mono F' φ f' := by
  obtain ⟨H⟩ := hF
  obtain ⟨hf, hΓ⟩ := h
  let δ : C(I, Cls Q) := ⟨fun a ↦ H (a, PC.pt P.rel),
    (map_continuous H).comp (continuous_id.prodMk continuous_const)⟩
  have hδ : δ 0 = proj f := (H.apply_zero _).trans hf.symm
  obtain ⟨D, hD, hD0⟩ := isCoveringMap_proj.exists_path_lifts δ f hδ
  have hD' : ∀ a, proj (D a) = H (a, PC.pt P.rel) := fun a ↦ congrFun hD a
  refine ⟨D 1, (hD' 1).trans (H.apply_one _), fun s ↦ ?_⟩
  obtain ⟨Γ, h1⟩ := hΓ s
  let K : C(I × I, Cls Q) := ⟨fun x ↦ H (x.1, PC.loop P.rel s x.2),
    (map_continuous H).comp (continuous_fst.prodMk
      ((PC.loop P.rel s).continuous.comp continuous_snd))⟩
  have hK : ∀ t, K (0, t) = proj (Γ.toContinuousMap t) := fun t ↦
    (H.apply_zero _).trans (h1 t).symm
  let L : C(I × I, StepFun Q) := isCoveringMap_proj.liftHomotopy K Γ.toContinuousMap hK
  have hL : ∀ a t, proj (L (a, t)) = H (a, PC.loop P.rel s t) := fun a t ↦
    congrFun (isCoveringMap_proj.liftHomotopy_lifts K Γ.toContinuousMap hK) (a, t)
  have hL0 : ∀ t, L (0, t) = Γ t :=
    isCoveringMap_proj.liftHomotopy_zero K Γ.toContinuousMap hK
  have e0 : L (1, 0) = D 1 :=
    lift_unique (g := fun a ↦ L (a, 0)) (g' := fun a ↦ D a)
      (L.continuous.comp (continuous_id.prodMk continuous_const)) D.continuous
      (fun a ↦ (hL a 0).trans ((congrArg (fun x ↦ H (a, x)) (PC.loop P.rel s).source).trans
        (hD' a).symm)) ((hL0 0).trans (Γ.source.trans hD0.symm)) 1
  have e1 : L (1, 1) = φ (P.letter s) • D 1 :=
    lift_unique (g := fun a ↦ L (a, 1)) (g' := fun a ↦ φ (P.letter s) • D a)
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      ((continuous_const_smul (φ (P.letter s))).comp D.continuous)
      (fun a ↦ (hL a 1).trans ((congrArg (fun x ↦ H (a, x)) (PC.loop P.rel s).target).trans
        ((hD' a).symm.trans (proj_smul (φ (P.letter s)) (D a)).symm)))
      ((hL0 1).trans (Γ.target.trans (congrArg (fun x ↦ φ (P.letter s) • x) hD0.symm))) 1
  exact ⟨⟨⟨fun t ↦ L (1, t), L.continuous.comp (continuous_const.prodMk continuous_id)⟩, e0, e1⟩,
    fun t ↦ (hL 1 t).trans (H.apply_one _)⟩

/-- Two homomorphisms of one map differ by an inner automorphism. -/
theorem mono_unique {F : C(PC P.rel, Cls Q)} {φ φ' : P.group →* Q} {f f' : StepFun Q}
    (h : Mono F φ f) (h' : Mono F φ' f') : ∃ c : Q, ∀ x, φ' x = c * φ x * c⁻¹ := by
  obtain ⟨c, hc⟩ := exists_smul_of_proj (h.1.trans h'.1.symm)
  have e : φ' = (MulAut.conj c).toMonoidHom.comp φ := by
    refine PresData.hom_ext fun s ↦ ?_
    obtain ⟨Γ, h1⟩ := h.2 s
    obtain ⟨Γ', h1'⟩ := h'.2 s
    have h2 : c • Γ 1 = Γ' 1 :=
      lift_unique (g := fun t ↦ c • Γ t) (g' := fun t ↦ Γ' t)
        ((continuous_const_smul c).comp Γ.continuous) Γ'.continuous
        (fun t ↦ (proj_smul c (Γ t)).trans ((h1 t).trans (h1' t).symm))
        ((congrArg (fun x ↦ c • x) Γ.source).trans (hc.trans Γ'.source.symm)) 1
    have h3 : (c * φ (P.letter s)) • f = (φ' (P.letter s) * c) • f := calc
      (c * φ (P.letter s)) • f = c • (φ (P.letter s) • f) := mul_smul _ _ _
      _ = c • Γ 1 := congrArg (fun x ↦ c • x) Γ.target.symm
      _ = Γ' 1 := h2
      _ = φ' (P.letter s) • f' := Γ'.target
      _ = φ' (P.letter s) • (c • f) := by rw [hc]
      _ = (φ' (P.letter s) * c) • f := (mul_smul _ _ _).symm
    change φ' (P.letter s) = c * φ (P.letter s) * c⁻¹
    exact eq_mul_inv_of_mul_eq (smul_free h3).symm
  exact ⟨c, DFunLike.congr_fun e⟩

/-- Every map out of the complex is given by loops and discs at any name of the base point. -/
theorem exists_out {Y : Type*} [TopologicalSpace Y] (F : C(PC P.rel, Y)) {y : Y}
    (hy : y = F (PC.pt P.rel)) : ∃ (g : P.S → Path y y)
      (d : ∀ r, Path (wordPath g (P.rel r)) (Path.refl y)), F = PC.out g d ∧
        ∀ s t, g s t = F (PC.loop P.rel s t) := by
  subst hy
  exact ⟨_, _, PC.eq_out F, fun _ _ ↦ rfl⟩

/-- **Maps to `Cls Q` with the same homomorphism are homotopic.** -/
theorem homotopic_of_mono {F F' : C(PC P.rel, Cls Q)} {φ : P.group →* Q} {f : StepFun Q}
    (h : Mono F φ f) (h' : Mono F' φ f) : F.Homotopic F' := by
  obtain ⟨g, d, e, hg⟩ := exists_out F h.1
  obtain ⟨g', d', e', hg'⟩ := exists_out F' h'.1
  have hκ : ∀ s, (g s).Homotopic (g' s) := by
    intro s
    obtain ⟨Γ, h1⟩ := h.2 s
    obtain ⟨Γ', h1'⟩ := h'.2 s
    exact homotopic_congr ((SimplyConnectedSpace.paths_homotopic Γ Γ').map
      (⟨proj, isCoveringMap_proj.continuous⟩ : C(StepFun Q, Cls Q)))
      (fun t ↦ (hg s t).trans (h1 t).symm) fun t ↦ (hg' s t).trans (h1' t).symm
  have h2 : (PC.out g d).Homotopic (PC.out g' d') :=
    PC.homotopic_out (fun s ↦ pathOfHomotopy (hκ s).some) fun r ↦ homotopic_disc _ _ (f := f) rfl
  rw [e, e']
  exact h2

end Monodromy

/-! ## The map of a complex to the space of its own group -/

section Det

variable (P : PresData)

theorem rel_homotopic_refl (r : P.R) :
    (wordPath (gens P.letter) (P.rel r)).Homotopic (Path.refl (base P.group)) := by
  have h1 := lifts_wordPath_one P.letter (P.rel r)
  have h2 : FreeGroup.lift P.letter (FreeGroup.mk (P.rel r)) = 1 := by
    have h : FreeGroup.lift P.letter = P.proj :=
      FreeGroup.ext_hom _ _ fun _ ↦ FreeGroup.lift_apply_of
    rw [h]
    exact P.proj_rel r
  rw [h2] at h1
  exact h1.homotopic_refl

/-- The loop of each letter goes to the loop of its value in the group. -/
def det : C(PC P.rel, Cls P.group) :=
  PC.out (gens P.letter) fun r ↦ pathOfHomotopy (rel_homotopic_refl P r).some

theorem mono_det : Mono (det P) (MonoidHom.id P.group) (cst 1) :=
  ⟨rfl, fun s ↦ ⟨(step 1 (P.letter s)).cast rfl (cst_eq_smul (P.letter s)).symm, fun _ ↦ rfl⟩⟩

end Det

/-! ## The map of a homomorphism -/

section Push

variable {Q Q' : Type*} [Group Q] [Group Q'] (ψ : Q' →* Q) (f : StepFun Q)

/-- Apply `ψ` to all values and multiply by `f`. -/
def push (g : StepFun Q') : StepFun Q := fun x ↦ ψ (g x) * f x

theorem continuous_push : Continuous (push ψ f) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_edist_le fun g g' ↦ ?_)
  rw [edist_def, edist_def]
  refine measure_mono ?_
  rintro x ⟨hx, hn⟩
  exact ⟨hx, fun e ↦ hn (congrArg (fun a ↦ ψ a * f ⟨x, hx⟩) e)⟩

theorem push_smul (q : Q') (g : StepFun Q') : push ψ f (q • g) = ψ q • push ψ f g := by
  funext x
  change ψ (q * g x) * f x = ψ q * (ψ (g x) * f x)
  rw [map_mul, mul_assoc]

theorem push_one : push ψ f (cst 1) = f := by
  funext x
  change ψ 1 * f x = f x
  rw [map_one, one_mul]

/-- The map of the quotients. -/
def pushCls : C(Cls Q', Cls Q) where
  toFun := Quotient.lift (fun g ↦ proj (push ψ f g)) (by
    intro g g' h
    obtain ⟨q, hq⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    rw [← hq, push_smul, proj_smul])
  continuous_toFun :=
    (isCoveringMap_proj.continuous.comp (continuous_push ψ f)).quotient_lift _

theorem pushCls_proj (g : StepFun Q') : pushCls ψ f (proj g) = proj (push ψ f g) := rfl

theorem mono_push {P : PresData} {F : C(PC P.rel, Cls Q')} {φ : P.group →* Q'} {g : StepFun Q'}
    (h : Mono F φ g) : Mono ((pushCls ψ f).comp F) (ψ.comp φ) (push ψ f g) := by
  refine ⟨(pushCls_proj ψ f g).symm.trans (congrArg (pushCls ψ f) h.1), fun s ↦ ?_⟩
  obtain ⟨Γ, h1⟩ := h.2 s
  exact ⟨(Γ.map (continuous_push ψ f)).cast rfl (push_smul ψ f (φ (P.letter s)) g).symm,
    fun t ↦ (pushCls_proj ψ f (Γ t)).symm.trans (congrArg (pushCls ψ f) (h1 t))⟩

end Push

/-! ## The theorem -/

/-- If `G ∘ F` is homotopic to the identity, then the composition of the homomorphisms of `F` and
`G` is an inner automorphism. -/
theorem comp_conj {P P' : PresData} {F : C(PC P.rel, PC P'.rel)} {G : C(PC P'.rel, PC P.rel)}
    (hGF : (G.comp F).Homotopic (.id _)) {φ : P.group →* P'.group} {ψ : P'.group →* P.group}
    {f : StepFun P'.group} {g : StepFun P.group} (hφ : Mono ((det P').comp F) φ f)
    (hψ : Mono ((det P).comp G) ψ g) : ∃ c : P.group, ∀ x, ψ (φ x) = c * x * c⁻¹ := by
  have h0 : Mono ((pushCls ψ g).comp (det P')) ψ g := by
    have h := mono_push ψ g (mono_det P')
    rw [push_one, MonoidHom.comp_id] at h
    exact h
  have h1 : ((pushCls ψ g).comp (det P')).Homotopic ((det P).comp G) := homotopic_of_mono h0 hψ
  have h2 : (((pushCls ψ g).comp (det P')).comp F).Homotopic (((det P).comp G).comp F) :=
    h1.comp (ContinuousMap.Homotopic.refl F)
  have h3 : ((det P).comp (G.comp F)).Homotopic ((det P).comp (.id _)) :=
    (ContinuousMap.Homotopic.refl (det P)).comp hGF
  have h4 : ((pushCls ψ g).comp ((det P').comp F)).Homotopic (det P) := h2.trans h3
  obtain ⟨f', h5⟩ := mono_of_homotopic h4 (mono_push ψ g hφ)
  obtain ⟨c, hc⟩ := mono_unique (mono_det P) h5
  exact ⟨c, hc⟩

end Invariance

open Invariance in
/-- **Presentations with homotopy equivalent complexes have isomorphic groups.** -/
theorem mulEquiv_of_homotopyEquiv {P P' : PresData} (e : PC P.rel ≃ₕ PC P'.rel) :
    Nonempty (P.group ≃* P'.group) := by
  obtain ⟨f, hf⟩ := Quotient.exists_rep (((det P').comp e.toFun) (PC.pt P.rel))
  obtain ⟨g, hg⟩ := Quotient.exists_rep (((det P).comp e.invFun) (PC.pt P'.rel))
  obtain ⟨φ, hφ⟩ := exists_mono ((det P').comp e.toFun) (f := f) hf
  obtain ⟨ψ, hψ⟩ := exists_mono ((det P).comp e.invFun) (f := g) hg
  obtain ⟨c, hc⟩ := comp_conj e.left_inv hφ hψ
  obtain ⟨c', hc'⟩ := comp_conj e.right_inv hψ hφ
  refine ⟨MulEquiv.ofBijective φ ⟨(injective_iff_map_eq_one φ).mpr fun x hx ↦ ?_, fun y ↦
    ⟨ψ (c'⁻¹ * y * c'), ?_⟩⟩⟩
  · have h1 := hc x
    rw [hx, map_one] at h1
    exact conj_eq_one_iff.mp h1.symm
  · rw [hc']
    group

end

end BorsukMutualDomination
