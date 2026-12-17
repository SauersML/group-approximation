/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Inclusions
public import AsphericalHopfQuestion.Aspherical.VanKampen

/-!
# The complement of a closed set that lies in a slice

Let `A` be a closed subset of a real normed space `E`.  The complement of `A × {0}` in `E × ℝ` is
the union of two contractible open sets, `{(x, s) | x ∈ A → 0 < s}` and
`{(x, s) | x ∈ A → s < 0}`, and their intersection is `(E ∖ A) × ℝ`.

* `isPathConnected_compl_slice`: if `A ≠ E`, the complement of `A × {0}` is path connected.
* `isSimplyConnected_compl_slice`: if `E ∖ A` is path connected, it is simply connected.
* `isSimplyConnected_compl`: **if a closed set `K` lies in the common kernel of two independent
  linear functionals, and is not all of it, then its complement is simply connected.**  Nothing is
  asked of `K` otherwise, and no general position is needed.
* `desuspend`, `InclIso.of_slice`: if for `A' ⊆ A` the inclusion of the complements of `A × {0}`
  and `A' × {0}` in `E × V` is an isomorphism in degree `i + dim V`, then the inclusion
  `E ∖ A → E ∖ A'` is one in degree `i`, for `i ≥ 1`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits
open AsphericalHopfQuestion.Construction
open scoped unitInterval

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 0. The union of two simply connected open sets -/

section Union

variable {X : Type*} [TopologicalSpace X] {U V : Set X}

/-- **The union of two simply connected open sets with path connected intersection is simply
connected.** -/
theorem isSimplyConnected_union (hUo : IsOpen U) (hVo : IsOpen V) (hU : IsSimplyConnected U)
    (hV : IsSimplyConnected V) (h : IsPathConnected (U ∩ V)) : IsSimplyConnected (U ∪ V) := by
  have key : ∀ {W : Set X}, W ⊆ U ∪ V → IsSimplyConnected W →
      IsSimplyConnected ((Subtype.val : ↥(U ∪ V) → X) ⁻¹' W) := by
    intro W hW hs
    refine Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.1 ?_
    rwa [Set.image_preimage_eq_of_subset (by rwa [Subtype.range_val])]
  have h' : IsPathConnected (((Subtype.val : ↥(U ∪ V) → X) ⁻¹' U) ∩ (Subtype.val ⁻¹' V)) :=
    h.preimage_coe fun _ hx => Or.inl hx.1
  exact simplyConnectedSpace_of_union (hUo.preimage continuous_subtypeVal)
    (hVo.preimage continuous_subtypeVal) (Set.eq_univ_of_forall fun x => x.2) h'
    (key Set.subset_union_left hU) (key Set.subset_union_right hV)

end Union

/-! ## 1. The two halves -/

/-- The points `(x, s)` with `0 < ε s` whenever `x ∈ A`.  Here `ε` is `1` or `-1`. -/
def side (A : Set E) (ε : ℝ) : Set (E × ℝ) := {p | p.1 ∈ A → 0 < ε * p.2}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem side_anti {A A' : Set E} (h : A' ⊆ A) (ε : ℝ) : side A ε ⊆ side A' ε :=
  fun _ hp hx => hp (h hx)

omit [NormedSpace ℝ E] in
theorem isOpen_side {A : Set E} (hA : IsClosed A) (ε : ℝ) : IsOpen (side A ε) := by
  have h : side A ε = (Prod.fst ⁻¹' A)ᶜ ∪ {p : E × ℝ | 0 < ε * p.2} :=
    Set.ext fun _ => imp_iff_not_or
  rw [h]
  exact (hA.preimage continuous_fst).isOpen_compl.union
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd))

theorem mix_pos {a t : ℝ} (ha : 0 < a) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : 0 < (1 - t) * a + t := by
  rcases h₀.eq_or_lt with h | h
  · rw [← h, sub_zero, one_mul, add_zero]
    exact ha
  · have := mul_nonneg (sub_nonneg.2 h₁) ha.le
    linarith

/-- Move all points to the height `ε`, then contract `E`. -/
theorem contractibleSpace_side (A : Set E) {ε : ℝ} (hε : ε * ε = 1) :
    ContractibleSpace (side A ε) := by
  rw [contractible_iff_id_nullhomotopic]
  have h : ∀ x : E, (x, ε) ∈ side A ε := fun x _ => by
    show 0 < ε * ε
    rw [hε]
    exact one_pos
  have h' : ∀ (t : I) (p : side A ε),
      ((p : E × ℝ).1, (1 - (t : ℝ)) * (p : E × ℝ).2 + (t : ℝ) * ε) ∈ side A ε := by
    intro t p hx
    have e : ε * ((1 - (t : ℝ)) * (p : E × ℝ).2 + (t : ℝ) * ε)
        = (1 - (t : ℝ)) * (ε * (p : E × ℝ).2) + (t : ℝ) := by
      linear_combination (t : ℝ) * hε
    show 0 < ε * ((1 - (t : ℝ)) * (p : E × ℝ).2 + (t : ℝ) * ε)
    rw [e]
    exact mix_pos (p.2 hx) t.2.1 t.2.2
  have c₁ : Continuous fun q : I × side A ε => (q.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  have c₂ : Continuous fun q : I × side A ε => (q.2 : E × ℝ).1 :=
    continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)
  have c₃ : Continuous fun q : I × side A ε => (q.2 : E × ℝ).2 :=
    continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)
  let m : C(side A ε, side A ε) := ⟨fun p => ⟨((p : E × ℝ).1, ε), h _⟩,
    ((continuous_fst.comp continuous_subtypeVal).prodMk continuous_const).subtype_mk _⟩
  have h₁ : (ContinuousMap.id (side A ε)).Homotopic m := Nonempty.intro {
    toFun := fun q => ⟨_, h' q.1 q.2⟩
    continuous_toFun := (c₂.prodMk (((continuous_const.sub c₁).mul c₃).add
      (c₁.mul continuous_const))).subtype_mk _
    map_zero_left := fun p => Subtype.ext (Prod.ext rfl (by
      show (1 - (0 : ℝ)) * (p : E × ℝ).2 + (0 : ℝ) * ε = (p : E × ℝ).2
      ring))
    map_one_left := fun p => Subtype.ext (Prod.ext rfl (by
      show (1 - (1 : ℝ)) * (p : E × ℝ).2 + (1 : ℝ) * ε = ε
      ring)) }
  have h₂ : m.Homotopic (ContinuousMap.const _ ⟨((0 : E), ε), h 0⟩) := Nonempty.intro {
    toFun := fun q => ⟨((1 - (q.1 : ℝ)) • (q.2 : E × ℝ).1, ε), h _⟩
    continuous_toFun := (((continuous_const.sub c₁).smul c₂).prodMk
      continuous_const).subtype_mk _
    map_zero_left := fun p => Subtype.ext (Prod.ext (by
      show (1 - (0 : ℝ)) • (p : E × ℝ).1 = (p : E × ℝ).1
      rw [sub_zero, one_smul]) rfl)
    map_one_left := fun p => Subtype.ext (Prod.ext (by
      show (1 - (1 : ℝ)) • (p : E × ℝ).1 = 0
      rw [sub_self, zero_smul]) rfl) }
  exact ⟨_, h₁.trans h₂⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem side_inter (A : Set E) : side A 1 ∩ side A (-1) = Prod.fst ⁻¹' Aᶜ := by
  ext p
  constructor
  · rintro ⟨h, h'⟩ hp
    have h₁ : 0 < 1 * p.2 := h hp
    have h₂ : 0 < -1 * p.2 := h' hp
    linarith
  · exact fun hp => ⟨fun h => absurd h hp, fun h => absurd h hp⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem side_union (A : Set E) : side A 1 ∪ side A (-1) = (A ×ˢ ({0} : Set ℝ))ᶜ := by
  ext p
  constructor
  · rintro (h | h) ⟨hx, hs⟩
    · have h₁ : 0 < 1 * p.2 := h hx
      rw [show p.2 = 0 from hs, mul_zero] at h₁
      exact lt_irrefl _ h₁
    · have h₁ : 0 < -1 * p.2 := h hx
      rw [show p.2 = 0 from hs, mul_zero] at h₁
      exact lt_irrefl _ h₁
  · intro h
    by_cases hx : p.1 ∈ A
    · have hs : p.2 ≠ 0 := fun hs => h ⟨hx, hs⟩
      rcases lt_or_gt_of_ne hs with h₁ | h₁
      · refine Or.inr fun _ => ?_
        show 0 < -1 * p.2
        linarith
      · refine Or.inl fun _ => ?_
        show 0 < 1 * p.2
        linarith
    · exact Or.inl fun h' => absurd h' hx

theorem isSimplyConnected_side (A : Set E) {ε : ℝ} (hε : ε * ε = 1) :
    IsSimplyConnected (side A ε) := by
  haveI := contractibleSpace_side A hε
  exact (inferInstance : SimplyConnectedSpace (side A ε))

theorem sign_pos : (1 : ℝ) * 1 = 1 := by norm_num

theorem sign_neg : (-1 : ℝ) * -1 = 1 := by norm_num

/-! ## 2. Connected and simply connected complements -/

section Connected

variable {A : Set E}

theorem isPathConnected_compl_slice (hne : (Aᶜ).Nonempty) :
    IsPathConnected ((A ×ˢ ({0} : Set ℝ))ᶜ : Set (E × ℝ)) := by
  obtain ⟨x, hx⟩ := hne
  rw [← side_union]
  refine (isSimplyConnected_side A sign_pos).isPathConnected.union
    (isSimplyConnected_side A sign_neg).isPathConnected ⟨(x, 0), ?_⟩
  rw [side_inter]
  exact hx

theorem isSimplyConnected_compl_slice (hA : IsClosed A) (h : IsPathConnected Aᶜ) :
    IsSimplyConnected ((A ×ˢ ({0} : Set ℝ))ᶜ : Set (E × ℝ)) := by
  rw [← side_union]
  refine isSimplyConnected_union (isOpen_side hA 1) (isOpen_side hA (-1))
    (isSimplyConnected_side A sign_pos) (isSimplyConnected_side A sign_neg) ?_
  rw [side_inter, ← Set.prod_univ]
  exact h.prod isPathConnected_univ

/-- Two steps at once. -/
theorem isSimplyConnected_compl_slice_slice (hA : IsClosed A) (hne : (Aᶜ).Nonempty) :
    IsSimplyConnected (((A ×ˢ ({0} : Set ℝ)) ×ˢ ({0} : Set ℝ))ᶜ : Set ((E × ℝ) × ℝ)) :=
  isSimplyConnected_compl_slice (hA.prod isClosed_singleton) (isPathConnected_compl_slice hne)

end Connected

/-! ## 3. Sets in the common kernel of two functionals -/

section Kernel

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The common kernel of two linear functionals. -/
def commonKer (f g : V →L[ℝ] ℝ) : Submodule ℝ V where
  carrier := {x | f x = 0 ∧ g x = 0}
  add_mem' := by
    rintro a b ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    exact ⟨by rw [map_add, h₁, h₃, add_zero], by rw [map_add, h₂, h₄, add_zero]⟩
  zero_mem' := ⟨map_zero f, map_zero g⟩
  smul_mem' := by
    rintro c a ⟨h₁, h₂⟩
    exact ⟨by rw [map_smul, h₁, smul_zero], by rw [map_smul, h₂, smul_zero]⟩

theorem mem_commonKer {f g : V →L[ℝ] ℝ} {x : V} :
    x ∈ commonKer f g ↔ f x = 0 ∧ g x = 0 := Iff.rfl

/-- The coordinates given by two functionals and dual vectors. -/
def kerCoordinates (f g : V →L[ℝ] ℝ) (u v : V) (hfu : f u = 1) (hfv : f v = 0) (hgu : g u = 0)
    (hgv : g v = 1) : V ≃ₜ (commonKer f g × ℝ) × ℝ where
  toFun x := ((⟨x - f x • u - g x • v, mem_commonKer.2 ⟨by
    rw [map_sub, map_sub, map_smul, map_smul, hfu, hfv, smul_zero, sub_zero, smul_eq_mul,
      mul_one, sub_self], by
    rw [map_sub, map_sub, map_smul, map_smul, hgu, hgv, smul_zero, sub_zero, smul_eq_mul,
      mul_one, sub_self]⟩⟩, f x), g x)
  invFun p := (p.1.1 : V) + p.1.2 • u + p.2 • v
  left_inv x := by
    show x - f x • u - g x • v + f x • u + g x • v = x
    abel
  right_inv p := by
    obtain ⟨⟨⟨y, h₁, h₂⟩, s⟩, t⟩ := p
    have e₁ : f (y + s • u + t • v) = s := by
      rw [map_add, map_add, map_smul, map_smul, hfu, hfv, show f y = 0 from h₁, smul_zero,
        add_zero, zero_add, smul_eq_mul, mul_one]
    have e₂ : g (y + s • u + t • v) = t := by
      rw [map_add, map_add, map_smul, map_smul, hgu, hgv, show g y = 0 from h₂, smul_zero,
        add_zero, zero_add, smul_eq_mul, mul_one]
    refine Prod.ext (Prod.ext (Subtype.ext ?_) e₁) e₂
    show y + s • u + t • v - f (y + s • u + t • v) • u - g (y + s • u + t • v) • v = y
    rw [e₁, e₂]
    abel
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.prodMk (Continuous.subtype_mk ?_ _) f.continuous)
      g.continuous
    exact (continuous_id.sub (f.continuous.smul continuous_const)).sub
      (g.continuous.smul continuous_const)
  continuous_invFun := by
    have c₁ : Continuous fun p : (commonKer f g × ℝ) × ℝ => (p.1.1 : V) :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
    have c₂ : Continuous fun p : (commonKer f g × ℝ) × ℝ => p.1.2 :=
      continuous_snd.comp continuous_fst
    exact (c₁.add (c₂.smul continuous_const)).add (continuous_snd.smul continuous_const)

/-- **The complement of a closed set in codimension two is simply connected.** -/
theorem isSimplyConnected_compl {K : Set V} (hK : IsClosed K) (f g : V →L[ℝ] ℝ) (u v : V)
    (hfu : f u = 1) (hfv : f v = 0) (hgu : g u = 0) (hgv : g v = 1)
    (hKf : ∀ x ∈ K, f x = 0) (hKg : ∀ x ∈ K, g x = 0) {y : V} (hyf : f y = 0) (hyg : g y = 0)
    (hy : y ∉ K) : IsSimplyConnected Kᶜ := by
  let e := kerCoordinates f g u v hfu hfv hgu hgv
  let A : Set (commonKer f g) := Subtype.val ⁻¹' K
  have hA : IsClosed A := hK.preimage continuous_subtypeVal
  have h : Kᶜ = e ⁻¹' ((A ×ˢ ({0} : Set ℝ)) ×ˢ ({0} : Set ℝ))ᶜ := by
    ext x
    refine not_congr ⟨fun hx => ?_, fun hx => ?_⟩
    · refine ⟨⟨?_, hKf x hx⟩, hKg x hx⟩
      show x - f x • u - g x • v ∈ K
      rwa [hKf x hx, hKg x hx, zero_smul, zero_smul, sub_zero, sub_zero]
    · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hx
      have h₁' : x - f x • u - g x • v ∈ K := h₁
      rwa [show f x = 0 from h₂, show g x = 0 from h₃, zero_smul, zero_smul, sub_zero,
        sub_zero] at h₁'
  rw [h, e.isSimplyConnected_preimage]
  exact isSimplyConnected_compl_slice_slice hA ⟨⟨y, hyf, hyg⟩, hy⟩

end Kernel

/-! ## 4. Desuspension -/

section Desuspension

theorem isZero_homology_side (A : Set E) {ε : ℝ} (hε : ε * ε = 1) {i : ℕ} (hi : 1 ≤ i) :
    IsZero (Homology i (side A ε)) := by
  haveI := contractibleSpace_side A hε
  exact isZero_homology_of_contractible hi

omit [NormedSpace ℝ E] in
/-- The inclusion of `S` as `S × {0}` in `S × V`. -/
theorem bijective_setMap_inl (i : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Set E) : Function.Bijective (setMap i
      (⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩ : C(E, E × V)) (S := S)
      (T := Prod.fst ⁻¹' S) fun _ hx => hx).hom := by
  refine bijective_of_isIso _ (isIso_setMap i _ _ (⟨fun p => ⟨(p : E × V).1, p.2⟩,
    (continuous_fst.comp continuous_subtypeVal).subtype_mk _⟩ :
      C(↥(Prod.fst ⁻¹' S : Set (E × V)), S)) (homotopic_of_eq (ContinuousMap.ext fun _ => rfl)) ?_)
  have c₁ : Continuous fun q : I × ↥(Prod.fst ⁻¹' S : Set (E × V)) => (q.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  have c₂ : Continuous fun q : I × ↥(Prod.fst ⁻¹' S : Set (E × V)) => (q.2 : E × V) :=
    continuous_subtypeVal.comp continuous_snd
  exact Nonempty.intro {
    toFun := fun q => ⟨((q.2 : E × V).1, (q.1 : ℝ) • (q.2 : E × V).2), q.2.2⟩
    continuous_toFun := ((continuous_fst.comp c₂).prodMk
      (c₁.smul (continuous_snd.comp c₂))).subtype_mk _
    map_zero_left := fun p => Subtype.ext (Prod.ext rfl (by
      show (0 : ℝ) • (p : E × V).2 = 0
      exact zero_smul ℝ _))
    map_one_left := fun p => Subtype.ext (Prod.ext rfl (by
      show (1 : ℝ) • (p : E × V).2 = (p : E × V).2
      exact one_smul ℝ _)) }

omit [NormedSpace ℝ E] in
theorem InclIso.of_preimage_fst {i : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S T : Set E} (h : InclIso i (Prod.fst ⁻¹' S : Set (E × V)) (Prod.fst ⁻¹' T)) :
    InclIso i S T :=
  h.of_map _ (fun x hx => h.1 (show ((x, 0) : E × V) ∈ Prod.fst ⁻¹' S from hx)) _ _
    (bijective_setMap_inl i V S) (bijective_setMap_inl i V T)

/-- **One step of the desuspension.** -/
theorem desuspend {A A' : Set E} (hA : IsClosed A) (hA' : IsClosed A') (h : A' ⊆ A) {i : ℕ}
    (hi : 1 ≤ i) (H : InclIso (i + 1) ((A ×ˢ ({0} : Set ℝ))ᶜ : Set (E × ℝ))
      (A' ×ˢ ({0} : Set ℝ))ᶜ) : InclIso i Aᶜ A'ᶜ := by
  have hU := isOpen_side hA 1
  have hV := isOpen_side hA (-1)
  have hU' := isOpen_side hA' 1
  have hV' := isOpen_side hA' (-1)
  have b : Function.Bijective (mvδ i hU hV).hom := bijective_of_isIso _ (isIso_mvδ i hU hV
    (isZero_homology_side A sign_pos (by omega)) (isZero_homology_side A sign_neg (by omega))
    (isZero_homology_side A sign_pos hi) (isZero_homology_side A sign_neg hi))
  have b' : Function.Bijective (mvδ i hU' hV').hom := bijective_of_isIso _ (isIso_mvδ i hU' hV'
    (isZero_homology_side A' sign_pos (by omega)) (isZero_homology_side A' sign_neg (by omega))
    (isZero_homology_side A' sign_pos hi) (isZero_homology_side A' sign_neg hi))
  rw [← side_union, ← side_union] at H
  obtain ⟨hs, hb⟩ := H
  have e : (setIncl i (Set.inter_subset_inter (side_anti h 1) (side_anti h (-1)))).hom
      ∘ (mvδ i hU hV).hom = (mvδ i hU' hV').hom ∘ (setIncl (i + 1) hs).hom :=
    funext fun a => setIncl_mvδ i hU hV hU' hV' (side_anti h 1) (side_anti h (-1)) a
  have k : InclIso i (side A 1 ∩ side A (-1)) (side A' 1 ∩ side A' (-1)) := by
    refine ⟨Set.inter_subset_inter (side_anti h 1) (side_anti h (-1)), ?_⟩
    refine (Function.Bijective.of_comp_iff _ b).1 ?_
    rw [e]
    exact b'.comp hb
  rw [side_inter, side_inter] at k
  exact k.of_preimage_fst

/-- The desuspension for `ℝ^m`. -/
theorem desuspend_pi (m : ℕ) : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A A' : Set E}, IsClosed A → IsClosed A' → A' ⊆ A → ∀ {i : ℕ}, 1 ≤ i →
      InclIso (i + m) ((A ×ˢ ({0} : Set (Fin m → ℝ)))ᶜ : Set (E × (Fin m → ℝ)))
        (A' ×ˢ ({0} : Set (Fin m → ℝ)))ᶜ → InclIso i Aᶜ A'ᶜ := by
  induction m with
  | zero =>
    intro E _ _ A A' _ _ _ i _ H
    have e : ∀ B : Set E, ((B ×ˢ ({0} : Set (Fin 0 → ℝ)))ᶜ : Set (E × (Fin 0 → ℝ)))
        = Prod.fst ⁻¹' Bᶜ := fun B => Set.ext fun p =>
      not_congr ⟨fun hp => hp.1, fun hp => ⟨hp, Subsingleton.elim _ _⟩⟩
    rw [e, e] at H
    exact H.of_preimage_fst
  | succ m ih =>
    intro E _ _ A A' hA hA' h i hi H
    have hd : Module.finrank ℝ ((Fin m → ℝ) × ℝ) = Module.finrank ℝ (Fin (m + 1) → ℝ) := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
        Module.finrank_self]
    have : ContinuousSMul ℝ ((Fin m → ℝ) × ℝ) := Prod.continuousSMul
    let L : ((Fin m → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
    let e : (E × (Fin m → ℝ)) × ℝ ≃ₜ E × (Fin (m + 1) → ℝ) :=
      (Homeomorph.prodAssoc E (Fin m → ℝ) ℝ).trans
        ((Homeomorph.refl E).prodCongr L.toHomeomorph)
    have he : ∀ (B : Set E) (p : (E × (Fin m → ℝ)) × ℝ),
        p ∈ ((B ×ˢ ({0} : Set (Fin m → ℝ))) ×ˢ ({0} : Set ℝ))ᶜ ↔
          e p ∈ (B ×ˢ ({0} : Set (Fin (m + 1) → ℝ)))ᶜ := by
      intro B p
      refine not_congr ⟨fun hp => ⟨hp.1.1, ?_⟩, fun hp => ?_⟩
      · show L (p.1.2, p.2) = 0
        rw [show p.1.2 = 0 from hp.1.2, show p.2 = 0 from hp.2]
        exact map_zero L
      · have h₀ : (p.1.2, p.2) = (0 : (Fin m → ℝ) × ℝ) := L.map_eq_zero_iff.1 hp.2
        exact ⟨⟨hp.1, congrArg Prod.fst h₀⟩, congrArg Prod.snd h₀⟩
    have H' := InclIso.of_homeo e (he A) (he A') H
    exact ih hA hA' h hi (desuspend (hA.prod isClosed_singleton) (hA'.prod isClosed_singleton)
      (Set.prod_mono h (Set.Subset.refl _)) (i := i + m) (by omega) H')

/-- **Desuspension.**  If the inclusion of the complements of `A × {0}` and `A' × {0}` in `E × V` is
an isomorphism in degree `i + dim V`, then `E ∖ A → E ∖ A'` is one in degree `i`. -/
theorem InclIso.of_slice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A A' : Set E} (hA : IsClosed A) (hA' : IsClosed A') (h : A' ⊆ A)
    {i : ℕ} (hi : 1 ≤ i) (H : InclIso (i + Module.finrank ℝ V)
      ((A ×ˢ ({0} : Set V))ᶜ : Set (E × V)) (A' ×ˢ ({0} : Set V))ᶜ) : InclIso i Aᶜ A'ᶜ := by
  let L : (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] V :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  have he : ∀ (B : Set E) (p : E × (Fin (Module.finrank ℝ V) → ℝ)),
      p ∈ (B ×ˢ ({0} : Set (Fin (Module.finrank ℝ V) → ℝ)))ᶜ ↔
        ((Homeomorph.refl E).prodCongr L.toHomeomorph) p ∈ (B ×ˢ ({0} : Set V))ᶜ := by
    intro B p
    refine not_congr ⟨fun hp => ⟨hp.1, ?_⟩, fun hp => ⟨hp.1, L.map_eq_zero_iff.1 hp.2⟩⟩
    show L p.2 = 0
    rw [show p.2 = 0 from hp.2]
    exact map_zero L
  exact desuspend_pi _ hA hA' h hi (InclIso.of_homeo _ (he A) (he A') H)

end Desuspension

end

end AsphericalHopfQuestion.Aspherical
