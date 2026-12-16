import GroupApproximation.HopfDegreeOne.SubspaceHomology
import GroupApproximation.AlgTop.PuncturedNormedSphere
import GroupApproximation.CharClass.KroneckerSphereHomology
import GroupApproximation.ThirdParty.HamSandwich.SphereOddDegree.AlgebraicTopology.SphereOrientationPosFromMV

/-!
# The complement of a finite union of boxes in `ℝⁿ`

Let `E` be a real normed space of dimension `k + 1`, `k ≥ 1`, and `A ⊆ E` a connected union of
finitely many compact convex sets, for example of closed boxes.  For every `x ∈ A` the inclusion
`E ∖ A → E ∖ {x}` is an isomorphism on `H_k`, and both groups are infinite cyclic
(`isIso_setIncl_compl_iUnion`, `nonempty_iso_int_compl_iUnion`).

This is the case of Hatcher, *Algebraic Topology*, Lemma 3.27, that is needed for the degree, with
`H_k` of complements in place of `H_{k+1}` of pairs.  The proof is Mayer-Vietoris by induction over
the number of sets.  The induction runs over all finite unions, connected or not, because the
intersection of a connected union with one more set need not be connected.

Also `isZero_homology_biUnion_open`: a union of `N` open convex sets has no homology in the positive
degrees from `N` on.
-/

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace GroupApproximation.HopfDegreeOne

open CategoryTheory CategoryTheory.Limits
open GroupApproximation.ThirdParty.HamSandwich.SphereOddDegree

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. The complement of a point -/

section Point

variable [FiniteDimensional ℝ E]

/-- The complement of a point in a space of dimension `k + 1` is homotopy equivalent to `S^k`. -/
def complSingletonEquivSphere {k : ℕ} (hE : Module.finrank ℝ E = k + 1) (x : E) :
    ContinuousMap.HomotopyEquiv ↥({x}ᶜ : Set E) (Sphere k) :=
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans finrank_euclideanSpace_fin.symm)
  let h : ↥({x}ᶜ : Set E) ≃ₜ ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin (k + 1)))) :=
    ((Homeomorph.addRight (-x)).trans e.toHomeomorph).subtype
      (p := fun y : E => y ∈ ({x}ᶜ : Set E))
      (q := fun z : EuclideanSpace ℝ (Fin (k + 1)) => z ∈ ({0}ᶜ : Set _)) (fun y => by
        refine not_congr ⟨fun h => ?_, fun h => ?_⟩
        · have h' : y = x := h
          show e (y + -x) = 0
          rw [h', add_neg_cancel, map_zero]
        · have h' : e (y + -x) = 0 := h
          have h'' : y + -x = 0 := e.injective (h'.trans (map_zero e).symm)
          show y = x
          exact add_neg_eq_zero.1 h'')
  h.toHomotopyEquiv.trans (AlgTop.puncturedHomotopyEquivSphere (EuclideanSpace ℝ (Fin (k + 1))))

/-- The isomorphism on homology induced by a homotopy equivalence. -/
def homologyIsoOfEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (i : ℕ)
    (e : ContinuousMap.HomotopyEquiv X Y) : Homology i X ≅ Homology i Y :=
  haveI := isIso_homologyMap_of_homotopic i e.toFun e.invFun e.left_inv e.right_inv
  asIso (homologyMap i e.toFun)

theorem isZero_homology_compl_singleton {k : ℕ} (hE : Module.finrank ℝ E = k + 1) (x : E) {i : ℕ}
    (hi : k + 1 ≤ i) : IsZero (Homology i ↥({x}ᶜ : Set E)) := by
  have h : IsZero (Homology i (Sphere k)) := CharClass.sphereHomologyOf_isZero_of_gt ℤ k i hi
  exact h.of_iso (homologyIsoOfEquiv i (complSingletonEquivSphere hE x))

theorem nonempty_iso_int_compl_singleton {k : ℕ} (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1)
    (x : E) : Nonempty (Homology k ↥({x}ᶜ : Set E) ≅ ModuleCat.of ℤ ℤ) :=
  ⟨homologyIsoOfEquiv k (complSingletonEquivSphere hE x) ≪≫
    modelIso_of_sphereTopHomologyIso (sphereTopHomologyIso_unconditional k hk)⟩

end Point

/-! ## 2. The complement of a bounded convex set -/

/-- At time `1` the point `y`, at time `0` the point at distance `ρ` from `x` on the ray from `x`
through `y`; in between a straight line. -/
def radial (x : E) (ρ t : ℝ) (y : E) : E := x + ((1 - t) * (ρ / ‖y - x‖) + t) • (y - x)

theorem radial_one (x : E) (ρ : ℝ) (y : E) : radial x ρ 1 y = y := by
  unfold radial
  rw [sub_self, zero_mul, zero_add, one_smul, add_sub_cancel]

omit [NormedSpace ℝ E] in
theorem radial_coeff_pos {x y : E} {ρ t : ℝ} (hρ : 0 < ρ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hy : y ≠ x) : 0 < (1 - t) * (ρ / ‖y - x‖) + t := by
  have hq : 0 < ρ / ‖y - x‖ := div_pos hρ (norm_pos_iff.2 (sub_ne_zero.2 hy))
  rcases ht₀.eq_or_lt with h | h
  · rw [← h, sub_zero, one_mul, add_zero]
    exact hq
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht₁) hq.le) h

theorem radial_ne {x y : E} {ρ t : ℝ} (hρ : 0 < ρ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hy : y ≠ x) :
    radial x ρ t y ≠ x := by
  intro h
  have h' : ((1 - t) * (ρ / ‖y - x‖) + t) • (y - x) = 0 := by
    have h'' : x + ((1 - t) * (ρ / ‖y - x‖) + t) • (y - x) = x + 0 := by
      rw [add_zero]
      exact h
    exact add_left_cancel h''
  rcases smul_eq_zero.1 h' with h'' | h''
  · exact (radial_coeff_pos hρ ht₀ ht₁ hy).ne' h''
  · exact hy (sub_eq_zero.1 h'')

/-- The radial push stays outside a convex set that contains `x` and lies in the ball. -/
theorem radial_notMem {C : Set E} (hC : Convex ℝ C) {x : E} (hx : x ∈ C) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : C ⊆ Metric.ball x ρ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {y : E} (hy : y ∉ C) :
    radial x ρ t y ∉ C := by
  have hyx : y ≠ x := fun h => hy (h ▸ hx)
  have hn : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  have hc := radial_coeff_pos hρ ht₀ ht₁ hyx
  obtain ⟨c, hcdef⟩ : ∃ c, c = (1 - t) * (ρ / ‖y - x‖) + t := ⟨_, rfl⟩
  have hr : radial x ρ t y = x + c • (y - x) := by
    rw [hcdef]
    rfl
  rw [← hcdef] at hc
  rw [hr]
  intro hmem
  rcases le_or_gt 1 c with h1 | h1
  · apply hy
    have hle : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have h := hC hx hmem (sub_nonneg.2 hle) (inv_nonneg.2 hc.le) (sub_add_cancel 1 c⁻¹)
    have e : (1 - c⁻¹) • x + c⁻¹ • (x + c • (y - x)) = y := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, ← add_assoc, ← add_smul,
        sub_add_cancel, one_smul, add_sub_cancel]
    rwa [e] at h
  · have hq : ρ / ‖y - x‖ < 1 := by
      by_contra hcon
      have hcon' : 1 ≤ ρ / ‖y - x‖ := not_lt.1 hcon
      have := mul_nonneg (sub_nonneg.2 ht₁) (sub_nonneg.2 hcon')
      nlinarith
    have hqc : ρ / ‖y - x‖ ≤ c := by
      have := mul_nonneg ht₀ (sub_nonneg.2 hq.le)
      nlinarith
    have hρc : ρ ≤ c * ‖y - x‖ := (div_le_iff₀ hn).1 hqc
    have hd : dist (x + c • (y - x)) x < ρ := Metric.mem_ball.1 (hb hmem)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.le] at hd
    exact absurd hρc (not_le.2 hd)

theorem radial_zero_notMem {C : Set E} {x : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hb : C ⊆ Metric.ball x ρ) {y : E} (hy : y ≠ x) : radial x ρ 0 y ∉ C := by
  intro hmem
  have hn : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hd : dist (radial x ρ 0 y) x < ρ := Metric.mem_ball.1 (hb hmem)
  unfold radial at hd
  rw [sub_zero, one_mul, add_zero, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (div_pos hρ hn).le, div_mul_cancel₀ _ hn.ne'] at hd
  exact lt_irrefl _ hd

theorem continuous_radial {S : Set E} {x : E} (ρ : ℝ) (hS : ∀ y ∈ S, y ≠ x) :
    Continuous fun p : unitInterval × S => radial x ρ (p.1 : ℝ) (p.2 : E) := by
  have h₁ : Continuous fun p : unitInterval × S => ((p.1 : unitInterval) : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous fun p : unitInterval × S => ((p.2 : S) : E) - x :=
    (continuous_subtype_val.comp continuous_snd).sub continuous_const
  have h₃ : ∀ p : unitInterval × S, ‖((p.2 : S) : E) - x‖ ≠ 0 := fun p =>
    norm_ne_zero_iff.2 (sub_ne_zero.2 (hS p.2 p.2.2))
  have h₄ : Continuous fun p : unitInterval × S => ρ / ‖((p.2 : S) : E) - x‖ :=
    continuous_const.div h₂.norm h₃
  unfold radial
  exact continuous_const.add ((((continuous_const.sub h₁).mul h₄).add h₁).smul h₂)

theorem compl_subset_compl_singleton {X : Type} {A : Set X} {x : X} (hx : x ∈ A) :
    Aᶜ ⊆ ({x}ᶜ : Set X) :=
  Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx)

/-- For `C` convex and bounded and `x ∈ C`, the inclusion `E ∖ C → E ∖ {x}` is an isomorphism on
homology.  The point `x` may lie on the boundary of `C`. -/
theorem isIso_setIncl_compl_convex (i : ℕ) {C : Set E} (hC : Convex ℝ C)
    (hbd : Bornology.IsBounded C) {x : E} (hx : x ∈ C) :
    IsIso (setIncl i (compl_subset_compl_singleton hx)) := by
  obtain ⟨ρ, hρ, hb⟩ := hbd.subset_ball_lt 0 x
  have hCx : ∀ y ∈ Cᶜ, y ≠ x := fun y hy h => hy (h ▸ hx)
  have hxx : ∀ y ∈ ({x}ᶜ : Set E), y ≠ x := fun y hy h => hy h
  have hι : Continuous fun y : ↥({x}ᶜ : Set E) => ((0 : unitInterval), y) :=
    continuous_const.prodMk continuous_id
  let g : C(↥({x}ᶜ : Set E), ↥(Cᶜ)) :=
    ⟨fun y => ⟨radial x ρ ((0 : unitInterval) : ℝ) y, radial_zero_notMem hρ hb (hxx y y.2)⟩,
      ((continuous_radial ρ hxx).comp hι).subtype_mk _⟩
  refine isIso_setMap i (ContinuousMap.id E)
    (mapsTo_id_of_subset (compl_subset_compl_singleton hx)) g ?_ ?_
  · exact Nonempty.intro {
      toFun := fun p => ⟨radial x ρ (p.1 : ℝ) (p.2 : E),
        radial_notMem hC hx hρ hb p.1.2.1 p.1.2.2 p.2.2⟩
      continuous_toFun := (continuous_radial ρ hCx).subtype_mk _
      map_zero_left := fun _ => rfl
      map_one_left := fun y => Subtype.ext (radial_one x ρ (y : E)) }
  · exact Nonempty.intro {
      toFun := fun p => ⟨radial x ρ (p.1 : ℝ) (p.2 : E),
        radial_ne hρ p.1.2.1 p.1.2.2 (hxx p.2 p.2.2)⟩
      continuous_toFun := (continuous_radial ρ hxx).subtype_mk _
      map_zero_left := fun _ => rfl
      map_one_left := fun y => Subtype.ext (radial_one x ρ (y : E)) }

/-! ## 3. Unions of open convex sets -/

/-- **A union of `N` open convex sets has no homology in degrees `i ≥ N`, `i ≥ 1`.** -/
theorem isZero_homology_biUnion_open {ι : Type} (s : Finset ι) :
    ∀ U : ι → Set E, (∀ j ∈ s, IsOpen (U j)) → (∀ j ∈ s, Convex ℝ (U j)) →
      ∀ i, s.card ≤ i → 1 ≤ i → IsZero (Homology i ↥(⋃ j ∈ s, U j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro U _ _ i _ hi
    exact isZero_homology_congr (by simp) (isZero_homology_of_convex (convex_empty (𝕜 := ℝ)) hi)
  | insert a s ha ih =>
    intro U hU hV i hs hi
    have hUa := hU a (Finset.mem_insert_self a s)
    have hVa := hV a (Finset.mem_insert_self a s)
    have hUs : ∀ j ∈ s, IsOpen (U j) := fun j hj => hU j (Finset.mem_insert_of_mem hj)
    have hVs : ∀ j ∈ s, Convex ℝ (U j) := fun j hj => hV j (Finset.mem_insert_of_mem hj)
    rw [Finset.card_insert_of_notMem ha] at hs
    refine isZero_homology_congr (Finset.set_biUnion_insert a s U).symm ?_
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine isZero_homology_congr ?_ (isZero_homology_of_convex hVa hi)
      simp
    · have hpos : 1 ≤ s.card := Finset.card_pos.2 hne
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      refine isZero_homology_union m hUa (isOpen_biUnion hUs)
        (isZero_homology_of_convex hVa hi) (ih U hUs hVs (m + 1) (by omega) hi) ?_
      refine isZero_homology_congr (Set.inter_iUnion₂ (U a) fun j _ => U j).symm ?_
      exact ih (fun j => U a ∩ U j) (fun j hj => hUa.inter (hUs j hj))
        (fun j hj => hVa.inter (hVs j hj)) m (by omega) (by omega)

/-- The same for a family indexed by a finite type. -/
theorem isZero_homology_iUnion_open {ι : Type} [Fintype ι] {U : ι → Set E}
    (hU : ∀ j, IsOpen (U j)) (hV : ∀ j, Convex ℝ (U j)) {i : ℕ} (hι : Fintype.card ι ≤ i)
    (hi : 1 ≤ i) : IsZero (Homology i ↥(⋃ j, U j)) :=
  isZero_homology_congr (by simp) (isZero_homology_biUnion_open Finset.univ U (fun j _ => hU j)
    (fun j _ => hV j) i hι hi)

/-! ## 4. Complements of finite unions of compact convex sets -/

/-- What the induction proves about the open set `B = X ∖ A`: no homology from degree `k + 1` on,
and a class of degree `k` is zero if it is zero in `X ∖ {x}` for every `x ∉ B`. -/
def DetectedByPoints {X : Type} [TopologicalSpace X] (k : ℕ) (B : Set X) : Prop :=
  (∀ i, k + 1 ≤ i → IsZero (Homology i B)) ∧
    ∀ a : Homology k B, (∀ (x : X) (hx : B ⊆ ({x}ᶜ : Set X)), (setIncl k hx).hom a = 0) → a = 0

theorem detectedByPoints_congr {X : Type} [TopologicalSpace X] {k : ℕ} {B B' : Set X}
    (h : B = B') (hB : DetectedByPoints k B) : DetectedByPoints k B' := h ▸ hB

/-- The step of the induction, by Mayer-Vietoris. -/
theorem DetectedByPoints.inter {X : Type} [TopologicalSpace X] {k : ℕ} {B B' : Set X}
    (hB : IsOpen B) (hB' : IsOpen B')
    (h : DetectedByPoints k B) (h' : DetectedByPoints k B')
    (hU : ∀ i, k + 1 ≤ i → IsZero (Homology i ↥(B ∪ B'))) : DetectedByPoints k (B ∩ B') := by
  refine ⟨fun i hi => isZero_homology_inter i hB hB' (hU (i + 1) (by omega)) (h.1 i hi)
    (h'.1 i hi), fun a ha => ?_⟩
  refine eq_zero_of_setIncl_eq_zero k hB hB' (hU (k + 1) le_rfl) a ?_ ?_
  · refine h.2 _ fun x hx => ?_
    rw [setIncl_setIncl]
    exact ha x _
  · refine h'.2 _ fun x hx => ?_
    rw [setIncl_setIncl]
    exact ha x _

theorem detectedByPoints_univ {k : ℕ} (hk : 1 ≤ k) :
    DetectedByPoints k (Set.univ : Set E) := by
  refine ⟨fun i hi => isZero_homology_of_convex convex_univ (by omega), fun a _ => ?_⟩
  haveI := ModuleCat.subsingleton_of_isZero
    (isZero_homology_of_convex (convex_univ (𝕜 := ℝ) (E := E)) hk)
  exact Subsingleton.elim _ _

section Unions

variable [FiniteDimensional ℝ E] {k : ℕ}

theorem detectedByPoints_compl_convex (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1) {C : Set E}
    (hC : Convex ℝ C) (hbd : Bornology.IsBounded C) : DetectedByPoints k (Cᶜ) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact detectedByPoints_congr Set.compl_empty.symm (detectedByPoints_univ hk)
  · refine ⟨fun i hi => ?_, fun a ha => ?_⟩
    · haveI := isIso_setIncl_compl_convex i hC hbd hx
      exact (isZero_homology_compl_singleton hE x hi).of_iso
        (asIso (setIncl i (compl_subset_compl_singleton hx)))
    · have hiso := isIso_setIncl_compl_convex k hC hbd hx
      have hinj := ((ConcreteCategory.isIso_iff_bijective
        (setIncl k (compl_subset_compl_singleton hx))).1 hiso).1
      exact hinj ((ha x (compl_subset_compl_singleton hx)).trans (map_zero _).symm)

/-- **The induction over the number of sets.** -/
theorem detectedByPoints_compl_biUnion (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1) {ι : Type}
    (s : Finset ι) : ∀ C : ι → Set E, (∀ j ∈ s, IsCompact (C j)) → (∀ j ∈ s, Convex ℝ (C j)) →
      DetectedByPoints k (⋃ j ∈ s, C j)ᶜ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro C _ _
    exact detectedByPoints_congr (by simp) (detectedByPoints_univ hk)
  | insert a s ha ih =>
    intro C hC hV
    have hCa := hC a (Finset.mem_insert_self a s)
    have hVa := hV a (Finset.mem_insert_self a s)
    have hCs : ∀ j ∈ s, IsCompact (C j) := fun j hj => hC j (Finset.mem_insert_of_mem hj)
    have hVs : ∀ j ∈ s, Convex ℝ (C j) := fun j hj => hV j (Finset.mem_insert_of_mem hj)
    have hcl : IsClosed (⋃ j ∈ s, C j) :=
      s.finite_toSet.isClosed_biUnion fun j hj => (hCs j hj).isClosed
    have e : (C a)ᶜ ∩ (⋃ j ∈ s, C j)ᶜ = (⋃ j ∈ insert a s, C j)ᶜ := by
      rw [Finset.set_biUnion_insert, Set.compl_union]
    refine detectedByPoints_congr e (DetectedByPoints.inter hCa.isClosed.isOpen_compl
      hcl.isOpen_compl (detectedByPoints_compl_convex hk hE hVa hCa.isBounded) (ih C hCs hVs) ?_)
    have h := ih (fun j => C a ∩ C j) (fun j hj => hCa.inter (hCs j hj))
      (fun j hj => hVa.inter (hVs j hj))
    have e' : (⋃ j ∈ s, C a ∩ C j)ᶜ = (C a)ᶜ ∪ (⋃ j ∈ s, C j)ᶜ := by
      rw [← Set.inter_iUnion₂, Set.compl_inter]
    exact (detectedByPoints_congr e' h).1

variable {ι : Type} [Finite ι] {C : ι → Set E}

theorem detectedByPoints_compl_iUnion (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1)
    (hC : ∀ j, IsCompact (C j)) (hV : ∀ j, Convex ℝ (C j)) :
    DetectedByPoints k (⋃ j, C j)ᶜ := by
  cases nonempty_fintype ι
  exact detectedByPoints_congr (by simp)
    (detectedByPoints_compl_biUnion hk hE Finset.univ C (fun j _ => hC j) (fun j _ => hV j))

/-- `H_i(E ∖ A) = 0` for `i ≥ dim E`. -/
theorem isZero_homology_compl_iUnion (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1)
    (hC : ∀ j, IsCompact (C j)) (hV : ∀ j, Convex ℝ (C j)) {i : ℕ} (hi : k + 1 ≤ i) :
    IsZero (Homology i ↥((⋃ j, C j)ᶜ)) :=
  (detectedByPoints_compl_iUnion hk hE hC hV).1 i hi

/-- In a connected union, a class of degree `k` that vanishes at one point is zero. -/
theorem eq_zero_of_eq_zero_at_point (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1)
    (hC : ∀ j, IsCompact (C j)) (hV : ∀ j, Convex ℝ (C j)) (hA : IsPreconnected (⋃ j, C j))
    {x : E} (hx : x ∈ ⋃ j, C j) (a : Homology k ↥((⋃ j, C j)ᶜ))
    (ha : (setIncl k (compl_subset_compl_singleton hx)).hom a = 0) : a = 0 := by
  have hsub : ∀ j, (⋃ j, C j)ᶜ ⊆ (C j)ᶜ := fun j =>
    Set.compl_subset_compl.2 (Set.subset_iUnion C j)
  -- vanishing at a point of `C j` is vanishing on `C j`
  have key : ∀ j, ∀ y ∈ C j, ∀ hy : (⋃ j, C j)ᶜ ⊆ ({y}ᶜ : Set E),
      ((setIncl k hy).hom a = 0 ↔ (setIncl k (hsub j)).hom a = 0) := by
    intro j y hyj hy
    have hiso := isIso_setIncl_compl_convex k (hV j) (hC j).isBounded hyj
    have hinj := ((ConcreteCategory.isIso_iff_bijective
      (setIncl k (compl_subset_compl_singleton hyj))).1 hiso).1
    have e : (setIncl k (compl_subset_compl_singleton hyj)).hom ((setIncl k (hsub j)).hom a)
        = (setIncl k hy).hom a := setIncl_setIncl k _ _ a
    constructor
    · intro h
      exact hinj ((e.trans h).trans (map_zero _).symm)
    · intro h
      rw [← e, h, map_zero]
  -- the sets where the class vanishes, and the others
  let J : Set ι := {j | (setIncl k (hsub j)).hom a = 0}
  have hclosed : ∀ T : Set ι, IsClosed (⋃ j ∈ T, C j) := fun T =>
    T.toFinite.isClosed_biUnion fun j _ => (hC j).isClosed
  have hall : ∀ j, ∀ y ∈ C j, j ∈ J := by
    intro j y hyj
    by_contra hj
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.1 hx
    have h₀ : j₀ ∈ J := (key j₀ x hj₀ (compl_subset_compl_singleton hx)).1 ha
    have hcover : (⋃ j, C j) ⊆ (⋃ j ∈ J, C j) ∪ ⋃ j ∈ Jᶜ, C j := by
      intro z hz
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hz
      by_cases hlJ : l ∈ J
      · exact Or.inl (Set.mem_iUnion₂.2 ⟨l, hlJ, hl⟩)
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨l, hlJ, hl⟩)
    obtain ⟨z, hz, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hA _ _ (hclosed J) (hclosed Jᶜ) hcover
      ⟨x, hx, Set.mem_iUnion₂.2 ⟨j₀, h₀, hj₀⟩⟩
      ⟨y, Set.mem_iUnion.2 ⟨j, hyj⟩, Set.mem_iUnion₂.2 ⟨j, hj, hyj⟩⟩
    obtain ⟨l₁, hl₁, hzl₁⟩ := Set.mem_iUnion₂.1 hz₁
    obtain ⟨l₂, hl₂, hzl₂⟩ := Set.mem_iUnion₂.1 hz₂
    exact hl₂ ((key l₂ z hzl₂ (compl_subset_compl_singleton hz)).1
      ((key l₁ z hzl₁ (compl_subset_compl_singleton hz)).2 hl₁))
  refine (detectedByPoints_compl_iUnion hk hE hC hV).2 a fun y hy => ?_
  have hyA : y ∈ ⋃ j, C j := by
    by_contra h
    exact hy h rfl
  obtain ⟨j, hyj⟩ := Set.mem_iUnion.1 hyA
  exact (key j y hyj hy).2 (hall j y hyj)

/-- **The complement of a connected finite union of compact convex sets.**  For `x ∈ A` the
inclusion `E ∖ A → E ∖ {x}` is an isomorphism on `H_k`, where `dim E = k + 1`. -/
theorem isIso_setIncl_compl_iUnion (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1)
    (hC : ∀ j, IsCompact (C j)) (hV : ∀ j, Convex ℝ (C j)) (hA : IsPreconnected (⋃ j, C j))
    {x : E} (hx : x ∈ ⋃ j, C j) : IsIso (setIncl k (compl_subset_compl_singleton hx)) := by
  refine (ConcreteCategory.isIso_iff_bijective
    (setIncl k (compl_subset_compl_singleton hx))).2 ⟨?_, fun b => ?_⟩
  · exact (injective_iff_map_eq_zero (setIncl k (compl_subset_compl_singleton hx)).hom).2
      fun a ha => eq_zero_of_eq_zero_at_point hk hE hC hV hA hx a ha
  · obtain ⟨ρ, hρ⟩ := (isCompact_iUnion hC).isBounded.subset_closedBall x
    have hxρ : x ∈ Metric.closedBall x ρ := hρ hx
    have hiso := isIso_setIncl_compl_convex k (convex_closedBall x ρ)
      Metric.isBounded_closedBall hxρ
    obtain ⟨c, hc⟩ := ((ConcreteCategory.isIso_iff_bijective
      (setIncl k (compl_subset_compl_singleton hxρ))).1 hiso).2 b
    refine ⟨(setIncl k (Set.compl_subset_compl.2 hρ)).hom c, ?_⟩
    exact (setIncl_setIncl k (Set.compl_subset_compl.2 hρ) (compl_subset_compl_singleton hx)
      c).trans hc

/-- `H_k(E ∖ A) ≅ ℤ` for a connected nonempty `A`. -/
theorem nonempty_iso_int_compl_iUnion (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1)
    (hC : ∀ j, IsCompact (C j)) (hV : ∀ j, Convex ℝ (C j)) (hA : _root_.IsConnected (⋃ j, C j)) :
    Nonempty (Homology k ↥((⋃ j, C j)ᶜ) ≅ ModuleCat.of ℤ ℤ) := by
  obtain ⟨x, hx⟩ := hA.nonempty
  obtain ⟨e⟩ := nonempty_iso_int_compl_singleton hk hE x
  haveI := isIso_setIncl_compl_iUnion hk hE hC hV hA.isPreconnected hx
  exact ⟨asIso (setIncl k (compl_subset_compl_singleton hx)) ≪≫ e⟩

end Unions

/-! ## 5. Closed boxes in `ℝⁿ` -/

/-- The statement for closed boxes `[a j, b j]` in `ℝ^{k+1}`. -/
theorem isIso_setIncl_compl_boxes {k : ℕ} (hk : 1 ≤ k) {ι : Type} [Finite ι]
    (a b : ι → Fin (k + 1) → ℝ) (hA : _root_.IsConnected (⋃ j, Set.Icc (a j) (b j)))
    {x : Fin (k + 1) → ℝ} (hx : x ∈ ⋃ j, Set.Icc (a j) (b j)) :
    IsIso (setIncl k (compl_subset_compl_singleton hx)) ∧
      Nonempty (Homology k ↥((⋃ j, Set.Icc (a j) (b j))ᶜ) ≅ ModuleCat.of ℤ ℤ) ∧
      Nonempty (Homology k ↥({x}ᶜ : Set (Fin (k + 1) → ℝ)) ≅ ModuleCat.of ℤ ℤ) := by
  have hE : Module.finrank ℝ (Fin (k + 1) → ℝ) = k + 1 := Module.finrank_fin_fun ℝ
  have hC : ∀ j, IsCompact (Set.Icc (a j) (b j)) := fun _ => isCompact_Icc
  have hV : ∀ j, Convex ℝ (Set.Icc (a j) (b j)) := fun j => convex_Icc (a j) (b j)
  exact ⟨isIso_setIncl_compl_iUnion hk hE hC hV hA.isPreconnected hx,
    nonempty_iso_int_compl_iUnion hk hE hC hV hA, nonempty_iso_int_compl_singleton hk hE x⟩

end

end GroupApproximation.HopfDegreeOne
