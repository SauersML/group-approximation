/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.ReflectionManifold
public import AsphericalHopfQuestion.ManifoldDegree.TopCut

/-!
# The top homology of a reflected space is not zero

Let `W` be a compact Hausdorff space with closed subsets `F j`, for `j` in a finite set `J` (the
mirrors), and let `D` be the union of the mirrors.  `Reflected F` is the space that one gets when
`W` is reflected in the mirrors (`Aspherical/Reflection.lean`).  Suppose that it is a closed
manifold of dimension `k + 1 ≥ 2`, and that for some point `y` outside of `D`

* `H_k(W) = 0`, and `H_k(D) → H_k(W - y)` is surjective;
* `D` is covered by open sets `U j` such that some map `q : D → D`, homotopic to the identity, takes
  `U j` into `F j`.

Then `H_{k+1}(Reflected F) ≠ 0` (`not_isZero_reflected`).  No orientation is defined.

The reason.  The reflected space contains a copy `g W` of `W` for each choice `g` of signs, and
`q` can be bent such that the point `q x` of the copy `g W` lies in the middle of the collar of
`F j` for all `x` in a slightly smaller set `v j`.  There the copies `g W` and `r_j g W` agree, where
`r_j` changes the sign at `j`.  So the sum over all `g` of the bent maps, with the sign of `g`, is
zero on all simplices that lie in one of the `v j`, and hence it is zero on homology
(`sum_signed_eq_zero`). The terms with `g ≠ 1` factor through `W`, without `y`, and are zero.  So
`H_k(D)` goes to zero in the reflected space without `y`.  So does then the small sphere around
`y`, and by Mayer-Vietoris it is the boundary of a class of degree `k + 1`.

No human expert has reviewed this.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Topology

namespace AsphericalHopfQuestion.ManifoldDegree

open AsphericalHopfQuestion.Construction
open AsphericalHopfQuestion.Aspherical
open AsphericalHopfQuestion.Singular
open AsphericalHopfQuestion.Singular.AffineBarycentricSubdivision

noncomputable section

/-! ## 1. Signs -/

section Signs

/-- `x` or `-x`. -/
def signed {A : Type*} [AddCommGroup A] : Bool → A → A
  | true, x => -x
  | false, x => x

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem signed_not (b : Bool) (x : A) : signed (!b) x = -signed b x := by
  cases b
  · rfl
  · exact (neg_neg x).symm

theorem map_signed (f : A →+ B) (b : Bool) (x : A) : f (signed b x) = signed b (f x) := by
  cases b
  · rfl
  · exact map_neg f x

theorem signed_zero (b : Bool) : signed b (0 : A) = 0 := by
  cases b
  · rfl
  · exact neg_zero

theorem eq_zero_of_signed {b : Bool} {x : A} (h : signed b x = 0) : x = 0 := by
  cases b
  · exact h
  · exact neg_eq_zero.1 h

/-- `-1` for `true` and `1` for `false`. -/
def val : Bool → ℤ
  | true => -1
  | false => 1

theorem val_not (b : Bool) : val (!b) = -val b := by
  cases b <;> rfl

theorem val_ne_zero (b : Bool) : val b ≠ 0 := by
  cases b <;> decide

theorem abs_val (b : Bool) : |(val b : ℝ)| = 1 := by
  cases b
  · change |((1 : ℤ) : ℝ)| = 1
    rw [Int.cast_one, abs_one]
  · change |((-1 : ℤ) : ℝ)| = 1
    rw [Int.cast_neg, Int.cast_one, abs_neg, abs_one]

/-- The number of the entries `true` is odd. -/
def isOdd {J : Type} [Fintype J] (g : J → Bool) : Bool := decide (∏ j, val (g j) < 0)

variable {J : Type} [DecidableEq J]

/-- Change the sign at `j`. -/
def flipAt (j : J) (g : J → Bool) : J → Bool := Function.update g j (!g j)

theorem flipAt_self (j : J) (g : J → Bool) : flipAt j g j = !g j := Function.update_self _ _ _

theorem flipAt_of_ne {i j : J} (h : i ≠ j) (g : J → Bool) : flipAt j g i = g i :=
  Function.update_of_ne h _ _

theorem flipAt_flipAt (j : J) (g : J → Bool) : flipAt j (flipAt j g) = g := by
  funext i
  by_cases h : i = j
  · subst h
    rw [flipAt_self, flipAt_self, Bool.not_not]
  · rw [flipAt_of_ne h, flipAt_of_ne h]

theorem flipAt_ne (j : J) (g : J → Bool) : flipAt j g ≠ g := by
  intro h
  have h₁ := congrFun h j
  rw [flipAt_self] at h₁
  cases h₂ : g j <;> rw [h₂] at h₁ <;> exact absurd h₁ (by decide)

theorem isOdd_flipAt [Fintype J] (j : J) (g : J → Bool) : isOdd (flipAt j g) = !isOdd g := by
  have h₁ : ∀ i, val (flipAt j g i) = val (g i) * (if i = j then -1 else 1) := by
    intro i
    by_cases h : i = j
    · subst h
      rw [flipAt_self, if_pos rfl, val_not, mul_neg_one]
    · rw [flipAt_of_ne h, if_neg h, mul_one]
  have h₂ : ∏ i, val (flipAt j g i) = -∏ i, val (g i) := by
    rw [Finset.prod_congr rfl fun i _ ↦ h₁ i, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ j fun _ ↦ (-1 : ℤ), if_pos (Finset.mem_univ j), mul_neg_one]
  have h₃ : ∏ i, val (g i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ val_ne_zero (g i)
  unfold isOdd
  rw [h₂]
  rcases lt_or_gt_of_ne h₃ with h | h
  · rw [decide_eq_true h, decide_eq_false (not_lt.2 (neg_nonneg.2 h.le))]
    rfl
  · rw [decide_eq_false (not_lt.2 h.le), decide_eq_true (neg_lt_zero.2 h)]
    rfl

end Signs

/-! ## 2. Maps that cancel in pairs -/

section Cancel

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The value of a chain map at a chain, as a function of the chain map. -/
def evalAt {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (n : ℕ) (c : K.X n) : (K ⟶ L) →+ L.X n where
  toFun φ := (φ.f n).hom c
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The value of a chain map at a homology class, as a function of the chain map. -/
def evalHomology {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (i : ℕ) (a : K.homology i) :
    (K ⟶ L) →+ L.homology i where
  toFun φ := hc i φ a
  map_zero' := hc_zero i a
  map_add' φ ψ := hc_add i φ ψ a

/-- Two maps that agree on a set agree on the simplices in this set. -/
theorem pushSimplex_congr {f f' : C(X, Y)} {S : Set X} (h : ∀ x ∈ S, f x = f' x) {n : ℕ}
    {σ : singularSimplices (TopCat.of X) n} (hσ : Set.range (mvSimplexMap σ) ⊆ S) :
    pushSimplex (TopCat.ofHom f) n σ = pushSimplex (TopCat.ofHom f') n σ := by
  apply singularSimplices_ext
  rw [pushSimplex_continuousMap, pushSimplex_continuousMap]
  exact ContinuousMap.ext fun x ↦ h _ (hσ ⟨x, rfl⟩)

/-- **Maps that cancel in pairs.**  Let `p g : X → Y` be a finite family of maps with signs, and
let `X` be covered by open sets `v j` such that for each `j` the maps with different signs agree
in pairs on `v j`.  Then the sum of the maps with their signs is zero on homology. -/
theorem sum_signed_eq_zero {G J : Type} [Fintype G] (s : G → Bool) (p : G → C(X, Y))
    {v : J → Set X}
    (hv : ∀ j, IsOpen (v j)) (hcov : ∀ x, ∃ j, x ∈ v j) (τ : J → G → G)
    (hτ : ∀ j g, τ j (τ j g) = g) (hne : ∀ j g, τ j g ≠ g) (hs : ∀ j g, s (τ j g) = !s g)
    (hp : ∀ j g, ∀ x ∈ v j, p (τ j g) x = p g x) (i : ℕ) (a : Homology i X) :
    ∑ g, signed (s g) ((homologyMap i (p g)).hom a) = 0 := by
  let 𝒰 : OpenCoverData (TopCat.of X) :=
    { sets := Set.range v
      isOpen_mem := by
        rintro _ ⟨j, rfl⟩
        exact hv j
      covers := fun x ↦ by
        obtain ⟨j, hj⟩ := hcov x
        exact ⟨v j, ⟨j, rfl⟩, hj⟩ }
  obtain ⟨P, hP⟩ : ∃ P : singularChainComplex ℤ (TopCat.of X) ⟶
        singularChainComplex ℤ (TopCat.of Y),
      P = ∑ g, signed (s g) (chMap ℤ (TopCat.ofHom (p g))) := ⟨_, rfl⟩
  -- the sum is zero on small simplices
  have h₁ : ∀ (n : ℕ) (σ : singularSimplices (TopCat.of X) n), IsSmallSimplex 𝒰 σ →
      (P.f n).hom (chainGenerator ℤ (TopCat.of X) n σ) = 0 := by
    rintro n σ ⟨_, ⟨j, rfl⟩, hσ⟩
    have e₁ : (P.f n).hom (chainGenerator ℤ (TopCat.of X) n σ)
        = ∑ g, signed (s g)
          (chainGenerator ℤ (TopCat.of Y) n (pushSimplex (TopCat.ofHom (p g)) n σ)) := by
      rw [hP]
      refine (map_sum (evalAt n (chainGenerator ℤ (TopCat.of X) n σ)) _ _).trans
        (Finset.sum_congr rfl fun g _ ↦ (map_signed _ _ _).trans (congrArg (signed (s g)) ?_))
      exact singularChainMap_generator ℤ (TopCat.ofHom (p g)) n σ
    rw [e₁]
    refine Finset.sum_involution (fun g _ ↦ τ j g) (fun g _ ↦ ?_) (fun g _ _ ↦ hne j g)
      (fun g _ ↦ Finset.mem_univ _) fun g _ ↦ hτ j g
    rw [hs, signed_not, pushSimplex_congr (hp j g) hσ, add_neg_cancel]
  have h₂ : smallChainsInclusion ℤ (TopCat.of X) 𝒰 ≫ P = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
    have h₃ : smallChainSubmodule ℤ (TopCat.of X) 𝒰 n ≤ LinearMap.ker (P.f n).hom := by
      rw [smallChainSubmodule, Submodule.span_le]
      rintro _ ⟨σ, hσ, rfl⟩
      exact h₁ n σ hσ
    exact h₃ (Subtype.property (p := fun c : singularChainGroup ℤ (TopCat.of X) n ↦
      c ∈ smallChainSubmodule ℤ (TopCat.of X) 𝒰 n) c)
  -- every class is small
  obtain ⟨b, hb⟩ := ((ConcreteCategory.isIso_iff_bijective _).1
    (smallChains_inclusion_homology_iso ℤ (TopCat.of X) 𝒰 i)).2 a
  have h₄ : hc i P a = 0 := by
    rw [← hb]
    refine (hc_comp i (smallChainsInclusion ℤ (TopCat.of X) 𝒰) P b).symm.trans ?_
    rw [h₂]
    exact hc_zero i b
  have h₅ : hc i P a = ∑ g, signed (s g) ((homologyMap i (p g)).hom a) := by
    rw [hP]
    exact (map_sum (evalHomology i a) _ _).trans
      (Finset.sum_congr rfl fun g _ ↦ map_signed (evalHomology i a) _ _)
  exact h₅.symm.trans h₄

/-- For a finite open cover `U` of a normal space there are smaller open sets `v j` that still cover
it, and continuous functions that are `0` on `v j` and `1` outside of `U j`. -/
theorem exists_fading [NormalSpace X] {J : Type} [Finite J] {U : J → Set X}
    (hU : ∀ j, IsOpen (U j)) (hcov : ⋃ j, U j = Set.univ) :
    ∃ (v : J → Set X) (η : J → C(X, ℝ)), (∀ j, IsOpen (v j)) ∧ (∀ x, ∃ j, x ∈ v j) ∧
      (∀ j, ∀ x ∈ v j, η j x = 0) ∧ (∀ j x, x ∉ U j → η j x = 1) ∧
        ∀ j x, η j x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨v, hv, hvo, hvU⟩ := exists_iUnion_eq_closure_subset hU (fun _ ↦ Set.toFinite _) hcov
  have h : ∀ j, ∃ f : C(X, ℝ), (∀ x ∈ v j, f x = 0) ∧ (∀ x, x ∉ U j → f x = 1) ∧
      ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    obtain ⟨f, h₀, h₁, h₂⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_closure (s := v j)) (hU j).isClosed_compl
      (Set.disjoint_compl_right_iff_subset.2 (hvU j))
    exact ⟨f, fun x hx ↦ h₀ (subset_closure hx), fun x hx ↦ h₁ hx, h₂⟩
  choose η h₀ h₁ h₂ using h
  refine ⟨v, η, hvo, fun x ↦ ?_, h₀, h₁, h₂⟩
  have hx := Set.mem_univ x
  rw [← hv] at hx
  exact Set.mem_iUnion.1 hx

end Cancel

/-! ## 3. The copies of `W` in the reflected space -/

section Copies

variable {W J : Type} [TopologicalSpace W] (F : J → Set W)

/-- The copy of `W` with the signs `g`. -/
def copy (g : J → Bool) : C(W, Reflected F) :=
  ⟨fun x ↦ ⟨(x, fun j ↦ (val (g j) : ℝ)), fun j ↦ Or.inr (abs_val (g j))⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

/-- The copy with all signs positive. -/
abbrev front : C(W, Reflected F) := copy F fun _ ↦ false

/-- The projection to `W`. -/
def down : C(Reflected F, W) := ⟨fun m ↦ m.1.1, continuous_fst.comp continuous_subtypeVal⟩

variable {F}

theorem copy_mapsTo (g : J → Bool) {S : Set W} {y : W} (hy : y ∉ S) :
    Set.MapsTo (copy F g) S ({front F y}ᶜ : Set (Reflected F)) := fun x hx h ↦ hy (by
  have h₁ : x = y := congrArg (down F) h
  rwa [← h₁])

/-- A copy with other signs does not meet the front. -/
theorem copy_mem_of_ne {g : J → Bool} (hg : g ≠ fun _ ↦ false) (y x : W) :
    copy F g x ∈ ({front F y}ᶜ : Set (Reflected F)) := by
  intro h
  refine hg (funext fun j ↦ ?_)
  have h₁ : (val (g j) : ℝ) = (val false : ℝ) :=
    congrArg (fun m : Reflected F ↦ m.1.2 j) h
  have h₂ : val (g j) = val false := Int.cast_injective h₁
  cases h₃ : g j
  · rfl
  · rw [h₃] at h₂
    exact absurd h₂ (by decide)

/-- Near the front of a point outside of the mirrors there is only the front. -/
theorem front_down {m : Reflected F} (hm : m.1.1 ∉ ⋃ j, F j) (hp : ∀ j, 0 < m.1.2 j) :
    front F (down F m) = m := by
  refine Subtype.ext (Prod.ext rfl (funext fun j ↦ ?_))
  have h₁ : |m.1.2 j| = 1 := (m.2 j).resolve_left fun h ↦ hm (Set.mem_iUnion.2 ⟨j, h.1⟩)
  rw [abs_of_pos (hp j)] at h₁
  rw [h₁]
  exact Int.cast_one

end Copies

/-! ## 4. The union of the mirrors is zero in homology -/

section Mirrors

variable {W J : Type} [TopologicalSpace W] [Finite J] {F : J → Set W}

/-- **The mirrors carry no homology of the reflected space without a point of the front.** -/
theorem front_eq_zero [NormalSpace ↥(⋃ j, F j)] {y : W} (hy : y ∉ ⋃ j, F j) {i : ℕ}
    (hW : IsZero (Homology i W)) {U : J → Set ↥(⋃ j, F j)} (hU : ∀ j, IsOpen (U j))
    (hcov : ⋃ j, U j = Set.univ) {q : C(↥(⋃ j, F j), ↥(⋃ j, F j))}
    (hq : q.Homotopic (ContinuousMap.id _)) (hqU : ∀ j, ∀ x ∈ U j, (q x : W) ∈ F j)
    (d : Homology i ↥(⋃ j, F j)) : (setMap i (front F) (copy_mapsTo _ hy)).hom d = 0 := by
  classical
  obtain ⟨_⟩ := nonempty_fintype J
  obtain ⟨v, η, hv, hvc, h₀, h₁, h₂⟩ := exists_fading hU hcov
  -- the height in the collar of the mirror `j`; it goes to `1` with the time `t`
  obtain ⟨θ, hθ⟩ : ∃ θ : J → unitInterval × ↥(⋃ j, F j) → ℝ,
      ∀ j z, θ j z = η j z.2 + (z.1 : ℝ) * (1 - η j z.2) := ⟨_, fun _ _ ↦ rfl⟩
  have hθ₀ : ∀ j x, θ j (0, x) = η j x := fun j x ↦ by
    have h : θ j (0, x) = η j x + ((0 : unitInterval) : ℝ) * (1 - η j x) := hθ j (0, x)
    rwa [Set.Icc.coe_zero, zero_mul, add_zero] at h
  have hθ₁ : ∀ j x, θ j (1, x) = 1 := fun j x ↦ by
    have h : θ j (1, x) = η j x + ((1 : unitInterval) : ℝ) * (1 - η j x) := hθ j (1, x)
    rwa [Set.Icc.coe_one, one_mul, add_sub_cancel] at h
  have hθc : ∀ j, Continuous (θ j) := fun j ↦ by
    rw [show θ j = fun z ↦ η j z.2 + (z.1 : ℝ) * (1 - η j z.2) from funext (hθ j)]
    fun_prop
  have hmem : ∀ (g : J → Bool) (z : unitInterval × ↥(⋃ j, F j)),
      (((q z.2 : W), fun j ↦ (val (g j) : ℝ) * θ j z) : W × (J → ℝ)) ∈ Reflected F := by
    intro g z
    change ∀ j, ((q z.2 : W) ∈ F j ∧ |(val (g j) : ℝ) * θ j z| ≤ 1) ∨
      |(val (g j) : ℝ) * θ j z| = 1
    intro j
    by_cases hz : z.2 ∈ U j
    · refine Or.inl ⟨hqU j z.2 hz, ?_⟩
      have a₁ := (h₂ j z.2).1
      have a₂ := sub_nonneg.2 (h₂ j z.2).2
      have a₃ := mul_nonneg z.1.2.1 a₂
      have a₄ := mul_nonneg (sub_nonneg.2 z.1.2.2) a₂
      rw [abs_mul, abs_val, one_mul, hθ, abs_of_nonneg (add_nonneg a₁ a₃)]
      linarith
    · right
      rw [hθ, h₁ j z.2 hz, sub_self, mul_zero, add_zero, mul_one, abs_val]
  have hoff : ∀ (g : J → Bool) (z : unitInterval × ↥(⋃ j, F j)),
      (⟨_, hmem g z⟩ : Reflected F) ∈ ({front F y}ᶜ : Set (Reflected F)) := by
    intro g z h
    have e : (q z.2 : W) = y := congrArg (down F) h
    exact hy (by
      rw [← e]
      exact (q z.2).2)
  -- the bent maps and their homotopies
  let B : (J → Bool) → C(unitInterval × ↥(⋃ j, F j), ({front F y}ᶜ : Set (Reflected F))) := fun g ↦
    ⟨fun z ↦ ⟨⟨_, hmem g z⟩, hoff g z⟩, (((continuous_subtypeVal.comp
      (q.continuous.comp continuous_snd)).prodMk
        (continuous_pi fun j ↦ continuous_const.mul (hθc j))).subtype_mk _).subtype_mk _⟩
  let p : (J → Bool) → C(↥(⋃ j, F j), ({front F y}ᶜ : Set (Reflected F))) := fun g ↦
    (B g).comp ⟨fun x ↦ (0, x), continuous_const.prodMk continuous_id⟩
  have hpg : ∀ g, homologyMap i (p g) = setMap i (copy F g) (copy_mapsTo g hy) := by
    intro g
    have e₁ : (p g).Homotopic ((restrictMap (copy F g) (copy_mapsTo g hy)).comp q) := by
      refine ⟨{ toContinuousMap := B g
                map_zero_left := fun _ ↦ rfl
                map_one_left := fun x ↦ ?_ }⟩
      refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun j ↦ ?_)))
      change (val (g j) : ℝ) * θ j (1, x) = val (g j)
      rw [hθ₁, mul_one]
    have e₂ : ((restrictMap (copy F g) (copy_mapsTo g hy)).comp q).Homotopic
        ((restrictMap (copy F g) (copy_mapsTo g hy)).comp (ContinuousMap.id _)) :=
      (ContinuousMap.Homotopic.refl _).comp hq
    exact homologyMap_eq_of_homotopic i (e₁.trans e₂)
  -- the bent maps cancel in pairs
  have hsum := sum_signed_eq_zero isOdd p hv hvc flipAt flipAt_flipAt flipAt_ne isOdd_flipAt (by
    intro j g x hx
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun l ↦ ?_)))
    change (val (flipAt j g l) : ℝ) * θ l (0, x) = (val (g l) : ℝ) * θ l (0, x)
    by_cases hl : l = j
    · subst hl
      rw [hθ₀, h₀ l x hx, mul_zero, mul_zero]
    · rw [flipAt_of_ne hl]) i d
  -- only the front is left
  have hrest : ∀ g : J → Bool, g ≠ (fun _ ↦ false) → (homologyMap i (p g)).hom d = 0 := by
    intro g hg
    let a : C(W, ({front F y}ᶜ : Set (Reflected F))) :=
      ⟨fun x ↦ ⟨copy F g x, copy_mem_of_ne hg y x⟩, (copy F g).continuous.subtype_mk _⟩
    have e₁ : setMap i (copy F g) (copy_mapsTo g hy)
        = homologyMap i (valMap (⋃ j, F j)) ≫ homologyMap i a :=
      homologyMap_comp i (valMap (⋃ j, F j)) a
    haveI := ModuleCat.subsingleton_of_isZero hW
    have e₂ : (homologyMap i (valMap (⋃ j, F j))).hom d = 0 := Subsingleton.elim _ _
    rw [hpg, e₁]
    exact (congrArg (fun x ↦ (homologyMap i a).hom x) e₂).trans (map_zero _)
  have h₃ : ∑ g : J → Bool, signed (isOdd g) ((homologyMap i (p g)).hom d)
      = signed (isOdd fun _ : J ↦ false) ((homologyMap i (p fun _ ↦ false)).hom d) :=
    Finset.sum_eq_single _ (fun g _ hg ↦ by rw [hrest g hg, signed_zero])
      fun h ↦ absurd (Finset.mem_univ _) h
  have h₄ := eq_zero_of_signed (h₃.symm.trans hsum)
  rwa [hpg] at h₄

/-- **The reflected space has top homology**, if it is a closed manifold of dimension `k + 1`. -/
theorem not_isZero_reflected [T2Space W] [CompactSpace W] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (hk : 1 ≤ k)
    (hE : Module.finrank ℝ E = k + 1) (hN : HasBalls E (Reflected F)) (hF : ∀ j, IsClosed (F j))
    {y : W} (hy : y ∉ ⋃ j, F j) (hW : IsZero (Homology k W))
    (hD : Function.Surjective
      (setIncl k (Set.subset_compl_singleton_iff.2 hy : (⋃ j, F j) ⊆ ({y}ᶜ : Set W))).hom)
    {U : J → Set ↥(⋃ j, F j)} (hU : ∀ j, IsOpen (U j)) (hcov : ⋃ j, U j = Set.univ)
    {q : C(↥(⋃ j, F j), ↥(⋃ j, F j))} (hq : q.Homotopic (ContinuousMap.id _))
    (hqU : ∀ j, ∀ x ∈ U j, (q x : W) ∈ F j) : ¬ IsZero (Homology (k + 1) (Reflected F)) := by
  have hDc : IsClosed (⋃ j, F j) := isClosed_iUnion_of_finite hF
  haveI : CompactSpace ↥(⋃ j, F j) := isCompact_iff_compactSpace.1 hDc.isCompact
  -- a ball around the point `y` of the front
  have hO : IsOpen ({m : Reflected F | m.1.1 ∈ (⋃ j, F j)ᶜ}
      ∩ ⋂ j, {m : Reflected F | 0 < m.1.2 j}) :=
    (hDc.isOpen_compl.preimage (down F).continuous).inter (isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const ((continuous_apply j).comp
        (continuous_snd.comp continuous_subtypeVal)))
  have hyO : front F y ∈ {m : Reflected F | m.1.1 ∈ (⋃ j, F j)ᶜ}
      ∩ ⋂ j, {m : Reflected F | 0 < m.1.2 j} := by
    refine ⟨hy, Set.mem_iInter.2 fun j ↦ ?_⟩
    change (0 : ℝ) < ((1 : ℤ) : ℝ)
    rw [Int.cast_one]
    exact one_pos
  obtain ⟨p, V, hV, hyV, hVO⟩ := hN (front F y) _ hO hyO
  have hfront : ∀ m ∈ V, front F (down F m) = m := fun m hm ↦
    front_down (hVO hm).1 fun j ↦ Set.mem_iInter.1 (hVO hm).2 j
  -- the small sphere around `y`
  obtain ⟨e⟩ := hV.nonempty_iso_int hk hE hyV
  obtain ⟨w, hw⟩ : ∃ w : Homology k ↥({front F y}ᶜ ∩ V), w ≠ 0 := by
    refine exists_ne_zero fun hz ↦ ?_
    have h : Subsingleton ℤ := ModuleCat.subsingleton_of_isZero (hz.of_iso e.symm)
    exact one_ne_zero (h.elim (1 : ℤ) 0)
  -- it dies in the complement of `y`
  have hr : Set.MapsTo (down F) ({front F y}ᶜ ∩ V) ({y}ᶜ : Set W) := fun m hm h ↦
    hm.1 ((hfront m hm.2).symm.trans (congrArg (front F) h))
  have hf : Set.MapsTo (front F) ({y}ᶜ : Set W) ({front F y}ᶜ : Set (Reflected F)) :=
    copy_mapsTo _ fun h ↦ h rfl
  have h₁ : (setIncl k (Set.inter_subset_left :
      {front F y}ᶜ ∩ V ⊆ ({front F y}ᶜ : Set (Reflected F)))).hom w = 0 := by
    have e₀ : restrictMap (ContinuousMap.id (Reflected F)) (mapsTo_id_of_subset
        (Set.inter_subset_left : {front F y}ᶜ ∩ V ⊆ ({front F y}ᶜ : Set (Reflected F))))
        = (restrictMap (front F) hf).comp (restrictMap (down F) hr) :=
      ContinuousMap.ext fun m ↦ Subtype.ext (hfront m.1 m.2.2).symm
    have e₁ : setIncl k (Set.inter_subset_left :
        {front F y}ᶜ ∩ V ⊆ ({front F y}ᶜ : Set (Reflected F)))
        = setMap k (down F) hr ≫ setMap k (front F) hf :=
      (congrArg (homologyMap k) e₀).trans (homologyMap_comp k _ _)
    obtain ⟨d, hd⟩ := hD ((setMap k (down F) hr).hom w)
    have e₂ := congrArg (fun m ↦ m.hom d) (setMap_comp k (ContinuousMap.id W) (front F)
      (mapsTo_id_of_subset (Set.subset_compl_singleton_iff.2 hy)) hf)
    have e₃ := front_eq_zero hy hW hU hcov hq hqU d
    rw [e₁]
    exact (congrArg (fun x ↦ (setMap k (front F) hf).hom x) hd).symm.trans (e₂.trans e₃)
  haveI := ModuleCat.subsingleton_of_isZero (hV.isZero hk)
  obtain ⟨a, ha⟩ := exists_mvδ_eq k isOpen_compl_singleton hV.isOpen w h₁ (Subsingleton.elim _ _)
  intro hz
  haveI := ModuleCat.subsingleton_of_isZero
    (isZero_homology_of_eq_univ hz (compl_singleton_union hyV))
  refine hw ?_
  rw [← ha, Subsingleton.elim a 0, map_zero]

end Mirrors

end

end AsphericalHopfQuestion.ManifoldDegree
