/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import GroupApproximation.HaglundCat0Group.Simple
import GroupApproximation.HaglundCat0Group.Solution
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known, at least one
where it holds and one where it fails, so that a definition that is accidentally always true or
always false is caught. Nothing here is part of the compared statement.

* `IsCAT0`: holds for the plane, fails for the integers (no geodesics) and for the plane with the
  maximum norm (geodesic triangles that are too thick).
* `IsCAT0Group`: holds for finite groups, fails for uncountable groups.
* `ComplexOfGroups`, `IsSimple`, `fundamentalGroup`: over one point the fundamental group is the
  local group; a complex over a triangle of cells with a nontrivial twisting element is not simple.
* `IsPath`: there is no path between two cells that are not connected.
* `HasCAT0Development`: holds over one point, fails for the projective plane with trivial local
  groups, whose fundamental group has an element of order 2 that would need a fixed point.
-/

set_option autoImplicit false

namespace HaglundCat0Group

open Metric

universe w

/-! ### CAT(0) spaces -/

theorem isCAT0_of_subsingleton (X : Type*) [MetricSpace X] [Subsingleton X] : IsCAT0 X where
  geodesic p q := ⟨fun _ => p, rfl, Subsingleton.elim _ _, fun s hs t ht => by
    rw [Subsingleton.elim q p, dist_self] at hs ht
    rw [dist_self, le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1, sub_self, abs_zero]⟩
  comparison p q r x y p' q' r' x' y' _ _ _ _ _ _ _ _ _ := by
    rw [Subsingleton.elim x y, dist_self]
    exact dist_nonneg

/-- The plane is a CAT(0) space. -/
example : IsCAT0 ℂ := isCAT0_of_stewart (isGeodesic_of_normed ℂ) (stewart_of_inner ℂ)

/-- The integers are not a CAT(0) space: no geodesic joins 0 and 1. -/
example : ¬ IsCAT0 ℤ := by
  intro h
  obtain ⟨c, h0, -, hc⟩ := h.geodesic 0 1
  have hd : dist (0 : ℤ) 1 = 1 := by rw [Int.dist_eq]; norm_num
  have k := hc 0 ⟨le_rfl, by rw [hd]; norm_num⟩ (1 / 2) ⟨by norm_num, by rw [hd]; norm_num⟩
  rw [h0, Int.dist_eq, Int.cast_zero, zero_sub, abs_neg, zero_sub, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at k
  have k3 : ((2 * |c (1 / 2)| : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    rw [k]
    norm_num
  have k4 : 2 * |c (1 / 2)| = 1 := by exact_mod_cast k3
  generalize |c (1 / 2)| = a at k4
  omega

/-- The plane with the maximum norm is not a CAT(0) space: `(1, 1)` and `(1, -1)` are both midpoints
of `(0, 0)` and `(2, 0)`. -/
example : ¬ IsCAT0 (ℝ × ℝ) := by
  intro h
  have d1 : dist ((0, 0) : ℝ × ℝ) (2, 0) = 2 := by
    simp only [Prod.dist_eq, Real.dist_eq]; norm_num
  have d2 : dist ((0, 0) : ℝ × ℝ) (1, 1) = 1 := by
    simp only [Prod.dist_eq, Real.dist_eq]; norm_num
  have d3 : dist ((1, 1) : ℝ × ℝ) (2, 0) = 1 := by
    simp only [Prod.dist_eq, Real.dist_eq]; norm_num
  have d4 : dist ((0, 0) : ℝ × ℝ) (1, -1) = 1 := by
    simp only [Prod.dist_eq, Real.dist_eq]; norm_num
  have d5 : dist ((1, -1) : ℝ × ℝ) (2, 0) = 1 := by
    simp only [Prod.dist_eq, Real.dist_eq]; norm_num
  have d6 : dist ((1, 1) : ℝ × ℝ) (1, -1) = 2 := by
    simp only [Prod.dist_eq, Real.dist_eq]; norm_num
  have e : ∀ a b : ℝ, dist (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) !₂[b, 0] = |a - b| :=
    fun a b => by
      rw [plane_dist, sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  have k := h.comparison (0, 0) (2, 0) (2, 0) (1, 1) (1, -1)
    !₂[0, 0] !₂[2, 0] !₂[2, 0] !₂[1, 0] !₂[1, 0]
    (by rw [e, d1]; norm_num) (by rw [e, d1]; norm_num) (by rw [dist_self, dist_self])
    (by rw [d1, d2, d3]; norm_num) (by rw [e, d2]; norm_num) (by rw [e, d3]; norm_num)
    (by rw [d1, d4, d5]; norm_num) (by rw [e, d4]; norm_num) (by rw [e, d5]; norm_num)
  rw [d6, dist_self] at k
  norm_num at k

/-! ### CAT(0) groups -/

/-- Finite groups are CAT(0) groups: they act on a point. -/
theorem isCAT0Group_of_finite (Q : Type*) [Group Q] [Finite Q] : IsCAT0Group Q :=
  ⟨PUnit, (inferInstance : MetricSpace PUnit), 1, ⟨PUnit.unit⟩, isCAT0_of_subsingleton _,
    fun _ => ⟨1, one_pos, Set.toFinite _⟩, Set.univ, isCompact_univ,
    fun x => ⟨1, x, Set.mem_univ _, rfl⟩⟩

/-- CAT(0) groups are countable. -/
theorem IsCAT0Group.countable {Γ : Type*} [Group Γ] (h : IsCAT0Group Γ) : Countable Γ := by
  obtain ⟨X, _, ρ, ⟨p⟩, hX, hprop, K, hK, hcov⟩ := h
  -- finitely many translates of a small ball around `k` come near a given point
  have s1 : ∀ k : X, ∃ r > 0, ∀ x : X,
      {γ : Γ | (ρ γ '' ball k r ∩ ball x r).Nonempty}.Finite := by
    intro k
    obtain ⟨r, hr, hfin⟩ := hprop k
    refine ⟨r / 4, by positivity, fun x => ?_⟩
    have near : ∀ γ ∈ {γ : Γ | (ρ γ '' ball k (r / 4) ∩ ball x (r / 4)).Nonempty},
        dist (ρ γ k) x < r / 2 := by
      rintro γ ⟨_, ⟨u, hu, rfl⟩, hy⟩
      have a : dist u k < r / 4 := hu
      have b : dist (ρ γ u) x < r / 4 := hy
      have c := dist_triangle (ρ γ k) (ρ γ u) x
      rw [(ρ γ).dist_eq, dist_comm k u] at c
      linarith
    rcases Set.eq_empty_or_nonempty
      {γ : Γ | (ρ γ '' ball k (r / 4) ∩ ball x (r / 4)).Nonempty} with he | ⟨γ₀, h₀⟩
    · rw [he]
      exact Set.finite_empty
    · refine (hfin.image fun δ => γ₀ * δ).subset
        fun γ hγ => ⟨γ₀⁻¹ * γ, ?_, mul_inv_cancel_left γ₀ γ⟩
      have a := near γ hγ
      have b := near γ₀ h₀
      have c := dist_triangle_right (ρ γ k) (ρ γ₀ k) x
      refine ⟨ρ (γ₀⁻¹ * γ) k, ⟨k, mem_ball_self hr, rfl⟩, ?_⟩
      have d : ρ γ₀ (ρ (γ₀⁻¹ * γ) k) = ρ γ k := by
        rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
      rw [mem_ball, ← (ρ γ₀).dist_eq, d]
      linarith
  -- the same for the compact set `K`
  have s2 : ∃ r > 0, ∀ x : X, {γ : Γ | (ρ γ '' K ∩ ball x r).Nonempty}.Finite := by
    refine hK.induction_on
      (p := fun s => ∃ r > 0, ∀ x : X, {γ : Γ | (ρ γ '' s ∩ ball x r).Nonempty}.Finite)
      ?_ ?_ ?_ ?_
    · refine ⟨1, one_pos, fun x => Set.finite_empty.subset ?_⟩
      rintro γ ⟨_, ⟨u, hu, _⟩, _⟩
      exact False.elim hu
    · rintro s t hst ⟨r, hr, hf⟩
      refine ⟨r, hr, fun x => (hf x).subset ?_⟩
      rintro γ ⟨_, ⟨u, hu, rfl⟩, hy⟩
      exact ⟨_, ⟨u, hst hu, rfl⟩, hy⟩
    · rintro s t ⟨r, hr, hf⟩ ⟨r', hr', hf'⟩
      refine ⟨min r r', lt_min hr hr', fun x => ((hf x).union (hf' x)).subset ?_⟩
      rintro γ ⟨_, ⟨u, hu | hu, rfl⟩, hy⟩
      · exact Or.inl ⟨_, ⟨u, hu, rfl⟩, ball_subset_ball (min_le_left _ _) hy⟩
      · exact Or.inr ⟨_, ⟨u, hu, rfl⟩, ball_subset_ball (min_le_right _ _) hy⟩
    · intro k _
      obtain ⟨r, hr, hf⟩ := s1 k
      exact ⟨ball k r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds k hr), r, hr, hf⟩
  obtain ⟨r, hr, hf⟩ := s2
  obtain ⟨F, -, hFfin, hF⟩ := hK.finite_cover_balls (half_pos hr)
  -- walk away from `p` along geodesics, in steps of length `r / 2`
  have s3 : ∀ n : ℕ, {γ : Γ | ∃ k ∈ K, dist p (ρ γ k) ≤ n * (r / 2)}.Countable := by
    intro n
    induction n with
    | zero =>
      refine ((hf p).subset ?_).countable
      rintro γ ⟨k, hk, hd⟩
      refine ⟨ρ γ k, ⟨k, hk, rfl⟩, ?_⟩
      rw [Nat.cast_zero, zero_mul] at hd
      rw [mem_ball, dist_comm]
      linarith
    | succ n ih =>
      refine ((Set.Countable.biUnion_iff ih).mpr fun δ _ =>
        (Set.Countable.biUnion_iff hFfin.countable).mpr fun f _ => (hf (ρ δ f)).countable).mono ?_
      rintro γ ⟨k, hk, hd⟩
      obtain ⟨y, hy1, hy2⟩ : ∃ y : X, dist p y ≤ n * (r / 2) ∧ dist y (ρ γ k) ≤ r / 2 := by
        obtain ⟨c, c0, c1, hc⟩ := hX.geodesic p (ρ γ k)
        push_cast at hd
        rcases le_total (dist p (ρ γ k)) (n * (r / 2)) with hle | hle
        · exact ⟨ρ γ k, hle, by rw [dist_self]; positivity⟩
        · have hn : 0 ≤ n * (r / 2) := by positivity
          refine ⟨c (n * (r / 2)), ?_, ?_⟩
          · have e := hc 0 ⟨le_rfl, dist_nonneg⟩ (n * (r / 2)) ⟨hn, hle⟩
            rw [c0] at e
            rw [e, zero_sub, abs_neg, abs_of_nonneg hn]
          · have e := hc (n * (r / 2)) ⟨hn, hle⟩ (dist p (ρ γ k)) ⟨dist_nonneg, le_rfl⟩
            rw [c1] at e
            rw [e, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith
      obtain ⟨δ, k', hk', rfl⟩ := hcov y
      obtain ⟨f, hfF, hkf⟩ := Set.mem_iUnion₂.mp (hF hk')
      refine Set.mem_iUnion₂.mpr ⟨δ, ⟨k', hk', hy1⟩,
        Set.mem_iUnion₂.mpr ⟨f, hfF, ρ γ k, ⟨k, hk, rfl⟩, ?_⟩⟩
      have a : dist k' f < r / 2 := hkf
      have b := dist_triangle (ρ γ k) (ρ δ k') (ρ δ f)
      rw [(ρ δ).dist_eq, dist_comm (ρ γ k) (ρ δ k')] at b
      rw [mem_ball]
      linarith
  have hcount : (Set.univ : Set Γ).Countable := by
    refine (Set.countable_iUnion s3).mono fun γ _ => ?_
    obtain ⟨_, k, hk, _⟩ := hcov p
    obtain ⟨n, hn⟩ := exists_nat_ge (dist p (ρ γ k) / (r / 2))
    exact Set.mem_iUnion.mpr ⟨n, k, hk, (div_le_iff₀ (half_pos hr)).mp hn⟩
  exact Set.countable_univ_iff.mp hcount

/-- The additive group of the real numbers is not a CAT(0) group. -/
example : ¬ IsCAT0Group (Multiplicative ℝ) := by
  intro h
  have : Countable ℝ := h.countable
  exact Cardinal.not_countable_real Set.countable_univ

/-! ### Complexes of groups over one point -/

/-- One cell and no arrows. -/
def pointScwol : Scwol.{0} where
  V := PUnit
  E _ _ := PEmpty
  comp a _ := PEmpty.elim a
  assoc a _ _ := PEmpty.elim a
  noLoops _ := ⟨fun a => PEmpty.elim a⟩

/-- The complex of groups over one point with the local group `Q`. -/
def pointComplex (Q : Type) [Group Q] : ComplexOfGroups.{0, 0} pointScwol where
  grp _ := Q
  ψ a := PEmpty.elim a
  ψ_injective a := PEmpty.elim a
  twist a _ := PEmpty.elim a
  conj a _ _ := PEmpty.elim a
  cocycle a _ _ := PEmpty.elim a

section Point

variable (Q : Type) [Group Q]

theorem pointComplex_isSimple : (pointComplex Q).IsSimple := fun a _ => PEmpty.elim a

theorem pointComplex_path {ρ σ : pointScwol.V} {c : (pointComplex Q).PathGroup}
    (hc : (pointComplex Q).IsPath ρ σ c) :
    ∃ q : (pointComplex Q).grp σ, c = (pointComplex Q).ofGrp σ q := by
  induction hc with
  | nil => exact ⟨1, ((pointComplex Q).grpHom ρ).map_one.symm⟩
  | grp _ x ih =>
    obtain ⟨q, rfl⟩ := ih
    exact ⟨q * x, ((pointComplex Q).ofGrp_mul _ q x).symm⟩
  | plus _ a _ => exact PEmpty.elim a
  | minus _ a _ => exact PEmpty.elim a

/-- The projection of the generators to the local group. -/
def pointGen : (pointComplex Q).Gen → Q :=
  Sum.elim (fun x => x.2) (fun e => PEmpty.elim e.2.2)

theorem pointGen_rel : ∀ r ∈ {r : FreeGroup (pointComplex Q).Gen | (pointComplex Q).Rel r},
    FreeGroup.lift (pointGen Q) r = 1 := by
  intro r hr
  have h1 : ∀ (σ : pointScwol.V) (x : (pointComplex Q).grp σ),
      FreeGroup.lift (pointGen Q) ((pointComplex Q).genGrp σ x) = x :=
    fun σ x => FreeGroup.lift_apply_of
  have hr' : (pointComplex Q).Rel r := hr
  cases hr' with
  | mul σ x y =>
    rw [map_mul, map_mul, map_inv, h1, h1, h1]
    exact mul_inv_cancel (G := Q) _
  | edge a _ => exact PEmpty.elim a
  | comp a _ => exact PEmpty.elim a

/-- Over one point the fundamental group is the local group. -/
theorem pointComplex_fundamentalGroup (σ₀ : pointScwol.V) :
    Nonempty (Q ≃* (pointComplex Q).fundamentalGroup σ₀) := by
  have hp : ∀ x : (pointComplex Q).grp σ₀,
      (pointComplex Q).grpHom σ₀ x ∈ (pointComplex Q).fundamentalGroup σ₀ := by
    intro x
    have h : (pointComplex Q).IsPath σ₀ σ₀ (1 * (pointComplex Q).ofGrp σ₀ x) :=
      ComplexOfGroups.IsPath.nil.grp x
    rw [one_mul] at h
    exact h
  have back : ∀ x : (pointComplex Q).grp σ₀,
      PresentedGroup.toGroup (pointGen_rel Q) ((pointComplex Q).ofGrp σ₀ x) = x :=
    fun x => PresentedGroup.toGroup.of (pointGen_rel Q) (x := Sum.inl ⟨σ₀, x⟩)
  have e : (pointComplex Q).grp σ₀ ≃* (pointComplex Q).fundamentalGroup σ₀ := by
    refine MulEquiv.ofBijective (((pointComplex Q).grpHom σ₀).codRestrict _ hp) ⟨?_, ?_⟩
    · intro x y hxy
      have h := congrArg (fun c : (pointComplex Q).fundamentalGroup σ₀ =>
        PresentedGroup.toGroup (pointGen_rel Q) (c : (pointComplex Q).PathGroup)) hxy
      exact (back x).symm.trans (h.trans (back y))
    · rintro ⟨c, hc⟩
      have hc' : (pointComplex Q).IsPath σ₀ σ₀ c := hc
      obtain ⟨q, rfl⟩ := pointComplex_path Q hc'
      exact ⟨q, rfl⟩
  exact ⟨e⟩

/-- The complex over one point has a CAT(0) development: a point. -/
theorem pointComplex_hasCAT0Development :
    (pointComplex Q).HasCAT0Development.{0, 0, w} PUnit.unit := by
  refine ⟨PUnit, (inferInstance : MetricSpace PUnit), 1, ⟨PUnit.unit⟩, inferInstance,
    isCAT0_of_subsingleton _,
    fun _ => ⟨PUnit.unit, 1, .nil, fun γ _ => ?_⟩⟩
  obtain ⟨q, hq⟩ := pointComplex_path Q (ComplexOfGroups.isPath_coe γ)
  exact ⟨q, by rw [one_mul, inv_one, mul_one]; exact hq⟩

end Point

/-- The conclusion of the main theorem is not true for every group: a finite group is a CAT(0) group
and is the fundamental group of a simple complex of finite groups with a CAT(0) development. -/
example (Q : Type) [Group Q] [Finite Q] : IsCAT0Group Q ∧
    ∃ (Y : Scwol.{0}) (G : ComplexOfGroups.{0, 0} Y) (σ₀ : Y.V), G.IsSimple ∧
      (∀ σ, Finite (G.grp σ)) ∧ G.HasCAT0Development.{0, 0, w} σ₀ ∧
        Nonempty (Q ≃* G.fundamentalGroup σ₀) :=
  ⟨isCAT0Group_of_finite Q, pointScwol, pointComplex Q, PUnit.unit, pointComplex_isSimple Q,
    fun _ => ‹Finite Q›, pointComplex_hasCAT0Development Q,
    pointComplex_fundamentalGroup Q PUnit.unit⟩

/-! ### A complex of groups that is not simple -/

/-- Three cells `0`, `1`, `2` with one arrow from each to each larger one. -/
def chain : Scwol.{0} where
  V := Fin 3
  E i j := PLift (i < j)
  comp a b := ⟨b.down.trans a.down⟩
  assoc _ _ _ := rfl
  noLoops i := ⟨fun a => lt_irrefl i a.down⟩

/-- All local groups have order 2, all homomorphisms are the identity, and the twisting element is
not trivial. -/
def twisted : ComplexOfGroups.{0, 0} chain where
  grp _ := Multiplicative (ZMod 2)
  ψ _ := MonoidHom.id _
  ψ_injective _ := Function.injective_id
  twist _ _ := Multiplicative.ofAdd 1
  conj _ _ _ := mul_inv_cancel_comm _ _
  cocycle _ _ _ := rfl

example : ¬ twisted.IsSimple := by
  intro h
  have k : Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
    h (ρ := (0 : Fin 3)) (σ := (1 : Fin 3)) (τ := (2 : Fin 3))
      (PLift.up (by decide) : PLift ((1 : Fin 3) < 2))
      (PLift.up (by decide) : PLift ((0 : Fin 3) < 1))
  exact absurd k (by decide)

/-! ### Two cells that are not connected -/

/-- Two cells and no arrows. -/
def twoPoints : Scwol.{0} where
  V := Bool
  E _ _ := PEmpty
  comp a _ := PEmpty.elim a
  assoc a _ _ := PEmpty.elim a
  noLoops _ := ⟨fun a => PEmpty.elim a⟩

theorem eq_of_isPath_twoPoints (G : ComplexOfGroups.{0, 0} twoPoints) {ρ σ : twoPoints.V}
    {c : G.PathGroup} (h : G.IsPath ρ σ c) : ρ = σ := by
  induction h with
  | nil => rfl
  | grp _ _ ih => exact ih
  | plus _ a _ => exact PEmpty.elim a
  | minus _ a _ => exact PEmpty.elim a

example (G : ComplexOfGroups.{0, 0} twoPoints) (c : G.PathGroup) :
    ¬ G.IsPath (false : Bool) (true : Bool) c := fun h =>
  Bool.false_ne_true (eq_of_isPath_twoPoints G h)

/-! ### The projective plane -/

/-- The cells of the projective plane with one cell in each dimension. -/
inductive Cell
  | face
  | edge
  | vertex

/-- The face is a polygon with two sides, both glued to the edge, and the edge has two ends, both
glued to the vertex. So there are two arrows each from the face to the edge, from the edge to the
vertex and from the face to the vertex. -/
inductive Arrow : Cell → Cell → Type
  | side (b : Bool) : Arrow .face .edge
  | tip (b : Bool) : Arrow .edge .vertex
  | corner (b : Bool) : Arrow .face .vertex

/-- The two sides pass through the edge in opposite directions. -/
def Arrow.comp : ∀ {ρ σ τ : Cell}, Arrow σ τ → Arrow ρ σ → Arrow ρ τ
  | _, _, _, .tip a, .side b => .corner (xor a b)

/-- The projective plane. -/
def projectivePlane : Scwol.{0} where
  V := Cell
  E := Arrow
  comp := Arrow.comp
  assoc a b c := by
    cases a <;> cases b
    cases c
  noLoops σ := ⟨fun a => by cases a⟩

/-- The projective plane with trivial local groups. -/
def trivialGroups : ComplexOfGroups.{0, 0} projectivePlane where
  grp _ := PUnit
  ψ _ := 1
  ψ_injective _ := fun _ _ _ => rfl
  twist _ _ := 1
  conj _ _ _ := rfl
  cocycle _ _ _ := rfl

theorem trivialGroups_isSimple : trivialGroups.IsSimple := fun _ _ => rfl

/-- The values of a homomorphism to the group of order 2. -/
def Arrow.val : ∀ {σ τ : Cell}, Arrow σ τ → Multiplicative (ZMod 2)
  | _, _, .side b => if b then Multiplicative.ofAdd 1 else 1
  | _, _, .tip b => if b then 1 else Multiplicative.ofAdd 1
  | _, _, .corner b => if b then 1 else Multiplicative.ofAdd 1

theorem Arrow.val_comp {ρ σ τ : Cell} (a : Arrow σ τ) (b : Arrow ρ σ) :
    a.val * b.val = (Arrow.comp a b).val := by
  cases a <;> cases b
  rename_i a b
  cases a <;> cases b <;> decide

/-- The values on all generators. -/
def planeGen : trivialGroups.Gen → Multiplicative (ZMod 2) :=
  Sum.elim (fun _ => 1) (fun e => Arrow.val e.2.2)

theorem planeGen_rel : ∀ r ∈ {r : FreeGroup trivialGroups.Gen | trivialGroups.Rel r},
    FreeGroup.lift planeGen r = 1 := by
  intro r hr
  have h1 : ∀ (σ : projectivePlane.V) (x : trivialGroups.grp σ),
      FreeGroup.lift planeGen (trivialGroups.genGrp σ x) = 1 :=
    fun σ x => FreeGroup.lift_apply_of
  have h2 : ∀ {σ τ : projectivePlane.V} (a : projectivePlane.E σ τ),
      FreeGroup.lift planeGen (trivialGroups.genEdge a) = Arrow.val a :=
    fun a => FreeGroup.lift_apply_of
  have hr' : trivialGroups.Rel r := hr
  cases hr' with
  | mul σ x y => simp only [map_mul, map_inv, h1, mul_one, inv_one]
  | edge a x => simp only [map_mul, map_inv, h1, h2, mul_one, inv_one, mul_inv_cancel]
  | comp a b =>
    simp only [map_mul, map_inv, h1, h2, one_mul]
    exact mul_inv_eq_one.mpr (Arrow.val_comp a b)

theorem trivialGroups_ofGrp (σ : projectivePlane.V) (x : trivialGroups.grp σ) :
    trivialGroups.ofGrp σ x = 1 := (trivialGroups.grpHom σ).map_one

theorem trivialGroups_ofEdge_mul {ρ σ τ : projectivePlane.V} (a : projectivePlane.E σ τ)
    (b : projectivePlane.E ρ σ) : trivialGroups.ofEdge a * trivialGroups.ofEdge b =
      trivialGroups.ofEdge (projectivePlane.comp a b) := by
  rw [ComplexOfGroups.ofEdge_mul, trivialGroups_ofGrp, one_mul]

/-- An arrow of the projective plane as an element of `FG(Y)`. -/
def planeEdge {σ τ : Cell} (a : Arrow σ τ) : trivialGroups.PathGroup :=
  trivialGroups.ofEdge (Y := projectivePlane) a

theorem planeEdge_mul {ρ σ τ : Cell} (a : Arrow σ τ) (b : Arrow ρ σ) :
    planeEdge a * planeEdge b = planeEdge (Arrow.comp a b) :=
  trivialGroups_ofEdge_mul a b

/-- The projective plane with trivial local groups has no CAT(0) development: its fundamental group
has an element of order 2, which would fix a point. -/
example : ¬ trivialGroups.HasCAT0Development.{0, 0, w} Cell.vertex := by
  rintro ⟨X, _, ρ, hX, hcomp, hcat, hstab⟩
  -- the loop through the edge
  have hp : trivialGroups.IsPath Cell.vertex Cell.vertex
      (1 * planeEdge (.tip false) * (planeEdge (.tip true))⁻¹) :=
    (ComplexOfGroups.IsPath.nil.plus (Y := projectivePlane) (Arrow.tip false)).minus
      (Arrow.tip true)
  rw [one_mul] at hp
  -- its square is trivial
  have e1 : planeEdge (.tip false) * planeEdge (.side false) =
      planeEdge (.tip true) * planeEdge (.side true) := by
    rw [planeEdge_mul, planeEdge_mul]
    rfl
  have e2 : planeEdge (.tip false) * planeEdge (.side true) =
      planeEdge (.tip true) * planeEdge (.side false) := by
    rw [planeEdge_mul, planeEdge_mul]
    rfl
  have e3 : (planeEdge (.tip true))⁻¹ * planeEdge (.tip false) =
      planeEdge (.side false) * (planeEdge (.side true))⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    exact e2
  have hsq : (planeEdge (.tip false) * (planeEdge (.tip true))⁻¹) ^ 2 = 1 := by
    calc (planeEdge (.tip false) * (planeEdge (.tip true))⁻¹) ^ 2
        = planeEdge (.tip false) * ((planeEdge (.tip true))⁻¹ * planeEdge (.tip false)) *
            (planeEdge (.tip true))⁻¹ := by rw [pow_two]; group
      _ = (planeEdge (.tip false) * planeEdge (.side false)) *
            (planeEdge (.tip true) * planeEdge (.side true))⁻¹ := by rw [e3]; group
      _ = 1 := by rw [e1, mul_inv_cancel]
  -- but it is not trivial
  have hne : planeEdge (.tip false) * (planeEdge (.tip true))⁻¹ ≠ 1 := by
    intro h
    have back : ∀ {σ τ : Cell} (a : Arrow σ τ),
        PresentedGroup.toGroup planeGen_rel (planeEdge a) = a.val := fun {σ τ} a =>
      PresentedGroup.toGroup.of planeGen_rel (x := Sum.inr ⟨σ, τ, a⟩)
    have k := congrArg (PresentedGroup.toGroup planeGen_rel) h
    rw [map_mul, map_inv, map_one, back, back] at k
    exact absurd k (by decide)
  -- it would fix a point, so it would lie in a conjugate of a trivial group
  obtain ⟨c, hc⟩ : ∃ c : trivialGroups.fundamentalGroup Cell.vertex,
      (c : trivialGroups.PathGroup) = planeEdge (.tip false) * (planeEdge (.tip true))⁻¹ :=
    ⟨⟨_, hp⟩, rfl⟩
  have hc2 : c ^ 2 = 1 := Subtype.ext (by
    rw [Subgroup.coe_pow, hc, hsq]
    rfl)
  obtain ⟨x, hx⟩ := hcat.exists_fixed (ρ c) 2 two_pos (by rw [← map_pow, hc2, map_one])
  obtain ⟨σ, p, -, hstab'⟩ := hstab x
  obtain ⟨g, hg⟩ := hstab' c hx
  apply hne
  rw [← hc, hg, trivialGroups_ofGrp σ g, mul_one, mul_inv_cancel]

end HaglundCat0Group
