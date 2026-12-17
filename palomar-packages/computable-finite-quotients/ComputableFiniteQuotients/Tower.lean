/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ComputableFiniteQuotients.Base
public import ComputableFiniteQuotients.HNNCentralizer
public import ComputableFiniteQuotients.HNNDescent
public import ComputableFiniteQuotients.Marking

/-!
# Letters that move points

Let `T` be a set of points of `Base P H`.  A `Letter` moves the points of one affine family to the
points of another one, `(p, e u * s)` to `(p', e' u * s')` for all `u` in `H`.  It is `Good` for `T`
if it moves points of `T` to points of `T` and other points to other points.

For finitely many good letters a tower of HNN extensions gives a finitely presented group `W` that
contains `Base P H`, in which each letter becomes a conjugation by an element, and in which these
elements together with the points in `T` generate no new element of `Base P H` (`exists_tower`).

Suppose that good letters lead from every point of `T` to one point `h` of `T`.  Then the subgroup
of the points in `T` is the intersection of `Base P H` with a finitely generated subgroup of `W`
(`exists_fg_subgroup`).  One more stable letter, which commutes with this subgroup, gives a finitely
presented group that contains the group `Secret T₁` (`exists_overgroup_of_letters`).
No embedding theorem is used.
-/

@[expose] public section

set_option autoImplicit false

namespace ComputableFiniteQuotients
namespace FiniteShadows

open Higman

/-! ## An injective map of HNN extensions -/

section Cent

variable {K W : Type} [Group K] [Group W]

/-- Let `j` be a homomorphism from `K` to `W` and `N` a subgroup of `W`.  A stable letter for the
preimage of `N` goes to a stable letter for `N`. -/
def centMap (j : K →* W) (N : Subgroup W) : CentHNN (N.comap j) →* CentHNN N :=
  HNNExtension.lift (HNNExtension.of.comp j) HNNExtension.t fun x ↦
    HNNExtension.t_mul_of (φ := MulEquiv.refl N) ⟨j x, x.2⟩

theorem centMap_of (j : K →* W) (N : Subgroup W) (x : K) :
    centMap j N (HNNExtension.of x) = HNNExtension.of (j x) :=
  HNNExtension.lift_of _ _ _ _

theorem centMap_t (j : K →* W) (N : Subgroup W) :
    centMap j N HNNExtension.t = HNNExtension.t :=
  HNNExtension.lift_t _ _ _

/-- If `j` is injective, so is the map of HNN extensions: it sends reduced words to reduced
words. -/
theorem centMap_injective {j : K →* W} (hj : Function.Injective j) (N : Subgroup W) :
    Function.Injective (centMap j N) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨d⟩ := HNNExtension.NormalWord.TransversalPair.nonempty K (N.comap j) (N.comap j)
  obtain ⟨w, hw⟩ : ∃ w : HNNExtension.NormalWord.ReducedWord K (N.comap j) (N.comap j),
      w.prod (MulEquiv.refl (N.comap j)) = x := by
    refine ⟨(x • (HNNExtension.NormalWord.empty : HNNExtension.NormalWord d)).toReducedWord, ?_⟩
    rw [HNNExtension.NormalWord.prod_smul, HNNExtension.NormalWord.prod_empty, mul_one]
  obtain ⟨g, l, hc⟩ := w
  let l' : List (ℤˣ × W) := l.map fun q ↦ (q.1, j q.2)
  have hc' : l'.IsChain
      (fun a b : ℤˣ × W ↦ a.2 ∈ HNNExtension.toSubgroup N N a.1 → a.1 = b.1) := by
    refine (List.isChain_map _).mpr (hc.imp fun a b hab ha ↦ hab ?_)
    rw [toSubgroup_self] at ha ⊢
    exact ha
  have hl : ∀ m : List (ℤˣ × K),
      centMap j N ((m.map (HNNDescent.letter (MulEquiv.refl (N.comap j)))).prod) =
        ((m.map fun q ↦ (q.1, j q.2)).map (HNNDescent.letter (MulEquiv.refl N))).prod := by
    intro m
    induction m with
    | nil => exact map_one _
    | cons q m ih =>
      have h1 : centMap j N (HNNDescent.letter (MulEquiv.refl (N.comap j)) q) =
          HNNDescent.letter (MulEquiv.refl N) (q.1, j q.2) := by
        change centMap j N (HNNExtension.t ^ ((q.1 : ℤˣ) : ℤ) * HNNExtension.of q.2) =
          HNNExtension.t ^ ((q.1 : ℤˣ) : ℤ) * HNNExtension.of (j q.2)
        rw [map_mul, map_zpow, centMap_t, centMap_of]
      rw [List.map_cons, List.prod_cons, map_mul, ih]
      exact congrArg (· * ((m.map fun q ↦ (q.1, j q.2)).map
        (HNNDescent.letter (MulEquiv.refl N))).prod) h1
  have hw' : centMap j N x = HNNDescent.gword (MulEquiv.refl N) (j g) l' := by
    rw [← hw]
    change centMap j N (HNNDescent.gword (MulEquiv.refl (N.comap j)) g l) = _
    rw [HNNDescent.gword, map_mul, hl, centMap_of]
    rfl
  have hnil : l' = [] := by
    refine HNNDescent.eq_nil_of_isChain (MulEquiv.refl N) (j g) l' hc' ?_
    rw [← hw', hx]
    exact one_mem _
  have hl0 : l = [] := List.map_eq_nil_iff.mp hnil
  subst hl0
  have hg : HNNExtension.of (j g) = (1 : CentHNN N) := by
    rw [← hx, hw', hnil, HNNDescent.gword_nil]
  have hg1 : g = 1 := by
    refine hj ((of_injective_centHNN N) ?_)
    rw [hg, map_one, map_one]
  rw [← hw]
  change HNNDescent.gword (MulEquiv.refl (N.comap j)) g [] = 1
  rw [HNNDescent.gword_nil, hg1, map_one]

end Cent

/-! ## Letters -/

variable {P H : Type} [Group H]

/-- A letter moves the point `(p, e u * s)` to the point `(p', e' u * s')`, for every `u`. -/
structure Letter (P H : Type) [Group H] where
  /-- The place of the points that are moved. -/
  p : P
  /-- The shift of the points that are moved. -/
  s : H
  /-- The linear part of the points that are moved. -/
  e : H →* H
  /-- The linear part is injective. -/
  inj : Function.Injective e
  /-- The place after the move. -/
  p' : P
  /-- The shift after the move. -/
  s' : H
  /-- The linear part after the move. -/
  e' : H →* H
  /-- The linear part after the move is injective. -/
  inj' : Function.Injective e'

namespace Letter

/-- A letter is good for `T` if it moves points of `T` to points of `T`, and other points to other
points. -/
def Good (T : Set (P × H)) (r : Letter P H) : Prop :=
  ∀ u, (r.p, r.e u * r.s) ∈ T ↔ (r.p', r.e' u * r.s') ∈ T

/-- The letter moves the point `x` to the point `y`. -/
def Moves (r : Letter P H) (x y : P × H) : Prop :=
  ∃ u, x = (r.p, r.e u * r.s) ∧ y = (r.p', r.e' u * r.s')

end Letter

/-- **The tower.**  Let `P` be finite and `H` finitely presented.  For finitely many good letters
there is a finitely presented group `W` that contains `Base P H`, with finitely many elements that
move the points as the letters do.  These elements and the points in `T` generate no new element of
`Base P H`. -/
theorem exists_tower [Finite P] [Group.IsFinitelyPresented H] (T : Set (P × H))
    (l : List (Letter P H)) (hl : ∀ r ∈ l, r.Good T) :
    ∃ (W : Type) (_ : Group W) (_ : Group.IsFinitelyPresented W) (ι : Base P H →* W) (F : Set W),
      Function.Injective ι ∧ F.Finite ∧
        (∀ g, ι g ∈ Subgroup.closure (ι '' (pts T : Set (Base P H)) ∪ F) → g ∈ pts T) ∧
          ∀ r ∈ l, ∃ f ∈ F, ∀ x y, r.Moves x y → f * ι (pt x.1 x.2) * f⁻¹ = ι (pt y.1 y.2) := by
  induction l with
  | nil =>
    refine ⟨Base P H, inferInstance, isFinitelyPresented_base P H, MonoidHom.id _, ∅,
      Function.injective_id, Set.finite_empty, fun g hg ↦ ?_, fun r hr ↦ ?_⟩
    · refine (Subgroup.closure_le (pts T)).mpr ?_ hg
      rintro y (⟨x, hx, rfl⟩ | hy)
      · exact hx
      · exact absurd hy (Set.notMem_empty y)
    · exact absurd hr List.not_mem_nil
  | cons r l ih =>
    obtain ⟨W, _, _, ι, F, hι, hF, hT, hm⟩ := ih fun r' hr' ↦ hl r' (List.mem_cons_of_mem _ hr')
    have hr : r.Good T := hl r List.mem_cons_self
    let α : Base Unit H →* W := ι.comp (aff r.p r.s r.e)
    let β : Base Unit H →* W := ι.comp (aff r.p' r.s' r.e')
    have hα : Function.Injective α := hι.comp (aff_injective r.p r.s r.inj)
    have hβ : Function.Injective β := hι.comp (aff_injective r.p' r.s' r.inj')
    let φ : α.range ≃* β.range := (MonoidHom.ofInjective hα).symm.trans (MonoidHom.ofInjective hβ)
    have hφ : ∀ x : Base Unit H, φ ⟨α x, ⟨x, rfl⟩⟩ = ⟨β x, ⟨x, rfl⟩⟩ := by
      intro x
      have h1 : (MonoidHom.ofInjective hα).symm ⟨α x, ⟨x, rfl⟩⟩ = x :=
        (MulEquiv.symm_apply_eq _).mpr (Subtype.ext rfl)
      change MonoidHom.ofInjective hβ ((MonoidHom.ofInjective hα).symm ⟨α x, ⟨x, rfl⟩⟩) = _
      rw [h1]
      exact Subtype.ext rfl
    have hgood : ∀ x : Base Unit H,
        aff r.p r.s r.e x ∈ pts T ↔ aff r.p' r.s' r.e' x ∈ pts T := by
      intro x
      have h1 : {y : Unit × H | (r.p, r.e y.2 * r.s) ∈ T} =
          {y : Unit × H | (r.p', r.e' y.2 * r.s') ∈ T} := Set.ext fun y ↦ hr y.2
      rw [aff_mem_pts r.p r.s r.inj, aff_mem_pts r.p' r.s' r.inj', h1]
    have hsub : ∀ g ∈ pts T,
        ι g ∈ Subgroup.closure (ι '' (pts T : Set (Base P H)) ∪ F) := fun g hg ↦
      Subgroup.subset_closure (Or.inl ⟨g, hg, rfl⟩)
    have hst : HNNDescent.Stable φ (Subgroup.closure (ι '' (pts T : Set (Base P H)) ∪ F)) := by
      constructor
      · rintro ⟨_, x, rfl⟩ hx
        rw [hφ x]
        exact hsub _ ((hgood x).mp (hT _ hx))
      · rintro ⟨_, x, rfl⟩ hx
        rw [← hφ x, MulEquiv.symm_apply_apply]
        exact hsub _ ((hgood x).mpr (hT _ hx))
    have : Group.IsFinitelyPresented (Base Unit H) := isFinitelyPresented_base Unit H
    have : Group.FG (Base Unit H) := ProductFinitePresentation.fg_of_isFinitelyPresented _
    have : Group.FG α.range := Group.fg_of_surjective α.rangeRestrict_surjective
    refine ⟨HNNExtension W α.range β.range φ, inferInstance,
      HNNFinitePresentation.isFinitelyPresented_hnnExtension φ, HNNExtension.of.comp ι,
      HNNExtension.of '' F ∪ {HNNExtension.t}, (HNNExtension.of_injective (φ := φ)).comp hι,
      (hF.image _).union (Set.finite_singleton _), fun g hg ↦ ?_, fun r' hr' ↦ ?_⟩
    · refine hT g (HNNDescent.mem_of_mem_closure_subset φ hst
        (ι '' (pts T : Set (Base P H)) ∪ F) Subgroup.subset_closure
        (Subgroup.closure_mono ?_ hg))
      rintro y (⟨x, hx, rfl⟩ | ⟨f, hf, rfl⟩ | hy)
      · exact Or.inl ⟨ι x, Or.inl ⟨x, hx, rfl⟩, rfl⟩
      · exact Or.inl ⟨f, Or.inr hf, rfl⟩
      · exact Or.inr hy
    · rcases List.mem_cons.mp hr' with h0 | hr'
      · rw [h0]
        refine ⟨HNNExtension.t, Or.inr rfl, ?_⟩
        rintro _ _ ⟨u, rfl, rfl⟩
        have h1 := HNNExtension.equiv_eq_conj (φ := φ) ⟨α (pt () u), ⟨pt () u, rfl⟩⟩
        rw [hφ (pt () u)] at h1
        have h2 : α (pt () u) = ι (pt r.p (r.e u * r.s)) :=
          congrArg ι (aff_pt r.p r.s r.e u)
        have h3 : β (pt () u) = ι (pt r.p' (r.e' u * r.s')) :=
          congrArg ι (aff_pt r.p' r.s' r.e' u)
        change (HNNExtension.of (β (pt () u)) : HNNExtension W α.range β.range φ) =
          HNNExtension.t * HNNExtension.of (α (pt () u)) * HNNExtension.t⁻¹ at h1
        rw [h2, h3] at h1
        exact h1.symm
      · obtain ⟨f, hf, h1⟩ := hm r' hr'
        refine ⟨HNNExtension.of f, Or.inl ⟨f, hf, rfl⟩, fun x y hxy ↦ ?_⟩
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← h1 x y hxy, map_mul, map_mul, map_inv]

/-- **The points of `T` as the trace of a finitely generated subgroup.**  Let `P` be finite and `H`
finitely presented.  Suppose that finitely many good letters lead from every point of `T` to one
point `h` of `T`.  Then the subgroup of the points in `T` is the preimage of a finitely generated
subgroup of a finitely presented group. -/
theorem exists_fg_subgroup [Finite P] [Group.IsFinitelyPresented H] (T : Set (P × H))
    (l : List (Letter P H)) (hl : ∀ r ∈ l, r.Good T) (h : P × H) (hT : h ∈ T)
    (hc : ∀ x ∈ T, Relation.ReflTransGen (fun x y ↦ ∃ r ∈ l, r.Moves x y) x h) :
    ∃ (W : Type) (_ : Group W) (_ : Group.IsFinitelyPresented W) (ι : Base P H →* W)
      (N : Subgroup W), Function.Injective ι ∧ N.FG ∧ N.comap ι = pts T := by
  obtain ⟨W, _, hW, ι, F, hι, hF, h1, h2⟩ := exists_tower T l hl
  refine ⟨W, inferInstance, hW, ι, Subgroup.closure (insert (ι (pt h.1 h.2)) F), hι,
    (Subgroup.fg_iff _).mpr ⟨_, rfl, hF.insert _⟩, le_antisymm (fun g hg ↦ h1 g ?_) ?_⟩
  · refine (Subgroup.closure_le _).mpr ?_ hg
    rintro y (rfl | hy)
    · exact Subgroup.subset_closure
        (Or.inl ⟨pt h.1 h.2, pt_mem_pts (p := h.1) (h := h.2) hT, rfl⟩)
    · exact Subgroup.subset_closure (Or.inr hy)
  · have key : ∀ x, Relation.ReflTransGen (fun x y ↦ ∃ r ∈ l, r.Moves x y) x h →
        ι (pt x.1 x.2) ∈ Subgroup.closure (insert (ι (pt h.1 h.2)) F) := by
      intro x hx
      induction hx using Relation.ReflTransGen.head_induction_on with
      | refl => exact Subgroup.subset_closure (Set.mem_insert _ _)
      | head hab _ ih =>
        obtain ⟨r, hr, hxy⟩ := hab
        obtain ⟨f, hf, h3⟩ := h2 r hr
        have hf' : f ∈ Subgroup.closure (insert (ι (pt h.1 h.2)) F) :=
          Subgroup.subset_closure (Set.mem_insert_of_mem _ hf)
        have h4 := mul_mem (mul_mem (inv_mem hf') ih) hf'
        rw [← h3 _ _ hxy] at h4
        have h5 : ∀ z : W, f⁻¹ * (f * z * f⁻¹) * f = z := fun z ↦ by group
        rwa [h5] at h4
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact key x (hc x hx)

/-- **An overgroup from letters.**  Let `P` be finite and `H` finitely presented.  Suppose that
finitely many good letters lead from every point of `T` to one point `h` of `T`, and that on some
line the points of `T` are those with number in `T₁`.  Then the group `Secret T₁` lies in a finitely
presented group. -/
theorem exists_overgroup_of_letters [Finite P] [Group.IsFinitelyPresented H] (T : Set (P × H))
    (l : List (Letter P H)) (hl : ∀ r ∈ l, r.Good T) (h : P × H) (hT : h ∈ T)
    (hc : ∀ x ∈ T, Relation.ReflTransGen (fun x y ↦ ∃ r ∈ l, r.Moves x y) x h)
    (T₁ : Set ℕ) (p₀ : P) (s₀ : H) (e₀ : Multiplicative ℤ →* H) (he : Function.Injective e₀)
    (hT₁ : ∀ n : ℤ, (p₀, e₀ (Multiplicative.ofAdd n) * s₀) ∈ T ↔ ∃ t ∈ T₁, n = (t : ℤ)) :
    ∃ (W : Type) (_ : Group W) (_ : Group.IsFinitelyPresented W) (i : Secret T₁ →* W),
      Function.Injective i := by
  obtain ⟨W, _, _, ι, N, hι, hN, hNT⟩ := exists_fg_subgroup T l hl h hT hc
  let j : Base Unit (Multiplicative ℤ) →* W := ι.comp (aff p₀ s₀ e₀)
  have hj : Function.Injective j := hι.comp (aff_injective p₀ s₀ he)
  have hL : N.comap j =
      pts {y : Unit × Multiplicative ℤ | (p₀, e₀ y.2 * s₀) ∈ T} :=
    SetLike.ext fun x ↦ (Iff.of_eq (congrArg (aff p₀ s₀ e₀ x ∈ ·) hNT)).trans
      (aff_mem_pts p₀ s₀ he T x)
  -- the group `Secret T₁` maps to the HNN extension of the line
  let b : Base Unit (Multiplicative ℤ) := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have hb : ∀ t : ℕ, turn (pt () 1) b t = pt () (Multiplicative.ofAdd (t : ℤ)) := by
    intro t
    have h1 : b ^ t = SemidirectProduct.inr (Multiplicative.ofAdd (t : ℤ)) := by
      change (SemidirectProduct.inr (Multiplicative.ofAdd 1) :
        Base Unit (Multiplicative ℤ)) ^ t = _
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    rw [turn, h1, conj_pt, mul_one]
  obtain ⟨θ, hθa, hθb, hθc⟩ := Secret.exists_hom (T := T₁)
    (HNNExtension.of (pt () 1) : CentHNN (N.comap j)) (HNNExtension.of b) HNNExtension.t (by
      intro t ht
      rw [← map_turn (HNNExtension.of : _ →* CentHNN (N.comap j)) (pt () 1) b t, hb]
      refine (commute_t_of_iff _ _).mpr ?_
      rw [hL]
      exact pt_mem_pts ((hT₁ t).mpr ⟨t, ht, rfl⟩))
  -- and back
  obtain ⟨κ, hκ1, hκ2⟩ := exists_base_hom (P := Unit)
    (zpowersHom (Secret T₁) Secret.b) fun _ ↦ Secret.a
  have hκ : N.comap j ≤ (Subgroup.centralizer {(Secret.c : Secret T₁)}).comap κ := by
    rw [hL, pts, Subgroup.closure_le]
    rintro _ ⟨⟨_, n⟩, hn, rfl⟩
    obtain ⟨t, ht, hnt⟩ := (hT₁ (Multiplicative.toAdd n)).mp hn
    have h1 : κ (pt () n) = turn Secret.a Secret.b t := by
      have h2 : zpowersHom (Secret T₁) Secret.b n = Secret.b ^ t := by
        rw [zpowersHom_apply, hnt, zpow_natCast]
      rw [hκ1, h2]
      rfl
    change κ (pt () n) ∈ Subgroup.centralizer {(Secret.c : Secret T₁)}
    rw [h1]
    refine Subgroup.mem_centralizer_iff.mpr fun c hc ↦ ?_
    rw [Set.mem_singleton_iff.mp hc]
    exact (Secret.commute ht).eq
  let ν : CentHNN (N.comap j) →* Secret T₁ := HNNExtension.lift κ Secret.c fun x ↦
    Subgroup.mem_centralizer_iff.mp (Subgroup.mem_comap.mp (hκ x.2)) _ (Set.mem_singleton _)
  have hν : ν.comp θ = MonoidHom.id _ := by
    refine PresentedGroup.ext fun k ↦ ?_
    match k with
    | 0 =>
      change ν (θ Secret.a) = Secret.a
      rw [hθa]
      refine ((HNNExtension.lift_of _ _ _ _).trans (hκ1 () 1)).trans ?_
      rw [map_one, one_mul, inv_one, mul_one]
    | 1 =>
      change ν (θ Secret.b) = Secret.b
      rw [hθb]
      refine ((HNNExtension.lift_of _ _ _ _).trans (hκ2 (Multiplicative.ofAdd 1))).trans ?_
      rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
    | 2 =>
      change ν (θ Secret.c) = Secret.c
      rw [hθc]
      exact HNNExtension.lift_t _ _ _
  have hθ : Function.Injective θ :=
    Function.LeftInverse.injective (g := ν) fun x ↦ DFunLike.congr_fun hν x
  exact ⟨CentHNN N, inferInstance, isFinitelyPresented_centHNN N hN, (centMap j N).comp θ,
    (centMap_injective hj N).comp hθ⟩

end FiniteShadows
end ComputableFiniteQuotients
