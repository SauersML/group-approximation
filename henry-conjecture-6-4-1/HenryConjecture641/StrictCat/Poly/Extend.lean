/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.PolyOf

/-!
# Functors out of a polygraph

A functor on a polygraph `X` is built dimension by dimension.
* `IsPolygraph.hom_ext`: it is determined by its values on the generators.
* `IsPolygraph.exists_hom`: it exists if for each generator a value can be chosen as soon as the
  functor is known on all arrows of smaller dimension.
* `IsPolygraph.exists_lift`: lifting along a map of polygraphs that is injective on generators.
* `IsPolygraph.existsUnique_polyOf`: a functor from `X` to `C` comes from exactly one map of
  polygraphs from `X` to `N(C)`; S. Henry, arXiv:1807.02627, 6.2.
* `polyMap ψ`: the map from `N(C)` to `N(C')` that belongs to a functor `ψ` from `C` to `C'`.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

universe u

namespace NUCat

variable {X E : NUCat.{u}} {gen : X.carrier → Prop}

/-! ## Tools -/

/-- The ends of an arrow of dimension `n` as a sphere below `n`. What fills the image of this sphere
under a functor `f` has the images of the ends as its ends. -/
theorem exists_lowSphere {n : Nat} {x : X.carrier} (hd : X.dim x = n) :
    ∃ τ : (X.below n).Sphere n, X.Fills n (τ.map (X.belowι n)) x ∧
      ∀ (W : NUCat.{u}) (f : Hom (X.below n) W) (e : W.carrier), W.Fills n (τ.map f) e →
        ∀ b j (hj : j < n), W.str.bd b j e = f.toFun (X.lowBd hj b x) := by
  cases n with
  | zero =>
    exact ⟨PUnit.unit, dim_eq_iff.1 hd, fun _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m =>
    have hx : X.str.HasDim (m + 1) x := dim_eq_iff.1 hd
    have hm := Nat.lt_succ_self m
    have par : (X.below (m + 1)).Parallel m (X.lowBd hm false x) (X.lowBd hm true x) :=
      ⟨below_hasDim.2 (X.nonUnital.src_dim m _ x hx hm),
        below_hasDim.2 (X.nonUnital.tgt_dim m _ x hx hm), fun k hk =>
        ⟨Subtype.ext ((X.str.src_src_lt x hk).trans (X.str.src_tgt_lt x hk).symm),
          Subtype.ext ((X.str.tgt_src_lt x hk).trans (X.str.tgt_tgt_lt x hk).symm)⟩⟩
    refine ⟨⟨(X.lowBd hm false x, X.lowBd hm true x), par⟩, ⟨hx, rfl, rfl⟩, ?_⟩
    intro W f e he b j hj
    have top (b : Bool) : W.str.bd b m e = f.toFun (X.lowBd hm b x) :=
      match b with
      | false => he.2.1
      | true => he.2.2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · refine (W.str.bd_bd_lt b b e h).symm.trans ((congrArg (W.str.bd b j) (top b)).trans ?_)
      refine (f.map_bd b j _).symm.trans (congrArg f.toFun (Subtype.ext ?_))
      exact (X.below_bd b j _).trans (X.str.bd_bd_lt b b x h)
    · subst h
      exact top b

/-- Functors on the arrows below `n`, for all `n`, that extend each other give one functor. -/
theorem exists_glue (T : ∀ n, Hom (X.below n) E)
    (hT : ∀ n x (hx : X.dim x < n),
      (T (n + 1)).toFun ⟨x, Nat.lt_succ_of_lt hx⟩ = (T n).toFun ⟨x, hx⟩) :
    ∃ F : Hom X E, ∀ n x (hx : X.dim x < n), F.toFun x = (T n).toFun ⟨x, hx⟩ := by
  let v (x : X.carrier) : E.carrier := (T (X.dim x + 1)).toFun ⟨x, Nat.lt_succ_self _⟩
  have top (x : X.carrier) (m : Nat) (hm : X.dim x < m) (e : m = X.dim x + 1) :
      (T m).toFun ⟨x, hm⟩ = v x := by
    subst e
    rfl
  have key (n : Nat) : ∀ x (hx : X.dim x < n), (T n).toFun ⟨x, hx⟩ = v x := by
    induction n with
    | zero => exact fun x hx => absurd hx (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with h | h
      · exact (hT n x h).trans (ih x h)
      · exact top x (n + 1) hx (congrArg Nat.succ h.symm)
  have hb (e : Bool) (k : Nat) (x : X.carrier) : v (X.str.bd e k x) = E.str.bd e k (v x) := by
    have hx := Nat.lt_succ_self (X.dim x)
    have hz : X.dim (X.str.bd e k x) < X.dim x + 1 := Nat.lt_succ_of_le (X.dim_bd_le e k x)
    refine (key _ _ hz).symm.trans (Eq.trans ?_ ((T (X.dim x + 1)).map_bd e k ⟨x, hx⟩))
    exact congrArg (T (X.dim x + 1)).toFun (Subtype.ext (X.below_bd e k ⟨x, hx⟩).symm)
  have hc (k : Nat) (x y : X.carrier) (h : X.str.tgt k x = X.str.src k y)
      (h' : E.str.tgt k (v x) = E.str.src k (v y)) :
      v (X.str.comp k x y h) = E.str.comp k (v x) (v y) h' := by
    have hx : X.dim x < max (X.dim x) (X.dim y) + 1 := Nat.lt_succ_of_le (Nat.le_max_left _ _)
    have hy : X.dim y < max (X.dim x) (X.dim y) + 1 := Nat.lt_succ_of_le (Nat.le_max_right _ _)
    have hz : X.dim (X.str.comp k x y h) < max (X.dim x) (X.dim y) + 1 :=
      Nat.lt_succ_of_le (Nat.le_of_eq (X.dim_comp k x y h))
    obtain ⟨a, e⟩ := (T (max (X.dim x) (X.dim y) + 1)).map_comp k ⟨x, hx⟩ ⟨y, hy⟩ (Subtype.ext h)
    exact (key _ _ hz).symm.trans (e.trans (InfCat.comp_congr (key _ x hx) (key _ y hy) a h'))
  exact ⟨Hom.ofBd v hb hc fun x => ((T (X.dim x + 1)).dim_map _).trans (X.below_dim _),
    fun n x hx => (key n x hx).symm⟩

/-! ## Uniqueness -/

/-- The values of a functor below `n + 1` at the generators of dimension `n`. -/
def GenValues.ofHom (gen : X.carrier → Prop) {n : Nat} (f : Hom (X.below (n + 1)) E) :
    GenValues X gen ((X.belowLE (Nat.le_succ n)).comp f) where
  val x _ hd := f.toFun ⟨x, Nat.lt_succ_of_le (Nat.le_of_eq hd)⟩
  dim_val _ _ hd := (f.dim_map _).trans ((X.below_dim _).trans hd)
  bd_val _ _ _ e j _ :=
    (f.map_bd e j _).symm.trans (congrArg f.toFun (Subtype.ext (X.below_bd e j _)))

/-- Two functors on the arrows below `n` that agree on the generators there are equal. -/
theorem IsPolygraph.below_hom_ext (hX : IsPolygraph X gen) {n : Nat} {f g : Hom (X.below n) E}
    (h : ∀ x (hx : X.dim x < n), gen x → f.toFun ⟨x, hx⟩ = g.toFun ⟨x, hx⟩) : f = g := by
  revert f g
  induction n with
  | zero =>
    intro f g _
    exact Hom.ext (funext fun x => absurd x.2 (Nat.not_lt_zero _))
  | succ n ih =>
    intro f g h
    have old : (X.belowLE (Nat.le_succ n)).comp f = (X.belowLE (Nat.le_succ n)).comp g :=
      ih fun x hx hg => h x (Nat.lt_succ_of_lt hx) hg
    obtain ⟨F, -, u⟩ := hX n E _ (GenValues.ofHom gen f)
    have hf : f = F := u f ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
    have hg : g = F := u g ⟨fun x hx => (congrFun (congrArg Hom.toFun old) ⟨x, hx⟩).symm,
      fun x hx hd => (h x (Nat.lt_succ_of_le (Nat.le_of_eq hd)) hx).symm⟩
    exact hf.trans hg.symm

/-- Two functors on a polygraph that agree on the generators are equal. -/
theorem IsPolygraph.hom_ext (hX : IsPolygraph X gen) {f g : Hom X E}
    (h : ∀ x, gen x → f.toFun x = g.toFun x) : f = g := by
  refine Hom.ext (funext fun x => ?_)
  have e : (X.belowι (X.dim x + 1)).comp f = (X.belowι (X.dim x + 1)).comp g :=
    hX.below_hom_ext fun y _ hy => h y hy
  exact congrFun (congrArg Hom.toFun e) ⟨x, Nat.lt_succ_self _⟩

/-! ## Existence -/

/-- **Existence with a choice in each step.** `P x e` says that `e` is allowed as the value at the
generator `x`. The value may depend on the functor `f` that is already built below `n`. -/
theorem IsPolygraph.exists_hom (hX : IsPolygraph X gen) (P : X.carrier → E.carrier → Prop)
    (step : ∀ (n : Nat) (f : Hom (X.below n) E),
      (∀ y (hy : X.dim y < n), gen y → P y (f.toFun ⟨y, hy⟩)) →
      ∀ x, gen x → X.dim x = n → ∃ e, E.dim e = n ∧
        (∀ b j (hj : j < n), E.str.bd b j e = f.toFun (X.lowBd hj b x)) ∧ P x e) :
    ∃ F : Hom X E, ∀ x, gen x → P x (F.toFun x) := by
  let A (n : Nat) : Type u :=
    {f : Hom (X.below n) E // ∀ y (hy : X.dim y < n), gen y → P y (f.toFun ⟨y, hy⟩)}
  have next (n : Nat) (a : A n) : ∃ b : A (n + 1), ∀ x (hx : X.dim x < n),
      b.1.toFun ⟨x, Nat.lt_succ_of_lt hx⟩ = a.1.toFun ⟨x, hx⟩ := by
    have s := step n a.1 a.2
    obtain ⟨F, hF, -⟩ := hX n E a.1
      { val := fun x hx hd => (s x hx hd).choose
        dim_val := fun x hx hd => (s x hx hd).choose_spec.1
        bd_val := fun x hx hd => (s x hx hd).choose_spec.2.1 }
    refine ⟨⟨F, fun y hy hg => ?_⟩, hF.old⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with h | h
    · exact Eq.mpr (congrArg (P y) (hF.old y h)) (a.2 y h hg)
    · exact Eq.mpr (congrArg (P y) (hF.gens y hg h)) (s y hg h).choose_spec.2.2
  let start : A 0 := ⟨ofNothing fun x => Nat.not_lt_zero _ x.2,
    fun _ hy => absurd hy (Nat.not_lt_zero _)⟩
  let T (n : Nat) : A n := Nat.rec (motive := A) start (fun n a => (next n a).choose) n
  obtain ⟨F, hF⟩ := exists_glue (fun n => (T n).1) fun n => (next n (T n)).choose_spec
  exact ⟨F, fun x hx => Eq.mpr (congrArg (P x) (hF (X.dim x + 1) x (Nat.lt_succ_self _)))
    ((T (X.dim x + 1)).2 x _ hx)⟩

/-! ## Lifting -/

section Lift

variable {L M W C : NUCat.{u}} {genL : L.carrier → Prop} {genM : M.carrier → Prop}

/-- **Lifting.** `i` is a map of polygraphs that is injective on generators. If over each generator
of `M` that does not come from `L` every sphere of `W` has a filler with the property `Q`, then
`h` and `g` have a common extension `F`. -/
theorem IsPolygraph.exists_lift (hL : IsPolygraph L genL) (hM : IsPolygraph M genM) (i : Hom L M)
    (hi : ∀ l, genL l → genM (i.toFun l))
    (inj : ∀ l l', genL l → genL l' → i.toFun l = i.toFun l' → l = l')
    (p : Hom W C) (h : Hom L W) (g : Hom M C) (sq : i.comp g = h.comp p)
    (Q : M.carrier → W.carrier → Prop)
    (new : ∀ x, genM x → (∀ l, genL l → i.toFun l ≠ x) →
      ∀ n (σ : W.Sphere n), C.Fills n (σ.map p) (g.toFun x) →
        ∃ e, W.Fills n σ e ∧ p.toFun e = g.toFun x ∧ Q x e) :
    ∃ F : Hom M W, i.comp F = h ∧ F.comp p = g ∧
      ∀ x, genM x → (∀ l, genL l → i.toFun l ≠ x) → Q x (F.toFun x) := by
  obtain ⟨F, hF⟩ := hM.exists_hom (E := W)
    (fun x e => (∀ l, genL l → i.toFun l = x → e = h.toFun l) ∧
      ((∀ l, genL l → i.toFun l ≠ x) → Q x e) ∧ p.toFun e = g.toFun x) (by
    intro n f hf x hx hd
    by_cases old : ∃ l, genL l ∧ i.toFun l = x
    · -- a generator that comes from `L`
      obtain ⟨l, hl, rfl⟩ := old
      have agree : (i.below n).comp f = (L.belowι n).comp h :=
        hL.below_hom_ext fun l' hl' hg => (hf (i.toFun l') _ (hi l' hg)).1 l' hg rfl
      refine ⟨h.toFun l, (h.dim_map l).trans ((i.dim_map l).symm.trans hd), fun b j hj => ?_,
        fun l' hl' e => congrArg h.toFun (inj l l' hl hl' e.symm), fun no => absurd rfl (no l hl),
        (congrFun (congrArg Hom.toFun sq) l).symm⟩
      refine (h.map_bd b j l).symm.trans
        ((congrFun (congrArg Hom.toFun agree) (L.lowBd hj b l)).symm.trans ?_)
      exact congrArg f.toFun (Subtype.ext (i.map_bd b j l))
    · -- a new generator
      have no : ∀ l, genL l → i.toFun l ≠ x := fun l hl e => old ⟨l, hl, e⟩
      have over : f.comp p = (M.belowι n).comp g :=
        hM.below_hom_ext fun y hy hg => (hf y hy hg).2.2
      obtain ⟨τ, hτ, ends⟩ := exists_lowSphere hd
      have hs : (τ.map (M.belowι n)).map g = (τ.map f).map p :=
        (Sphere.map_comp _ _ τ).symm.trans
          ((congrArg (fun k => Sphere.map k τ) over).symm.trans (Sphere.map_comp _ _ τ))
      have hg := hτ.map g
      rw [hs] at hg
      obtain ⟨e, he, hp, hQ⟩ := new x hx no n (τ.map f) hg
      exact ⟨e, dim_eq_iff.2 he.hasDim, ends W f e he, fun l hl e' => absurd e' (no l hl),
        fun _ => hQ, hp⟩)
  exact ⟨F, hL.hom_ext fun l hl => (hF _ (hi l hl)).1 l hl rfl,
    hM.hom_ext fun x hx => (hF x hx).2.2, fun x hx => (hF x hx).2.1⟩

/-- The lift is unique if there is never more than one filler with the property `Q`. -/
theorem IsPolygraph.lift_unique (hM : IsPolygraph M genM) (i : Hom L M) (p : Hom W C)
    (Q : M.carrier → W.carrier → Prop)
    (uniq : ∀ x, genM x → (∀ l, genL l → i.toFun l ≠ x) →
      ∀ n (σ : W.Sphere n) e e', W.Fills n σ e → W.Fills n σ e' → p.toFun e = p.toFun e' →
        Q x e → Q x e' → e = e')
    {F F' : Hom M W} (hi : i.comp F = i.comp F') (hp : F.comp p = F'.comp p)
    (hF : ∀ x, genM x → (∀ l, genL l → i.toFun l ≠ x) → Q x (F.toFun x))
    (hF' : ∀ x, genM x → (∀ l, genL l → i.toFun l ≠ x) → Q x (F'.toFun x)) : F = F' := by
  have key (n : Nat) : ∀ x, genM x → M.dim x < n → F.toFun x = F'.toFun x := by
    induction n with
    | zero => exact fun x _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx hd
      by_cases old : ∃ l, genL l ∧ i.toFun l = x
      · obtain ⟨l, -, rfl⟩ := old
        exact congrFun (congrArg Hom.toFun hi) l
      · have no : ∀ l, genL l → i.toFun l ≠ x := fun l hl e => old ⟨l, hl, e⟩
        have agree : (M.belowι (M.dim x)).comp F = (M.belowι (M.dim x)).comp F' :=
          hM.below_hom_ext fun y hy hg => ih y hg (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hd))
        obtain ⟨τ, hτ, -⟩ := exists_lowSphere (X := M) (x := x) rfl
        have hs : (τ.map (M.belowι _)).map F' = (τ.map (M.belowι _)).map F :=
          (Sphere.map_comp _ _ τ).symm.trans
            ((congrArg (fun k => Sphere.map k τ) agree).symm.trans (Sphere.map_comp _ _ τ))
        have h' := hτ.map F'
        rw [hs] at h'
        exact uniq x hx no _ _ _ _ (hτ.map F) h' (congrFun (congrArg Hom.toFun hp) x)
          (hF x hx no) (hF' x hx no)
  exact hM.hom_ext fun x hx => key _ x hx (Nat.lt_succ_self _)

end Lift

/-! ## Maps to `N(C)` -/

/-- **A functor from a polygraph to `C` comes from exactly one map of polygraphs to `N(C)`.** -/
theorem IsPolygraph.existsUnique_polyOf {C : NUCat.{u}} (hX : IsPolygraph X gen) (f : Hom X C) :
    ∃ F : Hom X (polyOf C),
      ((∀ x, gen x → polyGen C (F.toFun x)) ∧ F.comp (polyTo C) = f) ∧
      ∀ F' : Hom X (polyOf C),
        (∀ x, gen x → polyGen C (F'.toFun x)) ∧ F'.comp (polyTo C) = f → F' = F := by
  have hL : IsPolygraph nothing.{u} fun _ => True := isPolygraph_of_empty nothing_elim _
  have eq {D : NUCat.{u}} (a b : Hom nothing.{u} D) : a = b :=
    Hom.ext (funext fun x => (nothing_elim x).elim)
  obtain ⟨i⟩ : Nonempty (Hom nothing.{u} X) := ⟨ofNothing nothing_elim⟩
  obtain ⟨F, -, hF, hQ⟩ := hL.exists_lift hX i (fun l => (nothing_elim l).elim)
    (fun l => (nothing_elim l).elim) (polyTo C) (ofNothing nothing_elim) f (eq _ _)
    (fun _ e => polyGen C e) (by
      intro x _ _ n σ hσ
      obtain ⟨e, ⟨he, hf, ho⟩, -⟩ := exists_polyGen σ hσ
      exact ⟨e, hf, ho, he⟩)
  refine ⟨F, ⟨fun x hx => hQ x hx fun l => (nothing_elim l).elim, hF⟩, fun F' hF' => ?_⟩
  refine hX.lift_unique (genL := fun _ => True) i (polyTo C) (fun _ e => polyGen C e) ?_ (eq _ _)
    (hF'.2.trans hF.symm) (fun x hx _ => hF'.1 x hx) hQ
  intro x _ _ n σ e e' he he' hp q q'
  obtain ⟨_, -, u⟩ := exists_polyGen σ (he.map (polyTo C))
  exact (u e q he rfl).trans (u e' q' he' hp.symm).symm

variable {C C' : NUCat.{u}} (ψ : Hom C C')

/-- `N(ψ)`: the map of polygraphs from `N(C)` to `N(C')` over `ψ`. -/
noncomputable def polyMap : Hom (polyOf C) (polyOf C') :=
  ((polyOf_isPolygraph C).existsUnique_polyOf ((polyTo C).comp ψ)).choose

theorem polyMap_gen (x : (polyOf C).carrier) (hx : polyGen C x) :
    polyGen C' ((polyMap ψ).toFun x) :=
  ((polyOf_isPolygraph C).existsUnique_polyOf ((polyTo C).comp ψ)).choose_spec.1.1 x hx

theorem polyMap_comp_polyTo : (polyMap ψ).comp (polyTo C') = (polyTo C).comp ψ :=
  ((polyOf_isPolygraph C).existsUnique_polyOf ((polyTo C).comp ψ)).choose_spec.1.2

end NUCat

end HenryConjecture641.Lib
