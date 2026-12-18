/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Defs

/-!
# The orientals in the statement of the conjecture are determined up to isomorphism

`IsOrientals O c` in `Defs.lean` describes the functor of the orientals by its tables. Here it
is proved that two functors with this property are isomorphic, so it makes no difference in which
way the orientals are given.

* `NUCat.exists_hasDim`: every arrow has a dimension.
* `NUCat.IsPolygraph.hom_ext`: two functors on a polygraph that agree on the generators are equal.
* `IsOrientals.iso`: the isomorphism. It keeps the tables (`IsOrientals.iso_table`).
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641

universe u

/-! ## Functors on a polygraph -/

namespace NUCat

variable {C D : NUCat.{u}}

/-- Every arrow has a dimension. -/
theorem exists_hasDim (C : NUCat.{u}) (x : C.carrier) : ∃ n, C.str.HasDim n x := by
  obtain ⟨n, hn, -⟩ := C.str.exists_dim x
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : ∃ m, m < n ∧ C.str.src m x = x
    · obtain ⟨m, hm, hx⟩ := h
      exact ih m hm hx
    · exact ⟨n, hn, fun m hm hx => h ⟨m, hm, hx⟩⟩

/-- A functor, on the arrows below `n` only. -/
def Hom.below (f : Hom C D) (n : ℕ) : HomBelow C D n where
  toFun x := f.toFun x.1
  map_src k x _ e := (congrArg f.toFun e).trans (f.map_src k x.1)
  map_tgt k x _ e := (congrArg f.toFun e).trans (f.map_tgt k x.1)
  map_comp k x y _ h e :=
    let ⟨h', e'⟩ := f.map_comp k x.1 y.1 h
    ⟨h', (congrArg f.toFun e).trans e'⟩
  map_dim m x h := f.map_dim m x.1 h

/-- The value of a functor at an arrow fits the values at its ends. -/
theorem Hom.fits_below (f : Hom C D) {n : ℕ} {x : C.carrier} (hx : C.str.HasDim n x) :
    (f.below n).Fits x (f.toFun x) :=
  ⟨f.map_dim n x hx, fun k _ _ =>
    ⟨fun e => ((congrArg f.toFun e).trans (f.map_src k x)).symm,
      fun e => ((congrArg f.toFun e).trans (f.map_tgt k x)).symm⟩⟩

/-- **Two functors on a polygraph that agree on the generators are equal.** -/
theorem IsPolygraph.hom_ext {X E : NUCat.{u}} {gen : X.carrier → Prop} (hX : X.IsPolygraph gen)
    {f g : Hom X E} (h : ∀ x, gen x → f.toFun x = g.toFun x) : f = g := by
  have key (n : ℕ) : f.below n = g.below n := by
    induction n with
    | zero =>
      refine HomBelow.ext (funext fun x => ?_)
      obtain ⟨m, hm, -⟩ := x.2
      exact absurd hm (Nat.not_lt_zero m)
    | succ n ih =>
      obtain ⟨F, -, hF⟩ := hX n E (f.below n) (fun x _ _ => f.toFun x)
        fun _ _ hd => f.fits_below hd
      have hf : f.below (n + 1) = F :=
        hF (f.below (n + 1)) ⟨fun _ _ e => congrArg f.toFun e, fun _ _ _ => rfl⟩
      have hg : g.below (n + 1) = F :=
        hF (g.below (n + 1)) ⟨fun x _ e => (congrArg g.toFun e).trans
          (congrFun (congrArg HomBelow.toFun ih) x).symm, fun x hx _ => (h x.1 hx).symm⟩
      exact hf.trans hg.symm
  refine Hom.ext (funext fun x => ?_)
  obtain ⟨n, hn⟩ := X.exists_hasDim x
  exact congrFun (congrArg HomBelow.toFun (key (n + 1))) ⟨x, n, Nat.lt_succ_self n, hn⟩

end NUCat

/-- Two maps of polygraphs that agree on the generators are equal. -/
theorem Polygraph.hom_ext_gen {X Y : Polygraph.{u}} {f g : X ⟶ Y}
    (h : ∀ x, X.gen x → f.functor.toFun x = g.functor.toFun x) : f = g :=
  Polygraph.Hom.ext (X.isPolygraph.hom_ext h)

/-! ## The arrow with the same table -/

namespace IsOrientals

variable {O O' : SemiSimplexCategory ⥤ Polygraph.{0}}
  {c : ∀ n : SemiSimplexCategory, (O.obj n).cat.carrier → Table n.len}
  {c' : ∀ n : SemiSimplexCategory, (O'.obj n).cat.carrier → Table n.len}
  (h : IsOrientals O c) (h' : IsOrientals O' c') (n : SemiSimplexCategory)

include h h' in
theorem exists_same (a : (O.obj n).cat.carrier) : ∃ b, c' n b = c n a :=
  (h'.isCell_iff n (c n a)).1 ((h.isCell_iff n (c n a)).2 ⟨a, rfl⟩)

/-- The arrow of the second functor that has the same table. -/
noncomputable def carry (a : (O.obj n).cat.carrier) : (O'.obj n).cat.carrier :=
  Classical.choose (exists_same h h' n a)

theorem carry_table (a : (O.obj n).cat.carrier) : c' n (carry h h' n a) = c n a :=
  Classical.choose_spec (exists_same h h' n a)

theorem carry_carry (a : (O.obj n).cat.carrier) : carry h' h n (carry h h' n a) = a :=
  h.injective n ((carry_table h' h n _).trans (carry_table h h' n a))

theorem carry_injective {a b : (O.obj n).cat.carrier} (e : carry h h' n a = carry h h' n b) :
    a = b :=
  h.injective n ((carry_table h h' n a).symm.trans
    ((congrArg (c' n) e).trans (carry_table h h' n b)))

theorem carry_src (k : ℕ) (a : (O.obj n).cat.carrier) :
    carry h h' n ((O.obj n).cat.str.src k a) = (O'.obj n).cat.str.src k (carry h h' n a) := by
  refine h'.injective n ?_
  rw [carry_table h h' n, h.src, h'.src, carry_table h h' n]

theorem carry_tgt (k : ℕ) (a : (O.obj n).cat.carrier) :
    carry h h' n ((O.obj n).cat.str.tgt k a) = (O'.obj n).cat.str.tgt k (carry h h' n a) := by
  refine h'.injective n ?_
  rw [carry_table h h' n, h.tgt, h'.tgt, carry_table h h' n]

theorem carry_comp (k : ℕ) (a b : (O.obj n).cat.carrier)
    (e : (O.obj n).cat.str.tgt k a = (O.obj n).cat.str.src k b) :
    ∃ e' : (O'.obj n).cat.str.tgt k (carry h h' n a) = (O'.obj n).cat.str.src k (carry h h' n b),
      carry h h' n ((O.obj n).cat.str.comp k a b e) =
        (O'.obj n).cat.str.comp k (carry h h' n a) (carry h h' n b) e' := by
  have e' : (O'.obj n).cat.str.tgt k (carry h h' n a) =
      (O'.obj n).cat.str.src k (carry h h' n b) :=
    (carry_tgt h h' n k a).symm.trans ((congrArg (carry h h' n) e).trans (carry_src h h' n k b))
  refine ⟨e', h'.injective n (funext fun i => funext fun s => ?_)⟩
  have h₁ := h.comp n k a b e i s
  have h₂ := h'.comp n k (carry h h' n a) (carry h h' n b) e' i s
  rw [carry_table h h' n a, carry_table h h' n b] at h₂
  rw [carry_table h h' n]
  exact Nat.add_right_cancel (h₁.trans h₂.symm)

theorem carry_dim (m : ℕ) (a : (O.obj n).cat.carrier) (ha : (O.obj n).cat.str.HasDim m a) :
    (O'.obj n).cat.str.HasDim m (carry h h' n a) :=
  ⟨(carry_src h h' n m a).symm.trans (congrArg (carry h h' n) ha.1), fun i hi e =>
    ha.2 i hi (carry_injective h h' n ((carry_src h h' n i a).trans e))⟩

theorem carry_gen (a : (O.obj n).cat.carrier) (ha : (O.obj n).gen a) :
    (O'.obj n).gen (carry h h' n a) := by
  obtain ⟨s, hs, e⟩ := (h.gen_iff n a).1 ha
  exact (h'.gen_iff n _).2 ⟨s, hs, (carry_table h h' n a).trans e⟩

/-! ## The isomorphism -/

/-- The map of polygraphs that keeps the tables. -/
noncomputable def carryHom : O.obj n ⟶ O'.obj n :=
  (⟨⟨carry h h' n, carry_src h h' n, carry_tgt h h' n, carry_comp h h' n, carry_dim h h' n⟩,
    carry_gen h h' n⟩ : Polygraph.Hom (O.obj n) (O'.obj n))

theorem carryHom_comp : carryHom h h' n ≫ carryHom h' h n = 𝟙 (O.obj n) :=
  Polygraph.hom_ext_gen fun a _ => carry_carry h h' n a

/-- Both functors do the same with the face maps. -/
theorem carryHom_natural {m n : SemiSimplexCategory} (f : m ⟶ n) :
    O.map f ≫ carryHom h h' n = carryHom h h' m ≫ O'.map f := by
  refine Polygraph.hom_ext_gen fun a ha => h'.injective n ?_
  obtain ⟨s, hs, e⟩ := (h.gen_iff m a).1 ha
  have h₁ : c' n (carry h h' n ((O.map f).functor.toFun a)) =
      atom (s.map (SemiSimplexCategory.homEquiv f).toEmbedding) :=
    (carry_table h h' n _).trans (h.face m n f a s hs e)
  have h₂ : c' n ((O'.map f).functor.toFun (carry h h' m a)) =
      atom (s.map (SemiSimplexCategory.homEquiv f).toEmbedding) :=
    h'.face m n f (carry h h' m a) s hs ((carry_table h h' m a).trans e)
  exact h₁.trans h₂.symm

/-- **The functor of the orientals is determined up to isomorphism.** -/
noncomputable def iso : O ≅ O' :=
  NatIso.ofComponents
    (fun n => ⟨carryHom h h' n, carryHom h' h n, carryHom_comp h h' n, carryHom_comp h' h n⟩)
    fun f => carryHom_natural h h' f

/-- The isomorphism keeps the tables. -/
theorem iso_table (a : (O.obj n).cat.carrier) :
    c' n (((iso h h').hom.app n).functor.toFun a) = c n a :=
  carry_table h h' n a

/-- It is the only map that keeps the tables. -/
theorem iso_unique (φ : O ⟶ O') (hφ : ∀ n a, c' n ((φ.app n).functor.toFun a) = c n a) :
    φ = (iso h h').hom := by
  refine NatTrans.ext (funext fun n => Polygraph.hom_ext_gen fun a _ => h'.injective n ?_)
  exact (hφ n a).trans (iso_table h h' n a).symm

end IsOrientals

end HenryConjecture641
