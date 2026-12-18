/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.Cohomologous
public import HenryConjecture641.StrictCat.Classify
public import HenryConjecture641.StrictCat.EMFibrant
public import HenryConjecture641.StrictCat.Roof
public import HenryConjecture641.StrictCat.Statement

/-!
# If the nerve were an equivalence, the cup product would be strict

Suppose that the nerve, as a functor from the fibrant categories without identities to the Kan
complexes, induces an equivalence of the localizations at the trivial fibrations. Then there is a
trivial fibration `p : E → EM (ℤ/2 × ℤ/2) 3` and a strict functor `q : E → EM (ℤ/2) 6` which on the
nerve of `E` represents the cup product of the two classes of degree 3 (`strictCup_of_equivalence`).

The cup product of the two classes is a cocycle on the nerve of `EM (ℤ/2 × ℤ/2) 3`, so it is a map
of Kan complexes to the nerve of `EM (ℤ/2) 6`. An equivalence is full, and every morphism in the
localization of the fibrant categories is a roof `p⁻¹ q`. Two maps of Kan complexes that agree in
the localization pull a cocycle back to cohomologous cocycles. So the class of `q` and the cup
product are cohomologous, and that is what a strict cup product asks for
(`strictCup_of_cohomologous`).
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

namespace SSSet

/-- The coboundary commutes with homomorphisms of the coefficients. -/
theorem δ_hom_comp {X : SSSet} {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)
    {n : ℕ} {c : X.obj (op ⟨n⟩) → A} (hc : δ n c = 0) : δ n (fun x => φ (c x)) = 0 := by
  funext x
  have h : δ n c x = 0 := congrFun hc x
  rw [δ_apply] at h ⊢
  refine Eq.trans ?_ ((congrArg φ h).trans φ.map_zero)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_zsmul φ _ _).symm

/-- The nerve of `EM (ℤ/2 × ℤ/2) 3`. -/
abbrev nerveSource : SSSet := streetNerve.obj (EM (ZMod 2 × ZMod 2) 3)

/-- The two classes of degree 3. -/
def classFst (s : nerveSource.obj (op ⟨3⟩)) : ZMod 2 := (fundamental (ZMod 2 × ZMod 2) 3 s).1

def classSnd (s : nerveSource.obj (op ⟨3⟩)) : ZMod 2 := (fundamental (ZMod 2 × ZMod 2) 3 s).2

theorem δ_classFst : δ (X := nerveSource) 3 classFst = 0 :=
  δ_hom_comp (AddMonoidHom.fst (ZMod 2) (ZMod 2)) (δ_fundamental (ZMod 2 × ZMod 2) 3)

theorem δ_classSnd : δ (X := nerveSource) 3 classSnd = 0 :=
  δ_hom_comp (AddMonoidHom.snd (ZMod 2) (ZMod 2)) (δ_fundamental (ZMod 2 × ZMod 2) 3)

/-- The cup product of the two classes. -/
def cupClass : nerveSource.obj (op ⟨6⟩) → ZMod 2 :=
  cup (X := nerveSource) (p := 3) (q := 3) (n := 6) rfl classFst classSnd

theorem δ_cupClass : δ (X := nerveSource) 6 cupClass = 0 :=
  δ_cup (X := nerveSource) (p := 3) (q := 3) (n := 6) rfl δ_classFst δ_classSnd

end SSSet

/-- `EM A n` as a fibrant object. -/
def fibrantEM (A : Type) [AddCommGroup A] (n : ℕ) : NUCat.fibrant.{0}.FullSubcategory :=
  ⟨EM A n, EM_fibrant A n⟩

/-- If the class of degree 6 of `q` and the cup product of the two classes of degree 3 of `p` are
cohomologous on the nerve of `E`, then `p` and `q` form a strict cup product. -/
theorem strictCup_of_cohomologous {E : NUCat.{0}} {p : E ⟶ EM (ZMod 2 × ZMod 2) 3}
    {q : E ⟶ EM (ZMod 2) 6} (hp : NUCat.TrivFib p)
    {w : (streetNerve.obj E).obj (op ⟨5⟩) → ZMod 2}
    (hw : ∀ s : (streetNerve.obj E).obj (op ⟨6⟩),
      SSSet.fundamental (ZMod 2) 6 ((streetNerve.map q).app (op ⟨6⟩) s) +
        SSSet.cupClass ((streetNerve.map p).app (op ⟨6⟩) s) =
          SSSet.δ (X := streetNerve.obj E) 5 w s) : Nonempty StrictCup := by
  -- the faces, written with order embeddings
  have h36 : 3 ≤ 6 := by omega
  have f₁ : SemiSimplexCategory.homEquiv (SSSet.front h36) =
      (Fin.castLEOrderEmb (by omega) : Fin 4 ↪o Fin 7) :=
    SemiSimplexCategory.homEquiv.apply_symm_apply _
  have f₂ : SemiSimplexCategory.homEquiv (SSSet.back h36) =
      (Fin.natAddOrderEmb 3 : Fin 4 ↪o Fin 7) :=
    (SemiSimplexCategory.homEquiv.apply_symm_apply _).trans
      (RelEmbedding.ext fun x => Fin.ext (Nat.add_comm x.val 3))
  have f₃ : ∀ i : Fin 7, SemiSimplexCategory.homEquiv (SSSet.coface (n := 5) i) =
      (Fin.succAboveOrderEmb i : Fin 6 ↪o Fin 7) :=
    fun i => SemiSimplexCategory.homEquiv.apply_symm_apply _
  have swap : ∀ a b d : ZMod 2, a + b = d → a = b + d := by decide
  refine ⟨⟨E, p, hp, q, w, fun s => ?_⟩⟩
  have h₁ : EM.val (q.toFun (s.toFun (top 6))) + SSSet.cupClass (s ≫ p) =
      ∑ i : Fin 7, w (SSSet.face (streetNerve.obj E) i s) :=
    (hw s).trans (SSSet.δ_zmod_two 5 w s)
  have h₂ : SSSet.cupClass (s ≫ p) =
      (EM.val (p.toFun ((front s).toFun (top 3)))).1 *
        (EM.val (p.toFun ((back s).toFun (top 3)))).2 :=
    congrArg₂ (· * ·)
      (congrArg (fun f : Fin 4 ↪o Fin 7 =>
        (EM.val (p.toFun ((orientalMap f ≫ s).toFun (top 3)))).1) f₁)
      (congrArg (fun f : Fin 4 ↪o Fin 7 =>
        (EM.val (p.toFun ((orientalMap f ≫ s).toFun (top 3)))).2) f₂)
  have h₃ : ∑ i : Fin 7, w (SSSet.face (streetNerve.obj E) i s) =
      ∑ i : Fin 7, w (faceAt i s) :=
    Finset.sum_congr rfl fun i _ => congrArg w
      (congrArg (fun f : Fin 6 ↪o Fin 7 => orientalMap f ≫ s) (f₃ i))
  exact (swap _ _ _ h₁).trans (congrArg₂ (· + ·) h₂ h₃)

/-- **If the nerve is an equivalence, the cup product of the two classes of degree 3 is strict**,
up to a trivial fibration. -/
theorem strictCup_of_equivalence
    (hK : ∀ C : NUCat.{0}, NUCat.Fibrant C → SSSet.Kan (streetNerve.obj C))
    (hT : ∀ (C D : NUCat.{0}) (p : C ⟶ D), NUCat.TrivFib p → SSSet.TrivFib (streetNerve.map p))
    (h : (nerve hK hT).IsLocalizedEquivalence) : Nonempty StrictCup := by
  -- the cup product as a map of Kan complexes
  obtain ⟨g, hg⟩ : ∃ g : (nerve hK hT).functor.obj (fibrantEM (ZMod 2 × ZMod 2) 3) ⟶
      (nerve hK hT).functor.obj (fibrantEM (ZMod 2) 6),
      ∀ z : SSSet.nerveSource.obj (op ⟨6⟩),
        SSSet.fundamental (ZMod 2) 6 (g.hom.app (op ⟨6⟩) z) = SSSet.cupClass z :=
    ⟨ObjectProperty.homMk (SSSet.classify SSSet.cupClass SSSet.δ_cupClass),
      fun z => SSSet.fundamental_classify SSSet.δ_cupClass z⟩
  -- it comes from a roof
  obtain ⟨E, p, q, hp, e⟩ := NUCat.exists_roof (nerve hK hT) g
  -- so the two cocycles on the nerve of `E` are cohomologous
  obtain ⟨w, hw⟩ := SSSet.cohomologous_of_Q_map_eq _ _ e 5
    (SSSet.fundamental (ZMod 2) 6) (SSSet.δ_fundamental (ZMod 2) 6)
  exact strictCup_of_cohomologous (p := p.hom) (q := q.hom) hp (w := w) fun s =>
    (congrArg (SSSet.fundamental (ZMod 2) 6 ((streetNerve.map q.hom).app (op ⟨6⟩) s) + ·)
      (hg ((streetNerve.map p.hom).app (op ⟨6⟩) s)).symm).trans (hw s)

end HenryConjecture641.Lib
