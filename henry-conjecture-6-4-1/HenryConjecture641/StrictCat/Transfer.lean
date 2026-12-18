/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.ChainCup
public import HenryConjecture641.StrictCat.Classify
public import HenryConjecture641.StrictCat.DiagramColumns
public import HenryConjecture641.StrictCat.Pieces

/-!
# On a finite diagram of low dimension the strict cup product vanishes

Let `q` be a strict cocycle of degree 6 that is, up to a coboundary, the cup product of two strict
classes of degree 3 (`StrictCup`). On a diagram of shapes of dimension at most 5 the values of `q`
are zero. So the pullback of `q` to the nerve of the partially ordered set is a coboundary, and
hence so is the cup product of any two cochains that represent the two classes of degree 3
(`transfer_of_hasNerveMap`).
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

/-- The values of a strict cocycle on the facets of a simplex add up to zero, modulo 2. -/
theorem sum_val_faceAt {E : NUCat.{0}} {A : Type} [AddCommGroup A] {n : ℕ} (z : E ⟶ EM A n)
    (φ : A →+ ZMod 2) (s : oriental (n + 1) ⟶ E) :
    ∑ i : Fin (n + 2), φ (EM.val (z.toFun ((faceAt i s).toFun (top n)))) = 0 := by
  have h : SSSet.δ n (SSSet.fundamental A n) (s ≫ z) = 0 :=
    congrFun (SSSet.δ_fundamental A n) (s ≫ z)
  rw [SSSet.δ_apply] at h
  have h' := congrArg φ h
  rw [map_sum, map_zero] at h'
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
  rw [map_zsmul, Columns.sign_smul (A := ZMod 2) ZMod.neg_eq_self_mod_two]
  exact congrArg (fun f : Fin (n + 1) ↪o Fin (n + 2) =>
    φ (EM.val (z.toFun ((orientalMap f ≫ s).toFun (top n)))))
      ((SemiSimplexCategory.homEquiv (n := ⟨n⟩) (m := ⟨n + 1⟩)).apply_symm_apply
        (Fin.succAboveOrderEmb i)).symm

namespace Diagram.NerveMap

variable {E : NUCat.{0}} {D : Diagram E} (s : D.NerveMap) {A : Type} [AddCommGroup A] {n : ℕ}
  (z : E ⟶ EM A n) (φ : A →+ ZMod 2)

theorem onChains_of {k : ℕ} {t : Fin (k + 1) → D.P} (ht : StrictMono t) :
    s.onChains z φ k t = φ (EM.val (z.toFun ((s.app t ht).toFun (top k)))) := dite_eq_left ht

/-- The pullback of a strict cocycle to the nerve of the partially ordered set is a cocycle. -/
theorem sum_onChains {t : Fin (n + 2) → D.P} (ht : StrictMono t) :
    ∑ i : Fin (n + 2), s.onChains z φ n (t ∘ i.succAbove) = 0 := by
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (sum_val_faceAt z φ (s.app t ht))
  exact (s.onChains_of z φ (ht.comp (Fin.strictMono_succAbove i))).trans
    (congrArg (fun f : oriental n ⟶ E => φ (EM.val (z.toFun (f.toFun (top n)))))
      (s.face (Fin.succAboveOrderEmb i) t ht).symm)

end Diagram.NerveMap

theorem castLE_eq : (Fin.castLE (by omega : 4 ≤ 7) : Fin 4 → Fin 7) = ![0, 1, 2, 3] := by decide

theorem natAdd_eq : (Fin.natAdd 3 : Fin 4 → Fin 7) = ![3, 4, 5, 6] := by decide

open Classical in
/-- **If diagrams give maps of nerves, then the cup product of the two classes of a strict cup
product vanishes on every finite diagram of shapes of dimension at most 5.** -/
theorem transfer_of_hasNerveMap (h : HasNerveMap) : Transfer := by
  rintro S D x y ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨s, hs⟩ := h S.E S.p S.p_triv D
  obtain ⟨uq, hq⟩ := hs (ZMod 2) 6 S.q (AddMonoidHom.id (ZMod 2))
  obtain ⟨ux, hx⟩ := hs (ZMod 2 × ZMod 2) 3 S.p (AddMonoidHom.fst (ZMod 2) (ZMod 2))
  obtain ⟨uy, hy⟩ := hs (ZMod 2 × ZMod 2) 3 S.p (AddMonoidHom.snd (ZMod 2) (ZMod 2))
  -- the class of degree 6 vanishes, because the shapes have no cells of dimension 6
  obtain ⟨q', hq'⟩ := hq.exists_eq_of_zero (m := 5) fun p b hb =>
    absurd (D.low p b) (by omega)
  -- the given cochains are cohomologous to the pullbacks of the two strict classes
  obtain ⟨a, ha⟩ := Diagram.Represents.exists_eq (m := 2) hu hx
  obtain ⟨b, hb⟩ := Diagram.Represents.exists_eq (m := 2) hv hy
  -- so the product of the pullbacks is a coboundary
  let W : (Fin 6 → D.P) → ZMod 2 := fun t =>
    q' t + if ht : StrictMono t then S.w (s.app t ht) else 0
  have hW : ∀ t : Fin 7 → D.P, StrictMono t →
      s.onChains S.p (AddMonoidHom.fst (ZMod 2) (ZMod 2)) 3 (t ∘ ![0, 1, 2, 3]) *
        s.onChains S.p (AddMonoidHom.snd (ZMod 2) (ZMod 2)) 3 (t ∘ ![3, 4, 5, 6]) =
          ∑ i : Fin 7, W (t ∘ i.succAbove) := by
    intro t ht
    have e₁ : s.onChains S.p (AddMonoidHom.fst (ZMod 2) (ZMod 2)) 3 (t ∘ ![0, 1, 2, 3]) =
        (EM.val (S.p.toFun ((front (s.app t ht)).toFun (top 3)))).1 := by
      rw [← castLE_eq]
      exact (s.onChains_of S.p _ (ht.comp (Fin.strictMono_castLE _))).trans
        (congrArg (fun f : oriental 3 ⟶ S.E => (EM.val (S.p.toFun (f.toFun (top 3)))).1)
          (s.face (Fin.castLEOrderEmb (by omega) : Fin 4 ↪o Fin 7) t ht).symm)
    have e₂ : s.onChains S.p (AddMonoidHom.snd (ZMod 2) (ZMod 2)) 3 (t ∘ ![3, 4, 5, 6]) =
        (EM.val (S.p.toFun ((back (s.app t ht)).toFun (top 3)))).2 := by
      rw [← natAdd_eq]
      exact (s.onChains_of S.p _ (ht.comp (Fin.strictMono_natAdd 3))).trans
        (congrArg (fun f : oriental 3 ⟶ S.E => (EM.val (S.p.toFun (f.toFun (top 3)))).2)
          (s.face (Fin.natAddOrderEmb 3 : Fin 4 ↪o Fin 7) t ht).symm)
    have e₃ : ∀ i : Fin 7, (if h : StrictMono (t ∘ i.succAbove) then
        S.w (s.app (t ∘ i.succAbove) h) else 0) = S.w (faceAt i (s.app t ht)) := fun i =>
      (dite_eq_left (ht.comp (Fin.strictMono_succAbove i))).trans
        (congrArg S.w (s.face (Fin.succAboveOrderEmb i) t ht).symm)
    have e₄ : ∑ i : Fin 7, q' (t ∘ i.succAbove) =
        EM.val (S.q.toFun ((s.app t ht).toFun (top 6))) :=
      (hq' t ht).symm.trans (s.onChains_of S.q (AddMonoidHom.id (ZMod 2)) ht)
    have e₅ : ∑ i : Fin 7, W (t ∘ i.succAbove) = ∑ i : Fin 7, q' (t ∘ i.succAbove) +
        ∑ i : Fin 7, S.w (faceAt i (s.app t ht)) := by
      change ∑ i : Fin 7, (q' (t ∘ i.succAbove) + if h : StrictMono (t ∘ i.succAbove) then
        S.w (s.app (t ∘ i.succAbove) h) else 0) = _
      rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => e₃ i]
    have two : ∀ c d : ZMod 2, c = c + d + d := by decide
    rw [e₁, e₂, e₅, e₄, S.hw (s.app t ht)]
    exact two _ _
  obtain ⟨w, hw⟩ := Chains.exists_cup_eq (x := x 3) (y := y 3)
    (X := s.onChains S.p (AddMonoidHom.fst (ZMod 2) (ZMod 2)) 3)
    (Y := s.onChains S.p (AddMonoidHom.snd (ZMod 2) (ZMod 2)) 3)
    (fun t ht => s.sum_onChains S.p (AddMonoidHom.fst (ZMod 2) (ZMod 2)) (n := 3) ht)
    (fun t ht => s.sum_onChains S.p (AddMonoidHom.snd (ZMod 2) (ZMod 2)) (n := 3) ht) ha hb hW
  refine ⟨w, fun t ht => Eq.trans ?_ (hw t ht)⟩
  exact congrArg₂ (· * ·) (congrArg (fun f : Fin 4 → Fin 7 => x 3 (t ∘ f)) castLE_eq)
    (congrArg (fun f : Fin 4 → Fin 7 => y 3 (t ∘ f)) natAdd_eq)

end HenryConjecture641.Lib
