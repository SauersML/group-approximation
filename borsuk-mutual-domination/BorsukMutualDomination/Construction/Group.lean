/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Groups.Square
public import BorsukMutualDomination.Construction.Basic
public import BorsukMutualDomination.Groups.HopfFormula
public import BorsukMutualDomination.Groups.Steinberg

/-!
# The groups for the proof, as finite lists of words

The topology starts from a finitely presented group `G` with `G ≃* G × H`, where `H` is not trivial
and `H₁(H) = H₂(H) = 0`.  This file turns such groups into words.

* `ProductData`: a finite presentation `A` of `G`, letters `h_i` and words `Q_i`, `R_k` in them.
  Let `N` be the normal closure of the words `Q_i` and `R_k` in the free group `F` on the letters
  `h_i`.  The data say that `Q_i h_i⁻¹` lies in `[F, F]`, and that `R_k` is a product of commutators
  `f n f⁻¹ n⁻¹` with `n` in `N`, written out as a word and not reduced (`commWord`).
* `ProductData.H` is the presentation `⟨h_i | Q_i, R_k⟩`, and `ProductData.L` is the presentation of
  the product: all letters, all relators and one commutator for each pair of letters.
* `ProductData.prodEquiv`: the group of `L` is the product of the groups of `A` and `H`.
* `exists_productData`: there are such data for which the groups of `L` and `A` are isomorphic and
  some letter `h_i` is not trivial in the group of `L`.

The group is `G = H = St_5(R)`, the finitely presented group with `G ≃* G × G` of the file
`BorsukMutualDomination.Groups.Square`.  It is perfect by the Steinberg relations.  By the theorem of
Kervaire and Steinberg every perfect central extension of it is an isomorphism, and by Hopf's
formula this says `N ∩ [F, F] ≤ [F, N]`.  All of this is proved in this package.

W. Ji and J. Yang had a finitely presented group isomorphic to its own direct square before us: "A
universal finitely presented Kazhdan group isomorphic to its direct square", preprint, 14 December
2026, DOI 10.13140/RG.2.2.26320.14080.  Ours was found two days later, without knowledge of their
paper, for another ring.  Such a group also answers Problem 21.47 of the Kourovka Notebook, which
asks for a finitely presented group `G` isomorphic to `G × H` for some nontrivial `H`.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.Construction

open BorsukMutualDomination.Superperfect (IsSuperperfect isSuperperfect_steinberg)
open BorsukMutualDomination.HopfFormula (hopfMultiplierTrivial_of_isSuperperfect
  map_commutator_of_surjective)

/-! ## The group of a presentation -/

namespace PresData

variable (P : PresData) {Γ : Type*} [Group Γ]

/-- The projection from the free group on the letters to the group of the presentation. -/
def proj : FreeGroup P.S →* P.group :=
  PresentedGroup.mk _

/-- A letter as an element of the group of the presentation. -/
def letter (s : P.S) : P.group :=
  P.proj (FreeGroup.of s)

theorem proj_rel (r : P.R) : P.proj (FreeGroup.mk (P.rel r)) = 1 :=
  PresentedGroup.one_of_mem ⟨r, rfl⟩

/-- A map of the letters that respects the relators gives a homomorphism. -/
def toGroup (f : P.S → Γ) (h : ∀ r, FreeGroup.lift f (FreeGroup.mk (P.rel r)) = 1) :
    P.group →* Γ :=
  PresentedGroup.toGroup (f := f) (by
    rintro _ ⟨r, rfl⟩
    exact h r)

variable {P}

theorem toGroup_letter (f : P.S → Γ) (h : ∀ r, FreeGroup.lift f (FreeGroup.mk (P.rel r)) = 1)
    (s : P.S) : P.toGroup f h (P.letter s) = f s :=
  PresentedGroup.toGroup.of _

/-- Two homomorphisms that agree on the letters are equal. -/
theorem hom_ext {φ ψ : P.group →* Γ} (h : ∀ s, φ (P.letter s) = ψ (P.letter s)) : φ = ψ :=
  PresentedGroup.ext h

/-- A word in letters of `P`, read in the group of `P`. -/
theorem lift_letter {α : Type*} (f : α → P.S) (w : FreeGroup α) :
    FreeGroup.lift (fun a ↦ P.letter (f a)) w = P.proj (FreeGroup.map f w) := by
  have h : FreeGroup.lift (fun a ↦ P.letter (f a)) = P.proj.comp (FreeGroup.map f) :=
    FreeGroup.ext_hom _ _ fun _ ↦
      FreeGroup.lift_apply_of.trans (congrArg P.proj FreeGroup.map.of).symm
  exact DFunLike.congr_fun h w

/-- Every finitely presented group is the group of some `PresData`. -/
theorem exists_mulEquiv (G : Type) [Group G] [Group.IsFinitelyPresented G] :
    ∃ P : PresData, Nonempty (P.group ≃* G) := by
  obtain ⟨n, s, hs, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  obtain ⟨m, T, _, hT⟩ := hs.fin_param
  refine ⟨⟨Fin n, Fin m, fun k ↦ (T k).toWord⟩, ?_⟩
  have h : (Set.range fun k ↦ FreeGroup.mk (T k).toWord) = s := by
    simp only [FreeGroup.mk_toWord]
    exact hT
  change Nonempty (PresentedGroup (Set.range fun k ↦ FreeGroup.mk (T k).toWord) ≃* G)
  rw [h]
  exact ⟨e.symm⟩

end PresData

/-! ## Words that are products of commutators -/

section CommWord

open scoped commutatorElement

variable {α : Type*}

/-- The word `f₁ n₁ f₁⁻¹ n₁⁻¹ f₂ n₂ f₂⁻¹ n₂⁻¹ …` of a list of pairs of words `(f, n)`. -/
def commWord : List (List (α × Bool) × List (α × Bool)) → List (α × Bool)
  | [] => []
  | p :: l => p.1 ++ (p.2 ++ (FreeGroup.invRev p.1 ++ (FreeGroup.invRev p.2 ++ commWord l)))

theorem mk_commWord_nil :
    FreeGroup.mk (commWord ([] : List (List (α × Bool) × List (α × Bool)))) = 1 := rfl

theorem mk_commWord_cons (p : List (α × Bool) × List (α × Bool))
    (l : List (List (α × Bool) × List (α × Bool))) :
    FreeGroup.mk (commWord (p :: l)) =
      ⁅FreeGroup.mk p.1, FreeGroup.mk p.2⁆ * FreeGroup.mk (commWord l) := by
  simp only [commWord, commutatorElement_def, FreeGroup.inv_mk, FreeGroup.mul_mk,
    List.append_assoc]

theorem mk_commWord_append (l₁ l₂ : List (List (α × Bool) × List (α × Bool))) :
    FreeGroup.mk (commWord (l₁ ++ l₂)) =
      FreeGroup.mk (commWord l₁) * FreeGroup.mk (commWord l₂) := by
  induction l₁ with
  | nil => exact (one_mul _).symm
  | cons p l ih => rw [List.cons_append, mk_commWord_cons, ih, mk_commWord_cons, mul_assoc]

/-- The inverse of `[f, n]` is `[f⁻¹, f n f⁻¹]`. -/
theorem exists_commWord_inv {N : Subgroup (FreeGroup α)} [hN : N.Normal]
    (l : List (List (α × Bool) × List (α × Bool))) (hl : ∀ p ∈ l, FreeGroup.mk p.2 ∈ N) :
    ∃ l' : List (List (α × Bool) × List (α × Bool)), (∀ p ∈ l', FreeGroup.mk p.2 ∈ N) ∧
      FreeGroup.mk (commWord l') = (FreeGroup.mk (commWord l))⁻¹ := by
  induction l with
  | nil => exact ⟨[], hl, inv_one.symm⟩
  | cons p l ih =>
    obtain ⟨l', hl', h'⟩ := ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    have h₂ : FreeGroup.mk (p.1 ++ (p.2 ++ FreeGroup.invRev p.1)) =
        FreeGroup.mk p.1 * FreeGroup.mk p.2 * (FreeGroup.mk p.1)⁻¹ := by
      simp only [FreeGroup.inv_mk, FreeGroup.mul_mk, List.append_assoc]
    have h₁ : FreeGroup.mk (commWord
        [(FreeGroup.invRev p.1, p.1 ++ (p.2 ++ FreeGroup.invRev p.1))]) =
          ⁅FreeGroup.mk p.1, FreeGroup.mk p.2⁆⁻¹ := by
      rw [mk_commWord_cons, mk_commWord_nil, mul_one, h₂, ← FreeGroup.inv_mk,
        commutatorElement_def, commutatorElement_def]
      group
    refine ⟨l' ++ [(FreeGroup.invRev p.1, p.1 ++ (p.2 ++ FreeGroup.invRev p.1))],
      fun q hq ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hq with hq | hq
      · exact hl' q hq
      · rw [List.mem_singleton.mp hq, h₂]
        exact hN.conj_mem _ (hl p List.mem_cons_self) _
    · rw [mk_commWord_append, h', h₁, mk_commWord_cons, mul_inv_rev]

/-- Every element of `[F, N]` is given by a list of pairs `(f, n)` of words with `n` in `N`. -/
theorem exists_commWord [DecidableEq α] {N : Subgroup (FreeGroup α)} [N.Normal] {x : FreeGroup α}
    (hx : x ∈ ⁅(⊤ : Subgroup (FreeGroup α)), N⁆) :
    ∃ l : List (List (α × Bool) × List (α × Bool)), (∀ p ∈ l, FreeGroup.mk p.2 ∈ N) ∧
      FreeGroup.mk (commWord l) = x := by
  let M : Subgroup (FreeGroup α) :=
    { carrier := {x | ∃ l : List (List (α × Bool) × List (α × Bool)),
        (∀ p ∈ l, FreeGroup.mk p.2 ∈ N) ∧ FreeGroup.mk (commWord l) = x}
      one_mem' := ⟨[], fun _ hp ↦ absurd hp List.not_mem_nil, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨l₁, h₁, rfl⟩ ⟨l₂, h₂, rfl⟩
        exact ⟨l₁ ++ l₂, fun p hp ↦ (List.mem_append.mp hp).elim (h₁ p) (h₂ p),
          mk_commWord_append l₁ l₂⟩
      inv_mem' := by
        rintro _ ⟨l, hl, rfl⟩
        exact exists_commWord_inv l hl }
  have h : ⁅(⊤ : Subgroup (FreeGroup α)), N⁆ ≤ M := by
    refine Subgroup.commutator_le.mpr fun f _ n hn ↦
      ⟨[(f.toWord, n.toWord)], fun p hp ↦ ?_, ?_⟩
    · rw [List.mem_singleton.mp hp, FreeGroup.mk_toWord]
      exact hn
    · rw [mk_commWord_cons, mk_commWord_nil, mul_one, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
  exact h hx

end CommWord

/-! ## Presentations of a product -/

/-- A finite presentation `A`, letters `h_i` for `i : T`, and words `Q_i` and `R_k` in these
letters, where `R_k` is the product of the commutators `f n f⁻¹ n⁻¹` for the pairs `(f, n)` in the
list `pairs k`.  Let `F` be the free group on the letters `h_i` and `N` the normal closure of all
`Q_i` and `R_k`.  Then `Q_i` agrees with `h_i` modulo `[F, F]`, and `n` is in `N` for each pair. -/
structure ProductData where
  A : PresData
  T : Type
  K : Type
  [fintypeT : Fintype T]
  [fintypeK : Fintype K]
  Q : T → List (T × Bool)
  pairs : K → List (List (T × Bool) × List (T × Bool))
  Q_spec : ∀ i, FreeGroup.mk (Q i) * (FreeGroup.of i)⁻¹ ∈ commutator (FreeGroup T)
  pairs_spec : ∀ k, ∀ p ∈ pairs k, FreeGroup.mk p.2 ∈ Subgroup.normalClosure
    (Set.range fun r : T ⊕ K ↦ FreeGroup.mk (Sum.elim Q (fun k ↦ commWord (pairs k)) r))

attribute [instance] ProductData.fintypeT ProductData.fintypeK

namespace ProductData

variable (D : ProductData)

/-- The word `R_k`: the product of the commutators `f n f⁻¹ n⁻¹` for the pairs `(f, n)` in the list
`pairs k`, not reduced. -/
def R (k : D.K) : List (D.T × Bool) := commWord (D.pairs k)

/-- The presentation `⟨h_i | Q_i, R_k⟩`. -/
def H : PresData where
  S := D.T
  R := D.T ⊕ D.K
  rel := Sum.elim D.Q D.R

/-- The presentation of the product: the letters and relators of `A` and of `H`, and the relator
`g h g⁻¹ h⁻¹` for each letter `g` of `A` and each letter `h` of `H`. -/
def L : PresData where
  S := D.A.S ⊕ D.T
  R := (D.A.R ⊕ (D.T ⊕ D.K)) ⊕ (D.A.S × D.T)
  rel := Sum.elim
    (Sum.elim (fun r ↦ (D.A.rel r).map fun x ↦ (Sum.inl x.1, x.2))
      fun r ↦ (Sum.elim D.Q D.R r).map fun x ↦ (Sum.inr x.1, x.2))
    fun x ↦ [(Sum.inl x.1, true), (Sum.inr x.2, true), (Sum.inl x.1, false), (Sum.inr x.2, false)]

/-- In a commutative group the word `Q_i` has the value of the letter `h_i`: the exponent sum of
`h_j` in `Q_i` is `1` for `j = i` and `0` otherwise. -/
theorem prod_letters_Q {M : Type*} [CommGroup M] (c : D.T → M) (i : D.T) :
    ((D.Q i).map fun x ↦ cond x.2 (c x.1) (c x.1)⁻¹).prod = c i := by
  have h := Group.Abelianization.commutator_le_ker (FreeGroup.lift c) (D.Q_spec i)
  rw [MonoidHom.mem_ker, map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one,
    FreeGroup.lift_mk] at h
  exact h

/-- The homomorphism from the group of `A` to the group of the product. -/
def ofA : D.A.group →* D.L.group :=
  D.A.toGroup (fun s ↦ D.L.letter (Sum.inl s)) fun r ↦
    (PresData.lift_letter (P := D.L) (Sum.inl : D.A.S → D.L.S) _).trans
      (D.L.proj_rel (Sum.inl (Sum.inl r)))

/-- The homomorphism from the group of `H` to the group of the product. -/
def ofH : D.H.group →* D.L.group :=
  D.H.toGroup (fun t ↦ D.L.letter (Sum.inr t)) fun r ↦
    (PresData.lift_letter (P := D.L) (Sum.inr : D.T → D.L.S) _).trans
      (D.L.proj_rel (Sum.inl (Sum.inr r)))

theorem ofA_letter (s : D.A.S) : D.ofA (D.A.letter s) = D.L.letter (Sum.inl s) :=
  PresData.toGroup_letter _ _ s

theorem ofH_letter (t : D.T) : D.ofH (D.H.letter t) = D.L.letter (Sum.inr t) :=
  PresData.toGroup_letter (P := D.H) _ _ t

theorem letter_mul_comm (s : D.A.S) (t : D.T) :
    D.L.letter (Sum.inl s) * D.L.letter (Sum.inr t) =
      D.L.letter (Sum.inr t) * D.L.letter (Sum.inl s) := by
  let a : FreeGroup D.L.S := FreeGroup.of (Sum.inl s)
  let b : FreeGroup D.L.S := FreeGroup.of (Sum.inr t)
  have h : D.L.proj (a * b * a⁻¹ * b⁻¹) = 1 := D.L.proj_rel (Sum.inr (s, t))
  rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)

theorem commute_ofA_ofH (a : D.A.group) (b : D.H.group) : Commute (D.ofA a) (D.ofH b) := by
  have h₁ : ∀ s b, D.L.letter (Sum.inl s) * D.ofH b = D.ofH b * D.L.letter (Sum.inl s) := by
    intro s b
    have h : (MulAut.conj (D.L.letter (Sum.inl s))).toMonoidHom.comp D.ofH = D.ofH := by
      refine PresData.hom_ext fun t ↦ ?_
      change D.L.letter (Sum.inl s) * D.ofH (D.H.letter t) * (D.L.letter (Sum.inl s))⁻¹ =
        D.ofH (D.H.letter t)
      exact (congrArg (fun y ↦ D.L.letter (Sum.inl s) * y * (D.L.letter (Sum.inl s))⁻¹)
        (D.ofH_letter t)).trans
          ((mul_inv_eq_iff_eq_mul.mpr (D.letter_mul_comm s t)).trans (D.ofH_letter t).symm)
    exact mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun h b)
  have h : (MulAut.conj (D.ofH b)).toMonoidHom.comp D.ofA = D.ofA := by
    refine PresData.hom_ext fun s ↦ ?_
    change D.ofH b * D.ofA (D.A.letter s) * (D.ofH b)⁻¹ = D.ofA (D.A.letter s)
    rw [ofA_letter, mul_inv_eq_iff_eq_mul]
    exact (h₁ s b).symm
  exact (mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun h a)).symm

/-- The two projections of the product, on letters. -/
def prodLetter : D.L.S → D.A.group × D.H.group :=
  Sum.elim (fun s ↦ (D.A.letter s, 1)) fun t ↦ (1, D.H.letter t)

theorem lift_prodLetter_inl (w : FreeGroup D.A.S) :
    FreeGroup.lift D.prodLetter (FreeGroup.map Sum.inl w) = (D.A.proj w, 1) := by
  have h : (FreeGroup.lift D.prodLetter).comp (FreeGroup.map Sum.inl) =
      (MonoidHom.inl D.A.group D.H.group).comp D.A.proj :=
    FreeGroup.ext_hom _ _ fun _ ↦
      (congrArg (FreeGroup.lift D.prodLetter) FreeGroup.map.of).trans FreeGroup.lift_apply_of
  exact DFunLike.congr_fun h w

theorem lift_prodLetter_inr (w : FreeGroup D.T) :
    FreeGroup.lift D.prodLetter (FreeGroup.map Sum.inr w) = (1, D.H.proj w) := by
  have h : (FreeGroup.lift D.prodLetter).comp (FreeGroup.map Sum.inr) =
      (MonoidHom.inr D.A.group D.H.group).comp D.H.proj :=
    FreeGroup.ext_hom _ _ fun _ ↦
      (congrArg (FreeGroup.lift D.prodLetter) FreeGroup.map.of).trans FreeGroup.lift_apply_of
  exact DFunLike.congr_fun h w

theorem lift_prodLetter_rel (r : D.L.R) :
    FreeGroup.lift D.prodLetter (FreeGroup.mk (D.L.rel r)) = 1 := by
  rcases r with (r | r) | ⟨s, t⟩
  · exact (D.lift_prodLetter_inl (FreeGroup.mk (D.A.rel r))).trans
      (Prod.ext (D.A.proj_rel r) rfl)
  · exact (D.lift_prodLetter_inr (FreeGroup.mk (D.H.rel r))).trans
      (Prod.ext rfl (D.H.proj_rel r))
  · change (D.A.letter s, (1 : D.H.group)) * (((1 : D.A.group), D.H.letter t) *
      ((D.A.letter s, (1 : D.H.group))⁻¹ * (((1 : D.A.group), D.H.letter t)⁻¹ * 1))) = 1
    simp

/-- The homomorphism from the group of `L` to the product. -/
def toProd : D.L.group →* D.A.group × D.H.group :=
  D.L.toGroup D.prodLetter D.lift_prodLetter_rel

theorem toProd_inl (s : D.A.S) : D.toProd (D.L.letter (Sum.inl s)) = (D.A.letter s, 1) :=
  PresData.toGroup_letter _ _ _

theorem toProd_inr (t : D.T) : D.toProd (D.L.letter (Sum.inr t)) = (1, D.H.letter t) :=
  PresData.toGroup_letter _ _ _

theorem toProd_ofA (a : D.A.group) : D.toProd (D.ofA a) = (a, 1) := by
  have h : D.toProd.comp D.ofA = MonoidHom.inl D.A.group D.H.group :=
    PresData.hom_ext fun s ↦ (congrArg D.toProd (D.ofA_letter s)).trans (D.toProd_inl s)
  exact DFunLike.congr_fun h a

theorem toProd_ofH (b : D.H.group) : D.toProd (D.ofH b) = (1, b) := by
  have h : D.toProd.comp D.ofH = MonoidHom.inr D.A.group D.H.group :=
    PresData.hom_ext fun t ↦ (congrArg D.toProd (D.ofH_letter t)).trans (D.toProd_inr t)
  exact DFunLike.congr_fun h b

/-- The group of `L` is the product of the groups of `A` and `H`. -/
def prodEquiv : D.L.group ≃* D.A.group × D.H.group :=
  MonoidHom.toMulEquiv D.toProd (MonoidHom.noncommCoprod D.ofA D.ofH D.commute_ofA_ofH)
    (by
      refine PresData.hom_ext ?_
      rintro (s | t)
      · change D.ofA (D.toProd (D.L.letter (Sum.inl s))).1 *
          D.ofH (D.toProd (D.L.letter (Sum.inl s))).2 = D.L.letter (Sum.inl s)
        rw [toProd_inl, ofA_letter, map_one, mul_one]
      · change D.ofA (D.toProd (D.L.letter (Sum.inr t))).1 *
          D.ofH (D.toProd (D.L.letter (Sum.inr t))).2 = D.L.letter (Sum.inr t)
        rw [toProd_inr, ofH_letter, map_one, one_mul])
    (by
      refine MonoidHom.ext fun ⟨a, b⟩ ↦ ?_
      change D.toProd (D.ofA a * D.ofH b) = (a, b)
      rw [map_mul, toProd_ofA, toProd_ofH, Prod.mk_mul_mk, mul_one, one_mul])

theorem prodEquiv_inr (t : D.T) : D.prodEquiv (D.L.letter (Sum.inr t)) = (1, D.H.letter t) :=
  D.toProd_inr t

end ProductData

/-! ## The words `Q_i` and `R_k` -/

/-- A finitely presented group that is perfect and superperfect is the quotient of a free group `F`
on letters `h_i` by finitely many words `Q_i` and `R_k`, where `Q_i` agrees with `h_i` modulo
`[F, F]` and `R_k` lies in `[F, N]`, for `N` the kernel. -/
theorem exists_adapted_words {H : Type} [Group H] (hfp : Group.IsFinitelyPresented H)
    (hp : commutator H = ⊤) (hs : IsSuperperfect H) :
    ∃ (n m : ℕ) (φ : FreeGroup (Fin n) →* H) (Q : Fin n → FreeGroup (Fin n))
      (R : Fin m → FreeGroup (Fin n)), Function.Surjective φ ∧
      Subgroup.normalClosure (Set.range (Sum.elim Q R)) = φ.ker ∧
      (∀ i, Q i * (FreeGroup.of i)⁻¹ ∈ commutator (FreeGroup (Fin n))) ∧
      ∀ k, R k ∈ ⁅(⊤ : Subgroup (FreeGroup (Fin n))), φ.ker⁆ := by
  obtain ⟨n, φ, hφ, S, hS, hSN⟩ := hfp.out
  obtain ⟨m, T, _, hT⟩ := hS.fin_param
  have hTN : ∀ k, T k ∈ φ.ker := fun k ↦ by
    rw [← hSN]
    exact Subgroup.subset_normalClosure (hT ▸ Set.mem_range_self k)
  -- `H` is perfect, so each letter agrees with an element of the kernel modulo `[F, F]`
  have hex : ∀ i : Fin n, ∃ y ∈ φ.ker, y * (FreeGroup.of i)⁻¹ ∈ commutator (FreeGroup (Fin n)) := by
    intro i
    have h₁ : φ (FreeGroup.of i) ∈ commutator H := by
      rw [hp]
      exact Subgroup.mem_top _
    rw [← map_commutator_of_surjective φ hφ] at h₁
    obtain ⟨c, hc, hci⟩ := Subgroup.mem_map.mp h₁
    refine ⟨c⁻¹ * FreeGroup.of i, ?_, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, hci, inv_mul_cancel]
    · rw [mul_inv_cancel_right]
      exact Subgroup.inv_mem _ hc
  choose Q hQN hQ using hex
  -- the endomorphism `h_i ↦ Q_i` has values in the kernel and is the identity modulo `[F, F]`
  have hχN : ∀ x, FreeGroup.lift Q x ∈ φ.ker := fun x ↦
    FreeGroup.range_lift_le (Set.range_subset_iff.mpr hQN) ⟨x, rfl⟩
  have hχc : ∀ x, FreeGroup.lift Q x * x⁻¹ ∈ commutator (FreeGroup (Fin n)) := by
    have h₁ : (Group.Abelianization.of (G := FreeGroup (Fin n))).comp (FreeGroup.lift Q) =
        Group.Abelianization.of := by
      refine FreeGroup.ext_hom _ _ fun i ↦ ?_
      have h₂ := hQ i
      rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv,
        mul_inv_eq_one] at h₂
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact h₂
    intro x
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact DFunLike.congr_fun h₁ x
  refine ⟨n, m, φ, Q, fun k ↦ T k * (FreeGroup.lift Q (T k))⁻¹, hφ, le_antisymm ?_ ?_, hQ,
    fun k ↦ ?_⟩
  · refine Subgroup.normalClosure_le_normal (Set.range_subset_iff.mpr ?_)
    rintro (i | k)
    · exact hQN i
    · exact Subgroup.mul_mem _ (hTN k) (Subgroup.inv_mem _ (hχN (T k)))
  · rw [← hSN, ← hT]
    refine Subgroup.normalClosure_le_normal (Set.range_subset_iff.mpr fun k ↦ ?_)
    have h₁ : T k * (FreeGroup.lift Q (T k))⁻¹ ∈ Subgroup.normalClosure
        (Set.range (Sum.elim Q fun k ↦ T k * (FreeGroup.lift Q (T k))⁻¹)) :=
      Subgroup.subset_normalClosure ⟨Sum.inr k, rfl⟩
    have hQ' : ∀ i, Q i ∈ Subgroup.normalClosure
        (Set.range (Sum.elim Q fun k ↦ T k * (FreeGroup.lift Q (T k))⁻¹)) := fun i ↦
      Subgroup.subset_normalClosure ⟨Sum.inl i, rfl⟩
    have h₂ : FreeGroup.lift Q (T k) ∈ Subgroup.normalClosure
        (Set.range (Sum.elim Q fun k ↦ T k * (FreeGroup.lift Q (T k))⁻¹)) :=
      FreeGroup.range_lift_le (Set.range_subset_iff.mpr hQ') ⟨T k, rfl⟩
    have h₃ := Subgroup.mul_mem _ h₁ h₂
    rwa [inv_mul_cancel_right] at h₃
  · refine hopfMultiplierTrivial_of_isSuperperfect hp hs (Fin n) φ hφ (Subgroup.mem_inf.mpr
      ⟨Subgroup.mul_mem _ (hTN k) (Subgroup.inv_mem _ (hχN (T k))), ?_⟩)
    have h₁ := Subgroup.inv_mem _ (hχc (T k))
    rwa [mul_inv_rev, inv_inv] at h₁

/-- **The groups for the proof.**  There are a presentation `A` and words `Q_i`, `R_k` as in
`ProductData` for which the group of `A` is isomorphic to the group of the product presentation `L`,
and some letter `h_i` is not trivial in this group. -/
theorem exists_productData :
    ∃ D : ProductData, Nonempty (D.L.group ≃* D.A.group) ∧
      ∃ i : D.T, D.L.letter (Sum.inr i) ≠ 1 := by
  obtain ⟨A₀, _, hA, _, ⟨e⟩⟩ := BorsukMutualDomination.DirectSquare.exists_ring_iso_square
  obtain ⟨hfp, hnt, ⟨E⟩⟩ := BorsukMutualDomination.DirectSquare.steinberg_iso_square hA e
  have hp : commutator (SteinbergGroup (Fin 5) A₀) = ⊤ :=
    (BorsukMutualDomination.SteinbergGroup.fin_isPerfect (by decide)).commutator_eq_top
  obtain ⟨n, m, φ, Q, R, hφ, hker, hQ, hR⟩ :=
    exists_adapted_words hfp hp (isSuperperfect_steinberg le_rfl)
  obtain ⟨P, ⟨eP⟩⟩ := PresData.exists_mulEquiv (SteinbergGroup (Fin 5) A₀)
  choose pairs hpN hpR using fun k ↦ exists_commWord (hR k)
  have hN : Subgroup.normalClosure (Set.range fun r : Fin n ⊕ Fin m ↦ FreeGroup.mk
      (Sum.elim (fun i ↦ (Q i).toWord) (fun k ↦ commWord (pairs k)) r)) = φ.ker := by
    have h : (fun r : Fin n ⊕ Fin m ↦ FreeGroup.mk
        (Sum.elim (fun i ↦ (Q i).toWord) (fun k ↦ commWord (pairs k)) r)) = Sum.elim Q R := by
      funext r
      rcases r with i | k
      · exact FreeGroup.mk_toWord
      · exact hpR k
    rw [h, hker]
  let D : ProductData :=
    { A := P
      T := Fin n
      K := Fin m
      Q := fun i ↦ (Q i).toWord
      pairs := pairs
      Q_spec := fun i ↦ by
        rw [FreeGroup.mk_toWord]
        exact hQ i
      pairs_spec := fun k p hp ↦ hN.symm.le (hpN k p hp) }
  obtain ⟨eH⟩ : Nonempty (D.H.group ≃* SteinbergGroup (Fin 5) A₀) :=
    ⟨(QuotientGroup.quotientMulEquivOfEq hN).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ)⟩
  refine ⟨D, ⟨D.prodEquiv.trans ((MulEquiv.prodCongr eP eH).trans (E.symm.trans eP.symm))⟩, ?_⟩
  by_contra hcon
  -- if all letters `h_i` are trivial in the product, then `H` is trivial
  have h₁ : MonoidHom.id D.H.group = 1 := by
    refine PresData.hom_ext fun (i : D.T) ↦ ?_
    have h₂ : D.L.letter (Sum.inr i) = 1 := by
      by_contra h
      exact hcon ⟨i, h⟩
    have h₃ := D.prodEquiv_inr i
    rw [h₂, map_one] at h₃
    exact (Prod.mk_eq_one.mp h₃.symm).2
  obtain ⟨x, y, hxy⟩ := hnt.exists_pair_ne
  have h₄ : eH.symm x = eH.symm y :=
    (DFunLike.congr_fun h₁ (eH.symm x)).trans (DFunLike.congr_fun h₁ (eH.symm y)).symm
  exact hxy (eH.symm.injective h₄)

end BorsukMutualDomination.Construction
