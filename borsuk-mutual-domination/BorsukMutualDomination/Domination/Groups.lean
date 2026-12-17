/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Domination.Kill
public import BorsukMutualDomination.Domination.RetractGroups

/-!
# The groups of the two complexes

Let `G` be a group with `G ≃* G × G` and `U(G) = (G ∗ ℤ) ⋊ G`, as in `SwallowingGroup.lean`.  The
first step of the construction takes a presentation `A` of `U(G)` to the presentation `L` of the
product `U(G) × G`, by letters `h_i` that commute with all letters of `A`.  This file is about the
second step, which adds the letters `h_i` once more.

* `Kill.lift`, `Kill.hom_ext`: the universal property of the group of `killPres D g`.
* `exists_words`: if `D.A` presents `U(G) × G` and the letters `h_i` generate `G`, there are words
  `g j` such that `killPres D g` presents `U(G × G)`.  The new letters `h_i` are the second factor
  of the free factor `G × G`.  They commute with the two copies of the first factor, and the second
  factor of the acting copy acts on them by conjugation; so `h_k⁻¹` followed by the old letter `h_k`
  commutes with them.
* `exists_two_steps`: there are such data, where the second presentation has the group of `A` again
  and the first one has not.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

open Construction MutualRetracts
open BorsukMutualDomination.Superperfect (IsSuperperfect isSuperperfect_steinberg)

/-! ## Relations that need to be checked on letters only -/

section Letters

variable {P P' : PresData} {Γ : Type*} [Group Γ]

theorem commute_of_letters {c : Γ} {ψ : P.group →* Γ} (h : ∀ t, Commute c (ψ (P.letter t)))
    (y : P.group) : Commute c (ψ y) := by
  have h1 : (MulAut.conj c).toMonoidHom.comp ψ = ψ := by
    refine PresData.hom_ext fun t ↦ ?_
    change c * ψ (P.letter t) * c⁻¹ = ψ (P.letter t)
    rw [(h t).eq, mul_inv_cancel_right]
  have h2 : c * ψ y * c⁻¹ = ψ y := DFunLike.congr_fun h1 y
  exact mul_inv_eq_iff_eq_mul.mp h2

theorem commute_of_letters_letters {φ : P'.group →* Γ} {ψ : P.group →* Γ}
    (h : ∀ s t, Commute (φ (P'.letter s)) (ψ (P.letter t))) (x : P'.group) (y : P.group) :
    Commute (φ x) (ψ y) :=
  (commute_of_letters (c := ψ y) (ψ := φ) (fun s ↦ (commute_of_letters (h s) y).symm) x).symm

/-- If `(ψ s)⁻¹ (φ s)` commutes with the image of `ψ` for every letter `s`, then `φ x` acts on the
image of `ψ` like `ψ x`. -/
theorem conj_of_letters {φ ψ : P.group →* Γ}
    (h : ∀ s t, Commute ((ψ (P.letter s))⁻¹ * φ (P.letter s)) (ψ (P.letter t))) (x y : P.group) :
    φ x * ψ y * (φ x)⁻¹ = ψ (x * y * x⁻¹) := by
  let M : Subgroup P.group :=
    { carrier := {x | ∀ y, φ x * ψ y * (φ x)⁻¹ = ψ (x * y * x⁻¹)}
      one_mem' := by
        change ∀ y, φ 1 * ψ y * (φ 1)⁻¹ = ψ (1 * y * 1⁻¹)
        intro y
        rw [map_one, inv_one, inv_one, one_mul, one_mul, mul_one, mul_one]
      mul_mem' := by
        intro a b ha hb
        have ha' : ∀ y, φ a * ψ y * (φ a)⁻¹ = ψ (a * y * a⁻¹) := ha
        have hb' : ∀ y, φ b * ψ y * (φ b)⁻¹ = ψ (b * y * b⁻¹) := hb
        change ∀ y, φ (a * b) * ψ y * (φ (a * b))⁻¹ = ψ (a * b * y * (a * b)⁻¹)
        intro y
        have h1 : φ (a * b) * ψ y * (φ (a * b))⁻¹ = φ a * (φ b * ψ y * (φ b)⁻¹) * (φ a)⁻¹ := by
          rw [map_mul φ, mul_inv_rev]
          simp only [mul_assoc]
        have h2 : a * b * y * (a * b)⁻¹ = a * (b * y * b⁻¹) * a⁻¹ := by
          rw [mul_inv_rev]
          simp only [mul_assoc]
        rw [h1, hb', ha', h2]
      inv_mem' := by
        intro a ha
        have ha' : ∀ y, φ a * ψ y * (φ a)⁻¹ = ψ (a * y * a⁻¹) := ha
        change ∀ y, φ a⁻¹ * ψ y * (φ a⁻¹)⁻¹ = ψ (a⁻¹ * y * a⁻¹⁻¹)
        intro y
        have h1 := ha' (a⁻¹ * y * a⁻¹⁻¹)
        have h2 : a * (a⁻¹ * y * a⁻¹⁻¹) * a⁻¹ = y := by group
        rw [h2] at h1
        rw [map_inv φ, ← h1]
        simp only [mul_assoc, inv_inv, inv_mul_cancel_left, inv_mul_cancel, mul_one] }
  have hM : ∀ s, P.letter s ∈ M := by
    intro s
    change ∀ y, φ (P.letter s) * ψ y * (φ (P.letter s))⁻¹ = ψ (P.letter s * y * (P.letter s)⁻¹)
    intro y
    obtain ⟨c, hc⟩ : ∃ c, c = (ψ (P.letter s))⁻¹ * φ (P.letter s) := ⟨_, rfl⟩
    have h1 : c * ψ y * c⁻¹ = ψ y := by
      have h2 : Commute c (ψ y) := commute_of_letters (fun t ↦ by
        rw [hc]
        exact h s t) y
      rw [h2.eq, mul_inv_cancel_right]
    have h3 : φ (P.letter s) = ψ (P.letter s) * c := by rw [hc, mul_inv_cancel_left]
    have h4 : ψ (P.letter s) * c * ψ y * (ψ (P.letter s) * c)⁻¹ =
        ψ (P.letter s) * (c * ψ y * c⁻¹) * (ψ (P.letter s))⁻¹ := by
      rw [mul_inv_rev]
      simp only [mul_assoc]
    rw [h3, h4, h1, map_mul ψ, map_mul ψ, map_inv ψ]
  have h5 : Subgroup.closure (Set.range P.letter) ≤ M :=
    (Subgroup.closure_le M).mpr (Set.range_subset_iff.mpr hM)
  have h6 : Subgroup.closure (Set.range P.letter) = ⊤ := PresentedGroup.closure_range_of _
  rw [h6] at h5
  have h7 : ∀ y, φ x * ψ y * (φ x)⁻¹ = ψ (x * y * x⁻¹) := h5 (Subgroup.mem_top x)
  exact h7 y

end Letters

/-! ## The group of `killPres` -/

namespace Kill

variable (D : ProductData) {Γ : Type*} [Group Γ] (α : D.A.group →* Γ) (β : D.H.group →* Γ)

/-- The value of a word in the letters of `A` and the letters `h_i`. -/
def val : FreeGroup (D.A.S ⊕ D.T) →* Γ :=
  FreeGroup.lift (Sum.elim (fun s ↦ α (D.A.letter s)) fun t ↦ β (D.H.letter t))

theorem val_map_inl (w : FreeGroup D.A.S) :
    val D α β (FreeGroup.map Sum.inl w) = α (D.A.proj w) := by
  have h : (val D α β).comp (FreeGroup.map Sum.inl) = α.comp D.A.proj :=
    FreeGroup.ext_hom _ _ fun _ ↦
      (congrArg (val D α β) FreeGroup.map.of).trans FreeGroup.lift_apply_of
  exact DFunLike.congr_fun h w

theorem val_map_inr (w : FreeGroup D.T) :
    val D α β (FreeGroup.map Sum.inr w) = β (D.H.proj w) := by
  have h : (val D α β).comp (FreeGroup.map Sum.inr) = β.comp D.H.proj :=
    FreeGroup.ext_hom _ _ fun _ ↦
      (congrArg (val D α β) FreeGroup.map.of).trans FreeGroup.lift_apply_of
  exact DFunLike.congr_fun h w

theorem val_inr (t : D.T) :
    val D α β (FreeGroup.mk [(Sum.inr t, true)]) = β (D.H.letter t) :=
  FreeGroup.lift_apply_of

theorem val_inr_inv (t : D.T) :
    val D α β (FreeGroup.mk [(Sum.inr t, false)]) = (β (D.H.letter t))⁻¹ := by
  have h : (FreeGroup.mk [(Sum.inr t, true)] : FreeGroup (D.A.S ⊕ D.T))⁻¹ =
      FreeGroup.mk (FreeGroup.invRev [(Sum.inr t, true)]) := FreeGroup.inv_mk
  have h' : (FreeGroup.mk [(Sum.inr t, false)] : FreeGroup (D.A.S ⊕ D.T)) =
      (FreeGroup.mk [(Sum.inr t, true)])⁻¹ := h.symm
  rw [h', map_inv, val_inr]

theorem val_commRel (w : List ((D.A.S ⊕ D.T) × Bool)) (i : D.T) :
    val D α β (FreeGroup.mk (commRel w i)) =
      val D α β (FreeGroup.mk w) * β (D.H.letter i) *
        (β (D.H.letter i) * val D α β (FreeGroup.mk w))⁻¹ := by
  rw [mk_commRel, map_mul, map_mul, map_mul, map_inv, val_inr, val_inr_inv, mul_inv_rev,
    mul_assoc]

variable {J : Type} [Fintype J] (g : J → List ((D.A.S ⊕ D.T) × Bool))

/-- The homomorphism from the group of `A`. -/
def ofA : D.A.group →* (killPres D g).group :=
  D.A.toGroup (fun s ↦ (killPres D g).letter (Sum.inl s)) fun r ↦
    (PresData.lift_letter (P := killPres D g) (Sum.inl : D.A.S → (killPres D g).S) _).trans
      ((killPres D g).proj_rel (Sum.inl (Sum.inl r)))

/-- The homomorphism from the group of `H`. -/
def ofH : D.H.group →* (killPres D g).group :=
  D.H.toGroup (fun t ↦ (killPres D g).letter (Sum.inr t)) fun r ↦
    (PresData.lift_letter (P := killPres D g) (Sum.inr : D.T → (killPres D g).S) _).trans
      ((killPres D g).proj_rel (Sum.inl (Sum.inr r)))

theorem ofA_letter (s : D.A.S) :
    ofA D g (D.A.letter s) = (killPres D g).letter (Sum.inl s) :=
  PresData.toGroup_letter _ _ s

theorem ofH_letter (t : D.T) :
    ofH D g (D.H.letter t) = (killPres D g).letter (Sum.inr t) :=
  PresData.toGroup_letter (P := D.H) _ _ t

/-- Two homomorphisms from the group of `killPres` that agree on both parts are equal. -/
theorem hom_ext {f f' : (killPres D g).group →* Γ} (hA : f.comp (ofA D g) = f'.comp (ofA D g))
    (hH : f.comp (ofH D g) = f'.comp (ofH D g)) : f = f' := by
  refine PresData.hom_ext ?_
  rintro (s | t)
  · have h : f (ofA D g (D.A.letter s)) = f' (ofA D g (D.A.letter s)) :=
      DFunLike.congr_fun hA (D.A.letter s)
    rw [ofA_letter] at h
    exact h
  · have h : f (ofH D g (D.H.letter t)) = f' (ofH D g (D.H.letter t)) :=
      DFunLike.congr_fun hH (D.H.letter t)
    rw [ofH_letter] at h
    exact h

/-- The words `g j` commute with the letters `h_i`. -/
theorem commute_word (j : J) (i : D.T) :
    Commute (val D (ofA D g) (ofH D g) (FreeGroup.mk (g j))) (ofH D g (D.H.letter i)) := by
  have h1 : val D (ofA D g) (ofH D g) = (killPres D g).proj := by
    refine FreeGroup.ext_hom _ _ ?_
    rintro (s | t)
    · exact FreeGroup.lift_apply_of.trans (ofA_letter D g s)
    · exact FreeGroup.lift_apply_of.trans (ofH_letter D g t)
  have h2 : val D (ofA D g) (ofH D g) (FreeGroup.mk (commRel (g j) i)) = 1 :=
    (DFunLike.congr_fun h1 _).trans ((killPres D g).proj_rel (Sum.inr (j, i)))
  rw [val_commRel] at h2
  exact mul_inv_eq_one.mp h2

variable {g}

theorem val_rel (h : ∀ j i, Commute (val D α β (FreeGroup.mk (g j))) (β (D.H.letter i)))
    (r : (killPres D g).R) : val D α β (FreeGroup.mk ((killPres D g).rel r)) = 1 := by
  rcases r with (r | r) | ⟨j, i⟩
  · exact (val_map_inl D α β (FreeGroup.mk (D.A.rel r))).trans
      ((congrArg α (D.A.proj_rel r)).trans (map_one α))
  · exact (val_map_inr D α β (FreeGroup.mk (D.H.rel r))).trans
      ((congrArg β (D.H.proj_rel r)).trans (map_one β))
  · refine (val_commRel D α β (g j) i).trans ?_
    rw [(h j i).eq]
    exact mul_inv_cancel _

/-- A homomorphism from the group of `killPres`, given on both parts. -/
def lift (h : ∀ j i, Commute (val D α β (FreeGroup.mk (g j))) (β (D.H.letter i))) :
    (killPres D g).group →* Γ :=
  (killPres D g).toGroup (Sum.elim (fun s ↦ α (D.A.letter s)) fun t ↦ β (D.H.letter t))
    (val_rel D α β h)

variable (h : ∀ j i, Commute (val D α β (FreeGroup.mk (g j))) (β (D.H.letter i)))

theorem lift_ofA (x : D.A.group) : lift D α β h (ofA D g x) = α x := by
  have h1 : (lift D α β h).comp (ofA D g) = α := PresData.hom_ext fun s ↦
    (congrArg (lift D α β h) (ofA_letter D g s)).trans (PresData.toGroup_letter _ _ _)
  exact DFunLike.congr_fun h1 x

theorem lift_ofH (x : D.H.group) : lift D α β h (ofH D g x) = β x := by
  have h1 : (lift D α β h).comp (ofH D g) = β := PresData.hom_ext fun t ↦
    (congrArg (lift D α β h) (ofH_letter D g t)).trans (PresData.toGroup_letter _ _ _)
  exact DFunLike.congr_fun h1 x

end Kill

/-! ## Homomorphisms from `U(G × H)` -/

section FromU

variable {G H Γ : Type*} [Group G] [Group H] [Group Γ]

theorem commute_top_free {g y : G} (h : Commute g y) : Commute (U.top g) (U.free y) := by
  have h1 := U.top_conj_free g y
  rw [h.eq, mul_inv_cancel_right] at h1
  exact mul_inv_eq_iff_eq_mul.mp h1

/-- In `U(G)` both copies of `g` act on the free copy of `G` in the same way. -/
theorem commute_free_inv_mul_top (g y : G) :
    Commute ((U.free g)⁻¹ * U.top g) (U.free y) := by
  have h1 : U.top g * U.free y = U.free g * U.free y * (U.free g)⁻¹ * U.top g := by
    rw [← mul_inv_eq_iff_eq_mul, U.top_conj_free, map_mul, map_mul, map_inv]
  change (U.free g)⁻¹ * U.top g * U.free y = U.free y * ((U.free g)⁻¹ * U.top g)
  rw [mul_assoc, h1]
  simp only [mul_assoc, inv_mul_cancel_left]

theorem ofProd_free (x : G) : U.ofProd G H (U.free x, 1) = U.free (x, 1) := by
  change U.map (MonoidHom.inl G H) (U.free x) * U.top ((1 : G), (1 : H)) = _
  rw [U.map_free]
  exact (congrArg (U.free (x, (1 : H)) * ·) (map_one U.top)).trans (mul_one _)

theorem ofProd_t : U.ofProd G H (U.t, 1) = U.t := by
  change U.map (MonoidHom.inl G H) U.t * U.top ((1 : G), (1 : H)) = _
  rw [U.map_t]
  exact (congrArg (U.t * ·) (map_one U.top)).trans (mul_one _)

theorem ofProd_top (x : G) (h : H) : U.ofProd G H (U.top x, h) = U.top (x, h) := by
  change U.map (MonoidHom.inl G H) (U.top x) * U.top ((1 : G), h) = _
  rw [U.map_top, ← map_mul]
  exact congrArg U.top (Prod.ext (mul_one x) (one_mul h))

theorem ofProd_one (h : H) : U.ofProd G H (1, h) = U.top (1, h) := by
  have h1 := ofProd_top (G := G) 1 h
  rw [map_one] at h1
  exact h1

variable (a : U G × H →* Γ) (b : H →* Γ) (h₁ : ∀ x h, Commute (a (U.free x, 1)) (b h))
  (h₂ : ∀ x h, Commute (a (U.top x, 1)) (b h))
  (h₃ : ∀ k h, a (1, k) * b h * (a (1, k))⁻¹ = b (k * h * k⁻¹))

/-- A homomorphism from `U(G × H)`, given on `U(G) × H` and on the factor `H` of the free factor
`G × H`. -/
def fromU : U (G × H) →* Γ :=
  U.lift ((a.comp ((MonoidHom.inl (U G) H).comp U.free)).noncommCoprod b h₁) (a (U.t, 1))
    (a.comp (U.top.prodMap (MonoidHom.id H)))
    (by
      intro g x
      change a (U.top g.1, g.2) * (a (U.free x.1, 1) * b x.2) * (a (U.top g.1, g.2))⁻¹ =
        a (U.free (g.1 * x.1 * g.1⁻¹), 1) * b (g.2 * x.2 * g.2⁻¹)
      have h4 : a (U.top g.1, g.2) * a (U.free x.1, 1) * (a (U.top g.1, g.2))⁻¹ =
          a (U.free (g.1 * x.1 * g.1⁻¹), 1) := by
        rw [← map_inv a, ← map_mul a, ← map_mul a]
        refine congrArg a (Prod.ext (U.top_conj_free g.1 x.1) ?_)
        change g.2 * 1 * g.2⁻¹ = 1
        rw [mul_one, mul_inv_cancel]
      have h5 : a (U.top g.1, g.2) = a (U.top g.1, 1) * a (1, g.2) := by
        rw [← map_mul a]
        exact congrArg a (Prod.ext (mul_one _).symm (one_mul _).symm)
      have h6 : a (U.top g.1, g.2) * b x.2 * (a (U.top g.1, g.2))⁻¹ =
          b (g.2 * x.2 * g.2⁻¹) := by
        have h7 : a (U.top g.1, 1) * a (1, g.2) * b x.2 * (a (U.top g.1, 1) * a (1, g.2))⁻¹ =
            a (U.top g.1, 1) * (a (1, g.2) * b x.2 * (a (1, g.2))⁻¹) * (a (U.top g.1, 1))⁻¹ := by
          rw [mul_inv_rev]
          simp only [mul_assoc]
        rw [h5, h7, h₃, (h₂ g.1 _).eq, mul_inv_cancel_right]
      rw [← h4, ← h6]
      simp only [mul_assoc, inv_mul_cancel_left])
    (by
      intro g
      change a (U.top g.1, g.2) * a (U.t, 1) * (a (U.top g.1, g.2))⁻¹ = a (U.t, 1)
      rw [← map_inv a, ← map_mul a, ← map_mul a]
      refine congrArg a (Prod.ext (U.top_conj_t g.1) ?_)
      change g.2 * 1 * g.2⁻¹ = 1
      rw [mul_one, mul_inv_cancel])

theorem fromU_free (x : G × H) : fromU a b h₁ h₂ h₃ (U.free x) = a (U.free x.1, 1) * b x.2 :=
  U.lift_free ..

theorem fromU_t : fromU a b h₁ h₂ h₃ U.t = a (U.t, 1) := U.lift_t ..

theorem fromU_top (x : G × H) : fromU a b h₁ h₂ h₃ (U.top x) = a (U.top x.1, x.2) :=
  U.lift_top ..

theorem fromU_ofProd (p : U G × H) : fromU a b h₁ h₂ h₃ (U.ofProd G H p) = a p := by
  have h4 : (fromU a b h₁ h₂ h₃).comp (U.map (MonoidHom.inl G H)) =
      a.comp (MonoidHom.inl (U G) H) := by
    apply U.hom_ext
    · intro x
      rw [MonoidHom.comp_apply, U.map_free, fromU_free]
      exact (congrArg (a (U.free x, 1) * ·) (map_one b)).trans (mul_one _)
    · rw [MonoidHom.comp_apply, U.map_t, fromU_t]
      rfl
    · intro x
      rw [MonoidHom.comp_apply, U.map_top, fromU_top]
      rfl
  change fromU a b h₁ h₂ h₃ (U.map (MonoidHom.inl G H) p.1 * U.top ((1 : G), p.2)) = a p
  have h5 : fromU a b h₁ h₂ h₃ (U.map (MonoidHom.inl G H) p.1) = a (p.1, 1) :=
    DFunLike.congr_fun h4 p.1
  rw [map_mul, h5, fromU_top, ← map_mul]
  refine congrArg a (Prod.ext ?_ (one_mul p.2))
  change p.1 * U.top 1 = p.1
  rw [map_one, mul_one]

end FromU

/-! ## The words of the second step -/

/-- The words of the second step: three for each letter `h_i`. -/
abbrev Words (D : ProductData) : Type :=
  (D.T ⊕ D.T) ⊕ D.T → List ((D.A.S ⊕ D.T) × Bool)

/-- If `D.A` presents `U(G) × G` and the letters `h_i` present `G`, then for suitable words the
presentation `killPres` has the group `U(G × G)`. -/
theorem exists_words {G : Type} [Group G] (D : ProductData) (eA : D.A.group ≃* U G × G)
    (eH : D.H.group ≃* G) :
    ∃ g : Words D, Nonempty ((killPres D g).group ≃* U (G × G)) := by
  -- the words, and their values
  obtain ⟨g, e1, e2, e3⟩ : ∃ g : Words D,
      (∀ (Γ : Type) [Group Γ] (α : D.A.group →* Γ) (β : D.H.group →* Γ) (t : D.T),
        Kill.val D α β (FreeGroup.mk (g (Sum.inl (Sum.inl t)))) =
          α (eA.symm (U.free (eH (D.H.letter t)), 1))) ∧
      (∀ (Γ : Type) [Group Γ] (α : D.A.group →* Γ) (β : D.H.group →* Γ) (t : D.T),
        Kill.val D α β (FreeGroup.mk (g (Sum.inl (Sum.inr t)))) =
          α (eA.symm (U.top (eH (D.H.letter t)), 1))) ∧
      ∀ (Γ : Type) [Group Γ] (α : D.A.group →* Γ) (β : D.H.group →* Γ) (t : D.T),
        Kill.val D α β (FreeGroup.mk (g (Sum.inr t))) =
          (β (D.H.letter t))⁻¹ * α (eA.symm (1, eH (D.H.letter t))) := by
    choose u hu using fun t : D.T ↦ D.A.exists_word (eA.symm (U.free (eH (D.H.letter t)), 1))
    choose v hv using fun t : D.T ↦ D.A.exists_word (eA.symm (U.top (eH (D.H.letter t)), 1))
    choose w hw using fun t : D.T ↦ D.A.exists_word (eA.symm (1, eH (D.H.letter t)))
    refine ⟨Sum.elim (Sum.elim (fun t ↦ mapWord Sum.inl (u t)) fun t ↦ mapWord Sum.inl (v t))
      fun t ↦ (Sum.inr t, false) :: mapWord Sum.inl (w t), ?_, ?_, ?_⟩
    · intro Γ _ α β t
      exact (Kill.val_map_inl D α β (FreeGroup.mk (u t))).trans (congrArg α (hu t))
    · intro Γ _ α β t
      exact (Kill.val_map_inl D α β (FreeGroup.mk (v t))).trans (congrArg α (hv t))
    · intro Γ _ α β t
      refine (map_mul (Kill.val D α β) (FreeGroup.mk [(Sum.inr t, false)])
        (FreeGroup.map Sum.inl (FreeGroup.mk (w t)))).trans ?_
      rw [Kill.val_inr_inv, Kill.val_map_inl, hw]
  refine ⟨g, ?_⟩
  -- the homomorphism to `U(G × G)`
  let α : D.A.group →* U (G × G) := (U.ofProd G G).comp eA.toMonoidHom
  let β : D.H.group →* U (G × G) := (U.free.comp (MonoidHom.inr G G)).comp eH.toMonoidHom
  have hα : ∀ p, α (eA.symm p) = U.ofProd G G p := fun p ↦
    congrArg (U.ofProd G G) (eA.apply_symm_apply p)
  have hθ : ∀ j i, Commute (Kill.val D α β (FreeGroup.mk (g j))) (β (D.H.letter i)) := by
    rintro ((s | s) | s) i
    · rw [e1, hα, ofProd_free]
      exact (MonoidHom.commute_inl_inr (eH (D.H.letter s)) (eH (D.H.letter i))).map U.free
    · rw [e2, hα, ofProd_top]
      exact commute_top_free
        (MonoidHom.commute_inl_inr (eH (D.H.letter s)) (eH (D.H.letter i)))
    · rw [e3, hα, ofProd_one]
      exact commute_free_inv_mul_top ((1 : G), eH (D.H.letter s)) (1, eH (D.H.letter i))
  let θ : (killPres D g).group →* U (G × G) := Kill.lift D α β hθ
  -- the homomorphism from `U(G × G)`
  let a : U G × G →* (killPres D g).group := (Kill.ofA D g).comp eA.symm.toMonoidHom
  let b : G →* (killPres D g).group := (Kill.ofH D g).comp eH.symm.toMonoidHom
  have h₁ : ∀ x h, Commute (a (U.free x, 1)) (b h) := by
    intro x h
    have h1 := commute_of_letters_letters (P' := D.H) (P := D.H) (ψ := Kill.ofH D g)
      (φ := a.comp (((MonoidHom.inl (U G) G).comp U.free).comp eH.toMonoidHom))
      (fun s t ↦ by
        have h2 := Kill.commute_word D g (Sum.inl (Sum.inl s)) t
        rw [e1 _ (Kill.ofA D g) (Kill.ofH D g) s] at h2
        exact h2) (eH.symm x) (eH.symm h)
    change Commute (a (U.free (eH (eH.symm x)), 1)) (b h) at h1
    rw [eH.apply_symm_apply] at h1
    exact h1
  have h₂ : ∀ x h, Commute (a (U.top x, 1)) (b h) := by
    intro x h
    have h1 := commute_of_letters_letters (P' := D.H) (P := D.H) (ψ := Kill.ofH D g)
      (φ := a.comp (((MonoidHom.inl (U G) G).comp U.top).comp eH.toMonoidHom))
      (fun s t ↦ by
        have h2 := Kill.commute_word D g (Sum.inl (Sum.inr s)) t
        rw [e2 _ (Kill.ofA D g) (Kill.ofH D g) s] at h2
        exact h2) (eH.symm x) (eH.symm h)
    change Commute (a (U.top (eH (eH.symm x)), 1)) (b h) at h1
    rw [eH.apply_symm_apply] at h1
    exact h1
  have h₃ : ∀ k h, a (1, k) * b h * (a (1, k))⁻¹ = b (k * h * k⁻¹) := by
    intro k h
    have h1 := conj_of_letters (P := D.H) (ψ := Kill.ofH D g)
      (φ := a.comp ((MonoidHom.inr (U G) G).comp eH.toMonoidHom))
      (fun s t ↦ by
        have h2 := Kill.commute_word D g (Sum.inr s) t
        rw [e3 _ (Kill.ofA D g) (Kill.ofH D g) s] at h2
        exact h2) (eH.symm k) (eH.symm h)
    change a (1, eH (eH.symm k)) * b h * (a (1, eH (eH.symm k)))⁻¹ =
      Kill.ofH D g (eH.symm k * eH.symm h * (eH.symm k)⁻¹) at h1
    rw [eH.apply_symm_apply, ← map_inv eH.symm, ← map_mul eH.symm, ← map_mul eH.symm] at h1
    exact h1
  let η : U (G × G) →* (killPres D g).group := fromU a b h₁ h₂ h₃
  -- they are inverse to each other
  have hθa : ∀ p, θ (a p) = U.ofProd G G p := fun p ↦
    (Kill.lift_ofA D α β hθ (eA.symm p)).trans (hα p)
  have hθb : ∀ h, θ (b h) = U.free ((1 : G), h) := fun h ↦
    (Kill.lift_ofH D α β hθ (eH.symm h)).trans
      (congrArg (fun k ↦ U.free ((1 : G), k)) (eH.apply_symm_apply h))
  refine ⟨MonoidHom.toMulEquiv θ η (Kill.hom_ext D g ?_ ?_) (U.hom_ext ?_ ?_ ?_)⟩
  · refine MonoidHom.ext fun x ↦ ?_
    calc η (θ (Kill.ofA D g x)) = η (U.ofProd G G (eA x)) :=
          congrArg η (Kill.lift_ofA D α β hθ x)
      _ = a (eA x) := fromU_ofProd a b h₁ h₂ h₃ (eA x)
      _ = Kill.ofA D g x := congrArg (Kill.ofA D g) (eA.symm_apply_apply x)
  · refine MonoidHom.ext fun x ↦ ?_
    have h4 : a (U.free (1 : G), 1) = 1 := by
      have h5 : ((U.free (1 : G), (1 : G)) : U G × G) = 1 := Prod.ext (map_one U.free) rfl
      rw [h5, map_one]
    calc η (θ (Kill.ofH D g x)) = η (U.free ((1 : G), eH x)) :=
          congrArg η (Kill.lift_ofH D α β hθ x)
      _ = a (U.free (1 : G), 1) * b (eH x) := fromU_free a b h₁ h₂ h₃ (1, eH x)
      _ = b (eH x) := by rw [h4, one_mul]
      _ = Kill.ofH D g x := congrArg (Kill.ofH D g) (eH.symm_apply_apply x)
  · intro x
    calc θ (η (U.free x)) = θ (a (U.free x.1, 1) * b x.2) :=
          congrArg θ (fromU_free a b h₁ h₂ h₃ x)
      _ = U.free (x.1, 1) * U.free (1, x.2) := by rw [map_mul, hθa, hθb, ofProd_free]
      _ = U.free x := by
        rw [← map_mul]
        exact congrArg U.free (Prod.ext (mul_one x.1) (one_mul x.2))
  · exact (congrArg θ (fromU_t a b h₁ h₂ h₃)).trans ((hθa _).trans ofProd_t)
  · intro x
    exact (congrArg θ (fromU_top a b h₁ h₂ h₃ x)).trans ((hθa _).trans (ofProd_top x.1 x.2))

/-! ## The data -/

/-- The same words `Q_i` and `R_k`, with another presentation `A`. -/
abbrev withA (D : ProductData) (A : PresData) : ProductData := { D with A := A }

/-- For a finitely presented group `H` that is perfect and superperfect there are words `Q_i` and
`R_k` as in `ProductData` that present `H`. -/
theorem exists_data {H : Type} [Group H] (hfp : Group.IsFinitelyPresented H)
    (hp : commutator H = ⊤) (hs : IsSuperperfect H) :
    ∃ D : ProductData, Nonempty (D.H.group ≃* H) := by
  obtain ⟨n, m, φ, Q, R, hφ, hker, hQ, hR⟩ := exists_adapted_words hfp hp hs
  obtain ⟨P, _⟩ := PresData.exists_mulEquiv H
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
  exact ⟨{ A := P
           T := Fin n
           K := Fin m
           Q := fun i ↦ (Q i).toWord
           pairs := pairs
           Q_spec := fun i ↦ by
            rw [FreeGroup.mk_toWord]
            exact hQ i
           pairs_spec := fun k p hp ↦ hN.symm.le (hpN k p hp) },
    ⟨(QuotientGroup.quotientMulEquivOfEq hN).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ)⟩⟩

/-- The Steinberg group `St_5` of a nonzero ring is not commutative. -/
theorem exists_steinberg_not_commute (A : Type) [Ring A] [Nontrivial A] :
    ∃ x y : SteinbergGroup (Fin 5) A, x * y ≠ y * x := by
  refine ⟨SteinbergGroup.x 0 1 (by decide) (1 : A), SteinbergGroup.x 1 2 (by decide) (1 : A),
    fun h ↦ ?_⟩
  have h1 := SteinbergGroup.x_commutator (0 : Fin 5) 1 2 (by decide) (by decide) (by decide)
    (1 : A) (1 : A)
  rw [commutatorElement_eq_one_iff_mul_comm.mpr h, mul_one] at h1
  have h2 : (1 : A) = 0 := SteinbergGroup.x_injective (0 : Fin 5) 2 (by decide)
    (h1.symm.trans (SteinbergGroup.x_zero (0 : Fin 5) 2 (by decide)).symm)
  exact one_ne_zero h2

/-- **The two steps.**  There are data `D` and words `g` such that the second presentation has the
group of `D.A` again, and the first presentation `D.L` has not. -/
theorem exists_two_steps : ∃ (D : ProductData) (g : Words (withA D D.L)),
    Nonempty ((killPres (withA D D.L) g).group ≃* D.A.group) ∧
      IsEmpty (D.A.group ≃* D.L.group) := by
  obtain ⟨A₀, _, hA, _, ⟨e⟩⟩ := DirectSquare.exists_ring_iso_square
  obtain ⟨hfp, _, ⟨E⟩⟩ := DirectSquare.steinberg_iso_square hA e
  have hp : commutator (SteinbergGroup (Fin 5) A₀) = ⊤ :=
    (SteinbergGroup.fin_isPerfect (by decide)).commutator_eq_top
  have hU : Group.IsFinitelyPresented (U (SteinbergGroup (Fin 5) A₀)) := U.isFinitelyPresented
  have hne := exists_steinberg_not_commute A₀
  obtain ⟨P, ⟨eP⟩⟩ := PresData.exists_mulEquiv (U (SteinbergGroup (Fin 5) A₀))
  obtain ⟨D₀, ⟨eH⟩⟩ := exists_data hfp hp (isSuperperfect_steinberg le_rfl)
  let D : ProductData := withA D₀ P
  let eL : D.L.group ≃* U (SteinbergGroup (Fin 5) A₀) × SteinbergGroup (Fin 5) A₀ :=
    D.prodEquiv.trans (MulEquiv.prodCongr eP eH)
  obtain ⟨g, ⟨eK⟩⟩ := exists_words (withA D D.L) eL eH
  exact ⟨D, g, ⟨eK.trans ((U.congr E.symm).trans eP.symm)⟩, ⟨fun e' ↦
    (U.isEmpty_mulEquiv_prod hne (U.exists_not_commute hne) hne).false
      (eP.symm.trans (e'.trans eL))⟩⟩

end BorsukMutualDomination
