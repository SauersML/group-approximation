/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridsonQuestion116.Defs

/-!
# Bijections between groups that turn a step into one of finitely many steps

Let `f : G → H` be a map between groups. Multiply `x` from the right by a fixed `s`. Then `f x` is multiplied from the right by
`(f x)⁻¹ f (x s)`. If for every `s` only finitely many elements occur in this way, `f` is called `Controlled`. No generating
sets and no numbers are needed to say this, and it is stable under composition and products. Between finitely generated groups
the controlled maps are the maps that are Lipschitz for the word metrics (`Controlled.lipschitz`, `Controlled.of_lipschitz`).

`SameShape G H` says that there is a bijection that is controlled in both directions. For finitely generated groups this is the
same as `BilipschitzEquivalent G H` (`SameShape.bilipschitzEquivalent`, `BilipschitzEquivalent.sameShape`).
-/

@[expose] public section

open scoped Pointwise

namespace BridsonQuestion116

variable {G H K L : Type*} [Group G] [Group H] [Group K] [Group L]

/-! ## Controlled maps -/

/-- For every `s` the steps `x → x s` go to steps `f x → f x a` with only finitely many `a`. -/
def Controlled (f : G → H) : Prop :=
  ∀ s : G, (Set.range fun x ↦ (f x)⁻¹ * f (x * s)).Finite

theorem Controlled.of_hom (f : G →* H) : Controlled f := by
  intro s
  refine (Set.finite_singleton (f s)).subset ?_
  rintro _ ⟨x, rfl⟩
  refine Set.mem_singleton_iff.2 ?_
  change (f x)⁻¹ * f (x * s) = f s
  rw [map_mul, inv_mul_cancel_left]

theorem Controlled.comp {g : H → K} {f : G → H} (hg : Controlled g) (hf : Controlled f) :
    Controlled (g ∘ f) := by
  intro s
  refine ((hf s).biUnion fun a _ ↦ hg a).subset ?_
  rintro _ ⟨x, rfl⟩
  refine Set.mem_iUnion₂.2 ⟨(f x)⁻¹ * f (x * s), ⟨x, rfl⟩, ⟨f x, ?_⟩⟩
  change (g (f x))⁻¹ * g (f x * ((f x)⁻¹ * f (x * s))) = (g (f x))⁻¹ * g (f (x * s))
  rw [mul_inv_cancel_left]

theorem Controlled.prodMap {f : G → H} {g : K → L} (hf : Controlled f) (hg : Controlled g) :
    Controlled (Prod.map f g) := by
  intro s
  refine ((hf s.1).prod (hg s.2)).subset ?_
  rintro _ ⟨x, rfl⟩
  exact Set.mem_prod.2 ⟨⟨x.1, rfl⟩, ⟨x.2, rfl⟩⟩

/-! ## Groups of the same shape -/

/-- There is a bijection that is controlled in both directions. -/
def SameShape (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ e : G ≃ H, Controlled e ∧ Controlled e.symm

namespace SameShape

theorem of_mulEquiv (e : G ≃* H) : SameShape G H :=
  ⟨e.toEquiv, Controlled.of_hom e.toMonoidHom, Controlled.of_hom e.symm.toMonoidHom⟩

theorem refl (G : Type*) [Group G] : SameShape G G := of_mulEquiv (MulEquiv.refl G)

theorem symm (h : SameShape G H) : SameShape H G := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e.symm, h2, h1⟩

theorem trans (h : SameShape G H) (h' : SameShape H K) : SameShape G K := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e', h1', h2'⟩ := h'
  exact ⟨e.trans e', h1'.comp h1, h2.comp h2'⟩

theorem prod (h : SameShape G H) (h' : SameShape K L) : SameShape (G × K) (H × L) := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e', h1', h2'⟩ := h'
  exact ⟨e.prodCongr e', h1.prodMap h1', h2.prodMap h2'⟩

end SameShape

/-! ## Word metrics -/

/-- Every element of the group has a shortest word. -/
theorem exists_word {S : Set G} (hS : Subgroup.closure S = ⊤) (g : G) :
    ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g ∧ w.length = wordLength S g := by
  have hg : g ∈ Submonoid.closure (S ∪ S⁻¹) := by
    rw [← Subgroup.closure_toSubmonoid, hS]
    exact Subgroup.mem_top g
  obtain ⟨w, hw, hp⟩ := Submonoid.exists_list_of_mem_closure hg
  have hne : {n : ℕ | ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g ∧
      w.length = n}.Nonempty :=
    ⟨w.length, w, fun a ha ↦ hw a ha, hp, rfl⟩
  exact Nat.sInf_mem hne

theorem wordLength_prod_le {S : Set G} {w : List G} (hw : ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) :
    wordLength S w.prod ≤ w.length :=
  Nat.sInf_le ⟨w, hw, rfl, rfl⟩

theorem wordLength_mul_le {S : Set G} (hS : Subgroup.closure S = ⊤) (g h : G) :
    wordLength S (g * h) ≤ wordLength S g + wordLength S h := by
  obtain ⟨v, hv, hvp, hvl⟩ := exists_word hS g
  obtain ⟨w, hw, hwp, hwl⟩ := exists_word hS h
  have key : wordLength S (v ++ w).prod ≤ (v ++ w).length :=
    wordLength_prod_le fun a ha ↦ (List.mem_append.1 ha).elim (hv a) (hw a)
  rwa [List.prod_append, hvp, hwp, List.length_append, hvl, hwl] at key

theorem wordDist_self (S : Set G) (g : G) : wordDist S g g = 0 := by
  have h : wordLength S (1 : G) ≤ 0 :=
    Nat.sInf_le ⟨[], fun a ha ↦ absurd ha List.not_mem_nil, rfl, rfl⟩
  rw [wordDist, inv_mul_cancel]
  exact Nat.le_zero.1 h

theorem wordDist_triangle {S : Set G} (hS : Subgroup.closure S = ⊤) (x y z : G) :
    wordDist S x z ≤ wordDist S x y + wordDist S y z := by
  have h := wordLength_mul_le hS (x⁻¹ * y) (y⁻¹ * z)
  rwa [mul_assoc, mul_inv_cancel_left] at h

/-- For a finite generating set only finitely many elements have word length at most `n`. -/
theorem finite_wordLength_le (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) (n : ℕ) :
    {g : G | wordLength (S : Set G) g ≤ n}.Finite := by
  let A : Set G := (S : Set G) ∪ (S : Set G)⁻¹
  have hA : Finite A := (S.finite_toSet.union S.finite_toSet.inv).to_subtype
  refine ((List.finite_length_le A n).image fun l ↦ (l.map Subtype.val).prod).subset ?_
  intro g hg
  obtain ⟨w, hw, hp, hl⟩ := exists_word hS g
  have hw' : ∀ a ∈ w, a ∈ A := fun a ha ↦ hw a ha
  lift w to List A using hw'
  refine ⟨w, ?_, hp⟩
  have hg' : wordLength (S : Set G) g ≤ n := hg
  rw [List.length_map] at hl
  change w.length ≤ n
  exact hl.le.trans hg'

/-! ## Controlled is the same as Lipschitz -/

/-- A controlled map is Lipschitz for word metrics of finite generating sets. -/
theorem Controlled.lipschitz {f : G → H} (hf : Controlled f) (S : Finset G) {T : Set H}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hT : Subgroup.closure T = ⊤) :
    ∃ C : ℕ, ∀ x y, wordDist T (f x) (f y) ≤ C * wordDist (S : Set G) x y := by
  have hfin : (⋃ a ∈ (S : Set G) ∪ (S : Set G)⁻¹,
      Set.range fun x ↦ (f x)⁻¹ * f (x * a)).Finite :=
    (S.finite_toSet.union S.finite_toSet.inv).biUnion fun a _ ↦ hf a
  obtain ⟨C, hC⟩ := (hfin.image (wordLength T)).bddAbove
  have step : ∀ a, (a ∈ (S : Set G) ∨ a⁻¹ ∈ (S : Set G)) → ∀ x,
      wordDist T (f x) (f (x * a)) ≤ C := by
    intro a ha x
    exact mem_upperBounds.1 hC _
      (Set.mem_image_of_mem (wordLength T) (Set.mem_iUnion₂.2 ⟨a, ha, ⟨x, rfl⟩⟩))
  have words : ∀ w : List G, (∀ a ∈ w, a ∈ (S : Set G) ∨ a⁻¹ ∈ (S : Set G)) → ∀ x,
      wordDist T (f x) (f (x * w.prod)) ≤ C * w.length := by
    intro w
    induction w with
    | nil =>
      intro _ x
      rw [List.prod_nil, mul_one, wordDist_self]
      exact Nat.zero_le _
    | cons a w ih =>
      intro hw x
      have h1 := step a (hw a List.mem_cons_self) x
      have h2 := ih (fun b hb ↦ hw b (List.mem_cons_of_mem a hb)) (x * a)
      rw [List.prod_cons, List.length_cons, ← mul_assoc]
      calc wordDist T (f x) (f (x * a * w.prod))
          ≤ wordDist T (f x) (f (x * a)) + wordDist T (f (x * a)) (f (x * a * w.prod)) :=
            wordDist_triangle hT _ _ _
        _ ≤ C + C * w.length := add_le_add h1 h2
        _ = C * (w.length + 1) := by ring
  refine ⟨C, fun x y ↦ ?_⟩
  obtain ⟨w, hw, hp, hl⟩ := exists_word hS (x⁻¹ * y)
  have h := words w hw x
  rw [hp, hl, mul_inv_cancel_left] at h
  exact h

/-- A map that is Lipschitz for the word metrics is controlled, if the generating set of the target is finite. -/
theorem Controlled.of_lipschitz {f : G → H} {S : Set G} (T : Finset H)
    (hT : Subgroup.closure (T : Set H) = ⊤) (C : ℕ)
    (h : ∀ x y, wordDist (T : Set H) (f x) (f y) ≤ C * wordDist S x y) : Controlled f := by
  intro s
  refine (finite_wordLength_le T hT (C * wordLength S s)).subset ?_
  rintro _ ⟨x, rfl⟩
  have h1 : wordLength (T : Set H) ((f x)⁻¹ * f (x * s)) ≤ C * wordLength S (x⁻¹ * (x * s)) :=
    h x (x * s)
  rw [inv_mul_cancel_left] at h1
  exact h1

/-- Finitely generated groups of the same shape are bilipschitz equivalent. -/
theorem SameShape.bilipschitzEquivalent [Group.FG G] [Group.FG H] (h : SameShape G H) :
    BilipschitzEquivalent G H := by
  obtain ⟨e, h1, h2⟩ := h
  refine ⟨inferInstance, inferInstance, e, fun S T hS hT ↦ ?_⟩
  obtain ⟨A, hA⟩ := h1.lipschitz S hS hT
  obtain ⟨B, hB⟩ := h2.lipschitz T hT hS
  refine ⟨max A B, fun x y ↦
    ⟨(hA x y).trans (Nat.mul_le_mul_right _ (le_max_left A B)), ?_⟩⟩
  have h := hB (e x) (e y)
  rw [e.symm_apply_apply, e.symm_apply_apply] at h
  exact h.trans (Nat.mul_le_mul_right _ (le_max_right A B))

/-- Groups that are bilipschitz equivalent have the same shape. -/
theorem BilipschitzEquivalent.sameShape (h : BilipschitzEquivalent G H) : SameShape G H := by
  obtain ⟨_, _, e, he⟩ := h
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG G
  obtain ⟨T, hT⟩ := Group.exists_of_isMulFG H
  obtain ⟨C, hC⟩ := he S T hS hT
  refine ⟨e, Controlled.of_lipschitz T hT C fun x y ↦ (hC x y).1,
    Controlled.of_lipschitz (S := (T : Set H)) S hS C fun x y ↦ ?_⟩
  have h := (hC (e.symm x) (e.symm y)).2
  rwa [e.apply_symm_apply, e.apply_symm_apply] at h

/-- Groups that are bilipschitz equivalent are quasi-isometric. -/
theorem BilipschitzEquivalent.quasiIsometric (h : BilipschitzEquivalent G H) :
    QuasiIsometric G H := by
  obtain ⟨_, _, e, he⟩ := h
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG G
  obtain ⟨T, hT⟩ := Group.exists_of_isMulFG H
  obtain ⟨C, hC⟩ := he S T hS hT
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  refine ⟨S, T, hS, hT, e, C + 1, 0, by linarith, le_rfl, fun x y ↦ ⟨?_, ?_⟩,
    fun y ↦ ⟨e.symm y, ?_⟩⟩
  · have h1 : (wordDist (S : Set G) x y : ℝ) ≤ C * wordDist (T : Set H) (e x) (e y) := by
      exact_mod_cast (hC x y).2
    have h2 : (0 : ℝ) ≤ wordDist (T : Set H) (e x) (e y) := Nat.cast_nonneg _
    rw [sub_zero, div_le_iff₀ (by linarith)]
    linarith
  · have h1 : (wordDist (T : Set H) (e x) (e y) : ℝ) ≤ C * wordDist (S : Set G) x y := by
      exact_mod_cast (hC x y).1
    have h2 : (0 : ℝ) ≤ wordDist (S : Set G) x y := Nat.cast_nonneg _
    linarith
  · rw [e.apply_symm_apply, wordDist_self, Nat.cast_zero]

end BridsonQuestion116
