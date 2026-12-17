/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.EvenFree

/-!
# Homomorphisms on the group of even words

Let `R` assign to every letter an element of a group `K`, with `R (inv i) = (R i)⁻¹`. Suppose that
one letter is an involution, that there are at least two other letters, and that some point lies
outside all regions. Then `R` extends to a homomorphism from the group of even words to `K`
(`exists_evenHom`): the word `i₁ ... i₂ₙ` goes to `R i₁ ... R i₂ₙ`.

Words are lists of letters here (`mem_evenGroup_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.PingPong

universe u

variable {G ι : Type u} {X K : Type*} [Group G] [MulAction G X] [Group K] (L : Letters G X ι)

/-- The product of a list of letters. -/
def wordProd (l : List ι) : G := (l.map L.g).prod

theorem wordProd_nil : wordProd L [] = 1 := rfl

theorem wordProd_cons (i : ι) (l : List ι) : wordProd L (i :: l) = L.g i * wordProd L l := by
  unfold wordProd
  rw [List.map_cons, List.prod_cons]

theorem wordProd_append (l l' : List ι) : wordProd L (l ++ l') = wordProd L l * wordProd L l' := by
  unfold wordProd
  rw [List.map_append, List.prod_append]

variable {L}

theorem word_wordProd (l : List ι) : Word L l.length (wordProd L l) := by
  induction l with
  | nil => exact Word.nil
  | cons i l ih =>
    rw [wordProd_cons]
    exact Word.cons i _ _ ih

theorem Word.exists_list {n : ℕ} {γ : G} (h : Word L n γ) : ∃ l : List ι, l.length = n ∧
    wordProd L l = γ := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons i n γ _ ih =>
    obtain ⟨l, h1, h2⟩ := ih
    exact ⟨i :: l, by rw [List.length_cons, h1], by rw [wordProd_cons, h2]⟩

theorem wordProd_mem {l : List ι} (h : Even l.length) : wordProd L l ∈ evenGroup L := by
  obtain ⟨n, hn⟩ := h
  have h1 := word_wordProd (L := L) l
  rw [hn] at h1
  exact ⟨n, h1⟩

theorem mem_evenGroup_iff {γ : G} :
    γ ∈ evenGroup L ↔ ∃ l : List ι, Even l.length ∧ wordProd L l = γ := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨l, h1, h2⟩ := hn.exists_list
    exact ⟨l, ⟨n, h1⟩, h2⟩
  · rintro ⟨l, h1, rfl⟩
    exact wordProd_mem h1

/-- Induction over lists of even length, two letters at a time. -/
theorem even_list_induction {p : List ι → Prop} (h0 : p [])
    (h2 : ∀ i j l, Even l.length → p l → p (i :: j :: l)) : ∀ l : List ι, Even l.length → p l
  | [], _ => h0
  | [_], h => by
    obtain ⟨r, hr⟩ := h
    rw [List.length_singleton] at hr
    omega
  | i :: j :: l, h => by
    have h' : Even l.length := by
      obtain ⟨r, hr⟩ := h
      rw [List.length_cons, List.length_cons] at hr
      exact ⟨r - 1, by omega⟩
    exact h2 i j l h' (even_list_induction h0 h2 l h')

/-- **Homomorphisms on the even words.** -/
theorem exists_evenHom {o : ι} (ho : L.inv o = o) [Nontrivial {i : ι // i ≠ o}] {x : X}
    (hx : ∀ i, x ∉ L.H i) (R : ι → K) (hR : ∀ i, R (L.inv i) = (R i)⁻¹) :
    ∃ η : evenGroup L →* K, ∀ l : List ι, ∀ h : Even l.length,
      η ⟨wordProd L l, wordProd_mem h⟩ = (l.map R).prod := by
  let e : FreeGroup {i : ι // i ≠ o} ≃* evenGroup L :=
    (MonoidHom.ofInjective (lift_pair_injective ho hx)).trans
      (MulEquiv.subgroupCongr (range_lift_pair ho))
  let η : evenGroup L →* K :=
    (FreeGroup.lift fun i : {i : ι // i ≠ o} => R o * R i).comp e.symm.toMonoidHom
  have he : ∀ i : {i : ι // i ≠ o}, e (FreeGroup.of i) = ⟨pair L o i, pair_mem i⟩ := by
    intro i
    apply Subtype.ext
    change FreeGroup.lift (pair L o) (FreeGroup.of i) = pair L o i
    simp
  have hη : ∀ i : {i : ι // i ≠ o}, η ⟨pair L o i, pair_mem i⟩ = R o * R i := by
    intro i
    change FreeGroup.lift (fun i : {i : ι // i ≠ o} => R o * R i)
      (e.symm ⟨pair L o i, pair_mem i⟩) = R o * R i
    rw [← he i, MulEquiv.symm_apply_apply]
    simp
  have hg : L.g o * L.g o = 1 := by
    have h := L.g_inv o
    rw [ho] at h
    exact mul_eq_one_iff_eq_inv.2 h
  have hr : R o * R o = 1 := by
    have h := hR o
    rw [ho] at h
    exact mul_eq_one_iff_eq_inv.2 h
  -- the letter `o` and any letter
  have h1 : ∀ i, ∃ h : L.g o * L.g i ∈ evenGroup L, η ⟨L.g o * L.g i, h⟩ = R o * R i := by
    intro i
    by_cases hi : i = o
    · rw [hi]
      have h : L.g o * L.g o ∈ evenGroup L := by
        rw [hg]
        exact Subgroup.one_mem _
      refine ⟨h, ?_⟩
      have h' : (⟨L.g o * L.g o, h⟩ : evenGroup L) = 1 := Subtype.ext hg
      rw [h', map_one, hr]
    · exact ⟨pair_mem ⟨i, hi⟩, hη ⟨i, hi⟩⟩
  -- any two letters
  have h2 : ∀ i j, ∃ h : L.g i * L.g j ∈ evenGroup L, η ⟨L.g i * L.g j, h⟩ = R i * R j := by
    intro i j
    obtain ⟨a, ha⟩ := h1 (L.inv i)
    obtain ⟨b, hb⟩ := h1 j
    have e1 : (L.g o * L.g (L.inv i))⁻¹ * (L.g o * L.g j) = L.g i * L.g j := by
      rw [L.g_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    have h : L.g i * L.g j ∈ evenGroup L := by
      rw [← e1]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ a) b
    refine ⟨h, ?_⟩
    have e2 : (⟨L.g i * L.g j, h⟩ : evenGroup L) =
        ⟨L.g o * L.g (L.inv i), a⟩⁻¹ * ⟨L.g o * L.g j, b⟩ := Subtype.ext e1.symm
    rw [e2, map_mul, map_inv, ha, hb, hR, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  refine ⟨η, fun l hl => ?_⟩
  have key : ∀ l : List ι, Even l.length →
      ∃ h : wordProd L l ∈ evenGroup L, η ⟨wordProd L l, h⟩ = (l.map R).prod := by
    refine even_list_induction ⟨Subgroup.one_mem _, map_one η⟩ fun i j l _ ih => ?_
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := h2 i j
    have e1 : wordProd L (i :: j :: l) = L.g i * L.g j * wordProd L l := by
      rw [wordProd_cons, wordProd_cons, mul_assoc]
    have h : wordProd L (i :: j :: l) ∈ evenGroup L := by
      rw [e1]
      exact Subgroup.mul_mem _ b a
    refine ⟨h, ?_⟩
    have e2 : (⟨wordProd L (i :: j :: l), h⟩ : evenGroup L) =
        ⟨L.g i * L.g j, b⟩ * ⟨wordProd L l, a⟩ := Subtype.ext e1
    rw [e2, map_mul, ha, hb, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      mul_assoc]
  obtain ⟨_, h⟩ := key l hl
  exact h

end LochNessFiniteQuotients.PingPong
