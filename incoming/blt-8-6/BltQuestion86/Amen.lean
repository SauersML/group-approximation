/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BltQuestion86.Defs
public import BltQuestion86.Ext

/-!
# Amenability

`E φ` with `I = ℤ`, `V` finite and `M` an `F₂`-space is amenable: the sets
`{tp i * l | 0 ≤ i < n, l ∈ L}`, for `L` a finite subgroup of the elements of exponent `0`, are
Følner sets.
-/

@[expose] public section

set_option autoImplicit false

namespace BltQuestion86

variable {V M : Type} [AddCommGroup V] [AddCommGroup M]

theorem isAmenable_E [Finite V] [Module (ZMod 2) M] (φ : ℤ → V →+ V →+ M) :
    IsAmenable (E φ) := by
  classical
  intro S ε hε
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (((S.sup fun g => g.i.natAbs : ℕ) : ℝ) / ε)
  obtain ⟨n, hn, hn1⟩ : ∃ n : ℕ, n₀ ≤ n ∧ 0 < n := ⟨n₀ + 1, by omega, by omega⟩
  have hRn : ((S.sup fun g => g.i.natAbs : ℕ) : ℝ) ≤ ε * n := by
    have h1 := (div_le_iff₀ hε).1 hn₀
    have h2 : (n₀ : ℝ) ≤ n := Nat.cast_le.2 hn
    nlinarith
  have hS' : ((fun q : E φ × ℕ => (E.tp (-((q.2 : ℤ) + q.1.i)) * q.1 * E.tp (q.2 : ℤ) : E φ)) ''
      ((S : Set (E φ)) ×ˢ ((Finset.range n : Finset ℕ) : Set ℕ))).Finite :=
    ((Finset.finite_toSet S).prod (Finset.finite_toSet _)).image _
  obtain ⟨L, hL, hL0, hSL⟩ := E.exists_finite_subgroup hS'
  let L' : Finset (E φ) := (Set.toFinite (L : Set (E φ))).toFinset
  have hmem : ∀ l, l ∈ L' ↔ l ∈ L := fun l => (Set.toFinite (L : Set (E φ))).mem_toFinset
  let T : Finset ℕ → Finset (E φ) := fun I =>
    (I ×ˢ L').image fun q => (E.tp (q.1 : ℤ) * q.2 : E φ)
  have hTmem : ∀ I x, x ∈ T I ↔ ∃ i ∈ I, ∃ l ∈ L, (E.tp (i : ℤ) * l : E φ) = x := by
    intro I x
    constructor
    · intro hx
      obtain ⟨⟨i, l⟩, hq, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
      exact ⟨i, h1, l, (hmem l).1 h2, rfl⟩
    · rintro ⟨i, hi, l, hl, rfl⟩
      exact Finset.mem_image.2 ⟨(i, l), Finset.mem_product.2 ⟨hi, (hmem l).2 hl⟩, rfl⟩
  have hTcard : ∀ I, (T I).card = I.card * L'.card := by
    intro I
    refine (Finset.card_image_of_injOn ?_).trans (Finset.card_product _ _)
    rintro ⟨i, l⟩ hi ⟨j, l'⟩ hj h
    have h1 := hL0 l ((hmem l).1 (Finset.mem_product.1 (Finset.mem_coe.1 hi)).2)
    have h2 := hL0 l' ((hmem l').1 (Finset.mem_product.1 (Finset.mem_coe.1 hj)).2)
    change (E.tp (i : ℤ) * l : E φ) = E.tp (j : ℤ) * l' at h
    have h3 : (i : ℤ) = j := by
      have h4 := congrArg E.i h
      rwa [E.mul_i, E.mul_i, h1, h2, add_zero, add_zero] at h4
    obtain rfl : i = j := Int.ofNat_inj.1 h3
    rw [mul_left_cancel h]
  refine ⟨T (Finset.range n), ⟨E.tp ((0 : ℕ) : ℤ) * 1, (hTmem _ _).2
    ⟨0, Finset.mem_range.2 hn1, 1, L.one_mem, rfl⟩⟩, fun g hg => ?_⟩
  let J : Finset ℕ := (Finset.range n).filter fun i => ¬ (0 ≤ (i : ℤ) + g.i ∧ (i : ℤ) + g.i < n)
  have hJ : J.card ≤ g.i.natAbs := by
    rcases le_total 0 g.i with h0 | h0
    · have h1 : J ⊆ Finset.Ico (n - g.i.natAbs) n := by
        intro i hi
        obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hi
        have h4 := Finset.mem_range.1 h2
        exact Finset.mem_Ico.2 ⟨by omega, h4⟩
      have h2 := Finset.card_le_card h1
      rw [Nat.card_Ico] at h2
      omega
    · have h1 : J ⊆ Finset.range g.i.natAbs := by
        intro i hi
        obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hi
        have h4 := Finset.mem_range.1 h2
        exact Finset.mem_range.2 (by omega)
      have h2 := Finset.card_le_card h1
      rwa [Finset.card_range] at h2
  have hsub : (T (Finset.range n)).filter (fun a => g * a ∉ T (Finset.range n)) ⊆ T J := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    obtain ⟨i, hi, l, hl, rfl⟩ := (hTmem _ _).1 h1
    refine (hTmem _ _).2 ⟨i, Finset.mem_filter.2 ⟨hi, fun h3 => h2 ?_⟩, l, hl, rfl⟩
    refine (hTmem _ _).2 ⟨((i : ℤ) + g.i).toNat, Finset.mem_range.2 (by omega),
      E.tp (-((i : ℤ) + g.i)) * g * E.tp (i : ℤ) * l, L.mul_mem (hSL _ ⟨(g, i), ⟨hg, hi⟩, rfl⟩ ?_)
        hl, ?_⟩
    · rw [E.mul_i, E.mul_i, E.tp_i, E.tp_i]
      ring
    · have h4 : (E.tp (((((i : ℤ) + g.i).toNat : ℕ)) : ℤ) : E φ) =
          (E.tp (-((i : ℤ) + g.i)))⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, E.tp_mul, Int.toNat_of_nonneg h3.1, add_neg_cancel]
        rfl
      rw [h4]
      group
  have hR : g.i.natAbs ≤ S.sup fun g => g.i.natAbs :=
    Finset.le_sup (f := fun g : E φ => g.i.natAbs) hg
  have h1 := Finset.card_le_card hsub
  rw [hTcard] at h1
  have h2 : ((J.card * L'.card : ℕ) : ℝ) ≤ ε * ((n * L'.card : ℕ) : ℝ) := by
    have h3 : (J.card : ℝ) ≤ ε * n := (Nat.cast_le.2 (hJ.trans hR)).trans hRn
    have h4 : (0 : ℝ) ≤ L'.card := Nat.cast_nonneg _
    push_cast
    nlinarith
  rw [hTcard, Finset.card_range]
  refine le_trans ?_ h2
  refine Nat.cast_le.2 (le_trans (le_of_eq ?_) h1)
  congr

end BltQuestion86
