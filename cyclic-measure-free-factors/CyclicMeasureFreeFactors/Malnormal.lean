/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Roots and conjugates in free groups

Three facts on a free group `G`, all from the theorem of Nielsen and Schreier (subgroups of free groups
are free), which is in Mathlib.

* `zpow_eq_one_of_isFreeGroup`: a free group has no torsion.
* `exists_generator_of_comm`: a free group in which all elements commute is cyclic.
* `mem_zpowers_of_conj`: if `g ≠ 1` is not a proper power, `⟨g⟩` is malnormal: from
  `q g^k q⁻¹ ∈ ⟨g⟩` with `k ≠ 0` it follows that `q ∈ ⟨g⟩`.
-/

@[expose] public section

set_option autoImplicit false

namespace CyclicMeasureFreeFactors

universe u

/-- The exponent of a power, written with integers. -/
theorem toAdd_zpow_eq_mul (a : Multiplicative ℤ) (n : ℤ) :
    Multiplicative.toAdd (a ^ n) = n * Multiplicative.toAdd a := by
  rw [toAdd_zpow, smul_eq_mul]

section Free

variable {G : Type u} [Group G] [IsFreeGroup G]

open Classical in
/-- The exponent sum of the generator `x`. -/
noncomputable def expSum (x : IsFreeGroup.Generators G) : G →* Multiplicative ℤ :=
  IsFreeGroup.lift fun y => if y = x then Multiplicative.ofAdd 1 else 1

theorem expSum_self (x : IsFreeGroup.Generators G) :
    expSum x (IsFreeGroup.of x) = Multiplicative.ofAdd 1 := by
  rw [expSum, IsFreeGroup.lift_of, ite_eq_left rfl]

theorem expSum_of_ne {x y : IsFreeGroup.Generators G} (h : y ≠ x) :
    expSum x (IsFreeGroup.of y) = 1 := by
  rw [expSum, IsFreeGroup.lift_of, ite_eq_right h]

/-- A free group with at most one generator is cyclic. -/
theorem exists_generator_of_subsingleton (h : Subsingleton (IsFreeGroup.Generators G)) :
    ∃ x : G, ∀ y : G, y ∈ Subgroup.zpowers x := by
  have hz : ∀ (x : G), (∀ i, IsFreeGroup.of i ∈ Subgroup.zpowers x) → ∀ y : G,
      y ∈ Subgroup.zpowers x := by
    intro x hx y
    have key : ∀ z : FreeGroup (IsFreeGroup.Generators G),
        IsFreeGroup.mulEquiv G z ∈ Subgroup.zpowers x := by
      intro z
      induction z using FreeGroup.induction_on with
      | one => rw [map_one]; exact one_mem _
      | of i => exact hx i
      | inv_of i hi => rw [map_inv]; exact inv_mem hi
      | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
    have := key ((IsFreeGroup.mulEquiv G).symm y)
    rwa [MulEquiv.apply_symm_apply] at this
  rcases isEmpty_or_nonempty (IsFreeGroup.Generators G) with he | ⟨⟨i⟩⟩
  · exact ⟨1, hz 1 fun i => he.elim i⟩
  · exact ⟨IsFreeGroup.of i, hz _ fun j => by
      rw [Subsingleton.elim j i]
      exact Subgroup.mem_zpowers _⟩

/-- Two different generators do not commute. -/
theorem subsingleton_of_comm (hc : ∀ a b : G, a * b = b * a) :
    Subsingleton (IsFreeGroup.Generators G) := by
  classical
  refine ⟨fun x y => ?_⟩
  by_contra hxy
  obtain ⟨f, hf⟩ : ∃ f : G →* Equiv.Perm (Fin 3), ∀ z, f (IsFreeGroup.of z) =
      if z = x then Equiv.swap 0 1 else Equiv.swap 1 2 :=
    ⟨IsFreeGroup.lift _, IsFreeGroup.lift_of _⟩
  have h := congrArg f (hc (IsFreeGroup.of x) (IsFreeGroup.of y))
  rw [map_mul, map_mul, hf, hf, ite_eq_left rfl, ite_eq_right (Ne.symm hxy)] at h
  revert h
  decide

/-- A free group in which all elements commute is cyclic. -/
theorem exists_generator_of_comm (hc : ∀ a b : G, a * b = b * a) :
    ∃ x : G, ∀ y : G, y ∈ Subgroup.zpowers x :=
  exists_generator_of_subsingleton (subsingleton_of_comm hc)

/-- A free group with one generator is `1` or has an exponent sum that is injective. -/
theorem eq_one_of_expSum (h : Subsingleton (IsFreeGroup.Generators G)) {g : G}
    (hg : ∀ x : IsFreeGroup.Generators G, expSum x g = 1) : g = 1 := by
  rcases isEmpty_or_nonempty (IsFreeGroup.Generators G) with he | ⟨⟨i⟩⟩
  · have hz : ∀ z : FreeGroup (IsFreeGroup.Generators G), z = 1 := by
      intro z
      induction z using FreeGroup.induction_on with
      | one => rfl
      | of i => exact he.elim i
      | inv_of i _ => exact he.elim i
      | mul a b ha hb => rw [ha, hb, one_mul]
    have := hz ((IsFreeGroup.mulEquiv G).symm g)
    rwa [map_eq_one_iff _ (IsFreeGroup.mulEquiv G).symm.injective] at this
  · have hz : ∀ z : FreeGroup (IsFreeGroup.Generators G),
        ∃ n : ℤ, IsFreeGroup.mulEquiv G z = IsFreeGroup.of i ^ n := by
      intro z
      induction z using FreeGroup.induction_on with
      | one => exact ⟨0, by rw [map_one, zpow_zero]⟩
      | of j => exact ⟨1, by rw [Subsingleton.elim j i, zpow_one]; first | done | rfl⟩
      | inv_of j hj =>
        obtain ⟨n, hn⟩ := hj
        exact ⟨-n, by rw [map_inv, hn, zpow_neg]⟩
      | mul a b ha hb =>
        obtain ⟨n, hn⟩ := ha
        obtain ⟨m, hm⟩ := hb
        exact ⟨n + m, by rw [map_mul, hn, hm, zpow_add]⟩
    obtain ⟨n, hn⟩ := hz ((IsFreeGroup.mulEquiv G).symm g)
    rw [MulEquiv.apply_symm_apply] at hn
    have h1 := hg i
    rw [hn, map_zpow, expSum_self] at h1
    have h3 := congrArg Multiplicative.toAdd h1
    rw [toAdd_zpow_eq_mul, toAdd_ofAdd, toAdd_one, mul_one] at h3
    rw [hn, h3, zpow_zero]

end Free

section Torsion

variable {G : Type u} [Group G] [IsFreeGroup G]

omit [IsFreeGroup G] in
/-- All elements of `⟨g⟩` commute. -/
theorem zpowers_comm (g : G) (a b : Subgroup.zpowers g) : a * b = b * a := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hb
  exact Subtype.ext (zpow_mul_comm g i j)

/-- A free group has no torsion. -/
theorem zpow_eq_one_of_isFreeGroup {g : G} (hg : g ≠ 1) {n : ℤ} (h : g ^ n = 1) : n = 0 := by
  by_contra hn
  let g' : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩
  have h' : g' ^ n = 1 := Subtype.ext (by simpa [g'] using h)
  have h1 : g' = 1 := by
    refine eq_one_of_expSum (subsingleton_of_comm (zpowers_comm g)) fun x => ?_
    have h2 := congrArg (expSum x) h'
    rw [map_zpow, map_one] at h2
    have h3 := congrArg Multiplicative.toAdd h2
    rw [toAdd_zpow_eq_mul, toAdd_one, mul_eq_zero] at h3
    exact Multiplicative.toAdd.injective (h3.resolve_left hn)
  exact hg (congrArg Subtype.val h1)

/-- A free group with a non-trivial central element has at most one generator. -/
theorem subsingleton_of_central {w : G} (hw : w ≠ 1) (hc : ∀ a : G, a * w = w * a) :
    Subsingleton (IsFreeGroup.Generators G) := by
  -- `w` is a power of every generator
  have key : ∀ x : IsFreeGroup.Generators G, ∃ c : ℤ, w = IsFreeGroup.of x ^ c := by
    intro x
    let K : Subgroup G := Subgroup.closure {w, IsFreeGroup.of x}
    have hwK : w ∈ K := Subgroup.subset_closure (by simp)
    have hxK : IsFreeGroup.of x ∈ K := Subgroup.subset_closure (by simp)
    have h1 : ∀ a ∈ K, a * IsFreeGroup.of x = IsFreeGroup.of x * a := by
      have h : K ≤ Subgroup.centralizer {IsFreeGroup.of x} := by
        refine (Subgroup.closure_le _).2 ?_
        rintro a (rfl | rfl)
        · exact Subgroup.mem_centralizer_singleton_iff.2 (hc _).symm
        · exact Subgroup.mem_centralizer_singleton_iff.2 rfl
      exact fun a ha => Subgroup.mem_centralizer_singleton_iff.1 (h ha)
    have h2 : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
      intro a ha b hb
      have h : K ≤ Subgroup.centralizer {a} := by
        refine (Subgroup.closure_le _).2 ?_
        rintro c (rfl | rfl)
        · exact Subgroup.mem_centralizer_singleton_iff.2 (hc a).symm
        · exact Subgroup.mem_centralizer_singleton_iff.2 (h1 a ha).symm
      exact (Subgroup.mem_centralizer_singleton_iff.1 (h hb)).symm
    obtain ⟨⟨h, hh⟩, hgen⟩ := exists_generator_of_comm (G := K) fun a b =>
      Subtype.ext (h2 a a.2 b b.2)
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨w, hwK⟩)
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨IsFreeGroup.of x, hxK⟩)
    have hi' : h ^ i = w := congrArg Subtype.val hi
    have hj' : h ^ j = IsFreeGroup.of x := congrArg Subtype.val hj
    have h3 := congrArg (expSum x) hj'
    rw [map_zpow, expSum_self] at h3
    have h4 := congrArg Multiplicative.toAdd h3
    rw [toAdd_zpow_eq_mul, toAdd_ofAdd] at h4
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h4) with rfl | rfl
    · exact ⟨i, by rw [← hi', ← hj', zpow_one]⟩
    · exact ⟨-i, by rw [← hi', ← hj', zpow_neg_one, inv_zpow', neg_neg]⟩
  refine ⟨fun x y => ?_⟩
  by_contra hxy
  obtain ⟨c, hcx⟩ := key x
  obtain ⟨d, hdy⟩ := key y
  have h1 : expSum x w = 1 := by rw [hdy, map_zpow, expSum_of_ne (Ne.symm hxy), one_zpow]
  rw [hcx, map_zpow, expSum_self] at h1
  have h3 := congrArg Multiplicative.toAdd h1
  rw [toAdd_zpow_eq_mul, toAdd_ofAdd, toAdd_one, mul_one] at h3
  exact hw (by rw [hcx, h3, zpow_zero])

/-- If two elements `q` and `g ≠ 1` generate a free group and `q g^k q⁻¹ = g^n` with `k ≠ 0`, the group has
at most one generator. -/
theorem subsingleton_of_conj {q g : G} (hgen : ∀ K : Subgroup G, q ∈ K → g ∈ K → K = ⊤) (hg : g ≠ 1)
    {k n : ℤ} (hk : k ≠ 0) (h : q * g ^ k * q⁻¹ = g ^ n) :
    Subsingleton (IsFreeGroup.Generators G) := by
  by_cases hχ : ∃ χ : G →* Multiplicative ℤ, χ g ≠ 1
  · -- some exponent sum of `g` is not `0`, so `k = n` and `g ^ k` is central
    obtain ⟨χ, hχ⟩ := hχ
    have h1 := congrArg χ h
    rw [map_mul, map_mul, map_inv, mul_comm (χ q), mul_inv_cancel_right, map_zpow, map_zpow] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_zpow_eq_mul, toAdd_zpow_eq_mul] at h2
    have h3 : Multiplicative.toAdd (χ g) ≠ 0 := fun e => hχ (Multiplicative.toAdd.injective e)
    have hkn : k = n := mul_right_cancel₀ h3 h2
    rw [← hkn] at h
    have hqc : q * g ^ k = g ^ k * q := mul_inv_eq_iff_eq_mul.1 h
    refine subsingleton_of_central (w := g ^ k) (fun e => hk (zpow_eq_one_of_isFreeGroup hg e)) ?_
    have htop := hgen (Subgroup.centralizer {g ^ k}) (Subgroup.mem_centralizer_singleton_iff.2 hqc)
      (Subgroup.mem_centralizer_singleton_iff.2 ((Commute.refl g).zpow_right k).eq)
    intro a
    exact Subgroup.mem_centralizer_singleton_iff.1 (by rw [htop]; exact Subgroup.mem_top a)
  · -- all exponent sums of `g` are `0`, so the exponent sums of `q` alone would have to be free
    push Not at hχ
    refine ⟨fun x y => ?_⟩
    by_contra hxy
    have hall : ∀ a : G, ∃ m : ℤ, expSum x a = expSum x q ^ m ∧ expSum y a = expSum y q ^ m := by
      obtain ⟨K, hKmem⟩ : ∃ K : Subgroup G, ∀ a, a ∈ K ↔
          ∃ m : ℤ, expSum x a = expSum x q ^ m ∧ expSum y a = expSum y q ^ m := ⟨
        { carrier := {a | ∃ m : ℤ, expSum x a = expSum x q ^ m ∧ expSum y a = expSum y q ^ m}
          one_mem' := ⟨0, by simp, by simp⟩
          mul_mem' := by
            rintro a b ⟨m, h1, h2⟩ ⟨m', h3, h4⟩
            exact ⟨m + m', by rw [map_mul, h1, h3, zpow_add], by rw [map_mul, h2, h4, zpow_add]⟩
          inv_mem' := by
            rintro a ⟨m, h1, h2⟩
            exact ⟨-m, by rw [map_inv, h1, zpow_neg], by rw [map_inv, h2, zpow_neg]⟩ },
        fun a => Iff.rfl⟩
      have hK : K = ⊤ := hgen K ((hKmem q).2 ⟨1, by simp, by simp⟩)
        ((hKmem g).2 ⟨0, by rw [hχ, zpow_zero], by rw [hχ, zpow_zero]⟩)
      intro a
      exact (hKmem a).1 (by rw [hK]; exact Subgroup.mem_top a)
    obtain ⟨m, h1, h2⟩ := hall (IsFreeGroup.of x)
    obtain ⟨m', -, h4⟩ := hall (IsFreeGroup.of y)
    rw [expSum_self] at h1 h4
    rw [expSum_of_ne hxy] at h2
    have e1 := congrArg Multiplicative.toAdd h1
    have e2 := congrArg Multiplicative.toAdd h2
    have e4 := congrArg Multiplicative.toAdd h4
    rw [toAdd_zpow_eq_mul, toAdd_ofAdd] at e1 e4
    rw [toAdd_zpow_eq_mul, toAdd_one] at e2
    rcases mul_eq_zero.1 e2.symm with e | e
    · rw [e, zero_mul] at e1
      exact one_ne_zero e1
    · rw [e, mul_zero] at e4
      exact one_ne_zero e4

/-- **Malnormality.** If `g ≠ 1` is not a proper power in a free group and `q g^k q⁻¹ ∈ ⟨g⟩` with
`k ≠ 0`, then `q ∈ ⟨g⟩`. -/
theorem mem_zpowers_of_conj {q g : G} (hg : g ≠ 1) (hroot : ∀ (h : G) (k : ℕ), h ^ k = g → k = 1)
    {k : ℤ} (hk : k ≠ 0) (h : q * g ^ k * q⁻¹ ∈ Subgroup.zpowers g) : q ∈ Subgroup.zpowers g := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h
  let H : Subgroup G := Subgroup.closure {q, g}
  have hqH : q ∈ H := Subgroup.subset_closure (by simp)
  have hgH : g ∈ H := Subgroup.subset_closure (by simp)
  have hsub : Subsingleton (IsFreeGroup.Generators H) := by
    refine subsingleton_of_conj (G := H) (q := ⟨q, hqH⟩) (g := ⟨g, hgH⟩) ?_ ?_ hk (n := n) ?_
    · intro K hq' hg'
      have hle : H ≤ K.map H.subtype := by
        refine (Subgroup.closure_le _).2 ?_
        rintro a (rfl | rfl)
        · exact ⟨_, hq', rfl⟩
        · exact ⟨_, hg', rfl⟩
      refine eq_top_iff.2 fun a _ => ?_
      obtain ⟨b, hb, hab⟩ := hle a.2
      have : b = a := Subtype.ext hab
      exact this ▸ hb
    · exact fun e => hg (congrArg Subtype.val e)
    · exact Subtype.ext (by simpa using hn.symm)
  obtain ⟨⟨r, hr⟩, hgen⟩ := exists_generator_of_subsingleton hsub
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨q, hqH⟩)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨g, hgH⟩)
  have hi' : r ^ i = q := congrArg Subtype.val hi
  have hj' : r ^ j = g := congrArg Subtype.val hj
  -- `g` is not a proper power, so `j = 1` or `j = -1`
  rcases Int.natAbs_eq j with e | e
  · have h1 : j.natAbs = 1 := hroot r _ (by rw [← zpow_natCast, ← e, hj'])
    rw [e, h1, Nat.cast_one, zpow_one] at hj'
    exact Subgroup.mem_zpowers_iff.2 ⟨i, by rw [← hj', hi']⟩
  · have h1 : j.natAbs = 1 := hroot r⁻¹ _ (by rw [← zpow_natCast, inv_zpow', ← e, hj'])
    rw [e, h1, Nat.cast_one, zpow_neg_one] at hj'
    exact Subgroup.mem_zpowers_iff.2 ⟨-i, by rw [← hj', inv_zpow', neg_neg, hi']⟩

end Torsion

end CyclicMeasureFreeFactors
