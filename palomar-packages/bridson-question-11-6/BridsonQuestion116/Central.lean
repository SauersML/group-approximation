/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BridsonQuestion116.Coarse

/-!
# Central extensions that look like products

Let `z` be a central element of `K`, and `φ : K → ℤ` a function that counts `z` and changes only by a bounded amount if its
argument is multiplied from the right by a fixed element. Then `K` has the shape of `K/⟨z⟩ × ℤ` (`sameShape_of_central`).

This is the well-known fact that a central extension with a bounded class is quasi-isometric to the product, see S. M. Gersten,
*Bounded cocycles and combings of groups*, Internat. J. Algebra Comput. 2 (1992). For the lifts of a group of homeomorphisms of
the circle, the case that is used in `BridsonQuestion116/Solution.lean`, it is Corollary 3.8 of F. Fournier-Facio and A. Genevois,
arXiv:2208.07102v3.
-/

@[expose] public section

namespace BridsonQuestion116

/-- A central element generates a normal subgroup. -/
theorem normal_zpowers_of_central {K : Type*} [Group K] {z : K} (hz : ∀ k, Commute k z) :
    (Subgroup.zpowers z).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨m, rfl⟩ k
  refine ⟨m, ?_⟩
  change z ^ m = k * z ^ m * k⁻¹
  rw [((hz k).zpow_right m).eq, mul_inv_cancel_right]

/-- **A central extension with a bounded class has the shape of the product.** -/
theorem sameShape_of_central {K : Type*} [Group K] (z : K) [(Subgroup.zpowers z).Normal] (φ : K → ℤ)
    (hz : ∀ (k : K) (m : ℤ), φ (k * z ^ m) = φ k + m)
    (hb : ∀ s : K, (Set.range fun k ↦ φ (k * s) - φ k).Finite) :
    SameShape K ((K ⧸ Subgroup.zpowers z) × Multiplicative ℤ) := by
  have hmk : ∀ (k : K) (m : ℤ), ((k * z ^ m : K) : K ⧸ Subgroup.zpowers z) = k := by
    intro k m
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (z ^ m)).2
      (Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) m), mul_one]
  let F : K → (K ⧸ Subgroup.zpowers z) × Multiplicative ℤ :=
    fun k ↦ ((k : K ⧸ Subgroup.zpowers z), Multiplicative.ofAdd (φ k))
  have hinj : Function.Injective F := by
    intro k k' hk
    have h1 : (k : K ⧸ Subgroup.zpowers z) = k' := congrArg Prod.fst hk
    have h2 : φ k = φ k' := congrArg (fun x ↦ Multiplicative.toAdd x.2) hk
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 h1)
    have h3 : k' = k * z ^ m := by rw [hm, mul_inv_cancel_left]
    have h4 : m = 0 := by
      have h5 := hz k m
      rw [← h3] at h5
      omega
    rw [h3, h4, zpow_zero, mul_one]
  have hsur : Function.Surjective F := by
    rintro ⟨q, n⟩
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨k * z ^ (Multiplicative.toAdd n - φ k), Prod.ext (hmk k _) ?_⟩
    change Multiplicative.ofAdd (φ (k * z ^ (Multiplicative.toAdd n - φ k))) = n
    rw [hz, add_sub_cancel]
    rfl
  let e : K ≃ (K ⧸ Subgroup.zpowers z) × Multiplicative ℤ := Equiv.ofBijective F ⟨hinj, hsur⟩
  refine ⟨e, fun s ↦ ?_, fun t ↦ ?_⟩
  · refine ((Set.finite_singleton (s : K ⧸ Subgroup.zpowers z)).prod
      ((hb s).image Multiplicative.ofAdd)).subset ?_
    rintro _ ⟨k, rfl⟩
    refine Set.mem_prod.2 ⟨?_, φ (k * s) - φ k, ⟨k, rfl⟩, ?_⟩
    · change (k : K ⧸ Subgroup.zpowers z)⁻¹ * ((k * s : K) : K ⧸ Subgroup.zpowers z) = s
      rw [QuotientGroup.mk_mul, inv_mul_cancel_left]
    · change Multiplicative.ofAdd (φ (k * s) - φ k) = Multiplicative.ofAdd (-φ k + φ (k * s))
      rw [sub_eq_neg_add]
  · obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective t.1
    refine ((hb s).image fun m ↦ s * z ^ (Multiplicative.toAdd t.2 - m)).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨k, rfl⟩ := e.surjective x
    refine ⟨φ (k * s) - φ k, ⟨k, rfl⟩, ?_⟩
    have key : e (k * s * z ^ (Multiplicative.toAdd t.2 - (φ (k * s) - φ k))) = e k * t := by
      refine Prod.ext ?_ ?_
      · change ((k * s * z ^ (Multiplicative.toAdd t.2 - (φ (k * s) - φ k)) : K) :
          K ⧸ Subgroup.zpowers z) = (k : K ⧸ Subgroup.zpowers z) * t.1
        rw [hmk, QuotientGroup.mk_mul, hs]
      · change Multiplicative.ofAdd (φ (k * s * z ^ (Multiplicative.toAdd t.2 -
          (φ (k * s) - φ k)))) = Multiplicative.ofAdd (φ k + Multiplicative.toAdd t.2)
        rw [hz]
        refine congrArg Multiplicative.ofAdd ?_
        ring
    change s * z ^ (Multiplicative.toAdd t.2 - (φ (k * s) - φ k)) =
      (e.symm (e k))⁻¹ * e.symm (e k * t)
    rw [← key, e.symm_apply_apply, e.symm_apply_apply, mul_assoc k, inv_mul_cancel_left]

end BridsonQuestion116
