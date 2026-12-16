import GroupApproximation.TwoTapes.Normal
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# `2V` is simple

A nontrivial element moves some rectangle `R` off itself by prefix replacement.  Commuting it with two overlapping
switches inside `R` gives the commutator of those switches, which normally generates `2V`.
-/

namespace GroupApproximation
namespace TwoTapes

open BooneHigman

theorem not_prefix_of_streams {p a : List Bool} {x y : Tape} {k : ℕ} (hx : IsStreamPrefix p x)
    (hy : IsStreamPrefix a y) (hp : k < p.length) (hne : x k ≠ y k) : ¬ p <+: a := by
  intro h
  exact hne ((hx k hp).trans (IsStreamPrefix.of_prefix h hy k hp).symm)

/-- A nontrivial element of `2V` moves some rectangle to a disjoint one by prefix replacement. -/
theorem exists_moved_rect {f : brinTwoV} (hf : f ≠ 1) : ∃ p q a b : List Bool,
    Disjoint (rect p q) (rect a b) ∧ MapsRect f.1 p q a b := by
  obtain ⟨x, hx⟩ : ∃ x, f.1 x ≠ x := by
    by_contra h
    push Not at h
    exact hf (Subtype.ext (Equiv.ext h))
  have h : ∃ k, x.1 k ≠ (f.1 x).1 k ∨ x.2 k ≠ (f.1 x).2 k := by
    by_contra h
    push Not at h
    exact hx (Prod.ext (funext fun k ↦ (h k).1.symm) (funext fun k ↦ (h k).2.symm))
  obtain ⟨k, hk⟩ := h
  obtain ⟨p, q, a, b, hp, hq, ha, hb, hxr, hm⟩ := exists_mapsRect f.2 x (k + 1)
  have hy := hm.apply_mem hxr
  refine ⟨p, q, a, b, disjoint_rect_iff.2 (hk.imp (fun h ↦ ⟨?_, ?_⟩) fun h ↦ ⟨?_, ?_⟩), hm⟩
  · exact not_prefix_of_streams hxr.1 hy.1 hp h
  · exact not_prefix_of_streams hy.1 hxr.1 ha h.symm
  · exact not_prefix_of_streams hxr.2 hy.2 hq h
  · exact not_prefix_of_streams hy.2 hxr.2 hb h.symm

theorem groupComm_mul_of_commute {G : Type*} [Group G] (s : G) {z t : G} (h : Commute z t) :
    groupComm (s * z) t = groupComm s t := by
  have h1 : groupComm (s * z) t = s * (z * t * z⁻¹) * s⁻¹ * t⁻¹ := by
    rw [groupComm]
    group
  rw [h1, h.eq, mul_inv_cancel_right, groupComm]

/-- A nontrivial normal subgroup of `2V` is everything. -/
theorem eq_top_of_normal {N : Subgroup brinTwoV} [N.Normal] {f : brinTwoV} (hfN : f ∈ N)
    (hf : f ≠ 1) : N = ⊤ := by
  obtain ⟨p, q, a, b, hd, hm⟩ := exists_moved_rect hf
  have h1 : inside p q switchA * (f * inside p q switchA⁻¹ * f⁻¹) ∈ N := by
    have h2 := N.mul_mem ((inferInstance : N.Normal).conj_mem f hfN (inside p q switchA))
      (N.inv_mem hfN)
    rwa [map_inv, ← mul_assoc, ← mul_assoc]
  rw [conj_inside hm] at h1
  have hc : Commute (inside a b switchA⁻¹) (inside p q switchB) := inside_commute hd.symm _ _
  have h2 : groupComm (inside p q switchA * inside a b switchA⁻¹) (inside p q switchB) ∈ N := by
    rw [groupComm, mul_assoc, mul_assoc]
    refine N.mul_mem h1 ?_
    rw [← mul_assoc]
    exact (inferInstance : N.Normal).conj_mem _ (N.inv_mem h1) _
  have h3 : groupComm (inside p q switchA * inside a b switchA⁻¹) (inside p q switchB) =
      groupComm (inside p q switchA) (inside p q switchB) := groupComm_mul_of_commute _ hc
  rw [h3] at h2
  rw [eq_top_iff, ← normalClosure_inside_switches p q]
  exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 h2)

instance : Nontrivial brinTwoV :=
  ⟨⟨switchA, 1, exch_ne_one (disjoint_of_decide [] [] (by decide))⟩⟩

/-- **Brin's group `2V` is simple.** -/
instance isSimpleGroup_brinTwoV : IsSimpleGroup brinTwoV where
  eq_bot_or_eq_top_of_normal N hN := by
    by_cases h : ∃ f ∈ N, f ≠ 1
    · obtain ⟨f, hfN, hf⟩ := h
      exact Or.inr (eq_top_of_normal hfN hf)
    · push Not at h
      exact Or.inl ((Subgroup.eq_bot_iff_forall N).2 h)

end TwoTapes
end GroupApproximation
