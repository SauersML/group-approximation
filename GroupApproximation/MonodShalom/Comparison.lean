import GroupApproximation.GGT.AcylindricallyHyperbolicLimitSetEasy
import GroupApproximation.GGT.HyperbolicFreeGroupAH
import GroupApproximation.MonodShalom.Main
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# The definition of an acylindrically hyperbolic group, compared with the other ones on main

`MonodShalom.IsAcylindricallyHyperbolic` follows the words of Belegradek's paper. Here we compare it
with the notions used elsewhere in this project.

* `isAcylindricallyHyperbolic_of_limitSet`: a group that is acylindrically hyperbolic in the sense of
  `GGT.SequentialBoundary.IsAcylindricallyHyperbolicLimitSet` is so in the sense used here. The other
  notion allows pseudometric spaces, so we pass to the metric quotient.
* `isAcylindricallyHyperbolic_freeGroup`: the free group of rank two is acylindrically hyperbolic. So
  the definition is not empty.
* `exists_inCreg_not_acylindricallyHyperbolic`: the answer to Belegradek's question, for the class
  `TorsionFree.IsAcylindricallyHyperbolic`.
-/

namespace GroupApproximation
namespace MonodShalom

open Filter SeparationQuotient

theorem gromovProduct_comm {X : Type*} [MetricSpace X] (w x y : X) :
    gromovProduct w x y = gromovProduct w y x := by
  rw [gromovProduct, gromovProduct, dist_comm x y, add_comm (dist x w)]

theorem two_lt_encard {α : Type*} {s : Set α} {x y z : α} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) : 2 < s.encard := by
  have hsub : ({x, y, z} : Set α) ⊆ s := by
    rintro _ (rfl | rfl | rfl)
    · exact hx
    · exact hy
    · exact hz
  refine lt_of_lt_of_le ?_ (Set.encard_le_encard hsub)
  rw [Set.encard_insert_of_notMem, Set.encard_pair hyz]
  · norm_num
  · rintro (h | h)
    · exact hxy h
    · exact hxz h

/-- In a hyperbolic space the relation that defines the Gromov boundary is an equivalence relation. -/
theorem equivalence_boundary {X : Type*} [MetricSpace X] {δ : ℝ}
    (hδ : ∀ w x y z : X, min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z) :
    Equivalence fun s t : {s : ℕ → X // ConvergesToInfinity s} =>
      ∀ w : X, Tendsto (fun p : ℕ × ℕ => gromovProduct w (s.1 p.1) (t.1 p.2)) atTop atTop where
  refl s := s.2
  symm {s t} h w := by
    refine tendsto_atTop_atTop.2 fun M => ?_
    obtain ⟨i, hi⟩ := tendsto_atTop_atTop.1 (h w) M
    refine ⟨i.swap, fun p hp => ?_⟩
    rw [gromovProduct_comm]
    exact hi p.swap ⟨hp.2, hp.1⟩
  trans {s t u} h h' w := by
    refine tendsto_atTop_atTop.2 fun M => ?_
    obtain ⟨i, hi⟩ := tendsto_atTop_atTop.1 (h w) (M + δ)
    obtain ⟨k, hk⟩ := tendsto_atTop_atTop.1 (h' w) (M + δ)
    refine ⟨(i.1, k.2), fun p hp => ?_⟩
    have h1 := hi (p.1, max i.2 k.1) ⟨hp.1, le_max_left _ _⟩
    have h2 := hk (max i.2 k.1, p.2) ⟨le_max_right _ _, hp.2⟩
    have h3 := hδ w (s.1 p.1) (t.1 (max i.2 k.1)) (u.1 p.2)
    have h4 := le_min h1 h2
    linarith

theorem isAcylindricallyHyperbolic_of_limitSet (G : Type) [Group G]
    (h : GGT.SequentialBoundary.IsAcylindricallyHyperbolicLimitSet G) :
    IsAcylindricallyHyperbolic G := by
  obtain ⟨X, _, _, hiso, hgeo, ⟨δ, hδ⟩, hacy, w, a, b, c, ha, hb, hc, hab, hbc, hac⟩ := h
  haveI : IsIsometricSMul G X := ⟨fun g => Isometry.of_dist_eq (hiso g)⟩
  have hgp : ∀ x y z : X, gromovProduct (mk x) (mk y) (mk z) =
      HullGeometry.gromovProduct y z x := fun x y z => by
    rw [gromovProduct, HullGeometry.gromovProduct, dist_mk, dist_mk, dist_mk]
  have hyp : ∀ w x y z : SeparationQuotient X,
      min (gromovProduct w x y) (gromovProduct w y z) - δ ≤ gromovProduct w x z := by
    intro w x y z
    obtain ⟨w, rfl⟩ := surjective_mk w
    obtain ⟨x, rfl⟩ := surjective_mk x
    obtain ⟨y, rfl⟩ := surjective_mk y
    obtain ⟨z, rfl⟩ := surjective_mk z
    rw [hgp, hgp, hgp]
    exact hδ w x y z
  have conv : ∀ a : ℕ → G, GGT.SequentialBoundary.ConvergesAtInfinity (fun i => a i • w) w →
      ConvergesToInfinity fun i => a i • (mk w : SeparationQuotient X) := by
    intro a ha z
    obtain ⟨z, rfl⟩ := surjective_mk z
    refine tendsto_atTop_atTop.2 fun M => ?_
    obtain ⟨N, hN⟩ := GGT.SequentialBoundary.convergesAtInfinity_basepoint (w' := z) ha M
    refine ⟨(N, N), fun p hp => ?_⟩
    change M ≤ gromovProduct (mk z) (a p.1 • mk w) (a p.2 • mk w)
    rw [← mk_smul, ← mk_smul, hgp]
    exact hN p.1 p.2 hp.1 hp.2
  have sep : ∀ (a b : ℕ → G) (ha : ConvergesToInfinity fun i => a i • (mk w : SeparationQuotient X))
      (hb : ConvergesToInfinity fun i => b i • (mk w : SeparationQuotient X)),
      ¬ GGT.SequentialBoundary.EquivAtInfinity (fun i => a i • w) (fun i => b i • w) w →
        (Quot.mk _ ⟨_, ha⟩ : GromovBoundary (SeparationQuotient X)) ≠ Quot.mk _ ⟨_, hb⟩ := by
    intro a b ha hb hne e
    have h1 := (equivalence_boundary hyp).eqvGen_iff.1 (Quot.eqvGen_exact e)
    refine hne fun M => ?_
    obtain ⟨i, hi⟩ := tendsto_atTop_atTop.1 (h1 (mk w)) M
    refine ⟨max i.1 i.2, fun p q hp hq => ?_⟩
    have h2 := hi (p, q) ⟨(le_max_left _ _).trans hp, (le_max_right _ _).trans hq⟩
    change M ≤ gromovProduct (mk w) (a p • mk w) (b q • mk w) at h2
    rw [← mk_smul, ← mk_smul, hgp] at h2
    exact h2
  refine ⟨SeparationQuotient X, inferInstance, inferInstance, ⟨fun g => Isometry.of_dist_eq ?_⟩,
    ⟨?_, δ, hyp⟩, ?_, ?_⟩
  · intro x y
    obtain ⟨x, rfl⟩ := surjective_mk x
    obtain ⟨y, rfl⟩ := surjective_mk y
    rw [← mk_smul, ← mk_smul, dist_mk, dist_mk]
    exact hiso g x y
  · intro x y
    obtain ⟨x, rfl⟩ := surjective_mk x
    obtain ⟨y, rfl⟩ := surjective_mk y
    obtain ⟨f, hf, h0, h1⟩ := hgeo x y
    rw [dist_mk]
    refine ⟨fun t => mk (f t), congrArg mk h0, congrArg mk h1, fun s hs t ht => ?_⟩
    rw [dist_mk]
    exact hf s hs t ht
  · intro ε hε
    obtain ⟨R, N, hN⟩ := hacy ε hε
    refine ⟨R, N, fun x y hxy => ?_⟩
    obtain ⟨x, rfl⟩ := surjective_mk x
    obtain ⟨y, rfl⟩ := surjective_mk y
    rw [dist_mk] at hxy
    obtain ⟨hfin, hcard⟩ := hN x y hxy
    simp only [← mk_smul, dist_mk]
    rw [← hfin.cast_ncard_eq]
    exact_mod_cast hcard
  · exact two_lt_encard ⟨mk w, a, conv a ha, rfl⟩ ⟨mk w, b, conv b hb, rfl⟩
      ⟨mk w, c, conv c hc, rfl⟩ (sep a b _ _ hab) (sep b c _ _ hbc) (sep a c _ _ hac)

/-- The free group of rank two is acylindrically hyperbolic in the sense of Belegradek's paper. -/
theorem isAcylindricallyHyperbolic_freeGroup : IsAcylindricallyHyperbolic (FreeGroup (Fin 2)) :=
  isAcylindricallyHyperbolic_of_limitSet _
    (GGT.SequentialBoundary.isAcylindricallyHyperbolicLimitSet_of_isAcylindricallyHyperbolic _)

/-- The answer to Belegradek's Question 8.2, for the notion of an acylindrically hyperbolic group that
is used elsewhere in this project. -/
theorem exists_inCreg_not_acylindricallyHyperbolic :
    ∃ (G : Type) (_ : Group G), InCreg ℝ G ∧ InCreg ℂ G ∧
      ¬ Manuscript.NonMF.TorsionFree.IsAcylindricallyHyperbolic G := by
  obtain ⟨G, _, h₁, h₂, h₃⟩ := negativeAnswer
  exact ⟨G, inferInstance, h₁, h₂, fun _ => h₃ (isAcylindricallyHyperbolic_of_limitSet G
    (GGT.SequentialBoundary.isAcylindricallyHyperbolicLimitSet_of_isAcylindricallyHyperbolic G))⟩

end MonodShalom
end GroupApproximation
