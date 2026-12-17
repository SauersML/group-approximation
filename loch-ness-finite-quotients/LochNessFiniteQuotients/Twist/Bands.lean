/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Twist.LineTwist

/-!
# Twists in disjoint bands that go to the end of the surface

* `exists_twist_off`: if the circle below a line does not meet the compact set `K`, then there
  is a twist about this circle, with its lift, in a compact band that does not meet `K`.
* `exists_disjoint_bands`: let the space be locally compact and σ-compact. If for every compact set
  `K` and all large `n` there is a compact set with the property `Q n` that does not meet `K`, then
  there are such sets for infinitely many `n` that are pairwise disjoint and locally finite.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients

open Set Topology Filter

/-! ### One band -/

section Twist

variable {F P : Type*} [TopologicalSpace P] [Group F] [MulAction F P]

/-- There is a twist about the circle below `l`, with its lift, that preserves the orientation,
fixes `(0, 0)` and is the identity outside `B`. -/
def HasTwist (p : P → {x : Surface // x ≠ basePoint}) (l : Line F P) (B : Set Surface) : Prop :=
  ∃ (T : Surface ≃ₜ Surface) (h : T basePoint = basePoint) (ε c : ℝ) (θ : ℝ → ℝ) (k : P ≃ₜ P),
    T ∈ orientationPreserving ∧ T ∈ supportedIn B ∧
      IsTwistLift p l ε c θ (restrictPunctured T h) k 0 1

theorem HasTwist.mono {p : P → {x : Surface // x ≠ basePoint}} {l : Line F P} {B B' : Set Surface}
    (H : HasTwist p l B) (h : B ⊆ B') : HasTwist p l B' := by
  obtain ⟨T, h1, ε, c, θ, k, h2, h3, h4⟩ := H
  exact ⟨T, h1, ε, c, θ, k, h2, fun x hx => h3 x fun hx' => hx (h hx'), h4⟩

/-- **A twist in a band off `K`.** -/
theorem exists_twist_off [SimplyConnectedSpace P] [LocallyPathConnectedSpace P]
    [ProperlyDiscontinuousSMul F P] {p : P → {x : Surface // x ≠ basePoint}}
    (hp : IsQuotientCoveringMap p F) (l : Line F P) {K : Set Surface} (hK : IsCompact K)
    (h0 : ∀ x, l.height x = 0 → (p x : Surface) ∉ K) :
    ∃ B : Set Surface, IsCompact B ∧ Disjoint B K ∧ (∀ x, l.height x = 0 → (p x : Surface) ∈ B) ∧
      HasTwist p l B := by
  have := hp.toContinuousConstSMul
  have ha : Continuous fun x => (p x : Surface) := continuous_subtypeVal.comp hp.continuous
  have haw : ∀ (n : ℤ) (x : P), (p (l.gen ^ n • x) : Surface) = p x := fun n x =>
    congrArg Subtype.val (hp.map_smul (l.gen ^ n))
  have hV : IsOpen {x | (p x : Surface) ∉ K} := hK.isClosed.isOpen_compl.preimage ha
  obtain ⟨ε, hε, h1, h2⟩ := exists_thin_strip l.chart_gen l.disjoint hV
    (fun n x hx => by
      have hx' : (p (l.gen ^ n • x) : Surface) ∉ K := hx
      rwa [haw] at hx') h0
  have hε2 : ε / 2 < ε := half_lt_self hε
  obtain ⟨T, h, θ, k, h3, h4, h5⟩ := exists_twist_of_line hp l (half_pos hε) hε2 h2
  have h6 : IsCompact ((fun x => (p x : Surface)) '' {x | |l.height x| ≤ ε / 2}) :=
    isCompact_closedRing l.chart_gen ha haw (ε / 2)
  refine ⟨_, h6, disjoint_left.2 ?_, fun x hx => ⟨x, ?_, rfl⟩,
    T, h, ε, ε / 2, θ, k, h3, h4, h5⟩
  · rintro _ ⟨x, hx, rfl⟩ hxK
    have hx' : |l.height x| ≤ ε / 2 := hx
    exact h1 x (hx'.trans_lt hε2) hxK
  · change |l.height x| ≤ ε / 2
    rw [hx, abs_zero]
    exact (half_pos hε).le

end Twist

/-! ### All bands -/

/-- **Disjoint bands**, in a σ-compact space in which every point has a compact neighbourhood. -/
theorem exists_disjoint_bands {X : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] {Q : ℕ → Set X → Prop} (h : ∀ K : Set X, IsCompact K →
      ∀ᶠ n in atTop, ∃ B : Set X, IsCompact B ∧ Disjoint B K ∧ Q n B) :
    ∃ (n : ℕ → ℕ) (B : ℕ → Set X), StrictMono n ∧ (∀ k, IsCompact (B k)) ∧ (∀ k, Q (n k) (B k)) ∧
      (Pairwise fun i j => Disjoint (B i) (B j)) ∧ LocallyFinite B := by
  let C : CompactExhaustion X := default
  -- choose the triples `(j, n, B)` one after the other, where `B` does not meet the set `C j`
  obtain ⟨f, hf, hr⟩ := exists_seq_of_forall_finset_exists
    (fun y : ℕ × ℕ × Set X => IsCompact y.2.2 ∧ Disjoint y.2.2 (C y.1) ∧ Q y.2.1 y.2.2)
    (fun x y => x.1 < y.1 ∧ x.2.1 < y.2.1 ∧ Disjoint x.2.2 y.2.2) (fun s hs => by
      obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ s, x.1 < N ∧ x.2.1 < N := by
        refine ⟨s.sup (fun x => max x.1 x.2.1) + 1, fun x hx => ?_⟩
        have h1 : max x.1 x.2.1 ≤ s.sup fun x => max x.1 x.2.1 :=
          Finset.le_sup (f := fun x : ℕ × ℕ × Set X => max x.1 x.2.1) hx
        exact ⟨Nat.lt_succ_of_le ((le_max_left _ _).trans h1),
          Nat.lt_succ_of_le ((le_max_right _ _).trans h1)⟩
      have hK : IsCompact (C N ∪ ⋃ x ∈ s, x.2.2) :=
        (C.isCompact N).union (s.isCompact_biUnion fun x hx => (hs x hx).1)
      obtain ⟨n, ⟨B, h1, h2, h3⟩, hn⟩ := ((h _ hK).and (eventually_ge_atTop N)).exists
      rw [disjoint_union_right] at h2
      refine ⟨(N, n, B), ⟨h1, h2.1, h3⟩, fun x hx =>
        ⟨(hN x hx).1, (hN x hx).2.trans_le hn, (h2.2.mono_right ?_).symm⟩⟩
      exact subset_iUnion₂ (s := fun (x : ℕ × ℕ × Set X) (_ : x ∈ s) => x.2.2) x hx)
  have hj : StrictMono fun k => (f k).1 := fun i j hij => (hr i j hij).1
  refine ⟨fun k => (f k).2.1, fun k => (f k).2.2, fun i j hij => (hr i j hij).2.1,
    fun k => (hf k).1, fun k => (hf k).2.2, fun i j hij => ?_, fun x => ?_⟩
  · rcases lt_or_gt_of_ne hij with h1 | h1
    · exact (hr i j h1).2.2
    · exact (hr j i h1).2.2.symm
  · obtain ⟨m, hm⟩ := C.exists_mem_nhds x
    refine ⟨C m, hm, (finite_lt_nat m).subset fun k hk => ?_⟩
    change k < m
    by_contra hkm
    obtain ⟨y, hy, hyC⟩ := hk
    have h1 : k ≤ (f k).1 := hj.le_apply
    exact disjoint_left.1 (hf k).2.1 hy (C.subset ((not_lt.1 hkm).trans h1) hyC)

/-! ### The surface is locally compact -/

theorem isClosedEmbedding_surface : IsClosedEmbedding (Subtype.val : Surface → ℂ × ℂ) := by
  have h : IsClosed {q : ℂ × ℂ | q.2 ^ 2 = Complex.sin (Real.pi * q.1)} :=
    isClosed_eq (continuous_snd.pow 2)
      (Complex.continuous_sin.comp (continuous_const.mul continuous_fst))
  exact h.isClosedEmbedding_subtypeVal

instance locallyCompactSpace_surface : LocallyCompactSpace Surface :=
  isClosedEmbedding_surface.locallyCompactSpace

instance sigmaCompactSpace_surface : SigmaCompactSpace Surface :=
  isClosedEmbedding_surface.sigmaCompactSpace

end LochNessFiniteQuotients

end
