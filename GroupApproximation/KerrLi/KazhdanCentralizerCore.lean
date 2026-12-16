import GroupApproximation.KerrLi.Interfaces
import GroupApproximation.KunThom.CentralizerBisectionRepresentationFrameRetained
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# The centralizer of a Kazhdan group in a sofic approximation

Alekseev and Thom (arXiv:2608.05362v1, Theorem 3.1) show that the centralizer of a sofic
embedding of a Kazhdan group is, after a negligible change of the finite sets, an ultraproduct of
finite permutation groups.  This file proves the form with sequences, `CentralizerModel`, from the
cluster groupoids of Kun and Thom (arXiv:2608.06222v3, Section 4) and the flexible stability of
finite groups, which enters `nonempty_centralizerModel_of_stability` as an argument.

* `bisectionGroup`: the total bisections of a groupoid form a group; `b' * b` is first `b`, then
  `b'`.
* `card_disagreement_trans_le_of_near`: in a cluster system whose blocks expand at a fixed level
  `c`, every representative of the class of a composite differs from the composite of the
  representatives on at most `(h / (18 c) + d) |X|` points of the block `X`.
* `card_patch_mul_ne_le`: hence the patched permutations of the bisections multiply up to a small
  uniform error.  Along a cluster frame this error is `mulError`, and it vanishes.
* `enlarge`: a sofic approximation on slightly larger sets, the new points being fixed.
* `nonempty_centralizerModel_of_stability`: flexible stability turns the patched permutations into
  finite permutation groups.  They almost commute with the approximation, uniformly, because the
  worst bisection at each index does; they exhaust the almost centralizing sequences by the
  forward half of Lemma 4.2(4) of Kun and Thom.
-/

open Filter GroupApproximation CategoryTheory
open GroupApproximation.BlockPatching GroupApproximation.FinitePartialBijection
open GroupApproximation.CompressorNormalizationAssembly
open GroupApproximation.CentralizerNormalizationImprove

namespace KerrLi

/-! ### The group of total bisections -/

section BisectionGroup

universe u v

variable {C : Type u} [Groupoid.{v} C]

/-- Two bisections are equal when they have the same arrow at every object. -/
theorem bisection_ext {b c : FiniteGroupoid.Bisection C}
    (h : ∀ X, (⟨b.objEquiv X, b.hom X⟩ : Σ Y, X ⟶ Y) = ⟨c.objEquiv X, c.hom X⟩) : b = c := by
  obtain ⟨e, f⟩ := b
  obtain ⟨e', f'⟩ := c
  have he : e = e' := Equiv.ext fun X ↦ congrArg Sigma.fst (h X)
  subst he
  have hf : f = f' := funext fun X ↦ eq_of_heq (Sigma.mk.inj_iff.mp (h X)).2
  rw [hf]

instance bisectionMul : Mul (FiniteGroupoid.Bisection C) where
  mul a b := ⟨b.objEquiv.trans a.objEquiv, fun X ↦ b.hom X ≫ a.hom (b.objEquiv X)⟩

instance bisectionOne : One (FiniteGroupoid.Bisection C) where
  one := ⟨Equiv.refl C, fun X ↦ 𝟙 X⟩

instance bisectionInv : Inv (FiniteGroupoid.Bisection C) where
  inv a := ⟨a.objEquiv.symm, fun X ↦ eqToHom (a.objEquiv.apply_symm_apply X).symm ≫
    Groupoid.inv (a.hom (a.objEquiv.symm X))⟩

/-- **The total bisections of a groupoid form a group.**  The product `a * b` is first `b`, then
`a`, as for permutations. -/
instance bisectionGroup : Group (FiniteGroupoid.Bisection C) :=
  Group.ofLeftAxioms
    (fun a b c ↦ bisection_ext fun X ↦
      congrArg (Sigma.mk (β := fun Y ↦ X ⟶ Y) (a.objEquiv (b.objEquiv (c.objEquiv X))))
        (Category.assoc (c.hom X) (b.hom (c.objEquiv X))
          (a.hom (b.objEquiv (c.objEquiv X)))).symm)
    (fun a ↦ bisection_ext fun X ↦
      congrArg (Sigma.mk (β := fun Y ↦ X ⟶ Y) (a.objEquiv X)) (Category.comp_id (a.hom X)))
    (fun a ↦ bisection_ext fun X ↦ by
      have key : ∀ (Z : C) (hZ : X = Z),
          (⟨Z, a.hom X ≫ eqToHom (congrArg a.objEquiv hZ) ≫ Groupoid.inv (a.hom Z)⟩ :
            Σ Y, X ⟶ Y) = ⟨X, 𝟙 X⟩ := by
        rintro Z rfl
        rw [eqToHom_refl, Category.id_comp, Groupoid.comp_inv]
      exact key (a.objEquiv.symm (a.objEquiv X)) (a.objEquiv.symm_apply_apply X).symm)

/-- A finite groupoid has finitely many total bisections. -/
theorem finite_bisection [Finite C] [∀ X Y : C, Finite (X ⟶ Y)] :
    Finite (FiniteGroupoid.Bisection C) :=
  Finite.of_injective (fun b (X : C) ↦ (⟨b.objEquiv X, b.hom X⟩ : Σ Y, X ⟶ Y))
    fun _ _ h ↦ bisection_ext fun X ↦ congrFun h X

end BisectionGroup

/-! ### Patched bisections multiply up to a small error -/

section Patch

universe u

variable {I : Type u} [Fintype I]

/-- The bisections of a cluster groupoid are finite in number. -/
theorem finite_clusterBisection (E : ScaledFinitePartialClusterData I) :
    Finite (FiniteGroupoid.Bisection E.presentation.Obj) := by
  haveI : ∀ X Y : E.presentation.Obj, Finite (X ⟶ Y) := fun X Y ↦ by
    have hrep : Finite (E.Rep X.val Y.val) := inferInstance
    haveI : Finite (E.presentation.Rep X.val Y.val) := hrep
    infer_instance
  exact finite_bisection

/-- The improved composite of the representatives of two bisections at an object. -/
noncomputable def mulRep (E : ScaledFinitePartialClusterData I)
    (b' b : FiniteGroupoid.Bisection E.presentation.Obj) (X : I) :
    E.Rep X (scaledBisectionIndexEquiv b' (scaledBisectionIndexEquiv b X)) :=
  ⟨E.improve (scaledBisectionRep b X).1
      (scaledBisectionRep b' (scaledBisectionIndexEquiv b X)).1,
    E.improve_mem _ (scaledBisectionRep b X).2 _
      (scaledBisectionRep b' (scaledBisectionIndexEquiv b X)).2⟩

/-- The representative of a product is near the improved composite of the representatives. -/
theorem near_mulRep (E : ScaledFinitePartialClusterData I)
    (b' b : FiniteGroupoid.Bisection E.presentation.Obj) (X : I) :
    E.Near (X := X) (Y := scaledBisectionIndexEquiv b' (scaledBisectionIndexEquiv b X))
      (scaledBisectionRep (b' * b) X) (mulRep E b' b X) := by
  have h₁ : E.presentation.ofRep (X := ⟨X⟩) (Y := b.objEquiv ⟨X⟩) (scaledBisectionRep b X) =
      b.hom ⟨X⟩ := Quotient.out_eq _
  have h₂ : E.presentation.ofRep (X := b.objEquiv ⟨X⟩) (Y := b'.objEquiv (b.objEquiv ⟨X⟩))
      (scaledBisectionRep b' (scaledBisectionIndexEquiv b X)) = b'.hom (b.objEquiv ⟨X⟩) :=
    Quotient.out_eq _
  have h₃ : E.presentation.ofRep (X := ⟨X⟩) (Y := b'.objEquiv (b.objEquiv ⟨X⟩))
      (scaledBisectionRep (b' * b) X) = b.hom ⟨X⟩ ≫ b'.hom (b.objEquiv ⟨X⟩) :=
    Quotient.out_eq _
  have h₄ : E.presentation.ofRep (X := ⟨X⟩) (Y := b.objEquiv ⟨X⟩) (scaledBisectionRep b X) ≫
      E.presentation.ofRep (X := b.objEquiv ⟨X⟩) (Y := b'.objEquiv (b.objEquiv ⟨X⟩))
        (scaledBisectionRep b' (scaledBisectionIndexEquiv b X)) =
      E.presentation.ofRep (X := ⟨X⟩) (Y := b'.objEquiv (b.objEquiv ⟨X⟩)) (mulRep E b' b X) :=
    rfl
  rw [h₁, h₂] at h₄
  exact (E.presentation.ofRep_eq_ofRep_iff _ _).mp (h₃.trans h₄)

/-- **A representative of a composite class is close to the composite.**  The gap of the cluster
groupoid only puts the two within a fixed proportion of the block.  Separating again at the fixed
expansion level `c` replaces it by the candidate threshold divided by `c`. -/
theorem card_disagreement_trans_le_of_near {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]
    (D : ScaledPartialClusterSystem I L) {X X' X'' : I}
    (f : FinitePartialBijection (D.model X) (D.model X'))
    (g : FinitePartialBijection (D.model X') (D.model X''))
    (k : FinitePartialBijection (D.model X) (D.model X''))
    (hf : f.IsClusterCandidate (D.act X) (D.act X') D.h (min (D.scale X) (D.scale X')))
    (hg : g.IsClusterCandidate (D.act X') (D.act X'') D.h (min (D.scale X') (D.scale X'')))
    (hkc : k.IsClusterCandidate (D.act X) (D.act X'') D.h (min (D.scale X) (D.scale X'')))
    (hnear : k.twoSidedDisagreement (D.improve f g) < 2 * min (D.scale X) (D.scale X''))
    {c : ℝ} (hc : 0 < c) (hhc : D.h ≤ c) (hexp : HasTaggedExpansionAtScale (D.act X) c 1) :
    ((k.disagreement (f.trans g)).card : ℝ) ≤
      (D.h / (18 * c) + D.d) * Fintype.card (D.model X) := by
  obtain ⟨hr, -, hd⟩ := D.improve_spec f hf g hg
  have hm1 := D.one_le_min_scale X X''
  have hm17 := D.size_min_left X X''
  have hmX : min (D.scale X) (D.scale X'') ≤ Fintype.card (D.model X) / 18 := by
    rw [← D.scale_eq X]
    exact min_le_left _ _
  obtain ⟨m, hm⟩ : ∃ m, min (D.scale X) (D.scale X'') = m := ⟨_, rfl⟩
  rw [hm] at hkc hr hnear hm1 hm17 hmX
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx0 : 0 ≤ D.h * m / c := div_nonneg (mul_nonneg D.h_pos.le hm0) hc.le
  have hxm : D.h * m / c ≤ m := by
    rw [div_le_iff₀ hc, mul_comm (m : ℝ) c]
    exact mul_le_mul_of_nonneg_right hhc hm0
  have hfl : ⌊D.h * m / c⌋₊ ≤ m := Nat.floor_le_of_le hxm
  have hcx : c * (D.h * m / c) = D.h * m := by
    have hcne : c ≠ 0 := hc.ne'
    field_simp
  have hlt := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (D.h * m / c)) hc
  have hone : (k.disagreement (D.improve f g)).card ≤
      k.twoSidedDisagreement (D.improve f g) := Nat.le_add_right _ _
  have htwo : ((D.improve f g).disagreement (f.trans g)).card ≤
      (D.improve f g).twoSidedDisagreement (f.trans g) := Nat.le_add_right _ _
  have hsep : ((k.disagreement (D.improve f g)).card : ℝ) ≤ D.h * m / c := by
    refine card_disagreement_le_of_reseparation (D.act X) (D.act X'') k (D.improve f g)
      hx0 (hasTaggedExpansionAtScale_mono hexp (Nat.le_add_left 1 _)) ?_ ?_
    · have h₁ := hkc.forwardSmall
      have h₂ := hr.forwardSmall
      push_cast
      linarith
    · have hsize : (k.disagreement (D.improve f g)).card + (⌊D.h * m / c⌋₊ + 1) ≤
          Fintype.card (D.model X) := by omega
      exact hsize
  have htri := card_disagreement_le k (D.improve f g) (f.trans g)
  have htri' : ((k.disagreement (f.trans g)).card : ℝ) ≤
      ((k.disagreement (D.improve f g)).card : ℝ) +
        (((D.improve f g).disagreement (f.trans g)).card : ℝ) := by
    exact_mod_cast htri
  have htwo' : (((D.improve f g).disagreement (f.trans g)).card : ℝ) ≤
      ((D.improve f g).twoSidedDisagreement (f.trans g) : ℝ) := by
    exact_mod_cast htwo
  have hdiv : ((Fintype.card (D.model X) / 18 : ℕ) : ℝ) ≤
      (Fintype.card (D.model X) : ℝ) / 18 := Nat.cast_div_le
  have hmr : (m : ℝ) ≤ (Fintype.card (D.model X) : ℝ) / 18 :=
    (Nat.cast_le.mpr hmX).trans hdiv
  have hbound : D.h * m / c ≤ D.h / (18 * c) * Fintype.card (D.model X) := by
    calc D.h * m / c ≤ D.h * ((Fintype.card (D.model X) : ℝ) / 18) / c :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmr D.h_pos.le) hc.le
      _ = D.h / (18 * c) * Fintype.card (D.model X) := by ring
  rw [add_mul]
  linarith

variable {Y : FiniteModel}

/-- **Patched bisections multiply up to a small uniform error.**  If every representative of a
composite class differs from the composite on at most `δ |X|` points, then the patch of a product
of bisections differs from the product of the patches on at most `δ |Y|` points besides the
points covered by no block. -/
theorem card_patch_mul_ne_le (E : ScaledFinitePartialClusterData I) (ι : ∀ X, E.model X → Y)
    (hinj : ∀ X, Function.Injective (ι X))
    (hdisj : ∀ (X X' : I) (x : E.model X) (z : E.model X'), ι X x = ι X' z → X = X')
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : ∀ {X X' X'' : I} (f : E.Rep X X') (g : E.Rep X' X'') (k : E.Rep X X''),
      E.Near k ⟨E.improve f.1 g.1, E.improve_mem f.1 f.2 g.1 g.2⟩ →
        ((k.1.disagreement (f.1.trans g.1)).card : ℝ) ≤ δ * Fintype.card (E.model X))
    (b' b : FiniteGroupoid.Bisection E.presentation.Obj) :
    ((Finset.univ.filter fun y : Y ↦ (scaledBisectionArrows ι hinj hdisj (b' * b)).patch y ≠
        (scaledBisectionArrows ι hinj hdisj b').patch
          ((scaledBisectionArrows ι hinj hdisj b).patch y)).card : ℝ) ≤
      ((scaledClusterEmbedding E ι hinj hdisj).uncovered.card : ℝ) + δ * Fintype.card Y := by
  classical
  have hrep : ∀ X, ∃ k : E.Rep X (scaledBisectionIndexEquiv b' (scaledBisectionIndexEquiv b X)),
      ((k.1.disagreement ((scaledBisectionRep b X).1.trans
        (scaledBisectionRep b' (scaledBisectionIndexEquiv b X)).1)).card : ℝ) ≤
          δ * Fintype.card (E.model X) ∧
      ∀ x (hx : x ∈ k.1.source), (scaledBisectionArrows ι hinj hdisj (b' * b)).patch (ι X x) =
        ι (scaledBisectionIndexEquiv b' (scaledBisectionIndexEquiv b X)) (k.1.apply x hx) :=
    fun X ↦ ⟨scaledBisectionRep (b' * b) X,
      hE (scaledBisectionRep b X) (scaledBisectionRep b' (scaledBisectionIndexEquiv b X))
        (scaledBisectionRep (b' * b) X) (near_mulRep E b' b X),
      fun x hx ↦ (scaledBisectionArrows ι hinj hdisj (b' * b)).patch_embed X x hx⟩
  choose k hk hpatch using hrep
  have hsub : (Finset.univ.filter fun y : Y ↦
      (scaledBisectionArrows ι hinj hdisj (b' * b)).patch y ≠
        (scaledBisectionArrows ι hinj hdisj b').patch
          ((scaledBisectionArrows ι hinj hdisj b).patch y)) ⊆
      (scaledClusterEmbedding E ι hinj hdisj).uncovered ∪ Finset.univ.biUnion fun X ↦
        ((k X).1.disagreement ((scaledBisectionRep b X).1.trans
          (scaledBisectionRep b' (scaledBisectionIndexEquiv b X)).1)).image (ι X) := by
    intro y hy
    rw [Finset.mem_union]
    by_cases hun : y ∈ (scaledClusterEmbedding E ι hinj hdisj).uncovered
    · exact Or.inl hun
    · right
      have hcov : ∃ (X : I) (x : E.model X), ι X x = y := by
        by_contra hno
        exact hun ((scaledClusterEmbedding E ι hinj hdisj).mem_uncovered.mpr
          fun X x hx ↦ hno ⟨X, x, hx⟩)
      obtain ⟨X, x, rfl⟩ := hcov
      refine Finset.mem_biUnion.mpr ⟨X, Finset.mem_univ _, Finset.mem_image.mpr ⟨x, ?_, rfl⟩⟩
      rw [mem_disagreement]
      intro hkx hfg heq
      obtain ⟨hf, hg⟩ := (mem_trans_source _ _ x).mp hfg
      have e₁ : (scaledBisectionArrows ι hinj hdisj b).patch (ι X x) =
          ι (scaledBisectionIndexEquiv b X) ((scaledBisectionRep b X).1.apply x hf) :=
        (scaledBisectionArrows ι hinj hdisj b).patch_embed X x hf
      have e₂ : (scaledBisectionArrows ι hinj hdisj b').patch
          (ι (scaledBisectionIndexEquiv b X) ((scaledBisectionRep b X).1.apply x hf)) =
          ι (scaledBisectionIndexEquiv b' (scaledBisectionIndexEquiv b X))
            ((scaledBisectionRep b' (scaledBisectionIndexEquiv b X)).1.apply
              ((scaledBisectionRep b X).1.apply x hf) hg) :=
        (scaledBisectionArrows ι hinj hdisj b').patch_embed (scaledBisectionIndexEquiv b X)
          ((scaledBisectionRep b X).1.apply x hf) hg
      refine (Finset.mem_filter.mp hy).2 ?_
      show (scaledBisectionArrows ι hinj hdisj (b' * b)).patch (ι X x) =
        (scaledBisectionArrows ι hinj hdisj b').patch
          ((scaledBisectionArrows ι hinj hdisj b).patch (ι X x))
      rw [hpatch X x hkx, e₁, e₂]
      exact congrArg (ι _) (heq.trans (trans_apply _ _ x hfg))
  have hcard : (Finset.univ.filter fun y : Y ↦
      (scaledBisectionArrows ι hinj hdisj (b' * b)).patch y ≠
        (scaledBisectionArrows ι hinj hdisj b').patch
          ((scaledBisectionArrows ι hinj hdisj b).patch y)).card ≤
      (scaledClusterEmbedding E ι hinj hdisj).uncovered.card +
        ∑ X, ((k X).1.disagreement ((scaledBisectionRep b X).1.trans
          (scaledBisectionRep b' (scaledBisectionIndexEquiv b X)).1)).card := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) _))
    exact Finset.sum_le_sum fun X _ ↦ Finset.card_image_le
  have hcast : ((Finset.univ.filter fun y : Y ↦
      (scaledBisectionArrows ι hinj hdisj (b' * b)).patch y ≠
        (scaledBisectionArrows ι hinj hdisj b').patch
          ((scaledBisectionArrows ι hinj hdisj b).patch y)).card : ℝ) ≤
      ((scaledClusterEmbedding E ι hinj hdisj).uncovered.card : ℝ) +
        ∑ X, (((k X).1.disagreement ((scaledBisectionRep b X).1.trans
          (scaledBisectionRep b' (scaledBisectionIndexEquiv b X)).1)).card : ℝ) := by
    exact_mod_cast hcard
  have hsum : ∑ X, (((k X).1.disagreement ((scaledBisectionRep b X).1.trans
      (scaledBisectionRep b' (scaledBisectionIndexEquiv b X)).1)).card : ℝ) ≤
      ∑ X, δ * (Fintype.card (E.model X) : ℝ) := Finset.sum_le_sum fun X _ ↦ hk X
  have htot : ∑ X, δ * (Fintype.card (E.model X) : ℝ) ≤ δ * Fintype.card Y :=
    (scaledClusterEmbedding E ι hinj hdisj).sum_mul_card_model_le hδ
  linarith

end Patch

/-! ### Counting on finite sets -/

section Counting

/-- A proportion times the size of the set is the number of points, also for the empty set. -/
theorem card_div_mul_card {X : Type*} [Fintype X] (s : Finset X) :
    (s.card : ℝ) / Fintype.card X * Fintype.card X = s.card := by
  rcases eq_or_ne (Fintype.card X : ℝ) 0 with h0 | h0
  · have h₁ : (s.card : ℝ) ≤ Fintype.card X := by exact_mod_cast Finset.card_le_univ s
    have h₂ : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    rw [h0] at h₁
    rw [h0, mul_zero]
    exact le_antisymm h₂ h₁
  · exact div_mul_cancel₀ _ h0

/-- Division by a natural number that may be zero. -/
theorem div_natCast_le {a c : ℝ} {N : ℕ} (hc : 0 ≤ c) (h : a ≤ c * N) : a / N ≤ c := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact hc
  · have hN : (0 : ℝ) < N := by exact_mod_cast h0
    rw [div_le_iff₀ hN]
    exact h

variable {X Y : FiniteModel}

/-- Extending two permutations by the identity does not change where they disagree. -/
theorem card_hammingDisagreement_viaEmbedding (e : X ↪ Y) (p q : Equiv.Perm X) :
    (hammingDisagreement (p.viaEmbedding e) (q.viaEmbedding e)).card =
      (hammingDisagreement p q).card := by
  have hmap : hammingDisagreement (p.viaEmbedding e) (q.viaEmbedding e) =
      (hammingDisagreement p q).map e := by
    ext y
    rw [mem_hammingDisagreement, Finset.mem_map]
    constructor
    · intro hy
      by_cases hr : y ∈ Set.range e
      · obtain ⟨x, rfl⟩ := hr
        refine ⟨x, (mem_hammingDisagreement _ _ _).mpr fun hx ↦ hy ?_, rfl⟩
        rw [Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply, hx]
      · refine absurd ?_ hy
        rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hr,
          Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hr]
    · rintro ⟨x, hx, rfl⟩ h
      rw [Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply] at h
      exact (mem_hammingDisagreement _ _ _).mp hx (e.injective h)
  rw [hmap, Finset.card_map]

/-- Extending two permutations by the identity does not increase their distance. -/
theorem hammingDistance_viaEmbedding_le (e : X ↪ Y) (p q : Equiv.Perm X) :
    hammingDistance Y (p.viaEmbedding e) (q.viaEmbedding e) ≤ hammingDistance X p q := by
  have hXY : (Fintype.card X : ℝ) ≤ Fintype.card Y := by
    exact_mod_cast Fintype.card_le_of_embedding e
  rw [hammingDistance, card_hammingDisagreement_viaEmbedding]
  refine div_natCast_le (hammingDistance_nonnegative X p q) ?_
  calc ((hammingDisagreement p q).card : ℝ)
      = hammingDistance X p q * Fintype.card X := (card_div_mul_card _).symm
    _ ≤ hammingDistance X p q * Fintype.card Y :=
        mul_le_mul_of_nonneg_left hXY (hammingDistance_nonnegative X p q)

/-- Let `θ` be a permutation of the larger set that extends `p` up to few errors.  Then `θ`
commutes with the extension of `q` as well as `p` commutes with `q`, up to the new points and
twice those errors. -/
theorem card_commutator_viaEmbedding_le (e : X ↪ Y) (θ : Equiv.Perm Y) (p q : Equiv.Perm X) :
    (hammingDisagreement (θ * q.viaEmbedding e) (q.viaEmbedding e * θ)).card ≤
      (Fintype.card Y - Fintype.card X) +
        2 * (Finset.univ.filter fun x : X ↦ θ (e x) ≠ e (p x)).card +
        (hammingDisagreement (p * q) (q * p)).card := by
  classical
  set S := Finset.univ.filter fun x : X ↦ θ (e x) ≠ e (p x)
  have hout : ∀ x, x ∉ S → θ (e x) = e (p x) := fun x hx ↦ by
    by_contra h
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hsub : hammingDisagreement (θ * q.viaEmbedding e) (q.viaEmbedding e * θ) ⊆
      (Finset.univ \ Finset.univ.map e) ∪
        ((S ∪ S.image q.symm) ∪ hammingDisagreement (p * q) (q * p)).map e := by
    intro y hy
    rw [Finset.mem_union]
    by_cases hr : y ∈ Finset.univ.map e
    · right
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hr
      refine Finset.mem_map_of_mem e ?_
      by_contra hx
      rw [Finset.mem_union, Finset.mem_union, not_or, not_or] at hx
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hx
      have h₂' : q x ∉ S := fun h ↦
        h₂ (Finset.mem_image.mpr ⟨q x, h, q.symm_apply_apply x⟩)
      have h₃' : p (q x) = q (p x) := by
        by_contra h
        exact h₃ ((mem_hammingDisagreement _ _ _).mpr h)
      apply (mem_hammingDisagreement _ _ _).mp hy
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.viaEmbedding_apply,
        hout _ h₂', hout _ h₁, Equiv.Perm.viaEmbedding_apply, h₃']
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩)
  have h₁ : (Finset.univ \ Finset.univ.map e).card = Fintype.card Y - Fintype.card X := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map, Finset.card_univ,
      Finset.card_univ]
  have h₂ := Finset.card_le_card hsub
  have h₃ := Finset.card_union_le (Finset.univ \ Finset.univ.map e)
    (((S ∪ S.image q.symm) ∪ hammingDisagreement (p * q) (q * p)).map e)
  rw [Finset.card_map] at h₃
  have h₄ := Finset.card_union_le (S ∪ S.image q.symm) (hammingDisagreement (p * q) (q * p))
  have h₅ := Finset.card_union_le S (S.image q.symm)
  have h₆ : (S.image q.symm).card ≤ S.card := Finset.card_image_le
  omega

/-- If `θ` extends `p` up to few errors and `v` is close to `p`, then `θ` extends `v` up to few
errors. -/
theorem card_extension_ne_le (e : X ↪ Y) (θ : Equiv.Perm Y) (p v : Equiv.Perm X) :
    (Finset.univ.filter fun x : X ↦ θ (e x) ≠ e (v x)).card ≤
      (Finset.univ.filter fun x : X ↦ θ (e x) ≠ e (p x)).card +
        (hammingDisagreement v p).card := by
  classical
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro x hx
  rw [Finset.mem_union]
  by_cases h : v x = p x
  · left
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← h]
    exact (Finset.mem_filter.mp hx).2
  · exact Or.inr ((mem_hammingDisagreement _ _ _).mpr h)

end Counting

/-! ### Larger finite sets -/

section Enlarge

variable {B : Type} [Group B]

/-- **A sofic approximation on slightly larger sets.**  The new points are fixed. -/
noncomputable def enlarge (A : SoficApproximation B) (M : ℕ → FiniteModel)
    (e : ∀ n, A.model n ↪ M n)
    (hM : Vanishing fun n ↦
      ((Fintype.card (M n) : ℝ) - Fintype.card (A.model n)) / Fintype.card (A.model n)) :
    SoficApproximation B where
  model := M
  map n b := (A.map n b).viaEmbedding (e n)
  card_tendsToInfinity m := by
    obtain ⟨N, hN⟩ := A.card_tendsToInfinity m
    exact ⟨N, fun n hn ↦ (hN n hn).trans (Fintype.card_le_of_embedding (e n))⟩
  asymptoticallyMultiplicative g h ε hε := by
    obtain ⟨N, hN⟩ := A.asymptoticallyMultiplicative g h ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmul : (A.map n g * A.map n h).viaEmbedding (e n) =
        (A.map n g).viaEmbedding (e n) * (A.map n h).viaEmbedding (e n) :=
      map_mul (Equiv.Perm.viaEmbeddingHom (e n)) (A.map n g) (A.map n h)
    show hammingDistance (M n) ((A.map n (g * h)).viaEmbedding (e n))
      ((A.map n g).viaEmbedding (e n) * (A.map n h).viaEmbedding (e n)) < ε
    rw [← hmul]
    exact (hammingDistance_viaEmbedding_le _ _ _).trans_lt (hN n hn)
  asymptoticallyFaithful g hg ε hε := by
    obtain ⟨N₁, hN₁⟩ := A.asymptoticallyFaithful g hg (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hM (ε / 2) (half_pos hε)
    obtain ⟨N₃, hN₃⟩ := A.card_tendsToInfinity 1
    refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
    have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn₂ : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn₃ : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hX : (0 : ℝ) < Fintype.card (A.model n) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hN₃ n hn₃)
    have hXY : (Fintype.card (A.model n) : ℝ) ≤ Fintype.card (M n) := by
      exact_mod_cast Fintype.card_le_of_embedding (e n)
    have hY : (0 : ℝ) < Fintype.card (M n) := hX.trans_le hXY
    have h₁ := hN₁ n hn₁
    rw [hammingDistance, lt_div_iff₀ hX] at h₁
    have h₂ : ((Fintype.card (M n) : ℝ) - Fintype.card (A.model n)) /
        Fintype.card (A.model n) < ε / 2 := lt_of_abs_lt (hN₂ n hn₂)
    rw [div_lt_iff₀ hX] at h₂
    have hone : (1 : Equiv.Perm (A.model n)).viaEmbedding (e n) = 1 :=
      map_one (Equiv.Perm.viaEmbeddingHom (e n))
    show 1 - ε < hammingDistance (M n) ((A.map n g).viaEmbedding (e n)) 1
    rw [← hone, hammingDistance, card_hammingDisagreement_viaEmbedding, lt_div_iff₀ hY]
    rcases le_or_gt ε 1 with hle | hgt
    · have h₃ := mul_le_mul_of_nonneg_left
        (show (Fintype.card (M n) : ℝ) ≤ (1 + ε / 2) * Fintype.card (A.model n) by linarith)
        (sub_nonneg.mpr hle)
      have h₄ := mul_nonneg (mul_nonneg hε.le hε.le) hX.le
      nlinarith
    · have h₃ : (1 - ε) * (Fintype.card (M n) : ℝ) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hY
      have h₄ : (0 : ℝ) ≤ ((hammingDisagreement (A.map n g) 1).card : ℝ) := Nat.cast_nonneg _
      linarith

end Enlarge

/-! ### Cluster frames -/

section Frame

variable {G : Type} [Group G] {A : SoficApproximation G} {K : Type} [Group K] {ι : K →* G}
  {R : RetainedComponents A K ι}

open Classical in
/-- The bisections of a cluster frame are finite in number at every index. -/
theorem finite_bis (F : ClusterFrame R) (n : ℕ) : Finite (F.Bis n) :=
  finite_clusterBisection (F.system n).clusterData

/-- The proportion of points where the patch of a product of bisections may differ from the
product of the patches. -/
noncomputable def mulError (F : ClusterFrame R) (n : ℕ) : ℝ :=
  ((F.embedding n).uncovered.card : ℝ) / Fintype.card (A.model n) +
    (F.threshold n / (18 * R.data.family.cheeger) + F.distance n)

theorem mulError_nonneg (F : ClusterFrame R) (n : ℕ) : 0 ≤ mulError F n := by
  have hc := R.data.family.cheeger_pos
  have h18 : (0 : ℝ) ≤ 18 * R.data.family.cheeger := by linarith
  exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (add_nonneg (div_nonneg (F.threshold_pos n).le h18) (F.distance_nonneg n))

/-- **The error of multiplication vanishes** when the threshold does. -/
theorem vanishing_mulError (F : ClusterFrame R) (hthr : Vanishing F.threshold) :
    Vanishing (mulError F) := by
  have h₁ : Vanishing fun n ↦
      ((F.embedding n).uncovered.card : ℝ) / Fintype.card (A.model n) := F.uncovered_negligible
  have h₂ : Vanishing fun n ↦ F.threshold n / (18 * R.data.family.cheeger) :=
    (hthr.const_mul (1 / (18 * R.data.family.cheeger))).congr fun n ↦ by ring
  exact h₁.add (h₂.add F.distance_vanishing)

open Classical in
/-- **Patched bisections of a cluster frame multiply up to `mulError`.** -/
theorem card_framePatch_mul_ne_le (F : ClusterFrame R) (n : ℕ) (b' b : F.Bis n) :
    ((Finset.univ.filter fun y : A.model n ↦
      F.patch n (b' * b) y ≠ F.patch n b' (F.patch n b y)).card : ℝ) ≤
        mulError F n * Fintype.card (A.model n) := by
  have hc := R.data.family.cheeger_pos
  have h18 : (0 : ℝ) ≤ 18 * R.data.family.cheeger := by linarith
  have hδ : 0 ≤ F.threshold n / (18 * R.data.family.cheeger) + F.distance n :=
    add_nonneg (div_nonneg (F.threshold_pos n).le h18) (F.distance_nonneg n)
  have hexp : ∀ X : F.Obj n,
      HasTaggedExpansionAtScale ((F.system n).act X) R.data.family.cheeger 1 := fun X ↦
    hasTaggedExpansionAtScale_of_cheeger ((restrictFrom R.data.family F.start).expands n X) hc
      le_rfl 1
  have h : ((Finset.univ.filter fun y : A.model n ↦
      F.patch n (b' * b) y ≠ F.patch n b' (F.patch n b y)).card : ℝ) ≤
      ((F.embedding n).uncovered.card : ℝ) +
        (F.threshold n / (18 * R.data.family.cheeger) + F.distance n) *
          Fintype.card (A.model n) :=
    card_patch_mul_ne_le (F.system n).clusterData (F.embedAt n) (F.embedAt_injective n)
      (F.embedAt_disjoint n) hδ
      (fun f g k hk ↦ card_disagreement_trans_le_of_near (F.system n) f.1 g.1 k.1
        ((mem_clusterCandidates _ _ _ _ _).mp f.2) ((mem_clusterCandidates _ _ _ _ _).mp g.2)
        ((mem_clusterCandidates _ _ _ _ _).mp k.2) hk hc (F.threshold_cheeger n) (hexp _)) b' b
  rw [mulError, add_mul, card_div_mul_card]
  exact h

/-- The generator defect of `v` is at most the commutation errors of `v` with the generators plus
the generator defect of any other sequence. -/
theorem generatorDefect_le (R : RetainedComponents A K ι) (v w : ∀ n, Equiv.Perm (A.model n))
    (n : ℕ) {r : ℝ} (h : ∀ s ∈ R.data.generators,
      hammingDistance (A.model n) (v n * A.map n (ι s)) (A.map n (ι s) * v n) ≤ r) :
    generatorDefect R v n ≤ R.data.generators.card * r + generatorDefect R w n := by
  have h₁ : ∑ s ∈ R.data.generators,
      hammingDistance (A.model n) (v n * A.map n (ι s)) (A.map n (ι s) * v n) ≤
        R.data.generators.card * r := by
    calc ∑ s ∈ R.data.generators,
          hammingDistance (A.model n) (v n * A.map n (ι s)) (A.map n (ι s) * v n)
        ≤ ∑ _s ∈ R.data.generators, r := Finset.sum_le_sum h
      _ = R.data.generators.card * r := by rw [Finset.sum_const, nsmul_eq_mul]
  have h₂ : 0 ≤ ∑ s ∈ R.data.generators,
      hammingDistance (A.model n) (w n * A.map n (ι s)) (A.map n (ι s) * w n) :=
    Finset.sum_nonneg fun _ _ ↦ hammingDistance_nonnegative _ _ _
  unfold generatorDefect
  linarith

end Frame

/-! ### The centralizer -/

section Centralizer

variable {B : Type} [Group B]

/-- A sequence that almost commutes with generators almost commutes with every element. -/
theorem almostCommutes_of_closure (A : SoficApproximation B) {v : ∀ n, Equiv.Perm (A.model n)}
    (S : Finset B) (hgen : Subgroup.closure (S : Set B) = ⊤)
    (hS : ∀ s ∈ S, A.AlmostCommutes v s) (b : B) : A.AlmostCommutes v b := by
  have hb : b ∈ Subgroup.closure (S : Set B) := by
    rw [hgen]
    exact Subgroup.mem_top b
  induction hb using Subgroup.closure_induction with
  | mem y hy => exact hS y (Finset.mem_coe.mp hy)
  | one => exact A.almostCommutes_one
  | mul y z _ _ hy hz => exact A.almostCommutes_mul hy hz
  | inv y _ hy => exact A.almostCommutes_inv hy

/-- **A cluster frame for a Kazhdan group and a prescribed error.**  The threshold vanishes, and
the prescribed commutation errors, together with the defects of the blocks, are small against
it. -/
theorem exists_clusterFrame_of_kazhdan [Countable B] [Infinite B]
    (hT : HasKazhdanPropertyT.{0, 0} B) (A : SoficApproximation B) (S : Finset B)
    (hone : 1 ∈ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set B) = ⊤)
    (ρ : ℕ → ℝ) (hρ0 : ∀ n, 0 ≤ ρ n) (hρ : Vanishing ρ) :
    ∃ (R : RetainedComponents A B (MonoidHom.id B)) (F : ClusterFrame R)
      (w : ∀ n, Equiv.Perm (A.model n)), R.data.generators = S ∧ Vanishing F.threshold ∧
        Vanishing fun n ↦
          (R.data.generators.card * ρ n + generatorDefect R w n) / F.threshold n := by
  have hid : Function.Injective (MonoidHom.id B) := fun _ _ h ↦ h
  obtain ⟨D⟩ := KunFixedDecomposition.expanderDecomposition hT S hone hsymm hgen
    (A.comap (MonoidHom.id B) hid)
  obtain ⟨enum, henum⟩ := exists_surjective_nat B
  let R : RetainedComponents A B (MonoidHom.id B) :=
    retainedOfDecomposition D hone hsymm hgen enum henum
  have hRS : R.data.generators = S := rfl
  obtain ⟨Q, κ, hQ, hQT, hκ⟩ := exists_kazhdanPair_retained hT R fun g hg ↦ hsymm g hg
  obtain ⟨w, hw1⟩ : ∃ w : ∀ n, Equiv.Perm (A.model n), ∀ n, w n = 1 :=
    ⟨fun _ ↦ 1, fun _ ↦ rfl⟩
  have hw : ∀ s ∈ R.data.generators, A.AlmostCommutes w (MonoidHom.id B s) := fun s _ ↦
    Vanishing.zero.congr fun n ↦ by
      show (0 : ℝ) = hammingDistance (A.model n) (w n * A.map n (MonoidHom.id B s))
        (A.map n (MonoidHom.id B s) * w n)
      rw [hw1 n, one_mul, mul_one, hammingDistance_self]
  obtain ⟨hw0, hwv⟩ := generatorDefect_vanishing R w hw
  obtain ⟨F, -, -, hthr, hdom⟩ := exists_clusterFrame R hQ hQT hκ 4 le_rfl
    (fun n ↦ R.data.generators.card * ρ n + generatorDefect R w n)
    (fun n ↦ add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hρ0 n)) (hw0 n))
    ((hρ.const_mul (R.data.generators.card : ℝ)).add hwv)
  exact ⟨R, F, w, hRS, hthr, hdom⟩

/-- **The centralizer of a Kazhdan group is given by finite permutation groups**, once finite
groups are flexibly stable with the constants `546` and `821`. -/
theorem nonempty_centralizerModel_of_stability
    (hstab : ∀ {H : Type} [Group H] [Finite H] {X : Type} [Fintype X] [DecidableEq X]
      (f : H → Equiv.Perm X) {D : ℝ},
      (∀ g h : H, ((Finset.univ.filter fun x ↦ f (g * h) x ≠ f g (f h x)).card : ℝ) ≤
        D * Fintype.card X) →
      ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (e : X ↪ Y) (θ : H →* Equiv.Perm Y),
        (Fintype.card Y : ℝ) ≤ (1 + 546 * D) * Fintype.card X ∧
        ∀ g : H, ((Finset.univ.filter fun x ↦ θ g (e x) ≠ e (f g x)).card : ℝ) ≤
          821 * D * Fintype.card X)
    [Countable B] [Infinite B]
    (hT : HasKazhdanPropertyT.{0, 0} B) (A : SoficApproximation B) (S : Finset B)
    (hone : 1 ∈ S) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set B) = ⊤)
    (ρ : ℕ → ℝ) (hρ0 : ∀ n, 0 ≤ ρ n) (hρ : Vanishing ρ) : Nonempty (CentralizerModel A S ρ) := by
  obtain ⟨R, F, w, hRS, hthr, hdom⟩ :=
    exists_clusterFrame_of_kazhdan hT A S hone hsymm hgen ρ hρ0 hρ
  have hD0 : ∀ n, 0 ≤ mulError F n := mulError_nonneg F
  have hD : Vanishing (mulError F) := vanishing_mulError F hthr
  have hstep : ∀ n, ∃ (M : FiniteModel) (e : A.model n ↪ M) (θ : F.Bis n →* Equiv.Perm M),
      (Fintype.card M : ℝ) ≤ (1 + 546 * mulError F n) * Fintype.card (A.model n) ∧
      ∀ g, ((Finset.univ.filter fun x : A.model n ↦ θ g (e x) ≠ e (F.patch n g x)).card : ℝ) ≤
        821 * mulError F n * Fintype.card (A.model n) := by
    intro n
    haveI := finite_bis F n
    obtain ⟨Y, i₁, i₂, e, θ, h₁, h₂⟩ := hstab (F.patch n) (card_framePatch_mul_ne_le F n)
    exact ⟨⟨Y, i₁, i₂⟩, e, θ, h₁, h₂⟩
  choose M e θ hcard hθ using hstep
  have hle : ∀ n, (Fintype.card (A.model n) : ℝ) ≤ Fintype.card (M n) := fun n ↦ by
    exact_mod_cast Fintype.card_le_of_embedding (e n)
  -- the enlargement is negligible
  have hclose : Vanishing fun n ↦
      ((Fintype.card (M n) : ℝ) - Fintype.card (A.model n)) / Fintype.card (A.model n) := by
    refine Vanishing.squeeze (fun n ↦ div_nonneg (sub_nonneg.mpr (hle n)) (Nat.cast_nonneg _))
      (fun n ↦ ?_) (hD.const_mul 546)
    refine div_natCast_le (mul_nonneg (by norm_num) (hD0 n)) ?_
    show (Fintype.card (M n) : ℝ) - Fintype.card (A.model n) ≤
      546 * mulError F n * Fintype.card (A.model n)
    have h := hcard n
    linarith
  -- at every index some bisection commutes worst with a given element
  have hworst : ∀ (b : B) (n : ℕ), ∃ β : F.Bis n, ∀ β' : F.Bis n,
      hammingDistance (A.model n) (F.patch n β' * A.map n b) (A.map n b * F.patch n β') ≤
        hammingDistance (A.model n) (F.patch n β * A.map n b) (A.map n b * F.patch n β) :=
    fun b n ↦ by
      haveI := finite_bis F n
      exact Finite.exists_max fun β : F.Bis n ↦
        hammingDistance (A.model n) (F.patch n β * A.map n b) (A.map n b * F.patch n β)
  refine ⟨{ A' := enlarge A M e hclose
            e := e
            𝒜 := fun n ↦ (θ n).range
            card_close := hclose
            map_e := fun n b x ↦ Equiv.Perm.viaEmbedding_apply (A.map n b) (e n) x
            commutes := ?_
            exhausts := ?_ }⟩
  · intro b ε hε
    choose β hβ using hworst b
    have hcomm : A.AlmostCommutes (fun n ↦ F.patch n (β n)) b :=
      almostCommutes_of_closure A R.data.generators R.data.generate
        (fun s hs ↦ F.almostCommutes_patch_generator hthr β ⟨s, hs⟩) b
    obtain ⟨N, hN⟩ := ((hD.const_mul 2188).add hcomm) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn a ha ↦ ?_⟩
    obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp ha
    show hammingDistance (M n) (θ n g * (A.map n b).viaEmbedding (e n))
      ((A.map n b).viaEmbedding (e n) * θ n g) ≤ ε
    have hsmall : 2188 * mulError F n + hammingDistance (A.model n)
        (F.patch n (β n) * A.map n b) (A.map n b * F.patch n (β n)) < ε :=
      lt_of_abs_lt (hN n hn)
    have hd0 := hammingDistance_nonnegative (A.model n) (F.patch n (β n) * A.map n b)
      (A.map n b * F.patch n (β n))
    refine le_trans ?_ hsmall.le
    have hc0 : 0 ≤ 2188 * mulError F n + hammingDistance (A.model n)
        (F.patch n (β n) * A.map n b) (A.map n b * F.patch n (β n)) :=
      add_nonneg (mul_nonneg (by norm_num) (hD0 n)) hd0
    rw [hammingDistance]
    refine div_natCast_le hc0 (le_trans ?_ (mul_le_mul_of_nonneg_left (hle n) hc0))
    have h₁ := card_commutator_viaEmbedding_le (e n) (θ n g) (F.patch n g) (A.map n b)
    have h₁' : ((hammingDisagreement (θ n g * (A.map n b).viaEmbedding (e n))
        ((A.map n b).viaEmbedding (e n) * θ n g)).card : ℝ) ≤
        ((Fintype.card (M n) : ℝ) - Fintype.card (A.model n)) +
          2 * ((Finset.univ.filter fun x : A.model n ↦
            θ n g (e n x) ≠ e n (F.patch n g x)).card : ℝ) +
          ((hammingDisagreement (F.patch n g * A.map n b) (A.map n b * F.patch n g)).card : ℝ) := by
      rw [← Nat.cast_sub (Fintype.card_le_of_embedding (e n))]
      exact_mod_cast h₁
    have h₂ : ((hammingDisagreement (F.patch n g * A.map n b)
        (A.map n b * F.patch n g)).card : ℝ) ≤
        hammingDistance (A.model n) (F.patch n (β n) * A.map n b)
          (A.map n b * F.patch n (β n)) * Fintype.card (A.model n) :=
      calc ((hammingDisagreement (F.patch n g * A.map n b)
            (A.map n b * F.patch n g)).card : ℝ)
          = hammingDistance (A.model n) (F.patch n g * A.map n b)
              (A.map n b * F.patch n g) * Fintype.card (A.model n) := (card_div_mul_card _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hβ n g) (Nat.cast_nonneg _)
    have h₃ := hcard n
    have h₄ := hθ n g
    linarith
  · intro v hv
    have hv' : ∀ n, ∀ s ∈ R.data.generators, hammingDistance (A.model n)
        (v n * A.map n (MonoidHom.id B s)) (A.map n (MonoidHom.id B s) * v n) ≤ ρ n :=
      fun n s hs ↦ hv n s (by rw [← hRS]; exact hs)
    have hv0 : ∀ n, 0 ≤ generatorDefect R v n := (generatorDefect_vanishing R v fun s hs ↦
      Vanishing.squeeze (fun n ↦ hammingDistance_nonnegative _ _ _) (fun n ↦ hv' n s hs) hρ).1
    have hdom' : Vanishing fun n ↦ generatorDefect R v n / F.threshold n :=
      Vanishing.squeeze (fun n ↦ div_nonneg (hv0 n) (F.threshold_pos n).le)
        (fun n ↦ div_le_div_of_nonneg_right (generatorDefect_le R v w n (hv' n))
          (F.threshold_pos n).le) hdom
    obtain ⟨a, ha⟩ := F.exists_bis_patch_close_of_retained hthr v hdom'
    refine ⟨fun n ↦ θ n (a n), fun n ↦ MonoidHom.mem_range.mpr ⟨a n, rfl⟩, ?_⟩
    refine Vanishing.squeeze (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun n ↦ ?_) ((hD.const_mul 821).add ha)
    have hd0 := hammingDistance_nonnegative (A.model n) (v n) (F.patch n (a n))
    refine div_natCast_le (add_nonneg (mul_nonneg (by norm_num) (hD0 n)) hd0) ?_
    show ((Finset.univ.filter fun x : A.model n ↦
        θ n (a n) (e n x) ≠ e n (v n x)).card : ℝ) ≤
      (821 * mulError F n + hammingDistance (A.model n) (v n) (F.patch n (a n))) *
        Fintype.card (A.model n)
    have h₁ : ((Finset.univ.filter fun x : A.model n ↦
        θ n (a n) (e n x) ≠ e n (v n x)).card : ℝ) ≤
        ((Finset.univ.filter fun x : A.model n ↦
          θ n (a n) (e n x) ≠ e n (F.patch n (a n) x)).card : ℝ) +
          ((hammingDisagreement (v n) (F.patch n (a n))).card : ℝ) := by
      exact_mod_cast card_extension_ne_le (e n) (θ n (a n)) (F.patch n (a n)) (v n)
    have h₂ : ((hammingDisagreement (v n) (F.patch n (a n))).card : ℝ) =
        hammingDistance (A.model n) (v n) (F.patch n (a n)) * Fintype.card (A.model n) :=
      (card_div_mul_card _).symm
    have h₃ := hθ n (a n)
    rw [add_mul]
    linarith

end Centralizer

end KerrLi
