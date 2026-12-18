import GroupApproximation
import GroupApproximation.Computability.MFRadicalComputer
import Audit.Scan
import Lean.Elab.Command

/-!
# Kernel audit of the headline theorems

`lake build` establishes that every module elaborates.  It does **not**
establish what the resulting proof terms depend on: an admitted proof
elaborates and contributes an admission axiom to the closure of anything that
uses it; compiler-backed decision shortcuts contribute `Lean.ofReduceBool`.

This file is run by CI with `lake env lean scripts/Audit.lean` after the build.
It fails, with a nonzero exit code, if either check below fails:

1. **Statement pinning.**  The `example`s restate the principal headline
   theorems verbatim.  The complete manuscript-mapped surface is pinned by
   `scripts/Signatures.lean` and `metadata/CLAIM_SIGNATURES.md`; if a mapped
   statement is weakened or gains a premise, that signature gate changes.
2. **Transitive axiom closure.**  Every declaration in the
   `GroupApproximation` namespace is traversed through the *kernel*
   environment, and the accumulated axiom set must be contained in the three
   axioms of classical Lean.  Admission axioms, `Lean.ofReduceBool`,
   `Lean.trustCompiler` and any hand-declared `axiom` are all rejected here.
-/

open Lean Elab Command
open Filter Set Topology
open scoped Topology

namespace GroupApproximation.Audit

universe u

/-! ## 1. Statement pinning -/

example : ∃ (G : Type) (_ : Group G), ¬ IsSofic G :=
  nonsofic_groups_exist

example : ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ ¬ IsSofic G :=
  exists_finitelyPresented_nonsofic_group

example :
    ∃ (E : Type) (_ : Group E), Countable E ∧ ¬ IsWeakMF E :=
  ChosenNonMFTheorem.exists_countable_not_isWeakMF

example :
    ∃ (E : Type) (_ : Group E),
      Group.IsFinitelyPresented E ∧ ¬ IsWeakMF E :=
  ChosenNonMFTheorem.exists_finitelyPresented_not_isWeakMF

example :
    Group.IsFinitelyPresented
        ChosenMarkedPresentation.MarkedGroup ∧
      ¬ IsOperatorMF ChosenMarkedPresentation.MarkedGroup :=
  ChosenNonMFTheorem.chosenFinitelyPresented_not_isOperatorMF

example :
    ¬ IsOperatorMF MarkedCompression.Explicit.theGroup :=
  ChosenNonMFTheorem.countableWitness_not_isOperatorMF

example :
    ∃ (E : Type) (_ : Group E),
      Group.IsFinitelyPresented E ∧ ¬ IsOperatorMF E :=
  ChosenNonMFTheorem.exists_finitelyPresented_not_isOperatorMF

example :
    ∃ (E : Type) (_ : Group E),
      Countable E ∧ Group.IsFinitelyPresented E ∧ ¬ IsOperatorMF E :=
  ChosenNonMFTheorem.exists_countable_finitelyPresented_not_isOperatorMF

example : SeededSelfAwareMFCompiler.HasMarkedMFSeed :=
  SeededSelfAwareMFCompiler.literal_hasMarkedMFSeed

example :
    Group.IsFinitelyPresented MFRadicalComputer.Carrier ∧
      ¬ IsOperatorMF MFRadicalComputer.Carrier ∧
      Computable MFRadicalComputer.controlRawWord ∧
      (∀ p, NormMFInvisible (MFRadicalComputer.word p)) ∧
      (∀ p, MFRadicalComputer.word p ∈
        ⁅normMFResidual MFRadicalComputer.Carrier,
          (⊤ : Subgroup MFRadicalComputer.Carrier)⁆) ∧
      (∀ p, MFRadicalComputer.word p = 1 ↔
        MFRadicalComputer.controlMachine.Halts p) ∧
      ¬ ComputablePred fun p : ℕ × ℕ => MFRadicalComputer.word p = 1 :=
  MFRadicalComputer.closed_package

example : ¬ (∀ (E : Type) [Group E] [Countable E], IsOperatorMF E) :=
  ChosenNonMFTheorem.not_every_countable_group_isOperatorMF

example : ¬ (∀ (E : Type) [Group E], IsOperatorMF E) :=
  ChosenNonMFTheorem.not_every_group_isOperatorMF

example :
    ¬ (∀ (E : Type) [Group E] [Group.IsFinitelyPresented E],
      IsOperatorMF E) :=
  ChosenNonMFTheorem.not_every_finitelyPresented_group_isOperatorMF

example : ¬ IsMixedApproximable SimultaneousStabilitySeed :=
  simultaneousStabilitySeed_not_isMixedApproximable

example (G : Type) [Group G] [Countable G] :
    IsPurelyPermutationField G → IsOperatorMF G :=
  IsPurelyPermutationField.isOperatorMF

example :
    FailsEveryStandardMFConvention LiteralNonMFPresentation.MarkedGroup :=
  LiteralNonMFEndpoint.literal_failsEveryStandardMFConvention

example (G : Type) [Group G] [Countable G] :
    IsOperatorMF G ↔ IsNormApproximable G 1 :=
  OperatorMFLocalNormalization.isOperatorMF_iff_isNormApproximable_one

example (k : ℕ) :
    IsClosed (MarkedGroupSpace.operatorMFLocus k) :=
  MarkedGroupSpace.isClosed_operatorMFLocus

example (k : ℕ) :
    IsOpen (MarkedGroupSpace.operatorMFLocus k)ᶜ :=
  MarkedGroupSpace.isOpen_compl_operatorMFLocus

example {k : ℕ} (M : MarkedGroupSpace k)
    (hM : ¬ IsOperatorMF M.Quotient) :
    ∃ R : ℕ, MarkedGroupSpace.cylinder M
      (MarkedGroupSpace.wordBall k R) ⊆
        (MarkedGroupSpace.operatorMFLocus k)ᶜ :=
  MarkedGroupSpace.exists_wordBall_cylinder_subset_compl_operatorMFLocus M hM

example {A : Type} [Ring A] [StarRing A]
    (D : ProperProjectionCompression A) :
    ∃ a b : A, b * a = 1 ∧ ¬ IsUnit a :=
  D.exists_leftInvertible_not_isUnit

example {A : Type} [Ring A] [StarRing A]
    (D : ProperProjectionCompression A) :
    ¬ IsDedekindFiniteMonoid A :=
  D.not_isDedekindFiniteMonoid

example (G : Type) [Group G] [Countable G] :
    IsOperatorMF G ↔ normMFResidual G = ⊥ :=
  isOperatorMF_iff_normMFResidual_eq_bot

example (G : Type) [Group G] [Countable G] :
    IsOperatorMF G ↔ coronaMFResidual G = ⊥ :=
  isOperatorMF_iff_coronaMFResidual_eq_bot

example (G H : Type) [Group G] [Group H] [Countable G] [Countable H]
    (f : G →* H) :
    (coronaMFResidual G).map f ≤ coronaMFResidual H :=
  map_coronaMFResidual_le f

example (Gamma E : Type) [Group Gamma] [Group E] [Countable E]
    (C : KazhdanCompressionCore Gamma E)
    (F : Subgroup E) [Finite F] [F.Normal] [Nontrivial F]
    (hF : F ≤ C.defectNormal) :
    ¬ IsOperatorMF E :=
  C.not_isOperatorMF_of_finiteNormal_le_defect F hF

example (Gamma E : Type) [Group Gamma] [Group E] [Countable E]
    (C : KazhdanCompressionCore Gamma E)
    (F : Subgroup E) [Finite F] [F.Normal]
    (hF : F ≤ C.defectNormal)
    (X : ℕ → FiniteModel) (hX : ∀ n, 0 < Fintype.card (X n))
    (rho : E →* NormMatrixCoronaUnitary X) :
    F ≤ rho.ker :=
  C.finiteNormal_le_normMatrixCoronaKernel F hF X hX rho

/-! ### The genuine C-star-corona target

These pins deliberately expand the opaque public target and the CDE predicate.
Pinning only their names would allow either definition to drift while every
downstream theorem continued to elaborate against the changed abbreviation. -/

noncomputable example (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)] :
    NormMatrixCStarCorona (fun n ↦ X n) =
      (BoundedMatrixSequence (fun n ↦ X n) ⧸
        nullMatrixSequenceIdeal (fun n ↦ X n) Filter.cofinite) :=
  rfl

noncomputable example (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)] :
    CompleteSpace (NormMatrixCStarCorona (fun n ↦ X n)) :=
  inferInstance

noncomputable example (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)] :
    NormedRing (NormMatrixCStarCorona (fun n ↦ X n)) :=
  inferInstance

noncomputable example (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)] :
    NormedAlgebra ℂ (NormMatrixCStarCorona (fun n ↦ X n)) :=
  inferInstance

noncomputable example (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)] :
    StarModule ℂ (NormMatrixCStarCorona (fun n ↦ X n)) :=
  inferInstance

noncomputable example (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)] :
    CStarRing (NormMatrixCStarCorona (fun n ↦ X n)) :=
  inferInstance

noncomputable example (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)] :
    CStarAlgebra (NormMatrixCStarCorona (fun n ↦ X n)) :=
  inferInstance

noncomputable example (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)] :
    NormMatrixCoronaUnitary X ≃*
      unitary (NormMatrixCStarCorona (fun n ↦ X n)) :=
  normMatrixCoronaUnitaryEquiv X

noncomputable example (X : ℕ → FiniteModel) [∀ n, Nonempty (X n)]
    (q : NormMatrixCoronaUnitary X) :
    normMatrixCoronaUnitaryEquiv X q =
      unitaryCoronaToCStarCoronaUnitary X q :=
  rfl

example (G : Type u) [Group G] [Countable G] :
    (∃ d : ℕ → ℕ, ∃ hd : ∀ n, 0 < d n,
      letI : ∀ n, Nonempty (naturalFiniteModel (d n)) := fun n ↦
        Fintype.card_pos_iff.mp (by simpa using hd n)
      StrictMono d ∧
        ∃ rho : G →* unitary (NormMatrixCStarCorona
          (fun n ↦ naturalFiniteModel (d n))), Function.Injective rho) ↔
      IsOperatorMF G := by
  simpa only [IsCDEOperatorMF] using isCDEOperatorMF_iff_isOperatorMF G

example {Gamma E : Type} [Group Gamma] [Group E] [Countable E]
    (C : KazhdanCompressionCore Gamma E)
    (F : Subgroup E) [Finite F] [F.Normal]
    (hF : F ≤ C.defectNormal)
    (X : ℕ → FiniteModel) (hX : ∀ n, 0 < Fintype.card (X n)) :
    let hne : ∀ n, Nonempty (X n) :=
      fun n ↦ Fintype.card_pos_iff.mp (hX n)
    letI := hne
    ∀ rho : E →* unitary (NormMatrixCStarCorona (fun n ↦ X n)),
      F ≤ rho.ker := by
  dsimp only
  intro rho
  exact C.finiteNormal_le_normMatrixCStarCoronaKernel F hF X hX rho

example (G : Type) [Group G] [Countable G] :
    IsSofic G ↔ AdmitsEssentiallyFreeNearAction G :=
  isSofic_iff_admitsEssentiallyFreeNearAction G

example :
    ∃ (G : Type) (_ : Group G),
      Countable G ∧ ¬ AdmitsEssentiallyFreeNearAction G :=
  countable_group_without_essentiallyFreeNearAction_exists

example : ¬ IsSofic UniversalRankFour.Ambient :=
  universalLeavittEL4_not_isSofic

example : ¬ IsSofic UniversalRankFour.Core :=
  universalLeavittEL3_not_isSofic

example : ¬ IsSofic UniversalLeavittUnits :=
  universalLeavittUnits_not_isSofic

example (m : ℕ) : ¬ IsSofic (UniversalLeavittGL m) :=
  universalLeavittGL_not_isSofic m

example (k : Type) [Field k] [Finite k] :
    ¬ IsSofic (BinaryLeavittUnits k) :=
  binaryLeavittUnits_not_isSofic k

example (k : Type) [Field k] [Finite k] (m : ℕ) :
    ¬ IsSofic (BinaryLeavittGL k m) :=
  binaryLeavittGL_not_isSofic k m

example : ¬ IsLEF ↥ThompsonV.thompsonV :=
  BinaryLeavitt.thompsonV_not_isLEF

example (m : ℕ) (hm : 1 ≤ m) :
    Group.FG (UniversalLeavittEL m) ∧
      Infinite (UniversalLeavittEL m) ∧
      HasKazhdanPropertyT.{0, 0} (UniversalLeavittEL m) ∧
      ¬ IsSofic (UniversalLeavittEL m) :=
  universalLeavitt_profile m hm

example (n : ℕ) (hn : 2 ≤ n) :
    HasTTmodT.{0, 0}
      (elementaryGroup (Fin n)
        (BinaryLeavitt.BinaryLeavittAlgebra (ZMod 2))) :=
  PropertyTTPaper.binaryLeavitt_elementaryGroup_hasTTmodT n hn

example : HasTTmodT.{0, 0}
    (BinaryLeavitt.BinaryLeavittAlgebra (ZMod 2))ˣ :=
  PropertyTTPaper.binaryLeavittUnits_hasTTmodT

noncomputable example (n : ℕ) (hn : 2 ≤ n) :
    elementaryGroup (Fin n)
        (BinaryLeavitt.BinaryLeavittAlgebra (ZMod 2)) ≃*
      (BinaryLeavitt.BinaryLeavittAlgebra (ZMod 2))ˣ :=
  PropertyTTPaper.binaryLeavitt_elementaryEquivUnits n hn

example {R : Type} [Ring R] [Nontrivial R]
    (X : Type) [Fintype X]
    (f : FreeAlgebra (ZMod 2) X →+* R) (hf : Function.Surjective f)
    (L : LeavittFamily R)
    (hdiv : HasSingleSandwichDivision R)
    (hdiag : HasElementaryDiagonalClass R)
    (n : ℕ) (hn : 2 ≤ n) :
    HasTTmodT.{0, 0} (elementaryGroup (Fin n) R) :=
  FiniteTypeLeavittTT.elementaryGroup_hasTTmodT
    X f hf L hdiv hdiag n hn

example (k : Type) [Field k] [Finite k]
    (m : ℕ) (hm : 1 ≤ m) :
    Group.FG (BinaryLeavittEL k m) ∧
      Infinite (BinaryLeavittEL k m) ∧
      HasKazhdanPropertyT.{0, 0} (BinaryLeavittEL k m) ∧
      ¬ IsSofic (BinaryLeavittEL k m) :=
  binaryLeavitt_finiteField_profile k m hm

example :
    Group.FG UniversalRankFour.Ambient ∧
      Infinite UniversalRankFour.Ambient ∧
      HasKazhdanPropertyT.{0, 0} UniversalRankFour.Ambient ∧
      ¬ IsSofic UniversalRankFour.Ambient :=
  ambient_profile

example :
    Countable UniversalRankFour.Ambient ∧
      Group.FG UniversalRankFour.Ambient ∧
      Infinite UniversalRankFour.Ambient ∧
      HasKazhdanPropertyT.{0, 0} UniversalRankFour.Ambient ∧
      ¬ IsSofic UniversalRankFour.Ambient :=
  ambient_full_profile

example :
    ∃ (H : Type) (_ : Group H),
      Infinite H ∧ Group.IsFinitelyPresented H ∧ ¬ IsSofic H ∧
        ∃ π : H →* UniversalRankFour.Ambient,
          Function.Surjective π :=
  exists_infinite_finitelyPresented_nonsofic_ambient_cover

/-- The positive control, pinned here so that it cannot be deleted while the
negative results remain.  Every other occurrence of `IsSofic` in the library is
a hypothesis to refute or a conclusion under a `¬`; if no group is ever
exhibited satisfying it, `¬ IsSofic G` is equally consistent with the
definition being unsatisfiable, and a kernel-clean proof of it would be worth
nothing.  See `GroupApproximation/SoficPositiveControl.lean`. -/
example (G : Type) [Group G] [Fintype G] [DecidableEq G] : IsSofic G :=
  isSofic_of_fintype G

example (G : Type) [Group G] [Finite G] : IsSofic G :=
  isSofic_of_finite G

example : IsSofic (Multiplicative ℤ) :=
  isSofic_multiplicative_int

example (G : Type) [Group G] :
    IsSofic G ↔ IsSoficProductRestricted G :=
  isSofic_iff_productRestricted G

example (G : Type) [Group G] [Finite G] : IsLEF G :=
  isLEF_of_finite G

example : IsLEF (Multiplicative ℤ) :=
  isLEF_multiplicative_int

example (G : Type) [Group G] [Finite G] : IsTextbookLEF G :=
  isTextbookLEF_of_finite G

example : IsTextbookLEF (Multiplicative ℤ) :=
  isTextbookLEF_multiplicative_int

example (G : Type) [Group G] : IsLEF G ↔ IsTextbookLEF G :=
  isLEF_iff_textbook G

example {H : Type} [Group H] [Finite H]
    (f : FreeGroup (Fin 2) →* H)
    (h₁ : f ThompsonFObstruction.relator₁ = 1)
    (h₂ : f ThompsonFObstruction.relator₂ = 1) :
    f ThompsonFObstruction.generatorCommutator = 1 :=
  ThompsonFObstruction.finite_image_generatorCommutator_eq_one f h₁ h₂

/-! ### The exact manuscript endpoints

One pin per printed headline statement of `Endpoint/ManuscriptStatements`,
restated verbatim so that a weakening stops typechecking here. -/

open Manuscript

example :
    (∀ m : ℕ, 1 ≤ m →
      Group.FG (UniversalLeavittEL m) ∧
        Infinite (UniversalLeavittEL m) ∧
        HasKazhdanPropertyT.{0, 0} (UniversalLeavittEL m) ∧
        ¬ IsSofic (UniversalLeavittEL m)) ∧
      ¬ IsSofic UniversalRankFour.Ambient ∧
      CountableNonsoficGroupExists :=
  theoremA_exact

example :
    ∃ (G : Type) (_ : Group G), Countable G ∧ ¬ IsSofic G :=
  countable_nonsofic_groups_exist

example (k : Type) [Field k] [Finite k] :
    ManuscriptProfile (BinaryLeavittUnits k) ∧
      (∀ (r : ℕ), 1 ≤ r → ∀ (C : BinaryPrefixCode (Fin r))
          (hC : (BinaryLeavitt.family k).IsComplete C)
          (M : BinaryLeavittGLRank k r),
          ((theoremB_Theta k C hC M : BinaryLeavittUnits k) :
              BinaryLeavitt.BinaryLeavittAlgebra k) =
            ∑ i, ∑ j, (BinaryLeavitt.family k).wordS (C.word i) *
              (M : Matrix (Fin r) (Fin r) (BinaryLeavitt.BinaryLeavittAlgebra k)) i j *
              (BinaryLeavitt.family k).wordT (C.word j)) ∧
      (∀ r : ℕ, 2 ≤ r → BinaryLeavittELRank k r = ⊤) ∧
      (∀ r : ℕ, 1 ≤ r → ManuscriptProfile (BinaryLeavittGLRank k r)) ∧
      (∀ r : ℕ, 2 ≤ r → ManuscriptProfile ↥(BinaryLeavittELRank k r)) :=
  theoremB_exact k

example (k : Type) [Field k] [Finite k] :
    ∃ (H : Type) (_ : Group H) (π : H →* BinaryLeavittUnits k),
      Function.Surjective π ∧ Infinite H ∧ Group.IsFinitelyPresented H ∧
        HasKazhdanPropertyT.{0, 0} H ∧ ¬ IsSofic H :=
  theoremC_exact k

example (k : Type) [Field k] [Finite k] :
    ∃ (H : Type) (_ : Group H),
      Infinite H ∧ Group.IsFinitelyPresented H ∧
        HasKazhdanPropertyT.{0, 0} H ∧ ¬ IsSofic H ∧
        (∃ π : H →* BinaryLeavittUnits k, Function.Surjective π) ∧
        (∀ m : ℕ, ∃ π : H →* BinaryLeavittGL k m, Function.Surjective π) ∧
        (∀ m : ℕ, 1 ≤ m →
          ∃ π : H →* BinaryLeavittEL k m, Function.Surjective π) :=
  theoremC_covers_theoremB_groups k

example {G : Type} [Group G]
    (Γ J : Subgroup G) (Q : Finset G) (q₀ : G)
    (hTG : HasKazhdanPropertyT.{0, 0} G)
    (hTΓ : HasKazhdanPropertyT.{0, 0} ↥Γ)
    (hΓinf : Infinite ↥Γ) (hJfg : Group.FG ↥J)
    (hJΓ : J ≤ Γ)
    (hgen : Subgroup.closure ((Γ : Set G) ∪ (Q : Set G)) = ⊤)
    (hcompress : ∀ q ∈ Q, ∀ g ∈ Γ, q * g * q⁻¹ ∈ Γ)
    (hq₀ : q₀ ∈ Q)
    (hcent : ∀ x ∈ conjSubgroup q₀ Γ, ∀ y ∈ J, x * y = y * x)
    (hdisj : conjSubgroup q₀ Γ ⊓ J = ⊥)
    (hS : IsSofic G) : IsLEF ↥J :=
  theoremD_subgroups Γ J Q q₀ hTG hTΓ hΓinf hJfg hJΓ hgen hcompress
    hq₀ hcent hdisj hS

example (k A : Type) [Field k] [Finite k] [Ring A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] (L : LeavittFamily A)
    (m : ℕ) (hm : 0 < m) (hm2 : 2 ≤ m)
    (hu : GeneralScheme.uUnit L (m := m) ∈ elementaryGroup (Fin (m + 1)) A)
    (hz : GeneralScheme.zUnit L hm ∈ elementaryGroup (Fin (m + 1)) A) :
    ManuscriptProfile ↥(elementaryGroup (Fin (m + 1)) A) :=
  cor_fgring_printed k A L m hm hm2 hu hz

example (k : Type) [Field k] : Subsingleton (BinaryLeavittWhiteheadK1 k) :=
  binaryLeavittWhiteheadK1_subsingleton k

example (c : ℝ) (hc : 0 < c) :
    ∃ m : ℕ, 4 ≤ m ∧ (KunSpectral.switched m).HasCheegerLowerBound 1 ∧
      ¬ KunSpectral.IsBipartite (KunSpectral.switched m) ∧
      KunSpectral.rayleigh (KunSpectral.switched m) (KunSpectral.testVector m)
        < -1 + c :=
  KunSpectral.no_uniform_spectral_gap c hc

/-! ## 2. Transitive axiom closure -/

/-- The axioms of classical Lean, which Mathlib itself uses.  Nothing else is
permitted anywhere in this development.

`lcProof` is deliberately absent: it is the compiler's erased-proof placeholder
and reaches a kernel closure through `partial def` and friends.  This library
has none, so if it ever appears the right response is to find out which
declaration introduced it, not to widen this list. -/
def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Named propositions that transcribe theorems of the literature which this
repository does not prove.  Under the same custody as `allowedAxioms`: the
list lives in the lint, so the corpus cannot untag its own citations.

Any user-written declaration on the trust surface that takes one of these --
or anything that unfolds to mention one -- as a premise, or embeds one in its
conclusion other than by proving it, is a LITERATURE_INPUT finding and fails
the audit.  The kernel cannot make this distinction: such an implication is
genuinely proved, and its axiom report is clean.  The point of the gate is
that a conditional result must not LIVE on the trust surface, however honest
its type: delete it, or prove its antecedent in the corpus and remove that
antecedent from the public statement.

The roster is empty: literature-transcription premises are not permitted in
the corpus.  Keep this mechanism in place so adding one cannot silently turn
an external theorem into a conditional trust-surface result. -/
def literatureInputNames : List Name := []

/-- The public results.  Their individual closures are reported separately so
that a CI log records exactly what each headline theorem rests on. -/
def headlineTheorems : List Name :=
  [``nonsofic_groups_exist,
   ``countable_nonsofic_groups_exist,
   ``isSofic_iff_admitsEssentiallyFreeNearAction,
   ``universalLeavittEL4_not_admitsEssentiallyFreeNearAction,
   ``countable_group_without_essentiallyFreeNearAction_exists,
   ``exists_finitelyPresented_nonsofic_group,
   ``exists_infinite_finitelyPresented_nonsofic_ambient_cover,
   ``ChosenNonMFTheorem.mark_normMFInvisible,
   ``ChosenNonMFTheorem.chosenFinitelyPresented_not_isWeakMF,
   ``ChosenNonMFTheorem.exists_countable_not_isWeakMF,
   ``ChosenNonMFTheorem.exists_finitelyPresented_not_isWeakMF,
   ``ChosenNonMFTheorem.chosenFinitelyPresented_not_isOperatorMF,
   ``ChosenNonMFTheorem.exists_finitelyPresented_not_isOperatorMF,
   ``ChosenNonMFTheorem.exists_countable_finitelyPresented_not_isOperatorMF,
   ``ChosenNonMFTheorem.not_every_countable_group_isOperatorMF,
   ``ChosenNonMFTheorem.not_every_group_isOperatorMF,
   ``ChosenNonMFTheorem.not_every_finitelyPresented_group_isOperatorMF,
   ``SeededSelfAwareMFCompiler.literal_hasMarkedMFSeed,
   ``MFRadicalComputer.closed_package,
   ``MFRadicalComputer.promised_word_problem_not_computable,
   ``ChosenMarkedPresentation.chosenFinitelyPresented_markedPackage,
   ``ChosenNonMFEndpoint.chosenFinitelyPresented_inclusionPackage,
   ``KazhdanCompressionCore.manuscriptCentralSignCriterion,
   ``LiteralP13HodgeCertificate.cleanP13Certificate,
   ``LiteralP13HodgeCertificate.p13_hodge_gap,
   ``LiteralP13HodgeCertificate.p13_generatorLaplacian_quadratic_gap,
   ``LiteralP13HodgeCertificate.manuscriptP13PropertyT,
   ``LiteralBaseP13PropertyTBridge.manuscriptBaseHasKazhdanPropertyT,
   ``LiteralNonMFEndpoint.mark_eq_compressionDefect_sq,
   ``LiteralNonMFEndpoint.kazhdanPinning,
   ``LiteralNonMFEndpoint.literal_mark_mem_manuscriptCoronaMFResidual,
   ``LiteralNonMFEndpoint.cliffordSign_blackHole,
   ``LiteralNonMFEndpoint.literal_failsEveryStandardMFConvention,
   ``LiteralNonMFEndpoint.literal_maximalGroupCStar_not_hasMFEmbedding,
   ``LiteralNonMFEndpoint.literal_maximalGroupCStar_not_isMFAlgebra,
   ``LiteralNonMFEndpoint.literal_reducedGroupCStar_not_hasMFEmbedding,
   ``LiteralNonMFEndpoint.literal_reducedGroupCStar_not_isMFAlgebra,
   ``LiteralNonMFEndpoint.manuscriptTheoremA,
   ``LiteralTheoremAPackage.manuscriptTheoremA_package,
   ``SimpleSoficEnvelopeUnconditional.manuscript_simpleSoficEnvelope,
   ``LiteralSixGenerator.literal_sixGenerated_finitelyPresented_nonMF,
   ``LiteralMarkedCylinder.literal_nonempty_clopen_nonMF_cylinder,
   ``LiteralWitnessConsequences.literalWitness_locallyFiniteKernel_nonMF,
   ``NonMFImpact.witness_reducedGroupCStar_stablyFinite_nonMF,
   ``NonMFImpact.affineBase_residuallyFinite_sofic_MF,
   ``NonMFImpact.scalingFamily_finitelyPresented_nonMF,
   ``NonMFImpact.cyclicBase_exactModel_obstruction,
   ``OperatorMFQuotientNonclosure.operatorMF_not_closed_under_this_quotient,
   ``LiteralUniformObstruction.literal_uniform_operatorNorm_obstruction,
   ``NonMFImpact.finiteNormal_obstruction_is_trivial_in_torsionFree_groups,
   ``NonMFImpact.sofic_nonMF_is_hyperlinear_nonMF,
   ``ManuscriptExactWrappers.manuscriptRadicalPortability,
   -- The collapse family.  These back printed theorems, so they belong on
   -- the roster the independent kernel re-check takes as roots; the
   -- namespace-wide axiom sweep below reaches them either way.
   ``ManuscriptExactWrappers.manuscriptInvolutiveCollapse,
   ``ManuscriptExactWrappers.manuscriptNormalKazhdanObstruction,
   ``ManuscriptExactWrappers.manuscriptAbstractNormalKazhdanObstruction,
   ``ManuscriptExactWrappers.manuscriptDefectSaturation,
   ``KazhdanCliffordConstruction.kazhdanCliffordConstruction,
   ``LiteralNonMFEndpoint.manuscriptTheoremD,
   ``LiteralBaseP13Replay.yFromUZXY_eq,
   ``LiteralBaseP13Replay.closure_Z_XY_eq_top,
   ``ExactHodgeCertificate.Certificate.hodge_gap,
   ``ExactHodgeCertificate.Certificate.isKazhdanPair,
   ``ExactHodgeCertificate.Certificate.hasKazhdanPropertyT,
   ``LiteralBaseP13RotationQuotient.p13GeneratorToRotation_kills,
   ``LiteralBaseP13RotationQuotient.p13ToRotation_surjective,
   ``KazhdanCompressionCore.finiteNormal_le_normMFResidual,
   ``KazhdanCompressionCore.finiteNormal_le_coronaMFResidual,
   ``KazhdanCompressionCore.finiteNormal_le_normMatrixCoronaKernel,
   ``normMatrixCStarCoronaQuotient,
   ``normMatrixCStarCoronaMk_eq_zero_iff,
   ``normMatrixCStarCoronaMk_surjective,
   ``normMatrixCStarCoronaCStarAlgebra,
   ``maximalGroupCStarUnitaryHom_injective,
   ``maximalGroupCStar_existsUnique_lift,
   ``maximalGroupCStar_not_hasMFEmbedding_of_not_isOperatorMF,
   ``maximalGroupCStar_not_isMFAlgebra_of_not_isOperatorMF,
   ``normMatrixCoronaUnitaryEquiv,
   ``unitaryCoronaToCStarCoronaUnitary_injective,
   ``unitaryCoronaToCStarCoronaUnitary_surjective,
   ``isCDEOperatorMF_iff_isOperatorMF,
   ``KazhdanCompressionCore.finiteNormal_le_normMatrixCStarCoronaKernel,
   ``KazhdanCompressionCore.not_isOperatorMF_of_finiteNormal_le_defect,
   ``isOperatorMF_iff_normMFResidual_eq_bot,
   ``coronaMFResidual_eq_normMFResidual,
   ``map_coronaMFResidual_le,
   ``isOperatorMF_iff_coronaMFResidual_eq_bot,
   ``normMFQuotient_isOperatorMF,
   ``coronaMFQuotient_isOperatorMF,
   ``exists_normMatrixCoronaRepresentation_ker_eq_normMFResidual,
   ``exists_normMatrixCoronaRepresentation_ker_eq_coronaMFResidual,
   ``existsUnique_normMFQuotient_factorization_to_isOperatorMF,
   ``existsUnique_coronaMFQuotient_factorization_to_isOperatorMF,
   ``isOperatorMF_of_residuallyFinite,
   ``IsOperatorMF.subgroup,
   ``OperatorNormAmplification.exists_tensorPower_pair_far,
   ``OperatorMFLocalNormalization.isOperatorMF_iff_isNormApproximable_one,
   ``MarkedGroupSpace.exists_wordBall_cylinder_subset_compl_operatorMFLocus,
   ``MarkedGroupSpace.isClosed_operatorMFLocus,
   ``MarkedGroupSpace.isOpen_compl_operatorMFLocus,
   ``MarkedGroupSpace.isOperatorMF_of_tendsto,
   ``not_injective_of_coronaMFInvisible,
   ``KazhdanCompressionCore.finiteNormal_uniform_invisibility,
   ``KazhdanCompressionCore.finiteNormal_uniform_invisibility_positiveModel,
   ``KazhdanCompressionCore.normalKazhdan_le_coronaMFResidual,
   ``FaithfulTracialState.matrix_mul_star_eq_one_of_star_mul_eq_one,
   ``ProperProjectionCompression.star_isometry_mul_eq_one_and_reverse_ne,
   ``ProperProjectionCompression.exists_leftInvertible_not_isUnit,
   ``ProperProjectionCompression.not_isDedekindFiniteMonoid,
   ``ProperProjectionCompression.not_isStablyFiniteRing,
   ``ProperProjectionCompression.no_faithfulTracialState,
   ``universalLeavittEL4_not_isSofic,
   ``universalLeavittEL3_not_isSofic,
   ``universalLeavittUnits_not_isSofic,
   ``universalLeavittGL_not_isSofic,
   ``binaryLeavittUnits_not_isSofic,
   ``binaryLeavittGL_not_isSofic,
   ``BinaryLeavitt.thompsonV_not_isLEF,
   ``universalLeavitt_profile,
   ``binaryLeavitt_finiteField_profile,
   ``ambient_profile,
   ``ambient_full_profile,
   ``Manuscript.theoremA_exact,
   ``Manuscript.theoremB_exact,
   ``Manuscript.theoremC_exact,
   ``Manuscript.theoremC_covers_theoremB_groups,
   ``Manuscript.theoremD_subgroups,
   ``Manuscript.cor_fgring_printed,
   ``Manuscript.cor_fgring_exact,
   ``Manuscript.cor_fgring_countableFree,
   ``binaryLeavittWhiteheadK1_subsingleton,
   ``KunSpectral.no_uniform_spectral_gap,
   -- The undecidability endpoints.  The namespace sweep below already refuses a
   -- disallowed axiom in any of these, so adding them buys no new *safety*; what
   -- it buys is the per-theorem `logInfo` line above, which is the only place a
   -- CI log states what an individual endpoint rests on.  These six carry the
   -- claim that they are unconditional, and a bulk "no disallowed axioms" over
   -- the namespace is not that claim: it would read the same if one of them
   -- rested on an admission that some *other* declaration also carried.  The
   -- reported closure is the machine's form of the sentence each of them makes.
   ``Computability.not_computablePred_wordProblemPred,
   ``Computability.operatorMF_recognition_not_computable,
   ``WordProblemRE.rePred_wordProblemPred,
   ``WordProblemRE.not_rePred_compl_wordProblemPred,
   ``WordProblemRE.operatorMF_negative_side_not_re,
   -- `NONMF is not r.e.` and MF-undecidability, restated at
   -- `IsOperatorMF (Carrier c)` and as the nonexistence of a decider and of an
   -- enumerator.  Same closure as the two rows above by construction; the rows
   -- exist so the CI log states it of the sentences the manuscript prints.
   ``MFRecognitionImpossible.mf_recognition_not_computable,
   ``MFRecognitionImpossible.no_mf_decider,
   ``MFRecognitionImpossible.nonMF_presentations_not_re,
   ``MFRecognitionImpossible.no_nonMF_enumerator,
   ``MFRecognitionImpossible.no_total_nonMF_enumerator,
   ``MFRecognitionImpossible.no_nonMF_certificate_system,
   ``MFRecognitionImpossible.exists_manyOne_reduction_wordProblem_to_operatorMF,
   ``MFRecognitionImpossible.exists_halting_reduction_to_operatorMF,
   ``MFRecognitionImpossible.mf_recognition_impossible,
   ``MFMicrostate.microstateNormalForm,
   ``MFRecognitionImpossible.torsionFreeMF_recognition_not_computable,
   ``MFRecognitionImpossible.torsionFreeMF_negative_side_not_re,
   ``CliffordBSAmenableMF.manuscriptSharpnessOfKazhdanHypothesis,
   -- The two analytic engines' own summits.  Both were already inside the
   -- namespace sweep and the nanoda closure via their consumers; these rows
   -- add the per-theorem log line that states what each engine itself rests
   -- on, rather than what its consumer rests on.
   ``QuestionTwoReduction.not_isOperatorMF_of_nontrivial_normal_kazhdan_defect,
   ``FiniteOrderRankMass.activeCore_reblocking_dimension_and_hsGap,
   ``FiniteOrderNormalGenerator.finiteOrder_normalGenerator_mem_normMFResidual_iff_mem_opToHSShadowResidual,
   ``simple_torsion_isOperatorMF_iff_hasFaithfulOpToHSAsymptoticModel,
   ``simple_torsion_MF_or_all_corona_homs_trivial,
   ``MFCamouflage.Hotel.actualCoronaMFClosure_eq_comap,
   ``MFCamouflage.Hotel.cyclic_quotient_isOperatorMF_iff_defect_mem,
   ``PropertyTFreeMFCollapse.stable_compression_criterion,
   ``InvolutionCollapseEndpoint.no_marked_model,
   ``InvolutionCollapseEndpoint.involutiveCollapseDefect_le_actualCoronaMFResidual,
   -- The MF-radical paper package.  One row per numbered statement of
   -- `Manuscript/MFRadicals`, so the paper-facing roster carries the same
   -- surface as `Endpoint/MFRadicalPaperAudit` rather than a subset of it.
   ``Manuscript.MFRadicals.manuscriptUniversalMFQuotient,
   ``Manuscript.MFRadicals.manuscriptMFIffRadicalTrivial,
   ``Manuscript.MFRadicals.manuscriptSemanticClosure,
   ``Manuscript.MFRadicals.manuscriptSoundSaturation,
   ``Manuscript.MFRadicals.manuscriptCompressionCollapse,
   ``Manuscript.MFRadicals.manuscriptExplicitSeed,
   ``Manuscript.MFRadicals.manuscriptTheoremA,
   ``Manuscript.MFRadicals.manuscriptTheoremB,
   ``Manuscript.MFRadicals.manuscriptTheoremC,
   ``Manuscript.MFRadicals.manuscriptFinitePerfectLampFamily,
   ``Manuscript.MFRadicals.manuscriptTheoremD,
   ``Manuscript.MFRadicals.manuscriptAlternatingFamilyExactRadicals,
   ``Manuscript.MFRadicals.manuscriptAlternatingFamilySameVisibleQuotient,
   ``Manuscript.MFRadicals.manuscriptAlternatingFamilyNoncommensurable,
   ``Manuscript.MFRadicals.manuscriptAlternatingFamilyBohrColumn,
   ``Manuscript.MFRadicals.manuscriptAlternatingFamilyTargetEquivalence,
   ``Manuscript.MFRadicals.manuscriptFinitePerfectLampFiveRadicals,
   ``Manuscript.MFRadicals.manuscriptMFRadicalPaperSuite,
   -- The Hilbert-hotel full-radical results.  These were audited only in the
   -- lightweight chosen-witness file; the paper advertises them, so they
   -- belong on the paper-facing roster too.
   ``HilbertHotel.Cover.not_isOperatorMF_model,
   ``HilbertHotel.CoverBlock.exists_finitelyPresented_kazhdan_full_mf_radical,
   -- The exact-radical implementation endpoints behind Theorem C.  These take
   -- their construction data as inputs, so they are headline rows only; the
   -- closed forms are the `Manuscript.MFRadicals` rows above.
   ``PerfectLampRadical.lampRange_le_actualCoronaMFResidual,
   ``PerfectLampRadical.actualCoronaMFResidual_eq_lampRange,
   ``AlternatingLampFamily.four_radicals_eq_lampRange,
   ``AlternatingLampFamily.alternatingFamilyPackage]

/-- Advertised closed endpoints.  A declaration on this list must have an
empty outer telescope.  Universally quantified mathematics belongs inside a
named `Prop`; the theorem itself may not accept data, typeclass instances, or
hypotheses from its caller. -/
def zeroInputEndpoints : List Name :=
  [``KazhdanCompressionCore.manuscriptCentralSignCriterion,
   ``KazhdanCliffordConstruction.kazhdanCliffordConstruction,
   ``LiteralNonMFEndpoint.manuscriptTheoremA,
   ``LiteralTheoremAPackage.manuscriptTheoremA_package,
   ``SeededSelfAwareMFCompiler.literal_hasMarkedMFSeed,
   ``MFRadicalComputer.closed_package,
   ``MFRadicalComputer.promised_word_problem_not_computable,
   ``SimpleSoficEnvelopeUnconditional.manuscript_simpleSoficEnvelope,
   ``LiteralNonMFEndpoint.manuscriptTheoremD,
   ``LiteralSixGenerator.literal_sixGenerated_finitelyPresented_nonMF,
   ``LiteralMarkedCylinder.literal_nonempty_clopen_nonMF_cylinder,
   ``LiteralWitnessConsequences.literalWitness_locallyFiniteKernel_nonMF,
   ``NonMFImpact.witness_reducedGroupCStar_stablyFinite_nonMF,
   ``NonMFImpact.affineBase_residuallyFinite_sofic_MF,
   ``NonMFImpact.scalingFamily_finitelyPresented_nonMF,
   ``NonMFImpact.cyclicBase_exactModel_obstruction,
   ``OperatorMFQuotientNonclosure.operatorMF_not_closed_under_this_quotient,
   ``LiteralUniformObstruction.literal_uniform_operatorNorm_obstruction,
   ``NonMFImpact.finiteNormal_obstruction_is_trivial_in_torsionFree_groups,
   ``NonMFImpact.sofic_nonMF_is_hyperlinear_nonMF,
   -- The trace-class consequences.  `#print axioms` cannot see a premise that
   -- lives in the *statement* rather than the proof term, so the endpoints
   -- that the manuscript badges at `lem:mftrace-group` and `thm:trace` are
   -- routed through this semantic check, which reads the elaborated type and
   -- so also catches a section `variable` that the printed header does not
   -- show.
   ``LiteralTraceConsequence.markedGroup_canonicalMaximalTrace_not_isMFTrace,
   ``LiteralTraceConsequence.markedGroup_separable_tracialState_not_isMFTrace,
   ``LiteralTraceConsequence.markedGroup_not_isMFRegularCharacter,
   ``LiteralTraceConsequence.markedGroup_canonicalTrace_isHyperlinearTrace_not_isMFTrace,
   ``LiteralTraceConsequence.markedGroup_separable_canonicalTrace_hyperlinear_not_isMFTrace,
   ``GroupApproximation.manuscriptMFTraceGroupBridge,
   ``GroupApproximation.manuscriptTraceSeparation,
   ``ShulmanTrace.canonicalMaximalTrace_isHyperlinearTrace_of_isSofic,
   -- The two closed involutive-collapse witnesses.  The second is the
   -- strongest statement of its kind in the tree: an explicit sofic group
   -- that is not MF.
   ``CommutingLampCollapse.literalCommutingLampQuotient_not_isCDEOperatorMF,
   ``CommutingLampQuotientSofic.literalSignFreeQuotient_isSofic_and_not_isCDEOperatorMF,
   -- MF recognition.  A corollary of this shape is where an Adian--Rabin
   -- theorem would be smuggled in as a premise, and an axiom report cannot
   -- tell an accepted premise from a proved one.  The binder check can.
   ``Computability.operatorMF_recognition_not_computable,
   ``WordProblemRE.operatorMF_negative_side_not_re,
   ``Computability.not_computablePred_wordProblemPred,
   ``WordProblemRE.not_rePred_compl_wordProblemPred,
   ``MFRecognitionImpossible.mf_recognition_not_computable,
   ``MFRecognitionImpossible.no_mf_decider,
   ``MFRecognitionImpossible.nonMF_presentations_not_re,
   ``MFRecognitionImpossible.no_nonMF_enumerator,
   ``MFRecognitionImpossible.no_total_nonMF_enumerator,
   ``MFRecognitionImpossible.no_nonMF_certificate_system,
   ``MFRecognitionImpossible.exists_manyOne_reduction_wordProblem_to_operatorMF,
   ``MFRecognitionImpossible.exists_halting_reduction_to_operatorMF,
   ``MFRecognitionImpossible.exists_mf_presentation,
   ``MFRecognitionImpossible.exists_nonMF_presentation,
   ``MFRecognitionImpossible.torsionFreeMF_recognition_not_computable,
   ``MFRecognitionImpossible.torsionFreeMF_negative_side_not_re,
   ``MFRecognitionImpossible.mf_recognition_impossible,
   ``MFMicrostate.microstateNormalForm,
   -- The MF-radical paper package.  Every printed headline of the paper is
   -- required to have an empty outer telescope, which is the machine check
   -- that none of them is carrying an unproved analytic input -- a symmetric
   -- double MF theorem, a routing homomorphism, or Peter--Weyl -- as a
   -- manuscript parameter.  The universally quantified ones are advertised
   -- through named propositions, as this list's own doc string requires.
   ``Manuscript.MFRadicals.manuscriptUniversalMFQuotient,
   ``Manuscript.MFRadicals.manuscriptMFIffRadicalTrivial,
   ``Manuscript.MFRadicals.manuscriptSemanticClosure,
   ``Manuscript.MFRadicals.manuscriptSoundSaturation,
   ``Manuscript.MFRadicals.manuscriptCompressionCollapse,
   ``Manuscript.MFRadicals.manuscriptExplicitSeed,
   ``Manuscript.MFRadicals.manuscriptTheoremA,
   ``Manuscript.MFRadicals.manuscriptTheoremB,
   ``Manuscript.MFRadicals.manuscriptTheoremC,
   ``Manuscript.MFRadicals.manuscriptFinitePerfectLampFamily,
   ``Manuscript.MFRadicals.manuscriptTheoremD,
   ``Manuscript.MFRadicals.manuscriptAlternatingFamilyExactRadicals,
   ``Manuscript.MFRadicals.manuscriptAlternatingFamilySameVisibleQuotient,
   ``Manuscript.MFRadicals.manuscriptAlternatingFamilyNoncommensurable,
   ``Manuscript.MFRadicals.manuscriptAlternatingFamilyBohrColumn,
   ``Manuscript.MFRadicals.manuscriptAlternatingFamilyTargetEquivalence,
   ``Manuscript.MFRadicals.manuscriptMFRadicalPaperSuite,
   ``HilbertHotel.Cover.not_isOperatorMF_model,
   ``HilbertHotel.CoverBlock.exists_finitelyPresented_kazhdan_full_mf_radical,
   -- STW Problem X(1), the negative answer to Brown's question.  Its module
   -- carries `#audit_closed_axioms`, which gates the axiom closure and the
   -- outer telescope but not the literature quarantine below -- and the
   -- quarantine is the check that matters most here, because the whole claim
   -- is that the refutation owes nothing to Tikuisis--White--Winter, whose
   -- typed input sits three imports away in `TikuisisWhiteWinterCore`.  Until
   -- these three lines existed no roster named a `NinetyNineProblems`
   -- declaration, so nothing in the corpus asked.
   ``NinetyNineProblems.not_problemX1Statement,
   ``NinetyNineProblems.literalFactorizationProperty,
   ``NinetyNineProblems.literalCanonicalTrace_hyperlinear_not_quasidiagonal,
   -- The `Manuscript/NonMF/Full` sentence endpoints (`non_mf_groups_exist.tex`).
   -- Each module already carries `#audit_closed_axioms`; listing them here adds
   -- the literature quarantine below, which reads the statement through its
   -- named `Prop`.  `thm:amenable-trace` and the remark after it, with the
   -- countability of `W` and `W₀` displayed:
   ``GroupApproximation.Full.NM08.manuscriptAmenableNonquasidiagonalTraceCountable,
   ``GroupApproximation.Full.NM08.manuscriptMFNotClosedUnderIntSemidirectCountable,
   -- "`W₀` is a direct limit of residually finite groups, so it is MF", with
   -- Korchagin's Corollary 10 proved rather than assumed:
   ``GroupApproximation.Full.NM09.manuscriptSentence_korchaginDirectLimit,
   -- `cor:one-sided-ring-maximal` at every `n ≥ 2`.  The parameterized sentence
   -- wrapper `manuscriptSentence_elementaryGroupCountableNontrivialNotMF` has a
   -- leading input and is deliberately not listed.
   ``GroupApproximation.Full.NM10.printedElementaryGroupNotMFRankTwo,
   ``GroupApproximation.Full.NM10.printedElementaryGroupNotMF_of_rankTwo,
   ``GroupApproximation.Full.NM10.printedOneSidedRingMaximalGroupClausesRankTwo,
   -- `lem:transient-matrices` with the compact-subset sentence of its proof:
   ``GroupApproximation.Full.NM11.printedCompactOrbitBound,
   ``GroupApproximation.Full.NM11.printedClopenNhdsOrbitBound,
   ``GroupApproximation.Full.NM11.printedTransientMatrices_compact_closed,
   -- The `Manuscript/NonMFNotes/Full` endpoints (`non_mf_group_notes.tex`),
   -- collected with printed labels in `Full/Root/NonMFNotesFull.lean`.  Only
   -- binder-free endpoints whose module import closure contains none of the
   -- literature packages below are listed; the `Gstar`, `VisibleQuotient`,
   -- `AbelianBoundary`, `TorsionFree`, `CliffordAmenable` and `Arithmetic`
   -- endpoints import quarantined modules and are deliberately not listed.
   -- `thm:exact-mf-residual`, the defect computation (partial endpoint):
   ``GroupApproximation.Full.NN01.exactResidual_state,
   ``GroupApproximation.Full.NN01.exactResidualDefects,
   -- `thm:mf-radical-arithmetic` and the radical-word semantics:
   ``GroupApproximation.Full.NN02.manuscriptMFRadicalArithmetic,
   ``GroupApproximation.Full.NN02.manuscriptRadicalWordSemantics,
   ``GroupApproximation.Full.NN02b.manuscriptLiteralMFRadicalArithmetic,
   ``GroupApproximation.Full.NN02b.manuscriptLiteralRadicalWordSemantics,
   -- `thm:fixed-radical-membership`, the unconditional clauses:
   ``GroupApproximation.Full.NN03.notesFixedRadicalMembershipClauses,
   -- Printed prose sentences (`E₀` kernel, Deligne type, block comparison):
   ``GroupApproximation.Full.NN12.e0_printed,
   ``GroupApproximation.Full.NN12.markedGroup_isDeligneType,
   ``GroupApproximation.Full.NN12.findim_paragraph_printed,
   ``GroupApproximation.Full.NN12.blockComparison_printed,
   -- The `Manuscript/SimpleKazhdanSofic/Full` endpoints (`simple_kazhdan_sofic_group.tex`),
   -- collected with printed labels in `Full/Root/{Main,Proof,Corollaries,Manuscript}.lean`.
   -- Each is a conjunction of the types of landed `Full.SKxx` endpoints; `manuscript` is the
   -- conjunction of all of them.
   ``GroupApproximation.Full.SKRoot.abstract_claims,
   ``GroupApproximation.Full.SKRoot.intro_ozawa_thom,
   ``GroupApproximation.Full.SKRoot.thm_main,
   ``GroupApproximation.Full.SKRoot.thm_main_brown_form,
   ``GroupApproximation.Full.SKRoot.thm_main_definitions,
   ``GroupApproximation.Full.SKRoot.thm_general,
   ``GroupApproximation.Full.SKRoot.general_remark,
   ``GroupApproximation.Full.SKRoot.tab_props,
   ``GroupApproximation.Full.SKRoot.proof_ingredients,
   ``GroupApproximation.Full.SKRoot.fig_models,
   ``GroupApproximation.Full.SKRoot.eq_elementary,
   ``GroupApproximation.Full.SKRoot.proof_ring_T,
   ``GroupApproximation.Full.SKRoot.proof_simplicity,
   ``GroupApproximation.Full.SKRoot.proof_finite_models,
   ``GroupApproximation.Full.SKRoot.proof_brown_formulation,
   ``GroupApproximation.Full.SKRoot.sec_main_proof,
   ``GroupApproximation.Full.SKRoot.sec_main_sharpness,
   ``GroupApproximation.Full.SKRoot.sec_main_example,
   ``GroupApproximation.Full.SKRoot.cor_lef,
   ``GroupApproximation.Full.SKRoot.cor_host,
   ``GroupApproximation.Full.SKRoot.sec_lef_route,
   ``GroupApproximation.Full.SKRoot.lem_nn,
   ``GroupApproximation.Full.SKRoot.lem_host,
   ``GroupApproximation.Full.SKRoot.lem_halfline,
   ``GroupApproximation.Full.SKRoot.cor_wp,
   ``GroupApproximation.Full.SKRoot.cor_wp_proof,
   ``GroupApproximation.Full.SKRoot.sec_questions,
   ``GroupApproximation.Full.SKRoot.manuscript]

/-- Does an elaborated declaration type still expose an outer input? -/
def hasLeadingInput : Expr → Bool
  | .forallE .. => true
  | .mdata _ body => hasLeadingInput body
  | _ => false

/-- Every declaration of this development, taken from the environment rather
than from a hand-maintained list, so that a new module cannot escape the
audit by not being mentioned here. -/
def projectDeclarations (env : Environment) : Array Name :=
  env.constants.fold (init := #[]) fun acc n _ =>
    if (`GroupApproximation).isPrefixOf n then acc.push n else acc

run_cmd do
  let env ← getEnv

  for n in zeroInputEndpoints do
    let some ci := env.find? n
      | throwError "zero-input endpoint `{n}` does not exist in the environment"
    if hasLeadingInput ci.type then
      throwError "advertised endpoint `{n}` has a leading declaration input; \
route its universal sentence through a named closed proposition"

  for n in headlineTheorems do
    unless env.contains n do
      throwError "audit target `{n}` does not exist in the environment"

  let decls := projectDeclarations env
  if decls.size < 100 then
    throwError "only {decls.size} declarations found in the `GroupApproximation` \
namespace; the audit is not seeing the library"
  let found := Audit.axiomScan env (headlineTheorems.toArray ++ decls) allowedAxioms
  unless found.isEmpty do
    let places := found.toList.map fun f => s!"{f.decl}, {f.detail}"
    throwError "the library depends on disallowed axioms: {places}"
  logInfo m!"audited {decls.size} declarations and the {headlineTheorems.length} \
headline theorems; no disallowed axioms"

/-! ## 2b. Route guards: printed-route proofs must stay printed-route

A ledger row that grades a proof `EXACT` is a claim about the *route*, not
only the type: the cited endpoint traverses the manuscript's printed
argument.  Nothing above checks that.  The axiom sweep would stay green, and
every type-level gate would stay green, if a refactor re-proved an endpoint
through an alternate route while leaving its statement byte-identical -- the
exact silent regression the ledger's route rows exist to prevent, performed
by accident.

Each pair below pins an endpoint to a declaration its proof must reach: the
dependency closure of the endpoint (types and proof terms, the same notion
the kernel's axiom collector walks) must contain the pinned declaration.  A
pair is added when a ledger row records that an endpoint travels a printed
route through a named declaration, and retired only together with that row.
The guard is one-sided by design: it cannot certify that a proof *is* the
printed argument -- that judgment stays human, in the ledger -- but it makes
the recorded judgment refutable by machine when the dependency disappears. -/

/-- The pinned (endpoint, required-dependency) pairs.  Sources: the `FN.03`
and `TA.11` ledger rows, whose notes record that these endpoints travel the
printed ultraproduct transport rather than the finite-stage corner. -/
def routeGuards : List (Name × Name) :=
  [ -- FN.03: the pinning endpoint consumes the printed-route seam ...
    (`GroupApproximation.LiteralNonMFEndpoint.kazhdanPinning,
     `GroupApproximation.UltraproductRigidityRoute.compressionDefects_hsTrivial_literal),
    -- ... and through it the printed `thm:kazhdan-transport` itself.
    (`GroupApproximation.LiteralNonMFEndpoint.kazhdanPinning,
     `GroupApproximation.KazhdanAsymptoticCommutant.manuscriptKazhdanTransport),
    -- TA.11: the negative-corner contradiction shares that transport step.
    (`GroupApproximation.LiteralNonMFEndpoint.negativeCorner_kazhdanTransport_contradiction,
     `GroupApproximation.KazhdanAsymptoticCommutant.manuscriptKazhdanTransport),
    -- PRE.11: the manuscript lifting wrapper travels the printed four-move
    -- patching route rather than the corona-quotient surjection.
    (`GroupApproximation.ManuscriptExactWrappers.manuscriptUnitaryLifting,
     `GroupApproximation.PrintedLiftingSteps.exists_boundedLift_polarPatch),
    -- KC.02: the general Kazhdan-Clifford construction's negative corner
    -- reaches its rigidity through the printed transport ...
    (`GroupApproximation.KazhdanCliffordConstruction.negativeCorner_kazhdanTransport_contradiction,
     `GroupApproximation.KazhdanAsymptoticCommutant.manuscriptKazhdanTransport),
    -- ... and so, now, does the row's cited headline.  Its rigidity arrives
    -- through the central-sign criterion, and the criterion it travels is the
    -- printed-route inhabitant of that closed proposition, not the
    -- finite-stage one.  Both pins are kept: the second is the row's subject,
    -- the first is the sentence the row quotes.
    (`GroupApproximation.KazhdanCliffordConstruction.kazhdanCliffordConstruction,
     `GroupApproximation.PrintedCentralSign.manuscriptCentralSignCriterionPrinted),
    (`GroupApproximation.KazhdanCliffordConstruction.kazhdanCliffordConstruction,
     `GroupApproximation.KazhdanAsymptoticCommutant.manuscriptKazhdanTransport),
    -- PA.05: the literal application of the criterion instantiates the printed
    -- inhabitant of it, not the finite-stage one.  The row grades the
    -- instantiation and its data, which the swap leaves untouched; this pins
    -- which inhabitant is instantiated.
    (`GroupApproximation.LiteralNonMFEndpoint.literal_centralSignCriterion,
     `GroupApproximation.PrintedCentralSign.manuscriptCentralSignCriterionPrinted),
    -- ID.06: the printed reverse step of `cor:generaltransport` is the exact
    -- identity `P = VPV* ⟹ V*PV = P`, so the reverse-transport endpoint must
    -- depend on it and not only on the approximate leakage bound ...
    (`GroupApproximation.KazhdanAsymptoticCommutant.transport_star_printed,
     `GroupApproximation.PrintedReverseTransport.star_conj_eq_of_conj_eq),
    -- ... and the corollary's own shape, which a badge would cite, likewise.
    (`GroupApproximation.KazhdanAsymptoticCommutant.compressionGroup_transport_both_printed,
     `GroupApproximation.PrintedReverseTransport.star_conj_eq_of_conj_eq),
    -- TR.05: the trace theorem's printed intermediate object is the tracial
    -- quotient along a free ultrafilter, and the extension step is the printed
    -- universal property rather than a second construction.
    (`GroupApproximation.ShulmanTrace.canonicalMaximalTrace_factorsThrough_tracialUltraproduct,
     `GroupApproximation.canonicalMaximalTrace_factorsThrough),
    -- INT.03: the row's complaint was that no single declaration carried both
    -- the printed `ω` route and the any-universe statement, so one declaration
    -- is pinned to both properties.  The route: its ambient is the weighted
    -- `B_ω` model built from the theorem's own data, not the cofinite corona ...
    (`GroupApproximation.OmegaRouteManuscriptTransport.manuscriptKazhdanTransport_omegaRoute_anyUniverse,
     `GroupApproximation.OmegaWeightedAmbient.omegaWeightedAmbient),
    -- ... and the universes: the Kazhdan source is freed through countability
    -- of a property-`(T)` group, which is what lets it be moved to its `Type 0`
    -- model rather than assumed to live there.
    (`GroupApproximation.OmegaRouteManuscriptTransport.manuscriptKazhdanTransport_omegaRoute_anyUniverse,
     `GroupApproximation.countable_of_hasKazhdanPropertyTComplex),
    -- KT.01: the printed proof of `thm:kazhdan-transport` opens by
    -- contradiction -- "suppose the conclusion fails: there are `γ₀`, `δ > 0`
    -- and an infinite `I` with the commutator at least `δ` on `I`" -- and the
    -- badged theorem used to reach the same conclusion directly, through the
    -- generic skeleton, leaving that opening stated and unconsumed.  It is
    -- consumed now, at the printed objects ...
    (`GroupApproximation.KazhdanAsymptoticCommutant.manuscriptKazhdanTransport,
     `GroupApproximation.PrintedTransportOpening.exists_gamma_infinite_commutator_defect),
    -- ... and so is the sentence after it, "fix a free ultrafilter `ω` on `ℕ`
    -- with `I ∈ ω`", which is where the printed proof's `ω` comes from.  Both
    -- pins are kept: the contradiction is the route, and the choice of `ω` is
    -- what makes it a contradiction rather than a second direct argument.
    (`GroupApproximation.KazhdanAsymptoticCommutant.manuscriptKazhdanTransport,
     `GroupApproximation.UltrafilterLimit.exists_freeUltrafilter_mem),
    -- CO.04/CO.20/CO.21/CO.21b: the manuscript projection-collapse theorem is
    -- proved by the printed corona route -- the join of the displacement
    -- supports, the rank-normalized `Λ`, the displacement cocycle, and the
    -- Delorme--Guichardet contradiction -- rather than by bootstrapping the
    -- finite-stage involutive endpoint through the sign `w = 1 - 2p` ...
    (`GroupApproximation.ProjectionCompressionCollapse.corona_projection_collapse,
     `GroupApproximation.CollapsePrintedProjectionCollapse.printed_projection_collapse),
    -- ... whose contradiction is the printed one, with ideal membership held
    -- only where the print proves it ...
    (`GroupApproximation.ProjectionCompressionCollapse.corona_projection_collapse,
     `GroupApproximation.CollapseKqAlmostRep.collapse_contradiction_localized_Kq),
    -- CO.21/CO.21b: and it runs there, on the printed closed invariant
    -- subspace, not on the ambient `K_ω`.  Pinning `Kq` itself is what makes
    -- "the printed space" a checked claim rather than a described one.
    (`GroupApproximation.ProjectionCompressionCollapse.corona_projection_collapse,
     `GroupApproximation.CollapseInvariantSubspace.Kq),
    -- ... and whose last paragraph is the Delorme form with the coboundary
    -- proved from property (T), `htransport` proved, and `π` built.
    (`GroupApproximation.ProjectionCompressionCollapse.corona_projection_collapse,
     `GroupApproximation.CollapseTransportEndpoint.transport_corona),
    -- CO.04: the badged `thm:collapse` travels the printed derivation --
    -- `p = ½(1 − Θ(k))`, then `thm:projection-collapse` -- rather than the
    -- finite-stage involutive endpoint, so the printed logical order is the
    -- formal dependency order.
    (`GroupApproximation.ManuscriptExactWrappers.manuscriptInvolutiveCollapse,
     `GroupApproximation.ProjectionCompressionCollapse.corona_projection_collapse),
    -- LI.19: the printed sentence "thm:kazhdan-transport uses finite
    -- dimensionality of M_d twice, for the conjugation action on
    -- L²(M_d, tr_d) and for finiteness of the norm ultraproduct".  Which facts
    -- a proof consumes is not a proposition, so it is pinned rather than
    -- stated: these two pairs are that sentence, machine-checked, and a
    -- re-route turns the audit red instead of leaving the sentence asserted.
    -- The conjugation action, realized at the doubled index `Y × Y` that is
    -- finite exactly because `Y` is ...
    (`GroupApproximation.KazhdanAsymptoticCommutant.manuscriptKazhdanTransport,
     `GroupApproximation.UltraproductModelConstruction.rowMat_conjDouble_mulVec),
    -- ... and finiteness, consumed where the compression step needs a
    -- Dedekind-finite ambient.  `Analysis/PrintedFiniteDimensionalUses` proves
    -- that neither survives the replacement Question 5 proposes.
    (`GroupApproximation.KazhdanAsymptoticCommutant.manuscriptKazhdanTransport,
     `GroupApproximation.ProperProjectionCompression.unitary_conjugate_eq_of_absorbs) ]

/-- The names that were compiled in this library.  Nothing that was compiled
before it can mention one of its names, so a walk that looks for such a name
need not go into Mathlib. -/
def ours (env : Environment) (names : List Name) : Array Name :=
  (names.filter (Audit.inCorpusModule env `GroupApproximation)).toArray

/-- Everything of this library in the dependency closure of `root`.  The walk
visits types and proof terms alike -- the same reachability the kernel's axiom
collector uses. -/
def dependencies (env : Environment) (root : Name) : Std.HashSet Name :=
  Audit.reach env (fun ci => ours env ci.getUsedConstantsAsSet.toList) #[root]

run_cmd do
  let env ← getEnv
  for (endpoint, required) in routeGuards do
    unless env.contains endpoint do
      throwError "route guard: endpoint `{endpoint}` does not exist in the \
environment"
    unless env.contains required do
      throwError "route guard: required dependency `{required}` does not \
exist in the environment"
    unless Audit.inCorpusModule env `GroupApproximation required do
      throwError "route guard: `{required}` is not from this library, and the \
walk only sees names that are"
    unless (dependencies env endpoint).contains required do
      throwError "route guard: `{endpoint}` no longer depends on \
`{required}`.  Its statement may be unchanged, but the proof no longer \
travels the printed route the ledger records for it; restore the route, or \
regrade the ledger row and retire this pair in the same commit"
  logInfo m!"route guards: {routeGuards.length} dependency pin(s) hold"

/-! ### The literature quarantine

`literatureInputNames` refuses a *tagged* premise anywhere in the corpus, and
it is empty because nothing in the corpus is tagged.  It cannot express the
rule that actually governs here.  Several modules formalize a printed route by
taking the external theorem it cites as a typed **package** -- a structure, or
a `Prop`, whose content is a theorem this repository does not prove -- and
proving everything downstream of it.  `Sofic/FournierFacioUniversalGroup`
takes Fournier-Facio's group apart into two such packages and proves the step
that joins them; that is worth more than an opaque citation, not less, and
tagging the packages would make it illegal.  The rule is narrower and sharper:
such a package may exist in the tree, and must never appear in the *statement*
of anything this development advertises as a result.

That is what the roster and the walk below enforce.  The walk is over the
**type**, not the proof term, and this is the load-bearing choice.  Reaching a
package from a proof term is not a defect: a closed theorem whose proof
mentions one must have *built* one, and the kernel already guarantees the
conclusion.  Reaching one from a statement is the defect, because that is a
conditional result wearing a clean axiom report -- the implication is
genuinely proved, and it assumes the citation anyway.

What this catches that `zeroInputEndpoints` does not: that check refuses a
leading binder, so it sees `DefectRoutingData D -> P` and does not see a
statement that mentions a *named* `Prop` which itself quantifies over one.
The walk unfolds through definitions, so the name buys no cover. -/

/-- Corpus-defined packages whose content is a theorem of the literature this
repository does not prove.  Each entry names the paper it transcribes.

The roster is under the same custody as `allowedAxioms` and
`literatureInputNames`: it lives in the lint, so the corpus cannot quietly
remove its own quarantine.  **An entry is retired only by proving it**, in
which case the same commit deletes the line; an entry that stops existing in
the environment fails the run rather than being skipped. -/
def literaturePackages : List Name :=
  [-- Tikuisis--White--Winter, Ann. of Math. (2) 185 (2017) 229--284, and the
   -- two inputs its group-level corollary needs: Lance (nuclearity of the
   -- reduced algebra of an amenable group) and Tu (the UCT for it).
   ``QuasidiagonalMF.TikuisisWhiteWinterInput,
   ``QuasidiagonalMF.AmenableNuclearInput,
   ``QuasidiagonalMF.AmenableUCTInput,
   -- `Quasidiagonal.UCPContractive` used to sit here.  **Retired 2026-08-19 by
   -- proof, not by argument**: `Quasidiagonal.ucpContractive` inhabits it.
   -- Both of its clauses are theorems now -- `ucp_map_star` for
   -- `*`-preservation, and `ucp_norm_le` for the bound, through
   -- `isCompletelyPositive_of_form` into the Stinespring estimate.  Neither was
   -- reachable until the complete-positivity predicate was corrected to
   -- constrain the whole form rather than its real part; the two-by-two
   -- counterexample that forced the correction is in
   -- `Analysis/QuasidiagonalTrace`.  Do not re-add this line without
   -- re-establishing that the structure is uninhabited.
   -- Derived, and on the roster because a statement that names one is
   -- conditional all the same: `AmenableMFInput` is the universal
   -- quantification of `isOperatorMF_of_isAmenable_of_tww` over the four
   -- above, and `CliffordAsideInert` proves `AmenableImpliesMF` equivalent
   -- to it.
   ``QuasidiagonalMF.AmenableMFInput,
   ``CyclicBaseCalibration.AmenableImpliesMF,
   -- Fournier-Facio's universal finitely presented torsion-free property-(T)
   -- group, arXiv:2608.02025 sec. 2, and the two theorems it is built from:
   -- Chiodo/Belegradek (the universal torsion-free host) and Osin (small
   -- cancellation over a relatively hyperbolic pair).
   ``FournierFacioUniversal.UniversalTorsionFreeHost,
   -- Chiodo's Theorem 3.10 is no longer irreducible: `ChiodoUniversalHost`
   -- proves every clause of it from the group `Monsters.ChiodoAbsorber`,
   -- which is built here, and one embedding of that group into a finitely
   -- presented torsion-free group.  That embedding is Chiodo's Theorem 2.2
   -- (Higman embedding preserving the set of torsion orders), and it is the
   -- entry below.  The host stays on the roster because the hull is on it:
   -- `universalTorsionFreeHost` produces the host from the hull and nothing
   -- else, so retiring the hull retires the host in the same commit.
   ``ChiodoHost.TorsionFreeHigmanHull,
   -- ... and that hull is itself two theorems, stated apart in
   -- `Higman/Program.lean`: Chiodo's Theorem 2.2 in general (Higman embedding
   -- with the torsion orders preserved) and Chiodo's Proposition 3.8 at the
   -- absorber (that `ChiodoAbsorber` is recursively presented).  The three
   -- names stay on the roster together: `nonempty_hull_of_inputs` produces the
   -- hull from these two and from nothing else, so proving both retires all
   -- three in the same commit.
   -- Higman's Sections 2-4 --- the sequence space, the Higman operations, and
   -- the closure of the benign family under them --- as one statement: a
   -- recursively enumerable normal subgroup of a free group of finite rank is
   -- benign.  With it, `Higman/EmbeddingTheorem.lean` proves Higman's
   -- embedding theorem outright, because the other half (the rope trick) is
   -- proved in `Higman/RopeTrick.lean`.
   -- Higman's Sections 2-4 with Chiodo's torsion clause: a recursively
   -- enumerable normal subgroup of a free group of finite rank has a benign
   -- witness whose overgroup is torsion-free.  One statement replacing two:
   -- `reBenign_of_reBenignTF` forgets the clause, and
   -- `torsionPreservation_of_reBenignTF` runs the rope trick with it, so the
   -- two entries below are derived from this one.
   -- ... and `REBenignTF` is itself derived, from the three entries below:
   -- `reBenignTF_of_inputs` composes Higman's Section 4 (the six operation
   -- closures still owed, plus the base case S), his Section 2, and his
   -- Section 5, and `benignTF_of_higmanGenerated` is the induction that binds
   -- them.  Three of the nine operations are proved and are not on the list.
   ``Higman.OperationClosures,
   ``Higman.HigmanTheoremThree,
   ``Higman.TransportSectionFive,
   ``Higman.REBenignTF,
   ``Higman.REBenign,
   -- The two gaps between Higman's theorem for finitely generated groups and
   -- Chiodo's Theorem 2.2: the Higman-Neumann-Neumann bridge from countably
   -- generated to finitely generated, and the torsion-order clause.
   -- `Higman/ChiodoReduction.lean` proves they compose to give the entry
   -- below, so the four names retire together.
   ``Higman.CountableToFG,
   -- ... and the bridge itself is now derived: `Higman/HNNEmbedding.lean`
   -- proves the group theory (every countable group embeds in a
   -- three-generator group), so what is left of it are the two standard
   -- torsion facts and the effectivity clause, and
   -- `countableToFG_of_inputs` composes those three into the bridge.
   -- `Higman.FreeProductTorsionFree` and `Higman.HNNTorsionFree` stood here
   -- and were **retired by proof on 2026-08-19**: the free-product clause is
   -- `Algebra/CoprodICyclicReduction.isPowerTorsionFree_coprodI`, carried to
   -- the binary product by `Higman.isPowerTorsionFree_coprod`, and the HNN
   -- clause is this repository's own `HNNBritton.isPowerTorsionFree_hnn`.
   -- What is left of the bridge is the effectivity clause alone.
   ``Higman.BridgeRecursive,
   ``Higman.TorsionPreservation,
   ``Higman.TorsionFreeHigmanEmbedding,
   ``Higman.AbsorberRecursivePresentation,
   ``FournierFacioUniversal.KazhdanEnvelope,
   ``SmallCancellationEnvelope.HyperbolicKazhdanPartner,
   -- Derived: `ofInputs` builds `UniversalKazhdanGroup` from the host and the
   -- envelope, and `universalFPTorsionFree_of_universalKazhdanGroup` reads
   -- `UniversalFPTorsionFree` off it.  Both stay on the roster for the reason
   -- above.
   ``FournierFacioUniversal.UniversalKazhdanGroup,
   ``ContainsSquareWitness.UniversalFPTorsionFree,
   -- Greendlinger's lemma for C'(1/6).  The one entry here that is a
   -- self-contained combinatorial theorem rather than a research programme:
   -- `Sofic/Greendlinger*` proves it for expressions with at most two
   -- conjugate factors, and the three-factor induction is what is left.
   ``SmallCancellationRouter.GreendlingerGate,
   ``SmallCancellationRouter.RoutingLemmaData,
   -- Hull's common-quotient theorem (Groups Geom. Dyn. 10 (2016) 1077--1119)
   -- and Osin (Trans. AMS 368 (2016) 851--888), as the routing data the
   -- full-MF-radical endpoints quantify over.
   ``DefectRoutingData,
   ``OrderPreservingRoutingData,
   ``FiveConditionRoutingData,
   ``RelativeCommonQuotientData,
   ``FournierFacioDefectData,
   -- Kun--Thom and Shulman, as the double-construction datum.
   ``KunThomShulmanDoubleData,
   -- Adian--Rabin, as reduction data for the C*-recognition consequences.
   ``CStarRecognitionConsequences.GroupCStarAdianRabinReductions]

/-- Everything of this library that can be reached from `seeds`, unfolding through
the type *and* the value of everything it meets.  Same reachability as
`dependencies`; what differs is where the quarantine seeds it -- see
`statementConstants`. -/
def reachableFrom (env : Environment) (seeds : List Name) : Std.HashSet Name :=
  Audit.reach env (seeds := seeds.toArray) fun ci =>
    -- A structure's own `ConstantInfo` mentions only the constants of
    -- its *sort*, so a package reached only through a field would be
    -- invisible without this: the fields live in the constructor's
    -- type.  `MainTheoremData D` names `FournierFacioDefectData` this
    -- way and no other.
    let ctors := match ci with
      | .inductInfo iv => iv.ctors
      | _ => []
    ours env (ci.getUsedConstantsAsSet.toList ++ ctors)

/-- The constants of a declaration's **type**, which is where the quarantine
walk starts.  Seeding at the declaration itself would drag in its proof term,
and a proof term is allowed to mention a package: it would have had to build
one, and the kernel has already checked the conclusion. -/
def statementConstants (env : Environment) (n : Name) : List Name :=
  match env.find? n with
  | some ci => ci.type.getUsedConstants.toList
  | none => []

/-! ### What the main README links to

A result that stands in the main README is advertised, whether or not somebody has added
it to one of the two lists above.  So its links are read, and every theorem in a file that
a result there links to is under the same rules as the lists. -/

/-- The Lean files and folders of this library that the main README gives as proofs: the
links in the lines that state a result, which begin with `- **`.  The tables at the end of
the README name every folder of the library and claim nothing about it. -/
def readmeLinks (readme : String) : List String :=
  ((readme.splitOn "\n").filter fun line => line.startsWith "- **").flatMap fun line =>
    ((line.splitOn "](").drop 1).filterMap fun rest =>
      let target := (rest.splitOn ")").headD ""
      let parts := (target.splitOn "/").filter (· != "")
      if parts.head? == some "GroupApproximation" then some ("/".intercalate parts) else none

/-- Does a link cover this module?  A link to a file means the file, a link to a folder
means every file in it. -/
def linkCovers (target : String) (module : Name) : Bool :=
  let path := "/".intercalate (module.components.map toString)
  path ++ ".lean" == target || path.startsWith (target ++ "/")

#guard readmeLinks "- **A?** [Yes](research/a.md). [[Lean](GroupApproximation/A/B.lean)]\n\
  | [`C`](GroupApproximation/C) | a table |\n- **D?** [Yes](GroupApproximation/D/), twice."
  == ["GroupApproximation/A/B.lean", "GroupApproximation/D"]
#guard linkCovers "GroupApproximation/A/B.lean" `GroupApproximation.A.B
#guard !linkCovers "GroupApproximation/A/B.lean" `GroupApproximation.A.B.C
#guard linkCovers "GroupApproximation/D" `GroupApproximation.D.E
#guard !linkCovers "GroupApproximation/D" `GroupApproximation.DE

/-- The theorems in the files that the main README links to, and the links that cover no
file of the library. -/
def linkedResults : CommandElabM (Array Name × List String) := do
  let env ← getEnv
  let links := (readmeLinks (← IO.FS.readFile "README.md")).eraseDups
  let mut out := #[]
  let mut open_ := links
  for m in env.header.modules, d in env.header.moduleData do
    unless links.any (linkCovers · m.module) do continue
    open_ := open_.filter (!linkCovers · m.module)
    -- Lean writes a lemma such as `f.congr_simp` into every module that needs it, and
    -- `getModuleIdxFor?` names only one of them.  So one name says nothing about the
    -- order of the two lists, but a module that owns none of its names does.
    let owns := fun (n : Name) =>
      ((env.getModuleIdxFor? n).bind fun i => env.header.modules[i.toNat]?).any
        (·.module == m.module)
    unless d.constNames.isEmpty || d.constNames.any owns do
      throwError "no declaration in {m.module} is its own: the modules are not in the \
order this expects"
    for n in d.constNames do
      if let some (.thmInfo _) := env.find? n then
        if Audit.userWritten env n then out := out.push n
  return (out, open_)

run_cmd do
  let links := (readmeLinks (← IO.FS.readFile "README.md")).eraseDups
  if links.isEmpty then
    throwError "the main README links to no file of the library, so its results cannot be found"
  let (names, missing) ← linkedResults
  logInfo m!"advertised by the main README: {names.size} theorems in the files behind \
{links.length - missing.length} of {links.length} links to the library"
  unless missing.isEmpty do
    throwError "the main README gives these files as proofs, but GroupApproximation.lean does \
not import them, so no build and no audit has seen them: {missing}"

run_cmd do
  let env ← getEnv
  for pkg in literaturePackages do
    unless env.contains pkg do
      throwError "literature quarantine: `{pkg}` does not exist in the \
environment.  A quarantine roster cannot outlive the name it quarantines: \
either restore the package, or delete this line together with whatever \
replaced it"
    unless Audit.inCorpusModule env `GroupApproximation pkg do
      throwError "literature quarantine: `{pkg}` is not from this library, and \
the walk only sees names that are"
  let roots := headlineTheorems ++ zeroInputEndpoints ++ (← linkedResults).1.toList
  for r in roots do
    unless env.contains r do
      throwError "literature quarantine: advertised result `{r}` does not \
exist in the environment"
  -- One walk from all statements together decides the check: a package is
  -- reached from them exactly when one of them reaches it.  A walk of its own
  -- for each result only serves to name the guilty ones, so it waits for a
  -- hit.  With about 300 results and a library of this size, walking for each
  -- of them every time does not finish.
  let together := reachableFrom env (roots.flatMap (statementConstants env))
  let mut breaches : Array String := #[]
  unless (literaturePackages.filter (fun p => together.contains p)).isEmpty do
    for r in roots do
      let reachable := reachableFrom env (statementConstants env r)
      let hits := literaturePackages.filter (fun p => reachable.contains p)
      unless hits.isEmpty do
        breaches := breaches.push s!"{r} states: {hits}"
  unless breaches.isEmpty do
    throwError "literature quarantine breached: the statement of an \
advertised result mentions a package this repository does not prove.  Such a \
result is conditional on a citation however clean its axiom report; either it \
must stop being advertised, or its premise must be proved in the corpus and \
removed from the statement:{Format.line}\
{Format.joinSep breaches.toList Format.line}"
  logInfo m!"literature quarantine: {literaturePackages.length} unproved \
package(s), none named by the statement of any of the {roots.length} \
advertised result(s)"

/-! ## 3. The environment scans

`Audit.Scan` carries the detectors and `scripts/Calibrate.lean` proves they can
fire; this section runs them on the real corpus and decides the exit code.

**There are no budgets.**  A finding fails the run, with two exceptions since
17 December 2026.  The three rules of style, RFL, ASSUMPTION_INSTANCE and UNUSED, fail
it only for an advertised result (`headlineTheorems`, `zeroInputEndpoints` and every
theorem in a file that the main README links to) and are counted for every other lemma.  Repeated statements, DUPLICATE, are compared over the
whole library and only counted; the log lists the advertised results that have a twin.
`scripts/Audit/README.md` gives the reasons.  Whatever touches truth fails the run for
every declaration.  Nothing is a ratchet, so there is no number a reviewer can
raise instead of fixing the corpus, and a scan cannot be quietened by editing
this file: these rules are named in `Audit.Scan` and pinned by the
calibration.  The list below is a reporting roster, not a gate: it exists
so that a passing log records a count for every detector, since a scan that has
silently stopped firing is otherwise indistinguishable from a clean corpus.  A
finding under a tag missing from the roster still fails, and is still named. -/

def scanTags : List String :=
  [ "AXIOM"                 -- anything here is a trust bypass
  , "TAUTOLOGY"             -- a proof that is its own premise is never intended
  , "EMPTY_PREMISE"         -- a vacuously true theorem is never intended
  , "UNCONDITIONAL"
  -- Structural `[Nonempty ...]` inputs used to obtain positive finite
  -- cardinalities or select an index.  Fixed at the declaration, not tolerated
  -- by a count here.
  , "ASSUMPTION_INSTANCE"
  , "UNUSED"
  , "TRIVIAL"
  , "DUPLICATE"
  , "RFL"
  -- Prose calling a result conditional on a statement with no Prop premise.
  -- Lives here rather than in `check.py` because only the environment can see
  -- both the docstring and the type; see `Scan.disclaimerPhrases`.
  , "STALE_DISCLAIMER"
  -- "There is no algorithm" for a predicate made from a function that nothing
  -- calls computable: true already for the two-element group.
  , "UNCOMPUTABLE_WITNESS"
  -- A premise or embedded conclusion mentioning a tagged transcription of an
  -- unproved literature theorem; the roster is `literatureInputNames` above.
  , "LITERATURE_INPUT" ]

/-- Keep this high enough that a failing log names every hit rather than a
sample of them. -/
def examplesPerTag : Nat := 64

/-- The advertised results: the two lists and what the main README links to.  A new row in
a list or a new line in the README is under every rule at once. -/
def advertisedResults : CommandElabM (Std.HashSet Name) := do
  let linked := (← linkedResults).1
  return Std.HashSet.ofList (headlineTheorems ++ zeroInputEndpoints ++ linked.toList)

/-- The verdict, factored out of the scan commands.  Each scan command below
reports its own findings through this; `Audit.Finding.fails` says which of them
fail the run, and both numbers are printed. -/
def reportFindings (label : String) (findings : Array Audit.Finding) :
    CommandElabM Unit := do
  let advertised ← advertisedResults
  let failing := findings.filter (Audit.Finding.fails advertised.contains)
  for tag in scanTags do
    let hits := findings.filter (fun f => f.tag == tag)
    let all := hits.size
    let adv := (hits.filter (fun f => advertised.contains f.decl)).size
    if Audit.countedUnlessAdvertised.contains tag then
      logInfo m!"{label} {tag}: {all}, of these {adv} on advertised results; the others are only counted"
    else if Audit.onlyCounted.contains tag then
      logInfo m!"{label} {tag}: {all}, of these {adv} on advertised results; all are only counted"
    else
      logInfo m!"{label} {tag}: {all}"

  -- Once per tag, not once per finding: a renamed tag produced one line of
  -- signal and 255 lines of repetition the first time this fired.
  let mut failures : Array String := #[]
  let mut reported : Array String := #[]
  for f in failing do
    unless reported.contains f.tag do
      reported := reported.push f.tag
      let hits := failing.filter (fun g => g.tag == f.tag)
      let examples :=
        (hits.map (fun h => s!"{h.decl}: {h.detail}")).toList.take examplesPerTag
      let roster := if scanTags.contains f.tag then "" else " (tag not on the roster)"
      failures := failures.push
        s!"{f.tag}: {hits.size} findings{roster}; e.g. {examples}"

  unless failures.isEmpty do
    throwError "audit failed:{Format.line}{Format.joinSep failures.toList Format.line}"

/-- How many commands the declaration scan is split across.

The scan is one pass over every theorem in the corpus, doing a
`forallTelescope` and an `inferType` per binder, and its cost grows with the
corpus.  At ~45k declarations it exceeded the 200000-heartbeat budget of a
single elaboration command and the whole audit died at `whnf`, with the
route guards and the allowed-constant check already green, so the failure
was in the finding scan and not in the mathematics.  Heartbeats are charged per command,
so splitting the pass across several commands gives each slice its own budget
and changes nothing about what is checked.  Raising `maxHeartbeats` instead is
both blocked by `scripts/check.py` and the wrong fix: the cost is real and
grows, and a bigger budget only moves the cliff. -/
def declScanChunks : Nat := 6

/-- Why UNCOMPUTABLE_WITNESS is a fault and not a matter of style: every group
with an element `g ≠ 1` satisfies the statement without `Computable w`. -/
example (G : Type) [Group G] (g : G) (hg : g ≠ 1) :
    ∃ w : Nat.Partrec.Code → G, ¬ ComputablePred fun c => w c = 1 := by
  classical
  refine ⟨fun c => if (Nat.Partrec.Code.eval c 0).Dom then 1 else g,
    fun h => ?_⟩
  have halting : ComputablePred fun c : Nat.Partrec.Code =>
      (Nat.Partrec.Code.eval c 0).Dom :=
    h.of_eq fun c => by
      by_cases hc : (Nat.Partrec.Code.eval c 0).Dom
      · simp [hc]
      · simp [hc, hg]
  exact ComputablePred.halting_problem 0 halting

/-- A fault that must be seen: `[Fact False]` is a premise that nobody can fulfil.  The
calibration cannot plant it, because `Fact` belongs to Mathlib. -/
theorem plantedFactFalse [h : Fact False] : (0 : ℕ) = 1 := h.out.elim

/-- Must not be reported: here the premise holds. -/
theorem plantedFactTrue [h : Fact (0 = 0)] : (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 := ⟨h.out, rfl⟩

run_cmd do
  let findings ← liftTermElabM <|
    Audit.declScan (← getEnv) #[``plantedFactFalse, ``plantedFactTrue]
  let hits := (findings.filter fun f => f.tag == "EMPTY_PREMISE").map (·.decl)
  unless hits == #[``plantedFactFalse] do
    throwError "EMPTY_PREMISE must report `[Fact False]` and nothing else here, but it reports {hits}"
  unless (findings.all fun f => f.tag != "EMPTY_PREMISE" || f.fails (fun _ => false)) do
    throwError "EMPTY_PREMISE does not fail the run"
  logInfo m!"calibration: the premise [Fact False] is reported and fails the run"

run_cmd do
  let env ← getEnv
  let advertised ← advertisedResults
  let findings := Audit.duplicateScan env (Audit.corpusNames env `GroupApproximation)
    advertised.contains
  reportFindings "library" findings
  for f in findings do
    if advertised.contains f.decl then
      logInfo s!"repeated statement: {f.decl}: {f.detail}"

run_cmd do
  let env ← getEnv
  let findings := Audit.uncomputableWitnessScan env
    (Audit.corpusNames env `GroupApproximation)
    [``ComputablePred, ``REPred]
    [``Computable, ``Computable₂, ``Primrec, ``Primrec₂, ``Partrec, ``Partrec₂]
  reportFindings "witness" findings

run_cmd do
  let env ← getEnv
  let findings := Audit.axiomScan env
      (Audit.corpusNames env `GroupApproximation) allowedAxioms
    ++ Audit.literatureScan env `GroupApproximation literatureInputNames
  reportFindings "axiom+literature" findings

run_cmd do
  let env ← getEnv
  let names := Audit.corpusNames env `GroupApproximation
  let width := names.size / declScanChunks + 1
  let slice := names.extract (0 * width) (min ((0 + 1) * width) names.size)
  unless slice.isEmpty do
    let findings ← liftTermElabM <| Audit.declScan env slice
    reportFindings "decl[0]" findings

run_cmd do
  let env ← getEnv
  let names := Audit.corpusNames env `GroupApproximation
  let width := names.size / declScanChunks + 1
  let slice := names.extract (1 * width) (min ((1 + 1) * width) names.size)
  unless slice.isEmpty do
    let findings ← liftTermElabM <| Audit.declScan env slice
    reportFindings "decl[1]" findings

run_cmd do
  let env ← getEnv
  let names := Audit.corpusNames env `GroupApproximation
  let width := names.size / declScanChunks + 1
  let slice := names.extract (2 * width) (min ((2 + 1) * width) names.size)
  unless slice.isEmpty do
    let findings ← liftTermElabM <| Audit.declScan env slice
    reportFindings "decl[2]" findings

run_cmd do
  let env ← getEnv
  let names := Audit.corpusNames env `GroupApproximation
  let width := names.size / declScanChunks + 1
  let slice := names.extract (3 * width) (min ((3 + 1) * width) names.size)
  unless slice.isEmpty do
    let findings ← liftTermElabM <| Audit.declScan env slice
    reportFindings "decl[3]" findings

run_cmd do
  let env ← getEnv
  let names := Audit.corpusNames env `GroupApproximation
  let width := names.size / declScanChunks + 1
  let slice := names.extract (4 * width) (min ((4 + 1) * width) names.size)
  unless slice.isEmpty do
    let findings ← liftTermElabM <| Audit.declScan env slice
    reportFindings "decl[4]" findings

run_cmd do
  let env ← getEnv
  let names := Audit.corpusNames env `GroupApproximation
  let width := names.size / declScanChunks + 1
  let slice := names.extract (5 * width) (min ((5 + 1) * width) names.size)
  unless slice.isEmpty do
    let findings ← liftTermElabM <| Audit.declScan env slice
    reportFindings "decl[5]" findings

end GroupApproximation.Audit
