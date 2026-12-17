import GroupApproximation.BergelsonMeans.AllGroups

/-!
# Actions whose laws hold almost everywhere

The theorems of `GroupApproximation.BergelsonMeans.AllGroups` assume the laws of the actions at
every point. Here `T i (g * h) x = T i g (T i h x)`, `T i 1 x = x` and the commuting relations are
assumed only for almost every `x`, where the null set may depend on `g` and `h`
(`CommutingActionsAE`). The group `G` is arbitrary.

* `existsUnique_invariant_mean_of_group_ae`: exactly one invariant mean on the algebra of the
  question.
* `existsUnique_two_sided_invariant_mean_of_group_ae`: the same for translations from both sides.

**The proof.** The proof in `AllGroups` uses the laws for one countable subgroup at a time. For a
countable group, remove the null set of all points from which some word in the maps leads to a point
where a law fails, and let the group act trivially there (`exists_repair`). No correlation changes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder

noncomputable section

namespace GroupApproximation.BergelsonMeans

universe w

section Actions

variable {G X : Type*} [Group G] [MeasurableSpace X]

/-- `T 0, ..., T (k - 1)` are measure-preserving maps for each `g`, and they are commuting actions
of `G` up to null sets: each law holds for almost every `x`, for each choice of the group
elements. -/
structure CommutingActionsAE (μ : Measure X) (k : ℕ) (T : ℕ → G → X → X) : Prop where
  one : ∀ i < k, ∀ᵐ x ∂μ, T i 1 x = x
  mul : ∀ i < k, ∀ g h, ∀ᵐ x ∂μ, T i (g * h) x = T i g (T i h x)
  preserves : ∀ i < k, ∀ g, MeasurePreserving (T i g) μ μ
  comm : ∀ i < k, ∀ j < k, i ≠ j → ∀ g h, ∀ᵐ x ∂μ, T i g (T j h x) = T j h (T i g x)

variable {μ : Measure X} {k : ℕ} {T : ℕ → G → X → X}

lemma CommutingActions.ae (hT : CommutingActions μ k T) : CommutingActionsAE μ k T where
  one i hi := ae_of_all _ (hT.one i hi)
  mul i hi g h := ae_of_all _ (hT.mul i hi g h)
  preserves := hT.preserves
  comm i hi j hj hij g h := ae_of_all _ (hT.comm i hi j hj hij g h)

lemma CommutingActionsAE.restrict_subgroup (hT : CommutingActionsAE μ k T) (K : Subgroup G) :
    CommutingActionsAE μ k (restrict T K) where
  one i hi := hT.one i hi
  mul i hi g h := hT.mul i hi g h
  preserves i hi g := hT.preserves i hi g
  comm i hi j hj hij g h := hT.comm i hi j hj hij g h

/-! ### Composite maps, almost everywhere -/

lemma ae_of_preserving {S : X → X} (hS : MeasurePreserving S μ μ) {p : X → Prop}
    (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂μ, p (S x) :=
  hS.quasiMeasurePreserving.ae h

lemma CommutingActionsAE.composite_preserves (hT : CommutingActionsAE μ k T) {j : ℕ} (hj : j ≤ k)
    (g : G) : MeasurePreserving (composite T g j) μ μ := by
  induction j with
  | zero => exact MeasurePreserving.id μ
  | succ j ih => exact (hT.preserves j (by omega) g).comp (ih (by omega))

lemma CommutingActionsAE.composite_comm (hT : CommutingActionsAE μ k T) {j i : ℕ} (hj : j ≤ i)
    (hi : i < k) (g h : G) :
    ∀ᵐ x ∂μ, composite T g j (T i h x) = T i h (composite T g j x) := by
  induction j with
  | zero => exact ae_of_all _ fun _ => rfl
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 : ∀ᵐ x ∂μ, T j g (T i h (composite T g j x)) = T i h (T j g (composite T g j x)) :=
      ae_of_preserving (p := fun y => T j g (T i h y) = T i h (T j g y))
        (hT.composite_preserves (by omega) g) (hT.comm j (by omega) i hi (by omega) g h)
    filter_upwards [h1, h2] with x e1 e2
    change T j g (composite T g j (T i h x)) = T i h (T j g (composite T g j x))
    rw [e1]
    exact e2

lemma CommutingActionsAE.composite_mul (hT : CommutingActionsAE μ k T) {j : ℕ} (hj : j ≤ k)
    (g h : G) :
    ∀ᵐ x ∂μ, composite T (g * h) j x = composite T g j (composite T h j x) := by
  induction j with
  | zero => exact ae_of_all _ fun _ => rfl
  | succ j ih =>
    have hj' : j < k := by omega
    have h1 := ih hj'.le
    have h2 : ∀ᵐ x ∂μ, T j (g * h) (composite T g j (composite T h j x))
        = T j g (T j h (composite T g j (composite T h j x))) :=
      ae_of_preserving (p := fun y => T j (g * h) y = T j g (T j h y))
        ((hT.composite_preserves hj'.le g).comp (hT.composite_preserves hj'.le h))
        (hT.mul j hj' g h)
    have h3 : ∀ᵐ x ∂μ, composite T g j (T j h (composite T h j x))
        = T j h (composite T g j (composite T h j x)) :=
      ae_of_preserving (p := fun y => composite T g j (T j h y) = T j h (composite T g j y))
        (hT.composite_preserves hj'.le h) (hT.composite_comm (le_refl j) hj' g h)
    filter_upwards [h1, h2, h3] with x e1 e2 e3
    change T j (g * h) (composite T (g * h) j x)
      = T j g (composite T g j (T j h (composite T h j x)))
    rw [e1, e2, e3]

/-- Two correlations agree if the composite maps in them are related almost everywhere. -/
lemma integral_prod_congr {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ → X → 𝕜}
    (h : ∀ j ≤ k, p j =ᵐ[μ] q j) :
    ∫ x, ∏ j ∈ Finset.range (k + 1), p j x ∂μ = ∫ x, ∏ j ∈ Finset.range (k + 1), q j x ∂μ := by
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ x ∂μ, ∀ j : ℕ, j ∈ Finset.range (k + 1) → p j x = q j x := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : j ∈ Finset.range (k + 1)
    · exact (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).mono fun x hx _ => hx
    · exact ae_of_all _ fun x hx => absurd hx hj
  exact h1.mono fun x hx => Finset.prod_congr rfl fun j hj => hx j hj

/-- The algebra of the question is closed under the translations `φ ↦ φ (a * ·)`. -/
lemma CommutingActionsAE.translate_mem {𝕜 : Type*} [RCLike 𝕜] (hT : CommutingActionsAE μ k T)
    (a : G) : ∀ φ ∈ correlationAlgebra 𝕜 μ k T,
      (fun g => φ (a * g)) ∈ correlationAlgebra 𝕜 μ k T := by
  refine comp_mem_adjoin (fun g => a * g) ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨h, hh1, hh2⟩ : ∃ h : ℕ → X → 𝕜,
      (∀ j, j ≤ k → h j = f j ∘ composite T a j) ∧ ∀ j, ¬ j ≤ k → h j = f j :=
    ⟨fun j => if j ≤ k then f j ∘ composite T a j else f j, fun _ hj => if_pos hj,
      fun _ hj => if_neg hj⟩
  refine Algebra.subset_adjoin ⟨h, fun j => ?_, funext fun g => ?_⟩
  · by_cases hj : j ≤ k
    · rw [hh1 j hj]
      exact (hf j).comp_measurePreserving (hT.composite_preserves hj a)
    · rw [hh2 j hj]
      exact hf j
  · unfold correlation
    refine integral_prod_congr (p := fun j x => f j (composite T (a * g) j x))
      (q := fun j x => h j (composite T g j x)) fun j hj => ?_
    refine (hT.composite_mul hj a g).mono fun x hx => ?_
    have h1 : h j (composite T g j x) = f j (composite T a j (composite T g j x)) :=
      congrFun (hh1 j hj) _
    change f j (composite T (a * g) j x) = h j (composite T g j x)
    rw [h1, hx]

/-! ### Repair on a null set -/

/-- The maps of a word, applied one after the other, the first letter first. -/
def word (T : ℕ → G → X → X) : List (Fin k × G) → X → X
  | [], x => x
  | p :: v, x => word T v (T p.1 p.2 x)

lemma word_preserves (hT : ∀ i < k, ∀ g, MeasurePreserving (T i g) μ μ) (v : List (Fin k × G)) :
    MeasurePreserving (word T v) μ μ := by
  induction v with
  | nil => exact MeasurePreserving.id μ
  | cons p v ih =>
    have h1 : word T (p :: v) = word T v ∘ T p.1 p.2 := rfl
    rw [h1]
    exact ih.comp (hT p.1 p.1.2 p.2)

/-- For a countable group, actions up to null sets can be changed on a null set so that they become
actions. -/
theorem exists_repair [Countable G] (hT : CommutingActionsAE μ k T) :
    ∃ T' : ℕ → G → X → X, CommutingActions μ k T' ∧ ∀ i < k, ∀ g, T' i g =ᵐ[μ] T i g := by
  classical
  -- `N` contains all points where a law fails
  have h1 : ∀ᵐ x ∂μ, ∀ i : Fin k, T i 1 x = x ∧ (∀ g h, T i (g * h) x = T i g (T i h x)) ∧
      ∀ j : Fin k, (i : ℕ) ≠ j → ∀ g h, T i g (T j h x) = T j h (T i g x) := by
    refine ae_all_iff.2 fun i => (hT.one i i.2).and (Eventually.and
      (ae_all_iff.2 fun g => ae_all_iff.2 fun h => hT.mul i i.2 g h) (ae_all_iff.2 fun j => ?_))
    by_cases hij : (i : ℕ) ≠ j
    · have h2 : ∀ᵐ x ∂μ, ∀ g h, T i g (T j h x) = T j h (T i g x) :=
        ae_all_iff.2 fun g => ae_all_iff.2 fun h => hT.comm i i.2 j j.2 hij g h
      exact h2.mono fun x hx _ => hx
    · exact ae_of_all _ fun x h => absurd h hij
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  -- `Y` is the set of all points from which no word leads to `N`
  obtain ⟨Y, hY⟩ : ∃ Y : Set X, ∀ x, x ∈ Y ↔ ∀ v : List (Fin k × G), word T v x ∉ N :=
    ⟨{x | ∀ v : List (Fin k × G), word T v x ∉ N}, fun _ => Iff.rfl⟩
  have hYm : MeasurableSet Y := by
    have e : Y = ⋂ v : List (Fin k × G), word T v ⁻¹' Nᶜ := by
      ext x
      simp only [hY, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
    rw [e]
    exact MeasurableSet.iInter fun v => (word_preserves hT.preserves v).measurable hNm.compl
  have hYae : ∀ᵐ x ∂μ, x ∈ Y := by
    have h2 : ∀ᵐ x ∂μ, x ∉ N := compl_mem_ae_iff.2 hN0
    have h3 : ∀ᵐ x ∂μ, ∀ v : List (Fin k × G), word T v x ∉ N :=
      ae_all_iff.2 fun v =>
        ae_of_preserving (p := fun y => y ∉ N) (word_preserves hT.preserves v) h2
    exact h3.mono fun x hx => (hY x).2 hx
  have hlaw : ∀ x ∈ Y, ∀ i : Fin k, T i 1 x = x ∧ (∀ g h, T i (g * h) x = T i g (T i h x)) ∧
      ∀ j : Fin k, (i : ℕ) ≠ j → ∀ g h, T i g (T j h x) = T j h (T i g x) := by
    intro x hx
    by_contra hc
    exact (hY x).1 hx [] (hN hc)
  have hinv : ∀ x ∈ Y, ∀ i < k, ∀ g, T i g x ∈ Y := fun x hx i hi g =>
    (hY _).2 fun v => (hY x).1 hx ((⟨i, hi⟩, g) :: v)
  obtain ⟨T', hp, hn⟩ : ∃ T' : ℕ → G → X → X,
      (∀ i < k, ∀ g, ∀ x ∈ Y, T' i g x = T i g x) ∧ ∀ i g x, x ∉ Y → T' i g x = x :=
    ⟨fun i g x => if i < k ∧ x ∈ Y then T i g x else x, fun i hi g x hx => if_pos ⟨hi, hx⟩,
      fun i g x hx => if_neg fun h => hx h.2⟩
  have hae : ∀ i < k, ∀ g, T' i g =ᵐ[μ] T i g := fun i hi g =>
    hYae.mono fun x hx => hp i hi g x hx
  refine ⟨T', ⟨?_, ?_, ?_, ?_⟩, hae⟩
  · intro i hi x
    by_cases hx : x ∈ Y
    · rw [hp i hi 1 x hx]
      exact (hlaw x hx ⟨i, hi⟩).1
    · exact hn i 1 x hx
  · intro i hi g h x
    by_cases hx : x ∈ Y
    · rw [hp i hi (g * h) x hx, hp i hi h x hx, hp i hi g _ (hinv x hx i hi h)]
      exact (hlaw x hx ⟨i, hi⟩).2.1 g h
    · rw [hn i (g * h) x hx, hn i h x hx, hn i g x hx]
  · intro i hi g
    have e : T' i g = fun x => if x ∈ Y then T i g x else x := by
      funext x
      by_cases hx : x ∈ Y
      · rw [if_pos hx]
        exact hp i hi g x hx
      · rw [if_neg hx]
        exact hn i g x hx
    have h2 : Measurable (T' i g) := by
      rw [e]
      exact Measurable.ite hYm (hT.preserves i hi g).measurable measurable_id'
    exact ⟨h2, (Measure.map_congr (hae i hi g)).trans (hT.preserves i hi g).map_eq⟩
  · intro i hi j hj hij g h x
    by_cases hx : x ∈ Y
    · rw [hp j hj h x hx, hp i hi g _ (hinv x hx j hj h), hp i hi g x hx,
        hp j hj h _ (hinv x hx i hi g)]
      exact (hlaw x hx ⟨i, hi⟩).2.2 ⟨j, hj⟩ hij g h
    · rw [hn j h x hx, hn i g x hx, hn j h x hx]

/-- Changing the maps on null sets does not change a correlation. -/
lemma correlation_repair {𝕜 : Type*} [RCLike 𝕜] {T' : ℕ → G → X → X}
    (hT' : CommutingActions μ k T') (hae : ∀ i < k, ∀ g, T' i g =ᵐ[μ] T i g) (f : ℕ → X → 𝕜) :
    correlation μ k T' f = correlation μ k T f := by
  have h1 : ∀ j ≤ k, ∀ g, ∀ᵐ x ∂μ, composite T' g j x = composite T g j x := by
    intro j
    induction j with
    | zero => exact fun _ _ => ae_of_all _ fun _ => rfl
    | succ j ih =>
      intro hj g
      have h2 := ih (by omega) g
      have h3 : ∀ᵐ x ∂μ, T' j g (composite T' g j x) = T j g (composite T' g j x) :=
        ae_of_preserving (p := fun y => T' j g y = T j g y)
          (hT'.ae.composite_preserves (by omega) g) (hae j (by omega) g)
      filter_upwards [h2, h3] with x e2 e3
      change T' j g (composite T' g j x) = T j g (composite T g j x)
      rw [← e2]
      exact e3
  funext g
  unfold correlation
  refine integral_prod_congr (p := fun j x => f j (composite T' g j x))
    (q := fun j x => f j (composite T g j x)) fun j hj => ?_
  exact (h1 j hj g).mono fun x hx => congrArg (f j) hx

end Actions

/-! ### The theorems -/

section Theorems

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [Group G] {X : Type w} [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {k : ℕ} {T : ℕ → G → X → X}

lemma CommutingActionsAE.subgroupMeans (hT : CommutingActionsAE μ k T) :
    SubgroupMeans 𝕜 μ k T := by
  intro K _
  obtain ⟨T', hT', hae⟩ := exists_repair (hT.restrict_subgroup K)
  have e : twoSidedAlgebra 𝕜 μ k T' = twoSidedAlgebra 𝕜 μ k (restrict T K) := by
    unfold twoSidedAlgebra
    simp only [correlation_repair hT' hae]
  rw [← e]
  exact exists_mean_countable hT'

/-- **The answer to Bergelson's question for every group, for actions up to null sets.** Let
`T 0, ..., T (k - 1)` be measure-preserving maps of a probability space `(X, μ)` for each element of
a group `G`, which are commuting actions of `G` in the sense that each law holds almost everywhere.
On the algebra of functions on `G` generated by the functions
`g ↦ ∫ f₀(x) f₁(T₀^g x) f₂(T₁^g T₀^g x) ⋯ f_k(T_{k-1}^g ⋯ T₀^g x) dμ(x)`, `f_i ∈ L^∞(X, μ)`,
there is exactly one invariant mean. -/
theorem existsUnique_invariant_mean_of_group_ae (hT : CommutingActionsAE μ k T) :
    ∃! m : correlationAlgebra 𝕜 μ k T →ₗ[𝕜] 𝕜, IsLeftInvariantMean m := by
  exact existsUnique_of_subgroupMeans hT.subgroupMeans hT.translate_mem

/-- **The same with translations from both sides.** -/
theorem existsUnique_two_sided_invariant_mean_of_group_ae (hT : CommutingActionsAE μ k T) :
    ∃ m : twoSidedAlgebra 𝕜 μ k T →ₗ[𝕜] 𝕜,
      (∀ m', IsLeftInvariantMean m' ↔ m' = m) ∧ ∀ m', IsRightInvariantMean m' ↔ m' = m := by
  exact exists_two_sided_of_subgroupMeans hT.subgroupMeans

end Theorems

end GroupApproximation.BergelsonMeans
