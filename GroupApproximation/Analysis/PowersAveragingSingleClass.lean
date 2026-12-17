import GroupApproximation.Analysis.PowersAveragingComposition
import GroupApproximation.Analysis.PowersAveragingFromPowersProperty

/-!
# From single-conjugacy-class averaging to the full averaging estimate

Powers' condition in its **weak** form controls only finite sets lying inside a
single conjugacy class, and that is the form the literature transfers along a
normal subgroup with trivial centraliser.  This module shows that the weakening
costs nothing on the analytic side: if every element of the group algebra
supported in one non-identity conjugacy class can be averaged down to arbitrarily
small norm, then so can every element of the kernel of the canonical trace, which
is `PowersAveragingEstimate`.

## Why the reduction works

Three facts, and all three are theorems here:

* conjugation preserves conjugacy classes, so averaging maps a combination of
  translations by members of one class to another such combination
  (`average_conjTranslationSum`);
* averaging is a contraction (`norm_reducedAverage_le`), so a bound already
  achieved is not destroyed by a later averaging;
* the composition of two averagings is a single averaging
  (`reducedAverage_comp`), so the whole iteration ends inside the shape
  `PowersAveragingEstimate` asks for.

Given those, the classes present in the support of a finitely supported element
can be killed one at a time, and the composite average is small on all of them
at once.

## The statement of the hypothesis

`SingleClassAveragingEstimate` deliberately names the *analytic* consequence of
the weak Powers property rather than the group-theoretic condition itself.  That
keeps this development independent of a definition this repository has not been
able to quote from a source; when it is quoted, connecting it to this Prop is one
lemma, and nothing here has to change.

## Manuscript status

Infrastructure for `cor:regular-nonmf-algebra`; certifies no printed sentence on
its own.
-/

namespace GroupApproximation
namespace ReducedGroupCStarTrace

universe u

noncomputable section

variable (G : Type u) [Group G]

/-! ## Elements supported in one conjugacy class -/

/-- `x` is a finite `ℂ`-combination of translations by members of the conjugacy
class `t`.  Coefficients are allowed to vanish off the class, which is what lets
a fibre of a larger combination be presented without reindexing. -/
def IsConjClassCombination (t : ConjClasses G) (x : ReducedGroupCStar G) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℂ) (γ : Fin m → G),
    (∀ j, c j = 0 ∨ ConjClasses.mk (γ j) = t) ∧
      x = ∑ j : Fin m, c j • reducedLeftRegular G (γ j)

/-- **The averaging estimate for one conjugacy class.**  This is the analytic
content of the weak Powers property. -/
def SingleClassAveragingEstimate : Prop :=
  ∀ t : ConjClasses G, t ≠ ConjClasses.mk (1 : G) →
    ∀ x : ReducedGroupCStar G, IsConjClassCombination G t x →
      ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (g : Fin n → G), 0 < n ∧
        ‖(n : ℂ)⁻¹ • ∑ i : Fin n,
          reducedLeftRegular G (g i) * x * star (reducedLeftRegular G (g i))‖ ≤ ε

/-- Conjugating stays inside a conjugacy class. -/
theorem conjClasses_mk_conj (x γ : G) :
    ConjClasses.mk (x * γ * x⁻¹) = ConjClasses.mk γ := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  exact ⟨x⁻¹, by group⟩

/-- **Averaging preserves membership in a single conjugacy class.** -/
theorem isConjClassCombination_average {t : ConjClasses G} {x : ReducedGroupCStar G}
    (hx : IsConjClassCombination G t x) {n : ℕ} (g : Fin n → G) :
    IsConjClassCombination G t
      ((n : ℂ)⁻¹ • ∑ i : Fin n,
        reducedLeftRegular G (g i) * x * star (reducedLeftRegular G (g i))) := by
  obtain ⟨m, c, γ, hcls, rfl⟩ := hx
  refine ⟨n * m, conjAverageCoeff c n, conjAverageFamily G γ g, fun l ↦ ?_,
    average_conjTranslationSum G c γ g⟩
  rcases hcls (finProdFinEquiv.symm l).2 with hzero | hclass
  · left
    rw [conjAverageCoeff_apply, hzero, mul_zero]
  · right
    rw [conjAverageFamily_conj, conjClasses_mk_conj, hclass]

/-! ## Averaging is additive -/

/-- Averaging distributes over a finite sum. -/
theorem reducedAverage_sum {ι : Type*} (s : Finset ι) (x : ι → ReducedGroupCStar G)
    {n : ℕ} (g : Fin n → G) :
    ((n : ℂ)⁻¹ • ∑ i : Fin n, reducedLeftRegular G (g i) * (∑ t ∈ s, x t) *
        star (reducedLeftRegular G (g i)))
      = ∑ t ∈ s, (n : ℂ)⁻¹ • ∑ i : Fin n,
          reducedLeftRegular G (g i) * x t * star (reducedLeftRegular G (g i)) := by
  have hinner : ∀ i : Fin n,
      reducedLeftRegular G (g i) * (∑ t ∈ s, x t) * star (reducedLeftRegular G (g i))
        = ∑ t ∈ s, reducedLeftRegular G (g i) * x t *
            star (reducedLeftRegular G (g i)) := by
    intro i
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_comm, Finset.smul_sum]

/-! ## One average that is small on a whole finite family -/

/-- **The induction.**  For a finite family of elements, each supported in one
non-identity conjugacy class, there is a *single* average that is small on every
member of the family at once. -/
theorem exists_average_small_on_finset (hcls : SingleClassAveragingEstimate G)
    (S : Finset (ConjClasses G)) (x : ConjClasses G → ReducedGroupCStar G)
    (hne : ∀ t ∈ S, t ≠ ConjClasses.mk (1 : G))
    (hx : ∀ t ∈ S, IsConjClassCombination G t (x t))
    (η : ℝ) (hη : 0 < η) :
    ∃ (n : ℕ) (g : Fin n → G), 0 < n ∧
      ∀ t ∈ S, ‖(n : ℂ)⁻¹ • ∑ i : Fin n,
        reducedLeftRegular G (g i) * x t * star (reducedLeftRegular G (g i))‖ ≤ η := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1, fun _ ↦ (1 : G), one_pos, by simp⟩
  | insert t S' ht ih =>
      obtain ⟨n₁, g₁, hn₁, hb₁⟩ :=
        ih (fun s hs ↦ hne s (Finset.mem_insert_of_mem hs))
          (fun s hs ↦ hx s (Finset.mem_insert_of_mem hs))
      set y : ReducedGroupCStar G := (n₁ : ℂ)⁻¹ • ∑ i : Fin n₁,
        reducedLeftRegular G (g₁ i) * x t * star (reducedLeftRegular G (g₁ i)) with hy
      have hyc : IsConjClassCombination G t y :=
        isConjClassCombination_average G (hx t (Finset.mem_insert_self t S')) g₁
      obtain ⟨n₂, g₂, hn₂, hb₂⟩ :=
        hcls t (hne t (Finset.mem_insert_self t S')) y hyc η hη
      refine ⟨n₂ * n₁, composeFamily G g₁ g₂, Nat.mul_pos hn₂ hn₁, fun s hs ↦ ?_⟩
      have hcomp : ∀ z : ReducedGroupCStar G,
          ((n₂ * n₁ : ℕ) : ℂ)⁻¹ • ∑ l : Fin (n₂ * n₁),
              reducedLeftRegular G (composeFamily G g₁ g₂ l) * z *
                star (reducedLeftRegular G (composeFamily G g₁ g₂ l))
            = (n₂ : ℂ)⁻¹ • ∑ j : Fin n₂, reducedLeftRegular G (g₂ j) *
                ((n₁ : ℂ)⁻¹ • ∑ i : Fin n₁,
                  reducedLeftRegular G (g₁ i) * z * star (reducedLeftRegular G (g₁ i))) *
                star (reducedLeftRegular G (g₂ j)) :=
        fun z ↦ (reducedAverage_comp G z g₁ g₂).symm
      rw [hcomp (x s)]
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · rw [← hy]
        exact hb₂
      · exact le_trans (norm_reducedAverage_le G _ hn₂ g₂) (hb₁ s hs')

/-! ## The class decomposition of a finitely supported element -/

/-- Only the identity is conjugate to the identity. -/
theorem eq_one_of_conjClasses_mk_eq_one {g : G}
    (h : ConjClasses.mk g = ConjClasses.mk (1 : G)) : g = 1 := by
  rw [ConjClasses.mk_eq_mk_iff_isConj] at h
  exact isConj_one_left.mp h

/-- A combination `∑ⱼ cⱼ xⱼ`, sorted by the values of a function `f` of the index. -/
theorem sum_smul_eq_sum_sum_ite_smul {α E : Type*} [DecidableEq α] [AddCommMonoid E]
    [Module ℂ E] {m : ℕ} (c : Fin m → ℂ) (x : Fin m → E) (f : Fin m → α) {s : Finset α}
    (h : ∀ j, f j ∈ s ∨ c j = 0) :
    ∑ j : Fin m, c j • x j
      = ∑ t ∈ s, ∑ j : Fin m, (if f j = t then c j else 0) • x j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, Finset.sum_ite_eq]
  by_cases hj : f j ∈ s
  · rw [if_pos hj]
  · rw [if_neg hj, (h j).resolve_left hj]

/-- A combination of translations without identity term is a finite sum of elements,
each supported in one non-identity conjugacy class. -/
theorem exists_translationSum_eq_sum_conjClasses {m : ℕ} {c : Fin m → ℂ} {γ : Fin m → G}
    (hc : ∀ j, γ j = 1 → c j = 0) :
    ∃ (S : Finset (ConjClasses G)) (x : ConjClasses G → ReducedGroupCStar G),
      (∀ t ∈ S, t ≠ ConjClasses.mk (1 : G)) ∧
        (∀ t ∈ S, IsConjClassCombination G t (x t)) ∧
          ∑ j : Fin m, c j • reducedLeftRegular G (γ j) = ∑ t ∈ S, x t := by
  classical
  refine ⟨(Finset.univ.image (fun j : Fin m ↦ ConjClasses.mk (γ j))).erase
      (ConjClasses.mk (1 : G)),
    fun t ↦ ∑ j : Fin m,
      (if ConjClasses.mk (γ j) = t then c j else 0) • reducedLeftRegular G (γ j),
    fun t ht ↦ (Finset.mem_erase.mp ht).1, fun t _ ↦ ?_, ?_⟩
  · refine ⟨m, fun j ↦ if ConjClasses.mk (γ j) = t then c j else 0, γ, fun j ↦ ?_, rfl⟩
    by_cases hj : ConjClasses.mk (γ j) = t
    · exact Or.inr hj
    · exact Or.inl (if_neg hj)
  · refine sum_smul_eq_sum_sum_ite_smul c (fun j ↦ reducedLeftRegular G (γ j))
      (fun j ↦ ConjClasses.mk (γ j)) fun j ↦ ?_
    by_cases hj : γ j = 1
    · exact Or.inr (hc j hj)
    · exact Or.inl (Finset.mem_erase.mpr
        ⟨fun h1 ↦ hj (eq_one_of_conjClasses_mk_eq_one G h1),
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)

/-! ## The estimate -/

/-- A sum over `s` has norm at most `δ`, if each term has norm at most
`δ / (|s| + 1)`. -/
theorem norm_sum_le_of_forall_le_div {ι E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i ∈ s, ‖f i‖ ≤ δ / ((s.card : ℝ) + 1)) : ‖∑ i ∈ s, f i‖ ≤ δ := by
  have hs : (0 : ℝ) < (s.card : ℝ) + 1 := Nat.cast_add_one_pos _
  calc ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, δ / ((s.card : ℝ) + 1) := Finset.sum_le_sum h
    _ = (s.card : ℝ) * (δ / ((s.card : ℝ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ δ := by
        rw [← mul_div_assoc, div_le_iff₀ hs]
        nlinarith [hδ, hs]

/-- A combination of translations without identity term has an average of norm at
most `δ`: one average, small on every conjugacy class it meets. -/
theorem exists_norm_average_translationSum_le (h : SingleClassAveragingEstimate G)
    {m : ℕ} {c : Fin m → ℂ} {γ : Fin m → G} (hc : ∀ j, γ j = 1 → c j = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (g : Fin n → G), 0 < n ∧
      ‖(n : ℂ)⁻¹ • ∑ i : Fin n, reducedLeftRegular G (g i) *
          (∑ j : Fin m, c j • reducedLeftRegular G (γ j)) *
          star (reducedLeftRegular G (g i))‖ ≤ δ := by
  obtain ⟨S, x, hne, hx, hsum⟩ := exists_translationSum_eq_sum_conjClasses G hc
  have hS : (0 : ℝ) < (S.card : ℝ) + 1 := Nat.cast_add_one_pos _
  obtain ⟨n, g, hn, hsmall⟩ :=
    exists_average_small_on_finset G h S x hne hx _ (div_pos hδ hS)
  refine ⟨n, g, hn, ?_⟩
  rw [hsum, reducedAverage_sum G S x g]
  exact norm_sum_le_of_forall_le_div S _ hδ.le hsmall

/-- **The full averaging estimate follows from the single-class one.**

The support of an approximant meets finitely many conjugacy classes; averaging
preserves that decomposition, is a contraction, and composes, so the classes can
be killed one at a time and the composite is still one average. -/
theorem powersAveragingEstimate_of_singleClass
    (h : SingleClassAveragingEstimate G) : PowersAveragingEstimate G := by
  intro a hτa ε hε
  have hδ : 0 < ε / 4 := by positivity
  -- Approximate `a` by a finite combination of translations without identity term.
  obtain ⟨m, c, γ, hc, hab⟩ := exists_translationSum_norm_sub_lt G hτa hδ
  -- One average, small on every class of that combination at once.
  obtain ⟨n, g, hn, hest⟩ := exists_norm_average_translationSum_le G h hc hδ
  -- Averaging is a contraction, which carries the estimate to `a`.
  refine ⟨n, g, hn, ?_⟩
  exact ((norm_reducedAverage_le_add G a _ hn g).trans
    (add_le_add hab.le hest)).trans (by linarith)

end

end ReducedGroupCStarTrace
end GroupApproximation

open GroupApproximation.ReducedGroupCStarTrace

#audit_axioms eq_one_of_conjClasses_mk_eq_one
#audit_axioms powersAveragingEstimate_of_singleClass
#audit_axioms IsConjClassCombination
#audit_axioms SingleClassAveragingEstimate
#audit_axioms conjClasses_mk_conj
#audit_axioms isConjClassCombination_average
#audit_axioms reducedAverage_sum
#audit_axioms exists_average_small_on_finset
