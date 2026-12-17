/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BurtonKechris324.Solution

/-!
# Tests of the definitions

Each definition of the shared block is tried on a case where it holds and on a case where it fails,
so that a definition that is accidentally always true or always false is caught. For the
co-induced action the two cases are an element that acts as the identity and one that does not.
`Problem324` is decided by the compared theorem itself.
Nothing here is part of the compared statement.
-/

set_option autoImplicit false

namespace BurtonKechris324

open MeasureTheory

/-! ### Weak containment -/

/-- Every action is weakly contained in itself. -/
example {G X : Type} [MeasurableSpace X] (a : G → X → X) (μ : Measure X) :
    WeaklyContained a μ a μ := by
  intro n S hS F ε hε
  refine ⟨S, hS, fun γ _ i j => ?_⟩
  rw [sub_self, abs_zero]
  exact hε

/-- An action on a space with a set of measure `1/2` is not weakly contained in an action on a
point. -/
example : ¬ WeaklyContained (fun (_ : Δ) (x : TwoDual A) => x) (haar A)
    (fun (_ : Δ) (y : Unit) => y) (Measure.dirac ()) := by
  intro h
  obtain ⟨B, _, hB⟩ := h 1 (fun _ => kernel u₁) (fun _ => measurableSet_kernel u₁) {1} (1 / 4)
    (by norm_num)
  have h1 : |(haar A).real ((fun x => x) '' kernel u₁ ∩ kernel u₁)
      - (Measure.dirac ()).real ((fun y => y) '' B 0 ∩ B 0)| < 1 / 4 :=
    hB 1 (Finset.mem_singleton_self 1) 0 0
  have h2 : (haar A).real (kernel u₁) = 1 / 2 := real_character (isWalsh_chi A) u₁_ne
  rw [Set.image_id', Set.image_id', Set.inter_self, Set.inter_self, h2] at h1
  rcases Set.eq_empty_or_nonempty (B 0) with h3 | ⟨y, h3⟩
  · rw [h3, measureReal_empty] at h1
    have h4 := abs_lt.mp h1
    linarith [h4.2]
  · rw [Set.eq_univ_of_forall (s := B 0) fun _ => h3, probReal_univ] at h1
    have h4 := abs_lt.mp h1
    linarith [h4.1]

/-! ### Representatives of the cosets -/

/-- Any choice of an element in each coset is a section. -/
example {G : Type} [Group G] (H : Subgroup G) : IsSection H (Quotient.out : G ⧸ H → G) :=
  fun c => QuotientGroup.out_eq' c

/-- A constant map is not a section if there are two cosets. -/
example (δ : Δ) : ¬ IsSection Γ (fun _ : Δ ⧸ Γ => δ) := by
  intro h
  have := infinite_quotient
  obtain ⟨c, d, hcd⟩ := exists_pair_ne (Δ ⧸ Γ)
  exact hcd ((h c).symm.trans (h d))

/-! ### The co-induced action -/

/-- The unit acts as the identity. -/
example {G X : Type} [Group G] [MulAction G X] {H : Subgroup G} {σ : G ⧸ H → G}
    (hσ : IsSection H σ) (y : G ⧸ H → X) : coinduced (X := X) hσ 1 y = y := coinduced_one hσ y

/-- The generator of `ℤ` does not act as the identity: it moves the coordinates. -/
example {σ : Δ ⧸ Γ → Δ} (hσ : IsSection Γ σ) :
    ∃ y : Δ ⧸ Γ → TwoDual A, coinduced (X := TwoDual A) hσ shift y ≠ y := by
  classical
  obtain ⟨x, hx⟩ := exists_dual u₁_ne
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at hx
    exact absurd (show (0 : ZMod 2) = 1 from hx) (by decide)
  obtain ⟨c⟩ : Nonempty (Δ ⧸ Γ) := ⟨QuotientGroup.mk 1⟩
  have hne : shift • c ≠ c := by
    intro h
    have h1 := congrArg level h
    rw [level_smul] at h1
    have h2 : Multiplicative.ofAdd (1 : ℤ) = 1 := mul_eq_right.mp h1
    exact one_ne_zero (ofAdd_eq_one.mp h2)
  refine ⟨fun d => if d = c then x else 0, fun h => ?_⟩
  have h1 : coinduced (X := TwoDual A) hσ shift (fun d => if d = c then x else 0) (shift • c)
      = if shift • c = c then x else 0 := congrFun h (shift • c)
  have h2 : coinduced (X := TwoDual A) hσ shift (fun d => if d = c then x else 0) (shift • c)
      = ((σ (shift • c))⁻¹ * (shift * σ (shift⁻¹ • shift • c)))
        • (if shift⁻¹ • shift • c = c then x else 0) := coinduced_apply hσ shift _ _
  rw [h2, ite_eq_left (inv_smul_smul shift c), ite_eq_right hne] at h1
  exact hx0 (smul_left_cancel _ (h1.trans (TwoDual.smul_zero _).symm))

/-! ### Amenable actions -/

/-- The action of `SL₃(𝔽₂[t]) × ℤ` on the cosets of the first factor is amenable. -/
example : ActsAmenably Δ (Δ ⧸ Γ) := actsAmenably

/-- No action on the empty set is amenable: the total mass has to be `1`. -/
example (G : Type) [SMul G Empty] : ¬ ActsAmenably G Empty := by
  rintro ⟨m, _, h1, h2, _⟩
  have h3 := h2 ∅ ∅ (Set.disjoint_empty ∅)
  rw [Set.union_self] at h3
  have h4 : (Set.univ : Set Empty) = ∅ := Set.eq_empty_of_forall_notMem fun x => x.elim
  rw [h4] at h1
  linarith

/-! ### Counterexamples -/

/-- The first example. -/
example : IsCounterexample Δ Γ := isCounterexample

/-- The whole group has index one, so it never gives a counterexample of infinite index. -/
example {G : Type} [Group G] : ¬ IsCounterexample G (⊤ : Subgroup G) := by
  rintro ⟨-, -, -, h, -⟩
  have := QuotientGroup.subsingleton_quotient_top (G := G)
  exact not_finite (G ⧸ (⊤ : Subgroup G))

/-- An element of `F × ℤ` lies in the first factor exactly if its second coordinate is `1`. -/
example {F : Type} [Group F] (g : F × Multiplicative ℤ) : g ∈ firstFactor F ↔ g.2 = 1 :=
  MonoidHom.mem_ker

/-! ### The conclusion of the question -/

/-- In a space with one point, sets given by propositions have measure `0` or `1`. -/
theorem real_of_subsingleton {Z : Type} [MeasurableSpace Z] [Subsingleton Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (f : Z → Z) (P Q : Prop) [Decidable (P ∧ Q)] :
    ν.real (f '' {_z | P} ∩ {_z | Q}) = if P ∧ Q then 1 else 0 := by
  by_cases h : P ∧ Q
  · have h1 : f '' {_z | P} ∩ {_z | Q} = Set.univ :=
      Set.eq_univ_of_forall fun z => ⟨⟨z, h.1, Subsingleton.elim _ _⟩, h.2⟩
    rw [h1, probReal_univ, ite_eq_left h]
  · have h1 : f '' {_z | P} ∩ {_z | Q} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro z ⟨⟨_, hP, _⟩, hQ⟩
      exact h ⟨hP, hQ⟩
    rw [h1, measureReal_empty, ite_eq_right h]

/-- The action on one point is weakly contained in the action that is co-induced from any
subgroup. (One point is an atom, so this case is excluded in `Problem324`.) -/
example {G : Type} [Group G] [MulAction G Unit] {H : Subgroup G} {σ : G ⧸ H → G}
    (hσ : IsSection H σ) : ContainedInCoinduced (X := Unit) (Measure.dirac ()) hσ := by
  classical
  intro n S _ F ε hε
  refine ⟨fun i => {_y | () ∈ S i}, fun i => MeasurableSet.const _, fun γ _ i j => ?_⟩
  have hS : ∀ i, {_x : Unit | () ∈ S i} = S i := fun i => Set.ext fun _ => Iff.rfl
  have h1 := real_of_subsingleton (Measure.dirac ()) (fun x : Unit => γ • x) (() ∈ S i) (() ∈ S j)
  rw [hS i, hS j] at h1
  have h2 := real_of_subsingleton (Measure.infinitePi fun _ : G ⧸ H => Measure.dirac ())
    (coinduced (X := Unit) hσ γ) (() ∈ S i) (() ∈ S j)
  exact (abs_eq_zero.mpr (sub_eq_zero.mpr (h1.trans h2.symm))).trans_lt hε

/-- The action of `SL₃(𝔽₂[t]) × ℤ` on the dual group of `𝔽₂[t]³` is not. -/
example {σ : Δ ⧸ Γ → Δ} (hσ : IsSection Γ σ) :
    ¬ ContainedInCoinduced (X := TwoDual A) (haar A) hσ :=
  not_containedInCoinduced hσ

end BurtonKechris324
