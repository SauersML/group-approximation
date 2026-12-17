import GroupApproximation.BrinKazhdan.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.SymmDiff
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Property (T) and sets that are moved by finitely many points

Let a group act on a set `X`, and let `A` be a subset such that every `g` changes `A` in finitely many points only. If the
group has property (T), then the number of changed points is bounded: `HasPropertyT.exists_ncard_symmDiff_le`.

This is one direction of Theorem 2.1 of G. Robertson and T. Steger, *Negative definite kernels and a dynamical
characterization of property (T) for countable groups*, Ergodic Theory Dynam. Systems 18 (1998) 247-253, for the counting
measure. There it comes from the theorem of Delorme and Guichardet; here the unitary representation is written down. Y.
Cornulier, *Group actions with commensurated subsets, wallings and cubings* (arXiv:1302.5982), treats the case of the
counting measure under the name Property FW.

* `HasPropertyT.exists_displacement_le`: in a group with property (T), a vector that is moved little by the Kazhdan set is
  moved little by the whole group, because it is close to an invariant vector;
* `inner_feature`: for `0 < c < 1` there are unit vectors, one for each finite set `S`, with inner products
  `c ^ |S ∆ T|`. They are explicit in a Hilbert space with one basis vector for each finite set;
* `exists_unitary_extension`: a permutation of a family with dense span that preserves the inner products comes from a
  unitary operator. Applied to the sets that differ from `A` in finitely many points, this gives a unitary
  representation in which `g` moves the vector of `A` by an amount that depends only on the number of changed points.
-/

set_option autoImplicit false

namespace GroupApproximation
namespace BrinKazhdan

open scoped symmDiff Finset

noncomputable section

/-! ### Small displacements -/

section Displacement

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem unitary_inv_apply (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (g : G) (x : E) : ρ g⁻¹ (ρ g x) = x := by
  have h : ρ (g⁻¹ * g) x = ρ g⁻¹ (ρ g x) := by
    rw [map_mul]
    rfl
  rw [← h, inv_mul_cancel, map_one]
  rfl

theorem unitary_apply_inv (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (g : G) (x : E) : ρ g (ρ g⁻¹ x) = x := by
  have h := unitary_inv_apply ρ g⁻¹ x
  rwa [inv_inv] at h

/-- The invariant vectors of a unitary representation. -/
def invariants (ρ : G →* (E ≃ₗᵢ[ℂ] E)) : Submodule ℂ E where
  carrier := {x | ∀ g, ρ g x = x}
  add_mem' := by
    intro x y hx hy
    have hx' : ∀ g, ρ g x = x := hx
    have hy' : ∀ g, ρ g y = y := hy
    show ∀ g, ρ g (x + y) = x + y
    intro g
    rw [map_add, hx' g, hy' g]
  zero_mem' := by
    show ∀ g, ρ g (0 : E) = 0
    intro g
    exact map_zero (ρ g)
  smul_mem' := by
    intro c x hx
    have hx' : ∀ g, ρ g x = x := hx
    show ∀ g, ρ g (c • x) = c • x
    intro g
    rw [(ρ g).map_smul, hx' g]

theorem mem_invariants {ρ : G →* (E ≃ₗᵢ[ℂ] E)} {x : E} : x ∈ invariants ρ ↔ ∀ g, ρ g x = x := Iff.rfl

theorem isClosed_invariants (ρ : G →* (E ≃ₗᵢ[ℂ] E)) : IsClosed (invariants ρ : Set E) := by
  have h : (invariants ρ : Set E) = ⋂ g, {x | ρ g x = x} := by
    ext x
    rw [Set.mem_iInter]
    exact Iff.rfl
  rw [h]
  exact isClosed_iInter fun g ↦ isClosed_eq (ρ g).continuous continuous_id

/-- The operators of a unitary representation preserve the orthogonal complement of the invariant vectors. -/
theorem rep_mem_orthogonal (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (g : G) {y : E} (hy : y ∈ (invariants ρ)ᗮ) :
    ρ g y ∈ (invariants ρ)ᗮ := by
  rw [Submodule.mem_orthogonal] at hy ⊢
  intro u hu
  have h := (ρ g).inner_map_map u y
  rw [mem_invariants.1 hu g, hy u hu] at h
  exact h

/-- The representation on the orthogonal complement of the invariant vectors. -/
def onOrthogonal (ρ : G →* (E ≃ₗᵢ[ℂ] E)) : G →* ((invariants ρ)ᗮ ≃ₗᵢ[ℂ] (invariants ρ)ᗮ) where
  toFun g :=
    { toFun := fun y ↦ ⟨ρ g y, rep_mem_orthogonal ρ g y.2⟩
      map_add' := fun y z ↦ Subtype.ext ((ρ g).map_add y z)
      map_smul' := fun c y ↦ Subtype.ext ((ρ g).map_smul c y)
      invFun := fun y ↦ ⟨ρ g⁻¹ y, rep_mem_orthogonal ρ g⁻¹ y.2⟩
      left_inv := fun y ↦ Subtype.ext (unitary_inv_apply ρ g y)
      right_inv := fun y ↦ Subtype.ext (unitary_apply_inv ρ g y)
      norm_map' := fun y ↦ (ρ g).norm_map y }
  map_one' := by
    refine LinearIsometryEquiv.ext fun y ↦ Subtype.ext ?_
    show ρ 1 (y : E) = y
    rw [map_one]
    rfl
  map_mul' g h := by
    refine LinearIsometryEquiv.ext fun y ↦ Subtype.ext ?_
    show ρ (g * h) (y : E) = ρ g (ρ h y)
    rw [map_mul]
    rfl

theorem coe_onOrthogonal (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (g : G) (y : (invariants ρ)ᗮ) :
    ((onOrthogonal ρ g y : (invariants ρ)ᗮ) : E) = ρ g y := rfl

end Displacement

/-- **In a group with property (T) small displacements by a Kazhdan set are small displacements by the whole group.** -/
theorem HasPropertyT.exists_displacement_le {G : Type} [Group G] (hT : HasPropertyT G) :
    ∃ (Q : Finset G) (ε : ℝ), 0 < ε ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (x : E) (δ : ℝ), 0 ≤ δ → (∀ q ∈ Q, ‖ρ q x - x‖ ≤ δ) →
          ∀ g, ε * ‖ρ g x - x‖ ≤ 2 * δ := by
  obtain ⟨Q, ε, hε, hQ⟩ := hT
  refine ⟨Q, ε, hε, fun E _ _ _ ρ x δ hδ hx g ↦ ?_⟩
  have hK : CompleteSpace (invariants ρ) := (isClosed_invariants ρ).completeSpace_coe
  -- split `x` into an invariant vector `p` and a vector `m` orthogonal to all invariant vectors
  obtain ⟨p, m, hp, hm, rfl⟩ : ∃ p m : E, p ∈ invariants ρ ∧ m ∈ (invariants ρ)ᗮ ∧ p + m = x :=
    ⟨(invariants ρ).starProjection x, x - (invariants ρ).starProjection x,
      Submodule.starProjection_apply_mem _ x, Submodule.sub_starProjection_mem_orthogonal x,
      add_sub_cancel _ _⟩
  have hd : ∀ h, ρ h (p + m) - (p + m) = ρ h m - m := by
    intro h
    rw [map_add, mem_invariants.1 hp h, add_sub_add_left_eq_sub]
  have key : ε * ‖m‖ ≤ δ := by
    by_contra hlt
    have hlt' : δ < ε * ‖m‖ := not_le.1 hlt
    have hm0 : 0 < ‖m‖ := by
      rcases (norm_nonneg m).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at hlt'
        exact absurd hδ (not_le.2 hlt')
      · exact h0
    have hc : ‖((‖m‖⁻¹ : ℝ) : ℂ)‖ = ‖m‖⁻¹ := by
      rw [Complex.norm_real, norm_inv, norm_norm]
    let y : (invariants ρ)ᗮ := ⟨m, hm⟩
    have hy : ‖y‖ = ‖m‖ := rfl
    obtain ⟨z, hz0, hz⟩ := hQ (invariants ρ)ᗮ (onOrthogonal ρ) (((‖m‖⁻¹ : ℝ) : ℂ) • y)
      (by rw [norm_smul, hc, hy, inv_mul_cancel₀ hm0.ne']) (fun q hq ↦ by
        have h1 : ‖onOrthogonal ρ q y - y‖ ≤ δ := by
          have h2 := hx q hq
          rw [hd q] at h2
          exact h2
        rw [map_smul, ← smul_sub, norm_smul, hc, inv_mul_lt_iff₀ hm0, mul_comm]
        exact lt_of_le_of_lt h1 hlt')
    have h3 : (z : E) ∈ invariants ρ := mem_invariants.2 fun h ↦ congrArg Subtype.val (hz h)
    have h4 : inner ℂ (z : E) (z : E) = 0 := Submodule.inner_right_of_mem_orthogonal h3 z.2
    exact hz0 (Subtype.ext (inner_self_eq_zero.1 h4))
  rw [hd g]
  have h5 : ‖ρ g m - m‖ ≤ ‖m‖ + ‖m‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [(ρ g).norm_map]
  have h6 := mul_le_mul_of_nonneg_left h5 hε.le
  rw [mul_add] at h6
  linarith

/-! ### Extending permutations to unitary operators -/

section Extension

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem norm_eq_of_inner_eq {x y : H} (h : inner ℂ x x = inner ℂ y y) : ‖x‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).1 ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x, ← inner_self_eq_norm_sq (𝕜 := ℂ) y, h]

theorem inner_linearCombination (w : I → H) (l : I →₀ ℂ) :
    inner ℂ (Finsupp.linearCombination ℂ w l) (Finsupp.linearCombination ℂ w l) =
      ∑ i ∈ l.support, ∑ j ∈ l.support, starRingEnd ℂ (l i) * (l j * inner ℂ (w i) (w j)) := by
  have h : Finsupp.linearCombination ℂ w l = ∑ i ∈ l.support, l i • w i := Finsupp.linearCombination_apply ℂ l
  rw [h, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_smul_right]

theorem denseRange_linearCombination {v : I → H}
    (h : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤) :
    DenseRange (Finsupp.linearCombination ℂ v) := by
  have h1 : Dense (Submodule.span ℂ (Set.range v) : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 h
  rw [← Finsupp.range_linearCombination, LinearMap.coe_range] at h1
  exact h1

/-- **Permutations of a family of vectors that preserve all inner products extend to a unitary representation**, when the
family spans a dense subspace. -/
theorem exists_unitary_extension [CompleteSpace H] {G : Type*} [Group G] (φ : G →* Equiv.Perm I) (v : I → H)
    (hv : DenseRange (Finsupp.linearCombination ℂ v))
    (hφ : ∀ g i j, inner ℂ (v (φ g i)) (v (φ g j)) = inner ℂ (v i) (v j)) :
    ∃ ρ : G →* (H ≃ₗᵢ[ℂ] H), ∀ g i, ρ g (v i) = v (φ g i) := by
  have hex : ∀ g, ∃ A : H ≃ₗᵢ[ℂ] H, ∀ i, A (v i) = v (φ g i) := by
    intro g
    let f : (I →₀ ℂ) ≃ₗ[ℂ] (I →₀ ℂ) := Finsupp.domLCongr (φ g)
    have h1 : ∀ l : I →₀ ℂ,
        Finsupp.linearCombination ℂ v (f l) = Finsupp.linearCombination ℂ (v ∘ φ g) l :=
      fun l ↦ Finsupp.linearCombination_equivMapDomain ℂ (φ g) l
    have h2 : ∀ l : I →₀ ℂ, ‖Finsupp.linearCombination ℂ v (f l)‖ = ‖Finsupp.linearCombination ℂ v l‖ := by
      intro l
      rw [h1 l]
      refine norm_eq_of_inner_eq ?_
      rw [inner_linearCombination, inner_linearCombination]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Function.comp_apply, Function.comp_apply, hφ g i j]
    refine ⟨f.extendOfIsometry (Finsupp.linearCombination ℂ v) (Finsupp.linearCombination ℂ v) hv hv h2,
      fun i ↦ ?_⟩
    have h3 := f.extendOfIsometry_eq (Finsupp.linearCombination ℂ v) (Finsupp.linearCombination ℂ v) hv hv h2
      (Finsupp.single i 1)
    rw [h1, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul] at h3
    exact h3
  choose U hU using hex
  have key : ∀ A B : H ≃ₗᵢ[ℂ] H, (∀ i, A (v i) = B (v i)) → A = B := by
    intro A B h
    have h4 : (A : H → H) = B := by
      refine hv.equalizer A.continuous B.continuous (funext fun l ↦ ?_)
      show A (Finsupp.linearCombination ℂ v l) = B (Finsupp.linearCombination ℂ v l)
      have h5 : Finsupp.linearCombination ℂ v l = ∑ i ∈ l.support, l i • v i :=
        Finsupp.linearCombination_apply ℂ l
      rw [h5, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, h i]
    exact LinearIsometryEquiv.ext fun x ↦ congrFun h4 x
  refine ⟨{ toFun := U, map_one' := key _ _ fun i ↦ ?_, map_mul' := fun g h ↦ key _ _ fun i ↦ ?_ }, hU⟩
  · rw [hU 1 i, map_one]
    rfl
  · rw [hU (g * h) i, map_mul]
    show v (φ g (φ h i)) = U g (U h (v i))
    rw [hU h i, hU g (φ h i)]

end Extension

/-! ### Vectors with inner products `c ^ |S ∆ T|` -/

section Feature

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The vector of the finite set `S`: a sum over all subsets `U` of `S`, with weights `t ^ |U|`. -/
def feature (b : Finset X → H) (c t : ℂ) (S : Finset X) : H := c ^ #S • ∑ U ∈ S.powerset, t ^ #U • b U

theorem inner_feature [DecidableEq X] {b : Finset X → H} (hb : Orthonormal ℂ b) {c t : ℂ}
    (hc : starRingEnd ℂ c = c) (ht : starRingEnd ℂ t = t) (hct : c ^ 2 * (1 + t ^ 2) = 1) (S T : Finset X) :
    inner ℂ (feature b c t S) (feature b c t T) = c ^ #(S ∆ T) := by
  have h1 : inner ℂ (∑ U ∈ S.powerset, t ^ #U • b U) (∑ V ∈ T.powerset, t ^ #V • b V) =
      (t ^ 2 + 1) ^ #(S ∩ T) := by
    have h2 : ∀ U ∈ S.powerset, inner ℂ (t ^ #U • b U) (∑ V ∈ T.powerset, t ^ #V • b V) =
        if U ∈ T.powerset then (t ^ 2) ^ #U else 0 := by
      intro U _
      have h3 : ∀ V ∈ T.powerset, inner ℂ (t ^ #U • b U) (t ^ #V • b V) =
          if U = V then (t ^ 2) ^ #U else 0 := by
        intro V _
        rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 hb U V, map_pow, ht]
        by_cases h : U = V
        · subst h
          rw [if_pos rfl, if_pos rfl]
          ring
        · rw [if_neg h, if_neg h, mul_zero, mul_zero]
      rw [inner_sum, Finset.sum_congr rfl h3, Finset.sum_ite_eq]
    have h4 : S.powerset.filter (fun U ↦ U ∈ T.powerset) = (S ∩ T).powerset := by
      ext U
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset, Finset.mem_powerset,
        Finset.subset_inter_iff]
    have h5 := Finset.sum_pow_mul_eq_add_pow (t ^ 2) 1 (S ∩ T)
    simp only [one_pow, mul_one] at h5
    rw [sum_inner, Finset.sum_congr rfl h2, ← Finset.sum_filter, h4, h5]
  have e1 : #(S \ T) + #(S ∩ T) = #S := Finset.card_sdiff_add_card_inter S T
  have e2 : #(T \ S) + #(S ∩ T) = #T := by
    rw [Finset.inter_comm S T]
    exact Finset.card_sdiff_add_card_inter T S
  have e3 : #(S ∆ T) = #(S \ T) + #(T \ S) := by
    rw [symmDiff_def]
    exact Finset.card_union_eq_card_add_card.2 disjoint_sdiff_sdiff
  have key : ∀ i j k : ℕ, c ^ (i + k) * (c ^ (j + k) * (t ^ 2 + 1) ^ k) = c ^ (i + j) := by
    intro i j k
    have h6 : (c ^ 2) ^ k * (t ^ 2 + 1) ^ k = 1 := by
      rw [← mul_pow, add_comm (t ^ 2) 1, hct, one_pow]
    calc c ^ (i + k) * (c ^ (j + k) * (t ^ 2 + 1) ^ k)
        = c ^ (i + j) * ((c ^ 2) ^ k * (t ^ 2 + 1) ^ k) := by ring
      _ = c ^ (i + j) := by rw [h6, mul_one]
  rw [feature, feature, inner_smul_left, inner_smul_right, h1, map_pow, hc, ← e1, ← e2, e3]
  exact key _ _ _

/-- The vectors of the finite sets span everything that the vectors `b S` span. -/
theorem mem_span_feature {b : Finset X → H} {c t : ℂ} (hc : c ≠ 0) (ht : t ≠ 0) (S : Finset X) :
    b S ∈ Submodule.span ℂ (Set.range (feature b c t)) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    have h1 : t ^ #S • b S + ∑ U ∈ S.powerset.erase S, t ^ #U • b U = ∑ U ∈ S.powerset, t ^ #U • b U :=
      Finset.add_sum_erase _ (fun U ↦ t ^ #U • b U) (Finset.mem_powerset_self S)
    have h2 : ∑ U ∈ S.powerset, t ^ #U • b U ∈ Submodule.span ℂ (Set.range (feature b c t)) := by
      have h0 : feature b c t S ∈ Submodule.span ℂ (Set.range (feature b c t)) :=
        Submodule.subset_span (Set.mem_range_self S)
      have h := Submodule.smul_mem _ (c ^ #S)⁻¹ h0
      rw [feature, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc), one_smul] at h
      exact h
    have h3 : ∑ U ∈ S.powerset.erase S, t ^ #U • b U ∈ Submodule.span ℂ (Set.range (feature b c t)) := by
      refine Submodule.sum_mem _ fun U hU ↦ Submodule.smul_mem _ _ (ih U ?_)
      obtain ⟨hne, hU'⟩ := Finset.mem_erase.1 hU
      exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.mem_powerset.1 hU', hne⟩
    rw [← h1] at h2
    have h4 := Submodule.smul_mem _ (t ^ #S)⁻¹ ((Submodule.add_mem_iff_left _ h3).1 h2)
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht), one_smul] at h4
    exact h4

end Feature

/-! ### Sets that differ from `A` in finitely many points -/

section Commensurate

variable {X : Type*}

/-- The subsets of `X` that differ from `A` in finitely many points. -/
abbrev Commensurate (A : Set X) := {B : Set X // (B ∆ A).Finite}

/-- A group that changes `A` in finitely many points permutes these subsets. -/
def permSets {G : Type*} [Group G] (φ : G →* Equiv.Perm X) {A : Set X} (hA : ∀ g, ((φ g '' A) ∆ A).Finite) :
    G →* Equiv.Perm (Commensurate A) :=
  MonoidHom.toHomPerm
    { toFun := fun g B ↦ ⟨φ g '' B.1, by
        have h : (φ g '' (B.1 ∆ A)).Finite := B.2.image _
        rw [Set.image_symmDiff (φ g).injective] at h
        exact (h.union (hA g)).subset (symmDiff_triangle (φ g '' B.1) (φ g '' A) A)⟩
      map_one' := funext fun B ↦ Subtype.ext (by
        show φ 1 '' B.1 = B.1
        rw [map_one, Equiv.Perm.coe_one, Set.image_id])
      map_mul' := fun g h ↦ funext fun B ↦ Subtype.ext (by
        show φ (g * h) '' B.1 = φ g '' (φ h '' B.1)
        rw [map_mul, Equiv.Perm.coe_mul, Set.image_comp]) }

theorem coe_permSets {G : Type*} [Group G] (φ : G →* Equiv.Perm X) {A : Set X}
    (hA : ∀ g, ((φ g '' A) ∆ A).Finite) (g : G) (B : Commensurate A) :
    (permSets φ hA g B).1 = φ g '' B.1 := rfl

theorem ncard_permSets {G : Type*} [Group G] (φ : G →* Equiv.Perm X) {A : Set X}
    (hA : ∀ g, ((φ g '' A) ∆ A).Finite) (g : G) (B C : Commensurate A) :
    ((permSets φ hA g B).1 ∆ (permSets φ hA g C).1).ncard = (B.1 ∆ C.1).ncard := by
  rw [coe_permSets, coe_permSets, ← Set.image_symmDiff (φ g).injective,
    Set.ncard_image_of_injective _ (φ g).injective]

theorem card_symmDiff_toFinset [DecidableEq X] {A : Set X} (B C : Commensurate A) :
    #(B.2.toFinset ∆ C.2.toFinset) = (B.1 ∆ C.1).ncard := by
  rw [← Set.ncard_coe_finset, Finset.coe_symmDiff, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset,
    symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]

end Commensurate

/-! ### The theorem -/

/-- A number below `1` whose first `M` powers are close to `1`. -/
theorem exists_powers_near_one (M : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ m ≤ M, 1 - η ≤ c ^ m := by
  have hM : (0 : ℝ) < M + 1 := by positivity
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 2 ∧ s * (M + 1) ≤ η :=
    ⟨min (1 / 2) (η / (M + 1)), lt_min (by norm_num) (div_pos hη hM), min_le_left _ _,
      (le_div_iff₀ hM).1 (min_le_right _ _)⟩
  refine ⟨1 - s, by linarith, by linarith, fun m hm ↦ ?_⟩
  have h1 : (m : ℝ) ≤ M := Nat.cast_le.2 hm
  have h2 : (m : ℝ) * s ≤ (M + 1) * s := mul_le_mul_of_nonneg_right (by linarith) hs.le
  have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -s by linarith) m
  rw [← sub_eq_add_neg, mul_neg] at h3
  linarith

/-- The weight that belongs to `c`. -/
theorem exists_weight {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (1 + t ^ 2) = 1 := by
  have h2 : 0 < c ^ 2 := by positivity
  have h1 : 1 < 1 / c ^ 2 := by
    rw [lt_div_iff₀ h2, one_mul]
    exact pow_lt_one₀ hc0.le hc1 two_ne_zero
  have h3 : 0 < 1 / c ^ 2 - 1 := by linarith
  refine ⟨Real.sqrt (1 / c ^ 2 - 1), Real.sqrt_pos.2 h3, ?_⟩
  rw [Real.sq_sqrt h3.le, add_sub_cancel, mul_one_div_cancel h2.ne']

/-- **In a group with property (T), a set that every element changes in finitely many points is changed in boundedly many
points.** -/
theorem HasPropertyT.exists_ncard_symmDiff_le {G X : Type} [Group G] (hT : HasPropertyT G)
    (φ : G →* Equiv.Perm X) {A : Set X} (hA : ∀ g, ((φ g '' A) ∆ A).Finite) :
    ∃ N : ℕ, ∀ g, ((φ g '' A) ∆ A).ncard ≤ N := by
  classical
  obtain ⟨Q, ε, hε, hQ⟩ := hT.exists_displacement_le
  obtain ⟨c, hc0, hc1, hc⟩ := exists_powers_near_one (Q.sup fun q ↦ ((φ q '' A) ∆ A).ncard)
    (show 0 < ε ^ 2 / 8 by positivity)
  obtain ⟨t, ht0, hct⟩ := exists_weight hc0 hc1
  have hct' : (c : ℂ) ^ 2 * (1 + (t : ℂ) ^ 2) = 1 := by exact_mod_cast hct
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc0.ne'
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
  -- the unit vectors of the sets that differ from `A` in finitely many points
  let b : HilbertBasis (Finset X) ℂ (lp (fun _ : Finset X ↦ ℂ) 2) := default
  let v : Commensurate A → lp (fun _ : Finset X ↦ ℂ) 2 := fun B ↦ feature b c t B.2.toFinset
  have hinner : ∀ B C : Commensurate A, inner ℂ (v B) (v C) = (c : ℂ) ^ (B.1 ∆ C.1).ncard := by
    intro B C
    rw [← card_symmDiff_toFinset B C]
    exact inner_feature b.orthonormal (Complex.conj_ofReal c) (Complex.conj_ofReal t) hct' _ _
  have hspan : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by
    refine top_unique (le_trans (le_of_eq b.dense_span.symm)
      (Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)))
    rintro _ ⟨S, rfl⟩
    show b S ∈ Submodule.span ℂ (Set.range v)
    refine Submodule.span_mono ?_ (mem_span_feature (b := b) hc' ht' S)
    rintro _ ⟨T, rfl⟩
    have h1 : ((T : Set X) ∆ A) ∆ A = T := symmDiff_symmDiff_cancel_right _ _
    have h2 : (((T : Set X) ∆ A) ∆ A).Finite := by
      rw [h1]
      exact T.finite_toSet
    refine ⟨⟨(T : Set X) ∆ A, h2⟩, congrArg (feature b c t) (Finset.coe_injective ?_)⟩
    rw [Set.Finite.coe_toFinset]
    exact h1
  obtain ⟨ρ, hρ⟩ := exists_unitary_extension (permSets φ hA) v (denseRange_linearCombination hspan)
    (fun g B C ↦ by rw [hinner, hinner, ncard_permSets])
  -- the distance of two of these vectors
  have hnorm : ∀ B : Commensurate A, ‖v B‖ ^ 2 = 1 := by
    intro B
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner, symmDiff_self, Set.bot_eq_empty, Set.ncard_empty, pow_zero]
    exact RCLike.one_re
  have hdist : ∀ B C : Commensurate A, ‖v B - v C‖ ^ 2 = 2 - 2 * c ^ (B.1 ∆ C.1).ncard := by
    intro B C
    have h1 : RCLike.re (inner ℂ (v B) (v C)) = c ^ (B.1 ∆ C.1).ncard := by
      rw [hinner, ← Complex.ofReal_pow]
      exact Complex.ofReal_re _
    rw [norm_sub_sq (𝕜 := ℂ), hnorm, hnorm, h1]
    ring
  let A₀ : Commensurate A := ⟨A, by
    rw [symmDiff_self]
    exact Set.finite_empty⟩
  have hmove : ∀ g, ‖ρ g (v A₀) - v A₀‖ ^ 2 = 2 - 2 * c ^ ((φ g '' A) ∆ A).ncard := by
    intro g
    have h := hdist (permSets φ hA g A₀) A₀
    rw [← hρ g A₀] at h
    exact h
  have hsmall : ∀ q ∈ Q, ‖ρ q (v A₀) - v A₀‖ ≤ ε / 2 := by
    intro q hq
    refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 ?_
    have h0 : ((φ q '' A) ∆ A).ncard ≤ Q.sup fun q ↦ ((φ q '' A) ∆ A).ncard :=
      Finset.le_sup (f := fun q ↦ ((φ q '' A) ∆ A).ncard) hq
    have h1 := hc _ h0
    have h2 : (ε / 2) ^ 2 = 2 * (ε ^ 2 / 8) := by ring
    rw [hmove q, h2]
    linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hc1
  refine ⟨N, fun g ↦ ?_⟩
  by_contra hlt
  have h1 := hQ _ ρ (v A₀) (ε / 2) (by linarith) hsmall g
  have h2 : ‖ρ g (v A₀) - v A₀‖ ≤ 1 := le_of_mul_le_mul_left (by linarith) hε
  have h3 : ‖ρ g (v A₀) - v A₀‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
  have h4 : c ^ ((φ g '' A) ∆ A).ncard ≤ c ^ N := pow_le_pow_of_le_one hc0.le hc1.le (not_le.1 hlt).le
  rw [hmove g] at h3
  linarith

end

end BrinKazhdan
end GroupApproximation
