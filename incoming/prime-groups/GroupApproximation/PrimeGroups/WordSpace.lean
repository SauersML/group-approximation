import GroupApproximation.PrimeGroups.Groups
import GroupApproximation.Algebra.WordMetricBall

/-!
# Groups with a word metric

For a finitely generated group with the word metric of a finite symmetric generating set:

* `wordMetricSpace`: the word metric as a metric space; it is left invariant
  (`isIsometricSMul_word`), coarsely connected (`connBy_word`), and its balls are finite
  (`finite_closedBall_word`).
* `coarselyAcyclic_one`: in a coarsely connected space, cycles of dimension `0` can be filled.  So
  for `k = 1` the first condition in the definition of `HasAddresses` is empty for such groups.
* `groupHasAddresses_of_int`: over `ℤ` it is enough to have counters with values in `ℤ`.

No human expert has reviewed this.
-/

universe u v

namespace GroupApproximation.PrimeGroups

open WordMetric

noncomputable section

/-! ## 1. Chains of paths -/

section Paths

variable {R : Type u} [CommRing R] {X : Type v}

theorem bd_pair (x y : X) : bd (simplex [x, y] : Chain R X) = simplex [y] - simplex [x] := by
  rw [bd_cons, bd_cons, bd_nil, map_zero, sub_zero, cone_simplex]

/-- A path from `x` to `y` gives a chain with boundary `[y] - [x]`. -/
theorem exists_path_chain {E : X → X → Prop} {U : Submodule R (Chain R X)}
    (hE : ∀ a b, E a b → simplex [a, b] ∈ U) {x y : X} (h : Relation.ReflTransGen E x y) :
    ∃ p ∈ U, bd p = simplex [y] - simplex [x] := by
  induction h with
  | refl => exact ⟨0, Submodule.zero_mem _, by rw [map_zero, sub_self]⟩
  | tail _ hab ih =>
    obtain ⟨p, hp, e⟩ := ih
    refine ⟨p + simplex [_, _], Submodule.add_mem _ hp (hE _ _ hab), ?_⟩
    rw [map_add, e, bd_pair]
    abel

theorem coarselyAcyclic_one [PseudoMetricSpace X] {c : ℝ} (hc : 0 ≤ c) (h : ConnBy X c) :
    CoarselyAcyclic R X 1 := by
  intro s
  refine ⟨c, fun j hj z hz ↦ ?_⟩
  obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have h0 : z = 0 := by
      refine eq_of_rips (f := (LinearMap.id : Chain R X →ₗ[R] Chain R X))
        (g := (0 : Chain R X →ₗ[R] Chain R X)) (fun l hl _ ↦ ?_) (mem_rips hz)
      obtain ⟨x, _⟩ := List.length_eq_one_iff.1 hl
      exact hX.elim x
    rw [h0]
    exact Submodule.zero_mem _
  · have hp : ∀ x : X, ∃ p ∈ rips R X c 2, bd p = simplex [x] - simplex [x₀] := by
      refine fun x ↦ exists_path_chain (fun a b hab ↦ simplex_mem_rips rfl ?_) (h x₀ x)
      intro a' ha' b' hb'
      rcases List.mem_pair.1 ha' with rfl | rfl <;> rcases List.mem_pair.1 hb' with rfl | rfl
      · rw [dist_self]
        exact hc
      · exact hab
      · rw [dist_comm]
        exact hab
      · rw [dist_self]
        exact hc
    choose p hp hbp using hp
    let P : Chain R X →ₗ[R] Chain R X := Finsupp.linearCombination R fun l ↦
      match l with
      | [x] => p x
      | _ => 0
    have hP : ∀ x, P (simplex [x]) = p x := fun x ↦ linearCombination_simplex _ _
    refine mem_bounds.2 ⟨P z, ?_, ?_⟩
    · refine mem_of_rips (fun l hl _ ↦ ?_) (mem_rips hz)
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
      rw [hP]
      exact hp x
    · have e : bd (P z) = z - cone x₀ (bd z) := by
        refine eq_of_rips (f := (bd ∘ₗ P : Chain R X →ₗ[R] Chain R X))
          (g := (LinearMap.id - cone x₀ ∘ₗ bd : Chain R X →ₗ[R] Chain R X)) (fun l hl _ ↦ ?_)
          (mem_rips hz)
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
        rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, hP,
          hbp, bd_cons, bd_nil, map_zero, sub_zero, cone_simplex]
      rw [e, bd_eq_zero hz, map_zero, sub_zero]

end Paths

/-! ## 2. Counters with values in the integers -/

theorem groupHasAddresses_of_int {G : Type v} [Group G] [PseudoMetricSpace G] {k : ℕ} (hk1 : 1 ≤ k)
    (hk : CoarselyAcyclic ℤ G k) (s₀ : ℝ) (h : ∀ s ≥ s₀, ∃ (φ : cycles ℤ G s k →+ ℤ) (D : ℝ → ℝ)
      (z : cycles ℤ G s k), IsAddress φ 1 D ∧ (z : Chain ℤ G) ∈ cycles ℤ G s₀ k ∧ φ z ≠ 0) :
    GroupHasAddresses ℤ G k := by
  refine ⟨hk1, hk, s₀, fun s hs ↦ ?_⟩
  obtain ⟨φ, D, z, hφ, hz, hne⟩ := h s hs
  refine ⟨ULift.{v} ℤ, inferInstance,
    (AddEquiv.ulift.symm : ℤ ≃+ ULift.{v} ℤ).toAddMonoidHom.comp φ, D, z,
    ⟨fun w hw ↦ ?_, fun r w hr hw ↦ ?_⟩, hz, fun h0 ↦ hne ?_⟩
  · change (AddEquiv.ulift.symm : ℤ ≃+ ULift.{v} ℤ) (φ w) = 0
    rw [hφ.boundary w hw, map_zero]
  · change (AddEquiv.ulift.symm : ℤ ≃+ ULift.{v} ℤ) (φ w) = 0
    rw [hφ.elsewhere r w hr hw, map_zero]
  · exact (AddEquiv.ulift.symm : ℤ ≃+ ULift.{v} ℤ).map_eq_zero_iff.1 h0

/-! ## 3. The word metric -/

section Word

variable {G : Type v} [Group G]

/-- The word metric of a symmetric generating set, as a metric space. -/
@[reducible] def wordMetricSpace {S : Set G} (hS : IsSymmetricGeneratingSet S) :
    PseudoMetricSpace G where
  dist x y := (wordDist S x y : ℝ)
  dist_self x := by rw [wordDist_self, Nat.cast_zero]
  dist_comm x y := by rw [wordDist_comm hS]
  dist_triangle x y z := by exact_mod_cast wordDist_triangle hS x y z

theorem dist_word {S : Set G} (hS : IsSymmetricGeneratingSet S) (x y : G) :
    letI := wordMetricSpace hS
    dist x y = wordNorm S (x⁻¹ * y) := rfl

theorem isIsometricSMul_word {S : Set G} (hS : IsSymmetricGeneratingSet S) :
    letI := wordMetricSpace hS
    IsIsometricSMul G G := by
  letI := wordMetricSpace hS
  refine ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ ?_⟩
  change (wordDist S (g * x) (g * y) : ℝ) = wordDist S x y
  rw [wordDist_left_invariant]

theorem connBy_word {S : Set G} (hS : IsSymmetricGeneratingSet S) :
    letI := wordMetricSpace hS
    ConnBy G 1 := by
  letI := wordMetricSpace hS
  have key : ∀ l : List G, (∀ g ∈ l, g ∈ S) → ∀ x : G,
      Relation.ReflTransGen (fun a b ↦ dist a b ≤ 1) x (x * l.prod) := by
    intro l
    induction l with
    | nil =>
      intro _ x
      rw [List.prod_nil, mul_one]
    | cons g l ih =>
      intro hl x
      rw [List.prod_cons, ← mul_assoc]
      refine Relation.ReflTransGen.head ?_ (ih (fun y hy ↦ hl y (List.mem_cons_of_mem g hy)) _)
      rw [dist_word hS, inv_mul_cancel_left]
      exact_mod_cast wordNorm_le_one_of_mem (hl g List.mem_cons_self)
  intro x y
  obtain ⟨l, hl⟩ := exists_isWord hS (x⁻¹ * y)
  have h := key l hl.letters x
  rwa [hl.prod_eq, mul_inv_cancel_left] at h

theorem finite_closedBall_word {S : Finset G} (hS : IsSymmetricGeneratingSet (↑S : Set G)) (r : ℝ) :
    letI := wordMetricSpace hS
    (Metric.closedBall (1 : G) r).Finite := by
  letI := wordMetricSpace hS
  refine (finite_ball hS ⌊r⌋₊).subset fun g hg ↦ ?_
  have h : dist (1 : G) g ≤ r := by
    rw [dist_comm]
    exact Metric.mem_closedBall.1 hg
  rw [dist_word hS, inv_one, one_mul] at h
  exact Nat.le_floor h

end Word

end

end GroupApproximation.PrimeGroups
