import GroupApproximation.Sigma1.Basic
import GroupApproximation.Sigma1.Kernel
import Mathlib.Tactic.DeriveFintype

/-!
# The `Σ¹`-conjecture for Artin groups is false

The example is the complete graph on four vertices `v`, `s`, `u`, `w` with the labels

* `2` for `{v, s}` and `{u, w}`,
* `2 * q` for `{s, u}`, where `q ≥ 3` is odd,
* `4` for `{u, v}`, `{v, w}` and `{w, s}`.

For `q = 3` this is example 1 in Section 7 of D. H. Kochloukova, arXiv:2009.14269v1. The character
`χ` has the value `1` on `v` and `s` and the value `-1` on `u` and `w`. The four edges between
`{v, s}` and `{u, w}` are dead, so the living subgraph consists of two edges without a common vertex
and is not connected (`not_connected_living`). But the kernel of `χ` is finitely generated
(`example_ker_fg`), so `[χ]` and `[-χ]` lie in `Σ¹`.

* `exists_mem_sigma1_not_connected`: the example, for every odd `q ≥ 3`.
* `not_sigma1Conjecture`: the conjecture is false.
-/

namespace Sigma1Artin

/-! ### Artin relations -/

theorem map_alternating {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) :
    ∀ (n : ℕ) (x y : M), f (alternating n x y) = alternating n (f x) (f y)
  | 0, _, _ => map_one f
  | n + 1, x, y => by
    change f (x * alternating n y x) = f x * alternating n (f y) (f x)
    rw [map_mul, map_alternating f n y x]

theorem alternating_two_mul {M : Type*} [Monoid M] (x y : M) :
    ∀ n : ℕ, alternating (2 * n) x y = (x * y) ^ n
  | 0 => (pow_zero _).symm
  | n + 1 => by
    have h : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [h]
    change x * (y * alternating (2 * n) x y) = (x * y) ^ (n + 1)
    rw [alternating_two_mul x y n, pow_succ', mul_assoc]

namespace LabelledGraph

variable {V : Type*} (Γ : LabelledGraph V)

theorem living_adj {χ : Γ.ArtinGroup →* Multiplicative ℝ} {u v : V} :
    (Γ.living χ).Adj u v ↔ Γ.graph.Adj u v ∧ Γ.vertexValue χ u ≠ 0 ∧ Γ.vertexValue χ v ≠ 0 ∧
      ¬ Γ.IsDeadEdge χ u v :=
  Iff.rfl

/-- The relation of an edge holds in the Artin group. -/
theorem artin_relation {u v : V} (h : Γ.graph.Adj u v) :
    alternating (Γ.label s(u, v)) (PresentedGroup.of u : Γ.ArtinGroup) (PresentedGroup.of v) =
      alternating (Γ.label s(u, v)) (PresentedGroup.of v) (PresentedGroup.of u) := by
  have hmem : alternating (Γ.label s(u, v)) (FreeGroup.of u) (FreeGroup.of v) *
      (alternating (Γ.label s(u, v)) (FreeGroup.of v) (FreeGroup.of u))⁻¹ ∈ Γ.relators :=
    ⟨u, v, h, rfl⟩
  have h1 := PresentedGroup.one_of_mem hmem
  rw [map_mul, map_inv, map_alternating, map_alternating, mul_inv_eq_one] at h1
  exact h1

/-- The relation of an edge with the label `2 * n`. -/
theorem artin_relation_even {u v : V} (h : Γ.graph.Adj u v) {n : ℕ}
    (hn : Γ.label s(u, v) = 2 * n) :
    (PresentedGroup.of u * PresentedGroup.of v : Γ.ArtinGroup) ^ n =
      (PresentedGroup.of v * PresentedGroup.of u : Γ.ArtinGroup) ^ n := by
  have h1 := Γ.artin_relation h
  rwa [hn, alternating_two_mul, alternating_two_mul] at h1

/-- An Artin group of a finite graph is finitely generated. -/
theorem fg_artinGroup [Finite V] : Group.FG Γ.ArtinGroup := by
  rw [Group.fg_iff]
  exact ⟨_, PresentedGroup.closure_range_of Γ.relators, Set.finite_range _⟩

/-- A subgroup that contains all vertices is the whole Artin group. -/
theorem eq_top_of_vertices (K : Subgroup Γ.ArtinGroup)
    (h : ∀ v : V, (PresentedGroup.of v : Γ.ArtinGroup) ∈ K) : K = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of Γ.relators, Subgroup.closure_le]
  rintro _ ⟨v, rfl⟩
  exact h v

/-- If all labels are even, then there is a character with any given values on the vertices. -/
theorem exists_character (heven : ∀ u v, Γ.graph.Adj u v → Even (Γ.label s(u, v))) (f : V → ℝ) :
    ∃ χ : Γ.ArtinGroup →* Multiplicative ℝ,
      ∀ v, χ (PresentedGroup.of v) = Multiplicative.ofAdd (f v) := by
  have hrel : ∀ r ∈ Γ.relators, FreeGroup.lift (fun v => Multiplicative.ofAdd (f v)) r = 1 := by
    rintro r ⟨u, v, h, rfl⟩
    obtain ⟨n, hn⟩ := heven u v h
    rw [← two_mul] at hn
    rw [map_mul, map_inv, map_alternating, map_alternating, hn, alternating_two_mul,
      alternating_two_mul, mul_inv_eq_one, mul_comm]
  exact ⟨PresentedGroup.toGroup hrel, fun _ => PresentedGroup.toGroup.of hrel⟩

end LabelledGraph

/-! ### The example -/

/-- The four vertices of the example. -/
inductive Vertex
  | v
  | s
  | u
  | w
  deriving DecidableEq, Fintype

/-- The labels of the example. (The values for two equal vertices are never used.) -/
def exampleLabel (q : ℕ) : Vertex → Vertex → ℕ
  | .v, .s => 2
  | .s, .v => 2
  | .u, .w => 2
  | .w, .u => 2
  | .s, .u => 2 * q
  | .u, .s => 2 * q
  | _, _ => 4

theorem exampleLabel_comm (q : ℕ) (x y : Vertex) : exampleLabel q x y = exampleLabel q y x := by
  cases x <;> cases y <;> rfl

theorem two_le_exampleLabel {q : ℕ} (hq : 1 ≤ q) (x y : Vertex) : 2 ≤ exampleLabel q x y := by
  have h : 2 ≤ 2 * q := by omega
  have h2 : 2 ≤ 2 := le_rfl
  have h4 : 2 ≤ 4 := by decide
  cases x <;> cases y <;> first | exact h | exact h2 | exact h4

/-- The complete graph on the four vertices with the labels of the example. -/
def exampleGraph (q : ℕ) (hq : 1 ≤ q) : LabelledGraph Vertex where
  graph := ⊤
  label := Sym2.lift ⟨exampleLabel q, exampleLabel_comm q⟩
  two_le_label := by
    intro e _
    induction e using Sym2.ind with
    | _ x y => exact two_le_exampleLabel hq x y

/-- The values of the character of the example: `1` on `v` and `s`, and `-1` on `u` and `w`. -/
noncomputable def weight : Vertex → ℝ
  | .v => 1
  | .s => 1
  | .u => -1
  | .w => -1

theorem weight_ne_zero (x : Vertex) : weight x ≠ 0 := by
  cases x
  · exact one_ne_zero
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero

theorem even_exampleLabel (q : ℕ) (x y : Vertex) : Even (exampleLabel q x y) := by
  cases x <;> cases y <;>
    first | exact even_two_mul q | exact even_two | exact ⟨2, rfl⟩

/-- An edge between vertices of different weight is dead. -/
theorem dead_of_weight_ne {q : ℕ} (hq : 3 ≤ q) {x y : Vertex} (h : weight x ≠ weight y) :
    weight x + weight y = 0 ∧ 4 ≤ exampleLabel q x y := by
  have h1 : (1 : ℝ) + -1 = 0 := add_neg_cancel 1
  have h2 : (-1 : ℝ) + 1 = 0 := neg_add_cancel 1
  have h3 : 4 ≤ 2 * q := by omega
  cases x <;> cases y <;>
    first
      | exact absurd rfl h
      | exact ⟨h1, h3⟩
      | exact ⟨h2, h3⟩
      | exact ⟨h1, Nat.le_refl 4⟩
      | exact ⟨h2, Nat.le_refl 4⟩

/-- The living subgraph of the example is not connected. The character `ψ` may be any character
whose values on the vertices are a positive multiple of the weights. -/
theorem not_connected_living {q : ℕ} (hq : 3 ≤ q) (hq' : 1 ≤ q)
    (ψ : (exampleGraph q hq').ArtinGroup →* Multiplicative ℝ) {t : ℝ} (ht : 0 < t)
    (hψ : ∀ x, weight x = t * (exampleGraph q hq').vertexValue ψ x) :
    ¬ ((exampleGraph q hq').living ψ).Connected := by
  intro hcon
  have hne : ∀ x, (exampleGraph q hq').vertexValue ψ x ≠ 0 := by
    intro x h0
    apply weight_ne_zero x
    rw [hψ x, h0, mul_zero]
  have hadj : ∀ x y, ((exampleGraph q hq').living ψ).Adj x y → weight x = weight y := by
    intro x y hxy
    by_contra hw
    obtain ⟨h1, h2⟩ := dead_of_weight_ne hq hw
    apply ((exampleGraph q hq').living_adj.mp hxy).2.2.2
    refine ⟨?_, even_exampleLabel q x y, h2⟩
    rw [hψ x, hψ y, ← mul_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left ht.ne'
  have key : ∀ x y : ((exampleGraph q hq').living ψ).verts,
      Relation.ReflTransGen ((exampleGraph q hq').living ψ).coe.Adj x y →
        weight x.1 = weight y.1 := by
    intro x y hxy
    induction hxy with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (hadj _ _ hs)
  have h := key ⟨.v, hne .v⟩ ⟨.u, hne .u⟩
    ((SimpleGraph.reachable_iff_reflTransGen _ _).mp (hcon.coe.preconnected _ _))
  have h1 : (1 : ℝ) = -1 := h
  linarith

/-- **The kernel in Kochloukova's example is finitely generated**, for every odd `q`. -/
theorem example_ker_fg {q : ℕ} (hq : Odd q) (hq' : 1 ≤ q)
    (χ : (exampleGraph q hq').ArtinGroup →* Multiplicative ℝ)
    (hχ : ∀ x, χ (PresentedGroup.of x) = Multiplicative.ofAdd (weight x)) : χ.ker.FG := by
  have rel : ∀ (x y : Vertex) (n : ℕ), x ≠ y → exampleLabel q x y = 2 * n →
      (PresentedGroup.of x * PresentedGroup.of y : (exampleGraph q hq').ArtinGroup) ^ n =
        (PresentedGroup.of y * PresentedGroup.of x : (exampleGraph q hq').ArtinGroup) ^ n :=
    fun x y n hxy hn => (exampleGraph q hq').artin_relation_even hxy hn
  have hab := rel .s .v 1 (by decide) rfl
  have hce := rel .w .u 1 (by decide) rfl
  have hac := rel .s .w 2 (by decide) rfl
  have hbc := rel .v .w 2 (by decide) rfl
  have hbe := rel .v .u 2 (by decide) rfl
  have hae := rel .s .u q (by decide) rfl
  rw [pow_one, pow_one] at hab hce
  have hgen : ∀ K : Subgroup (exampleGraph q hq').ArtinGroup,
      PresentedGroup.of Vertex.s ∈ K → PresentedGroup.of Vertex.v ∈ K →
        PresentedGroup.of Vertex.w ∈ K → PresentedGroup.of Vertex.u ∈ K → K = ⊤ := by
    intro K h1 h2 h3 h4
    apply (exampleGraph q hq').eq_top_of_vertices
    intro x
    cases x
    · exact h2
    · exact h1
    · exact h4
    · exact h3
  have hker := ker_eq_closure hq hab hce hac hbc hbe hae hgen χ (hχ .s) (hχ .v) (hχ .w) (hχ .u)
  rw [hker, Subgroup.fg_iff]
  exact ⟨_, rfl, Set.toFinite _⟩

/-- **The example.** For every odd `q ≥ 3` the Artin group of the example has a nonzero character
`χ` with the values `1, 1, -1, -1` on `v, s, u, w`. Both `[χ]` and `[-χ]` lie in `Σ¹`, the living
subgraph dominates (no vertex is dead), but the living subgraph is not connected. -/
theorem exists_mem_sigma1_not_connected {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (hq' : 1 ≤ q) :
    ∃ (χ : (exampleGraph q hq').ArtinGroup →* Multiplicative ℝ) (hχ : χ ≠ 1),
      (∀ x, (exampleGraph q hq').vertexValue χ x = weight x) ∧
      characterClass χ hχ ∈ Sigma1 (exampleGraph q hq').ArtinGroup ∧
      characterClass χ⁻¹ (inv_ne_one.mpr hχ) ∈ Sigma1 (exampleGraph q hq').ArtinGroup ∧
      (exampleGraph q hq').LivingDominates χ ∧
      ¬ ((exampleGraph q hq').living χ).Connected := by
  obtain ⟨χ, hval⟩ :=
    (exampleGraph q hq').exists_character (fun x y _ => even_exampleLabel q x y) weight
  have hval' : ∀ x, (exampleGraph q hq').vertexValue χ x = weight x :=
    fun x => congrArg Multiplicative.toAdd (hval x)
  have hχ : χ ≠ 1 := by
    intro h
    apply weight_ne_zero .v
    rw [← hval' .v, h]
    exact value_one_character _
  obtain ⟨h1, h2⟩ := characterClass_mem_Sigma1_of_ker_fg (exampleGraph q hq').fg_artinGroup χ hχ
    (example_ker_fg hq hq' χ hval)
  refine ⟨χ, hχ, hval', h1, h2, fun x hx => ?_, ?_⟩
  · rw [hval'] at hx
    exact absurd hx (weight_ne_zero x)
  · refine not_connected_living hq3 hq' χ one_pos fun x => ?_
    rw [one_mul, hval']

/-- **The `Σ¹`-conjecture for Artin groups is false.** -/
theorem not_sigma1Conjecture : ¬ Sigma1Conjecture := by
  intro hconj
  have hq : 1 ≤ 3 := by decide
  obtain ⟨χ, hχ, hval, hmem, -, -, -⟩ :=
    exists_mem_sigma1_not_connected (q := 3) ⟨1, rfl⟩ le_rfl hq
  rw [hconj Vertex (exampleGraph 3 hq)] at hmem
  obtain ⟨ψ, hψ, heq, hcon, -⟩ := hmem
  obtain ⟨t, ht, hmul⟩ := exists_pos_mul_of_characterClass_eq heq
  refine not_connected_living le_rfl hq ψ ht (fun x => ?_) hcon
  rw [← hval x]
  exact hmul _

end Sigma1Artin
