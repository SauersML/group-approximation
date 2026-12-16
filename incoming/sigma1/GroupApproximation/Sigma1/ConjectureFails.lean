import GroupApproximation.Sigma1.Artin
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
* `sigma1_ne_conjecturedSigma1`: each of these groups is a counterexample to the conjecture.
* `not_sigma1Conjecture`: the conjecture is false.
-/

namespace Sigma1Artin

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

theorem two_le_exampleLabel {q : ℕ} (hq : 3 ≤ q) (x y : Vertex) : 2 ≤ exampleLabel q x y := by
  have h : 2 ≤ 2 * q := by omega
  have h2 : 2 ≤ 2 := le_rfl
  have h4 : 2 ≤ 4 := by decide
  cases x <;> cases y <;> first | exact h | exact h2 | exact h4

/-- The complete graph on the four vertices with the labels of the example. -/
def exampleGraph (q : ℕ) (hq : 3 ≤ q) : LabelledGraph Vertex where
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
theorem not_connected_living {q : ℕ} (hq' : 3 ≤ q)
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
    obtain ⟨h1, h2⟩ := dead_of_weight_ne hq' hw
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
theorem example_ker_fg {q : ℕ} (hq : Odd q) (hq' : 3 ≤ q)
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
theorem exists_mem_sigma1_not_connected {q : ℕ} (hq : Odd q) (hq' : 3 ≤ q) :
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
  · refine not_connected_living hq' χ one_pos fun x => ?_
    rw [one_mul, hval']

/-- **Each of these groups is a counterexample**: for every odd `q ≥ 3`, the set `Σ¹` of the Artin
group is different from the set in the conjecture. -/
theorem sigma1_ne_conjecturedSigma1 (q : ℕ) (hq' : 3 ≤ q) (hq : Odd q) :
    Sigma1 (exampleGraph q hq').ArtinGroup ≠ (exampleGraph q hq').conjecturedSigma1 := by
  intro hconj
  obtain ⟨χ, hχ, hval, hmem, -, -, -⟩ := exists_mem_sigma1_not_connected hq hq'
  rw [hconj] at hmem
  obtain ⟨ψ, hψ, heq, hcon, -⟩ := hmem
  obtain ⟨t, ht, hmul⟩ := exists_pos_mul_of_characterClass_eq heq
  refine not_connected_living hq' ψ ht (fun x => ?_) hcon
  rw [← hval x]
  exact hmul _

/-- **The `Σ¹`-conjecture for Artin groups is false.** -/
theorem not_sigma1Conjecture : ¬ Sigma1Conjecture := fun hconj =>
  sigma1_ne_conjecturedSigma1 3 le_rfl ⟨1, rfl⟩ (hconj Vertex (exampleGraph 3 le_rfl))

end Sigma1Artin
