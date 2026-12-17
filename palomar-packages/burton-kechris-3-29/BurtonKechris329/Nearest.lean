/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BurtonKechris329.Choice
public import BurtonKechris329.Words

/-!
# A tree on a set of vertices of the Cayley tree of a free group

Let `O` be a nonempty set of elements of the free group on `G`. Send every element `φ` to an element
of `O` that is near to it, step by step (`step`, `near`): as long as `φ` is not in `O`, multiply it
from the left by the first letter, in a fixed enumeration, that brings it closer to `O`. The elements
that end in the same place form a subtree of the Cayley tree. Contracting these subtrees gives a tree
with the vertex set `O`. The construction commutes with multiplication from the right.

Now let `P` be a relation inside the orbits of an action of `G`, and let `s` be a cocycle on `P` with
values in the free group on `G` such that the value of `s x g` in `G` is `g`. For each `x` this
embeds the class of `x` into the free group. The contracted trees of all classes together are the
graph `tree P s`. It is a forest (`isForest_tree`), it generates `P` (`gen_tree`), it contains all
edges `x → g • x` with `s x g = g` (`tree_of_edge`), and it is measurable if `P` and `s` are
(`meas_tree`).
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris329

instance countable_freeGroup {α : Type*} [Countable α] : Countable (FreeGroup α) :=
  Function.Surjective.countable (f := (FreeGroup.mk : List (α × Bool) → FreeGroup α))
    fun φ => Quot.exists_rep φ

theorem snoc_cases {α : Type*} : ∀ w : List α, w = [] ∨ ∃ v a, w = v ++ [a]
  | [] => Or.inl rfl
  | b :: w => by
    rcases snoc_cases w with rfl | ⟨v, a, rfl⟩
    · exact Or.inr ⟨[], b, rfl⟩
    · exact Or.inr ⟨b :: v, a, rfl⟩

/-! ### Going to the nearest point of a set -/

section Near

variable {G : Type*} {O : Set (FreeGroup G)}

/-- The length of a shortest word that leads from `φ` into `O`. -/
noncomputable def gap (O : Set (FreeGroup G)) (φ : FreeGroup G) : ℕ :=
  sInf {k | ∃ w : List (G × Bool), w.length = k ∧ FreeGroup.mk w * φ ∈ O}

theorem gap_le {φ : FreeGroup G} (w : List (G × Bool)) (h : FreeGroup.mk w * φ ∈ O) :
    gap O φ ≤ w.length := Nat.sInf_le ⟨w, rfl, h⟩

theorem exists_word (hO : O.Nonempty) (φ : FreeGroup G) :
    ∃ w : List (G × Bool), w.length = gap O φ ∧ FreeGroup.mk w * φ ∈ O := by
  have h : {k | ∃ w : List (G × Bool), w.length = k ∧ FreeGroup.mk w * φ ∈ O}.Nonempty := by
    obtain ⟨o, ho⟩ := hO
    obtain ⟨w, hw⟩ := Quot.exists_rep (o * φ⁻¹)
    have hw' : FreeGroup.mk w = o * φ⁻¹ := hw
    exact ⟨w.length, w, rfl, by rw [hw', inv_mul_cancel_right]; exact ho⟩
  exact Nat.sInf_mem h

theorem gap_shift (O : Set (FreeGroup G)) (τ ψ : FreeGroup G) :
    gap {o | o * τ ∈ O} ψ = gap O (ψ * τ) := by
  simp only [gap, Set.mem_ofPred_eq, mul_assoc]

variable [Countable G]

theorem meas_gap {X : Type*} [MeasurableSpace X] {I : X → Set (FreeGroup G)}
    (hI : ∀ φ, Meas fun x => φ ∈ I x) (φ : FreeGroup G) : Meas fun x => gap (I x) φ := by
  refine meas_sInf (S := fun x => {k | ∃ w : List (G × Bool), w.length = k ∧
    FreeGroup.mk w * φ ∈ I x}) fun k => ?_
  exact Meas.exists (p := fun (w : List (G × Bool)) x => w.length = k ∧ FreeGroup.mk w * φ ∈ I x)
    fun w => (meas_const _).and (hI _)

variable [Nonempty G]

open Classical in
/-- One step towards `O`. -/
noncomputable def step (O : Set (FreeGroup G)) (φ : FreeGroup G) : FreeGroup G :=
  if φ ∈ O then φ else
    FreeGroup.mk [first fun a : G × Bool => gap O (FreeGroup.mk [a] * φ) < gap O φ] * φ

theorem step_of_mem {φ : FreeGroup G} (h : φ ∈ O) : step O φ = φ := ite_eq_left h

theorem step_eq (O : Set (FreeGroup G)) (φ : FreeGroup G) :
    step O φ = φ ∨ ∃ k, step O φ = FreeGroup.of k * φ ∨ step O φ = (FreeGroup.of k)⁻¹ * φ := by
  by_cases h : φ ∈ O
  · exact Or.inl (step_of_mem h)
  · have key : ∀ a : G × Bool, FreeGroup.mk [a] * φ = φ ∨ ∃ k,
        FreeGroup.mk [a] * φ = FreeGroup.of k * φ ∨
          FreeGroup.mk [a] * φ = (FreeGroup.of k)⁻¹ * φ := by
      rintro ⟨k, b⟩
      cases b with
      | true => exact Or.inr ⟨k, Or.inl rfl⟩
      | false => exact Or.inr ⟨k, Or.inr rfl⟩
    rw [step, ite_eq_right h]
    exact key _

theorem gap_step_lt (hO : O.Nonempty) {φ : FreeGroup G} (h : φ ∉ O) :
    gap O (step O φ) < gap O φ := by
  have h1 : ∃ a : G × Bool, gap O (FreeGroup.mk [a] * φ) < gap O φ := by
    obtain ⟨w, hw, hw'⟩ := exists_word hO φ
    rcases snoc_cases w with rfl | ⟨v, a, rfl⟩
    · have h2 : (1 : FreeGroup G) * φ ∈ O := hw'
      rw [one_mul] at h2
      exact absurd h2 h
    · refine ⟨a, ?_⟩
      have h2 : gap O (FreeGroup.mk [a] * φ) ≤ v.length := by
        refine gap_le v ?_
        rw [← mul_assoc, FreeGroup.mul_mk]
        exact hw'
      have h3 : (v ++ [a]).length = v.length + 1 := by simp
      omega
  rw [step, ite_eq_right h]
  exact first_spec (q := fun a : G × Bool => gap O (FreeGroup.mk [a] * φ) < gap O φ) h1

/-- The point of `O` in which `φ` ends. -/
noncomputable def near (O : Set (FreeGroup G)) (φ : FreeGroup G) : FreeGroup G :=
  (step O)^[gap O φ] φ

theorem iterate_step_mem (hO : O.Nonempty) (k : ℕ) (φ : FreeGroup G) (h : gap O φ ≤ k) :
    (step O)^[k] φ ∈ O := by
  induction k generalizing φ with
  | zero =>
    by_contra h1
    have h2 := gap_step_lt hO (φ := φ) h1
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine ih _ ?_
    by_cases h1 : φ ∈ O
    · rw [step_of_mem h1]
      have h2 : gap O φ ≤ ([] : List (G × Bool)).length := by
        refine gap_le [] ?_
        change (1 : FreeGroup G) * φ ∈ O
        rw [one_mul]
        exact h1
      exact h2.trans (Nat.zero_le _)
    · have h2 := gap_step_lt hO h1
      omega

theorem near_mem (hO : O.Nonempty) (φ : FreeGroup G) : near O φ ∈ O :=
  iterate_step_mem hO _ φ le_rfl

theorem near_of_mem {φ : FreeGroup G} (h : φ ∈ O) : near O φ = φ :=
  Function.iterate_fixed (step_of_mem h) _

theorem iterate_step_eq_near (hO : O.Nonempty) {k : ℕ} {φ : FreeGroup G} (h : gap O φ ≤ k) :
    (step O)^[k] φ = near O φ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Function.iterate_add_apply]
  exact Function.iterate_fixed (step_of_mem (near_mem hO φ)) j

theorem near_step (hO : O.Nonempty) (φ : FreeGroup G) : near O (step O φ) = near O φ := by
  by_cases h : φ ∈ O
  · rw [step_of_mem h]
  · have h1 := gap_step_lt hO h
    obtain ⟨k, hk⟩ : ∃ k, gap O φ = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have h2 : gap O (step O φ) ≤ k := by omega
    have h3 : gap O φ ≤ k + 1 := by omega
    rw [← iterate_step_eq_near hO h2, ← iterate_step_eq_near hO h3, Function.iterate_succ_apply]

/-- A function that does not change in one step has the same value in `near O φ` and in `φ`. -/
theorem near_eq_of_invariant {α : Type*} {F : FreeGroup G → α} (hF : ∀ φ, F (step O φ) = F φ)
    (φ : FreeGroup G) : F (near O φ) = F φ := by
  have h : ∀ k φ, F ((step O)^[k] φ) = F φ := by
    intro k
    induction k with
    | zero => exact fun φ => rfl
    | succ k ih =>
      intro φ
      rw [Function.iterate_succ_apply, ih, hF]
  exact h _ φ

theorem step_shift (O : Set (FreeGroup G)) (τ ψ : FreeGroup G) :
    step {o | o * τ ∈ O} ψ * τ = step O (ψ * τ) := by
  by_cases h : ψ * τ ∈ O
  · have h' : ψ ∈ {o | o * τ ∈ O} := h
    rw [step_of_mem h, step_of_mem h']
  · have h' : ψ ∉ {o | o * τ ∈ O} := h
    rw [step, ite_eq_right h', step, ite_eq_right h]
    simp only [gap_shift, mul_assoc]

/-- The construction commutes with multiplication from the right. -/
theorem near_shift (O : Set (FreeGroup G)) (τ ψ : FreeGroup G) :
    near {o | o * τ ∈ O} ψ * τ = near O (ψ * τ) := by
  have h : ∀ k ψ, (step {o | o * τ ∈ O})^[k] ψ * τ = (step O)^[k] (ψ * τ) := by
    intro k
    induction k with
    | zero => exact fun ψ => rfl
    | succ k ih =>
      intro ψ
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, step_shift]
  rw [near, near, gap_shift]
  exact h _ ψ

/-! The construction depends measurably on the set. -/

variable {X : Type*} [MeasurableSpace X] {I : X → Set (FreeGroup G)}

theorem meas_step (hI : ∀ φ, Meas fun x => φ ∈ I x) (φ : FreeGroup G) :
    Meas fun x => step (I x) φ := by
  have h1 : Meas fun x =>
      first fun a : G × Bool => gap (I x) (FreeGroup.mk [a] * φ) < gap (I x) φ :=
    meas_first (q := fun x (a : G × Bool) => gap (I x) (FreeGroup.mk [a] * φ) < gap (I x) φ)
      fun a => (meas_gap hI _).map₂ (meas_gap hI φ) fun m n => m < n
  exact (hI φ).select (meas_const φ) (h1.map fun a => FreeGroup.mk [a] * φ)

theorem meas_iterate_step (hI : ∀ φ, Meas fun x => φ ∈ I x) (k : ℕ) (φ : FreeGroup G) :
    Meas fun x => (step (I x))^[k] φ := by
  induction k with
  | zero => exact meas_const φ
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.bind (h := fun ψ x => step (I x) ψ) fun ψ => meas_step hI ψ

theorem meas_near (hI : ∀ φ, Meas fun x => φ ∈ I x) (φ : FreeGroup G) :
    Meas fun x => near (I x) φ :=
  (meas_gap hI φ).bind (h := fun k x => (step (I x))^[k] φ) fun k => meas_iterate_step hI k φ

end Near

/-! ### The tree of a relation with a cocycle into the free group -/

section Tree

variable {G : Type*} [Group G] {X : Type*} [MulAction G X] {P : X → G → Prop} {s : X → G → FreeGroup G}

/-- The relation `P` has a cocycle `s` with values in the free group on `G`, such that the value of
`s x g` in `G` is `g`. -/
structure IsLift (P : X → G → Prop) (s : X → G → FreeGroup G) : Prop where
  sub : IsSubrel P
  coc : IsCocycle P s
  prod_eq : ∀ x g, P x g → FreeGroup.prod (s x g) = g

/-- The places of the class of `x` in the free group. -/
def places (P : X → G → Prop) (s : X → G → FreeGroup G) (x : X) : Set (FreeGroup G) :=
  {φ | ∃ g, P x g ∧ s x g = φ}

theorem IsLift.injective (h : IsLift P s) {x : X} {u v : G} (hu : P x u) (hv : P x v)
    (e : s x u = s x v) : u = v := by
  rw [← h.prod_eq x u hu, ← h.prod_eq x v hv, e]

theorem IsLift.one_mem (h : IsLift P s) (x : X) : (1 : FreeGroup G) ∈ places P s x :=
  ⟨1, h.sub.one x, h.coc.one h.sub x⟩

theorem IsLift.nonempty (h : IsLift P s) (x : X) : (places P s x).Nonempty := ⟨1, h.one_mem x⟩

theorem IsLift.places_smul (h : IsLift P s) {x : X} {u : G} (hu : P x u) :
    places P s (u • x) = {o | o * s x u ∈ places P s x} := by
  ext o
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g * u, h.sub.mul hu hg, h.coc.mul hu hg⟩
  · rintro ⟨k, hk, e⟩
    have h1 := h.sub.inv hu
    have h2 : P (u⁻¹ • u • x) k := by
      rw [inv_smul_smul]
      exact hk
    refine ⟨k * u⁻¹, h.sub.mul h1 h2, ?_⟩
    rw [h.coc.mul h1 h2, inv_smul_smul, h.coc.inv h.sub hu, e, mul_inv_cancel_right]

variable [Countable G]

/-- The contracted trees of all classes of `P`: there is an edge from `x` to `g • x` if some edge of
the Cayley tree leads from an element that ends in the place of `x` to an element that ends in the
place of `g • x`. -/
def tree (P : X → G → Prop) (s : X → G → FreeGroup G) (x : X) (g : G) : Prop :=
  g ≠ 1 ∧ P x g ∧ ∃ φ k, near (places P s x) φ = 1 ∧
    near (places P s x) (FreeGroup.of k * φ) = s x g

theorem tree_of_edge (h : IsLift P s) {x : X} {g : G} (hg : P x g) (e : s x g = FreeGroup.of g) :
    tree P s x g := by
  refine ⟨?_, hg, 1, g, near_of_mem (h.one_mem x), ?_⟩
  · rintro rfl
    rw [h.coc.one h.sub] at e
    exact FreeGroup.of_ne_one _ e.symm
  · rw [mul_one, ← e]
    exact near_of_mem ⟨g, hg, rfl⟩

theorem near_smul (h : IsLift P s) {x : X} {u : G} (hu : P x u) (ψ : FreeGroup G) :
    near (places P s (u • x)) ψ * s x u = near (places P s x) (ψ * s x u) := by
  rw [h.places_smul hu, near_shift]

/-- Neighbours in the Cayley tree that end in different places give an edge. -/
theorem tree_of_near (h : IsLift P s) {x : X} {u v k : G} {φ : FreeGroup G} (hu : P x u)
    (hv : P x v) (eu : near (places P s x) φ = s x u)
    (ev : near (places P s x) (FreeGroup.of k * φ) = s x v) (huv : u ≠ v) :
    tree P s (u • x) (v * u⁻¹) := by
  have h1 := h.sub.inv hu
  have h2 : P (u⁻¹ • u • x) v := by
    rw [inv_smul_smul]
    exact hv
  refine ⟨fun e => huv (mul_inv_eq_one.1 e).symm, h.sub.mul h1 h2, φ * (s x u)⁻¹, k, ?_, ?_⟩
  · refine mul_right_cancel (b := s x u) ?_
    rw [near_smul h hu, inv_mul_cancel_right, one_mul, eu]
  · refine mul_right_cancel (b := s x u) ?_
    rw [near_smul h hu, mul_assoc, inv_mul_cancel_right, ev, h.coc.mul h1 h2, inv_smul_smul,
      h.coc.inv h.sub hu, inv_mul_cancel_right]

theorem gen_tree (h : IsLift P s) (x : X) (g : G) : Gen (tree P s) x g ↔ P x g := by
  constructor
  · exact fun hg => Gen.le h.sub (fun x g h' => h'.2.1) hg
  · intro hg
    have hP := isSubrel_gen (tree P s)
    have key : ∀ φ k, (∀ v, P x v → near (places P s x) (FreeGroup.of k * φ) = s x v →
          Gen (tree P s) x v)
        = ∀ u, P x u → near (places P s x) φ = s x u → Gen (tree P s) x u := by
      intro φ k
      obtain ⟨u, hu, eu⟩ := near_mem (h.nonempty x) φ
      obtain ⟨v, hv, ev⟩ := near_mem (h.nonempty x) (FreeGroup.of k * φ)
      refine propext ⟨fun h1 u' hu' eu' => ?_, fun h1 v' hv' ev' => ?_⟩
      · rw [← h.injective hu hu' (eu.trans eu')]
        by_cases huv : u = v
        · rw [huv]
          exact h1 v hv ev.symm
        · have h2 := h1 v hv ev.symm
          have h3 := hP.inv (Gen.edge (tree_of_near h hu hv eu.symm ev.symm huv))
          rw [smul_smul, inv_mul_cancel_right] at h3
          have h4 := hP.mul h2 h3
          rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right] at h4
      · rw [← h.injective hv hv' (ev.trans ev')]
        by_cases huv : u = v
        · rw [← huv]
          exact h1 u hu eu.symm
        · have h2 := h1 u hu eu.symm
          have h4 := hP.mul h2 (Gen.edge (tree_of_near h hu hv eu.symm ev.symm huv))
          rwa [inv_mul_cancel_right] at h4
    have h1 := eq_of_invariant (fun φ => ∀ u, P x u → near (places P s x) φ = s x u →
      Gen (tree P s) x u) key (s x g) 1
    have h2 : ∀ u, P x u → near (places P s x) 1 = s x u → Gen (tree P s) x u := by
      intro u hu eu
      rw [near_of_mem (h.one_mem x), ← h.coc.one h.sub x] at eu
      rw [← h.injective (h.sub.one x) hu eu]
      exact hP.one x
    have h3 : ∀ u, P x u → near (places P s x) (s x g * 1) = s x u → Gen (tree P s) x u :=
      h1.mpr h2
    refine h3 g hg ?_
    rw [mul_one]
    exact near_of_mem ⟨g, hg, rfl⟩

/-! #### The tree is a forest -/

open Classical in
/-- The label of an edge of the Cayley tree: `1` if both ends end in the same place, otherwise the
label of the edge of `tree P s` that it gives. -/
noncomputable def lab (P : X → G → Prop) (s : X → G → FreeGroup G) (x : X) (φ : FreeGroup G)
    (k : G) : FreeGroup G :=
  if near (places P s x) (FreeGroup.of k * φ) = near (places P s x) φ then 1 else
    FreeGroup.of (FreeGroup.prod
      (near (places P s x) (FreeGroup.of k * φ) * (near (places P s x) φ)⁻¹))

theorem lab_smul (h : IsLift P s) {x : X} {u : G} (hu : P x u) (ψ : FreeGroup G) (k : G) :
    lab P s (u • x) ψ k = lab P s x (ψ * s x u) k := by
  have e1 := near_smul h hu ψ
  have e2 := near_smul h hu (FreeGroup.of k * ψ)
  rw [mul_assoc] at e2
  rw [lab, lab, ← e1, ← e2]
  have e3 : near (places P s (u • x)) (FreeGroup.of k * ψ) * s x u
      * (near (places P s (u • x)) ψ * s x u)⁻¹
      = near (places P s (u • x)) (FreeGroup.of k * ψ) * (near (places P s (u • x)) ψ)⁻¹ := by
    group
  rw [e3]
  by_cases hc : near (places P s (u • x)) (FreeGroup.of k * ψ) = near (places P s (u • x)) ψ
  · rw [ite_eq_left hc, ite_eq_left (by rw [hc])]
  · rw [ite_eq_right hc, ite_eq_right fun e => hc (mul_right_cancel e)]

theorem pot_lab_step (h : IsLift P s) (x : X) (φ : FreeGroup G) :
    pot (lab P s x) (step (places P s x) φ) = pot (lab P s x) φ := by
  have h1 := near_step (h.nonempty x) φ
  rcases step_eq (places P s x) φ with e | ⟨k, e | e⟩
  · rw [e]
  · rw [e] at h1
    rw [e, pot_of_mul, lab, ite_eq_left h1, one_mul]
  · rw [e] at h1
    have h2 : near (places P s x) (FreeGroup.of k * ((FreeGroup.of k)⁻¹ * φ))
        = near (places P s x) ((FreeGroup.of k)⁻¹ * φ) := by
      rw [mul_inv_cancel_left]
      exact h1.symm
    have h3 := pot_of_mul (lab P s x) ((FreeGroup.of k)⁻¹ * φ) k
    rw [lab, ite_eq_left h2, one_mul, mul_inv_cancel_left] at h3
    rw [e]
    exact h3.symm

theorem pot_lab_near (h : IsLift P s) (x : X) (φ : FreeGroup G) :
    pot (lab P s x) (near (places P s x) φ) = pot (lab P s x) φ :=
  near_eq_of_invariant (pot_lab_step h x) φ

theorem pot_lab_smul (h : IsLift P s) {x : X} {u : G} (hu : P x u) (ψ : FreeGroup G) :
    pot (lab P s x) (ψ * s x u) = pot (lab P s (u • x)) ψ * pot (lab P s x) (s x u) := by
  have h1 := potential_unique (c := lab P s (u • x)) (F := fun ψ => pot (lab P s x) (ψ * s x u))
    (F' := pot (lab P s (u • x)))
    (fun φ g => by
      change pot (lab P s x) (FreeGroup.of g * φ * s x u)
        = lab P s (u • x) φ g * pot (lab P s x) (φ * s x u)
      rw [mul_assoc, pot_of_mul, lab_smul h hu])
    (fun φ g => pot_of_mul _ φ g) ψ
  have h2 : pot (lab P s x) (ψ * s x u) * (pot (lab P s x) (s x u))⁻¹
      = pot (lab P s (u • x)) ψ := by
    simpa only [one_mul, pot_one, inv_one, mul_one] using h1
  exact mul_inv_eq_iff_eq_mul.1 h2

theorem isForest_tree (h : IsLift P s) : IsForest (tree P s) := by
  have hσ : IsCocycle P fun x g => pot (lab P s x) (s x g) := by
    refine ⟨fun {x g u} hu hg => ?_⟩
    change pot (lab P s x) (s x (g * u))
      = pot (lab P s (u • x)) (s (u • x) g) * pot (lab P s x) (s x u)
    rw [h.coc.mul hu hg, pot_lab_smul h hu]
  refine IsForest.of_cocycle h.sub hσ fun x g ht => ⟨ht.2.1, ?_⟩
  obtain ⟨hg1, hg, φ, k, e1, e2⟩ := ht
  have h1 : pot (lab P s x) φ = 1 := by
    rw [← pot_lab_near h x φ, e1, pot_one]
  have h2 : ¬ s x g = 1 := fun e => hg1 (by rw [← h.prod_eq x g hg, e, map_one])
  rw [← e2, pot_lab_near h, pot_of_mul, h1, mul_one, lab, e1, e2, ite_eq_right h2, inv_one, mul_one,
    h.prod_eq x g hg]

/-! #### Measurability -/

omit [MulAction G X] in
theorem meas_tree [MeasurableSpace X] (hP : ∀ g, Meas fun x => P x g)
    (hs : ∀ g, Meas fun x => s x g) (g : G) : Meas fun x => tree P s x g := by
  have hI : ∀ φ, Meas fun x => φ ∈ places P s x := fun φ =>
    Meas.exists (p := fun g x => P x g ∧ s x g = φ) fun g =>
      (hP g).and ((hs g).eq (meas_const φ))
  refine (meas_const _).and ((hP g).and ?_)
  refine Meas.exists fun φ => Meas.exists fun k => ?_
  exact ((meas_near hI φ).eq (meas_const 1)).and ((meas_near hI _).eq (hs g))

end Tree

end BurtonKechris329
