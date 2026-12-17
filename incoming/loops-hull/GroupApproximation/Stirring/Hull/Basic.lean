import GroupApproximation.Stirring.Hull.Statement
import Mathlib.Data.Finset.Piecewise

/-!
# Chains of sites, and moving one coordinate at a time

* `Linked.induct`: induction along a chain; symmetry, transitivity, larger sets.
* `linked_to`: a site is joined to the site with one coordinate changed, if the sites in between are
  allowed.
* `linked_coords`: two sites are joined if this holds for each step that changes one coordinate of
  the first site into that of the second.
-/

set_option autoImplicit false

namespace Stirring.Hull

variable {d : ℕ} {R : Site d → Site d → Prop} {S S' : Set (Site d)} {x y z : Site d}

/-! ## Chains -/

theorem Linked.refl (x : Site d) : Linked R S x x := Relation.ReflTransGen.refl

theorem Linked.tail (h : Linked R S x y) (hy : y ∈ S) (hz : z ∈ S) (hR : R y z) :
    Linked R S x z :=
  Relation.ReflTransGen.tail h ⟨hy, hz, hR⟩

theorem Linked.single (hx : x ∈ S) (hy : y ∈ S) (h : R x y) : Linked R S x y :=
  (Linked.refl x).tail hx hy h

/-- Induction along a chain. -/
theorem Linked.induct (h : Linked R S x y) {P : Site d → Prop} (hx : P x)
    (hstep : ∀ a b, a ∈ S → b ∈ S → R a b → P a → P b) : P y := by
  have h' : Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ R a b) x y := h
  clear h
  induction h' with
  | refl => exact hx
  | tail _ hbc ih => exact hstep _ _ hbc.1 hbc.2.1 hbc.2.2 ih

theorem Linked.trans (h : Linked R S x y) (h' : Linked R S y z) : Linked R S x z :=
  h'.induct (P := fun w ↦ Linked R S x w) h fun _ _ ha hb hab ih ↦ Linked.tail ih ha hb hab

theorem Linked.symm (hR : ∀ a b, R a b → R b a) (h : Linked R S x y) : Linked R S y x :=
  h.induct (P := fun w ↦ Linked R S w x) (Linked.refl x) fun a b ha hb hab ih ↦
    (Linked.single hb ha (hR a b hab)).trans ih

theorem Linked.mono (h : Linked R S x y) (hS : S ⊆ S') : Linked R S' x y :=
  h.induct (P := fun w ↦ Linked R S' x w) (Linked.refl x) fun _ _ ha hb hab ih ↦
    Linked.tail ih (hS ha) (hS hb) hab

theorem Linked.mem (h : Linked R S x y) (hx : x ∈ S) : y ∈ S :=
  h.induct (P := fun w ↦ w ∈ S) hx fun _ _ _ hb _ _ ↦ hb

/-! ## The two kinds of steps -/

theorem near_iff {r : ℤ} : Near r x y ↔ ∀ i, x i - y i ≤ r ∧ y i - x i ≤ r := by
  unfold Near
  refine forall_congr' fun i ↦ ?_
  rw [abs_le]
  omega

theorem near_refl {r : ℤ} (hr : 0 ≤ r) (x : Site d) : Near r x x :=
  near_iff.2 fun i ↦ by omega

theorem near_symm {r : ℤ} (h : Near r x y) : Near r y x :=
  near_iff.2 fun i ↦ (near_iff.1 h i).symm

theorem near_mono {r s : ℤ} (hrs : r ≤ s) (h : Near r x y) : Near s x y :=
  fun i ↦ (h i).trans hrs

/-- The triangle inequality. -/
theorem near_trans {r s t : ℤ} (h : Near r x y) (h' : Near s y z) (hrs : r + s ≤ t) :
    Near t x z :=
  near_iff.2 fun i ↦ by
    have h1 := near_iff.1 h i
    have h2 := near_iff.1 h' i
    omega

theorem adj_symm (h : Adj x y) : Adj y x := by
  obtain ⟨i, h⟩ := h
  exact ⟨i, h.symm⟩

theorem adj_add (x : Site d) (i : Fin d) : Adj x (x + Pi.single i 1) := ⟨i, Or.inl rfl⟩

theorem near_add (x : Site d) (i : Fin d) : Near 1 x (x + Pi.single i 1) :=
  near_iff.2 fun j ↦ by
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega

theorem Adj.near (h : Adj x y) : Near 1 x y := by
  obtain ⟨i, h | h⟩ := h
  · rw [h]
    exact near_add x i
  · rw [h]
    exact near_symm (near_add y i)

/-! ## Changing one coordinate -/

theorem adj_update (x : Site d) (i : Fin d) (t : ℤ) :
    Adj (Function.update x i t) (Function.update x i (t + 1)) := by
  refine ⟨i, Or.inl ?_⟩
  ext j
  simp only [Pi.add_apply, Function.update_apply, Pi.single_apply]
  split_ifs <;> omega

theorem linked_up (x : Site d) (i : Fin d) (t : ℤ) (n : ℕ)
    (h : ∀ m, t ≤ m → m ≤ t + n → Function.update x i m ∈ S) :
    Linked Adj S (Function.update x i t) (Function.update x i (t + n)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact Linked.refl _
  | succ n ih =>
    have e : t + ((n + 1 : ℕ) : ℤ) = t + n + 1 := by omega
    rw [e]
    exact (ih fun m h1 h2 ↦ h m h1 (by omega)).tail (h _ (by omega) (by omega))
      (h _ (by omega) (by omega)) (adj_update x i _)

/-- Two sites that differ in one coordinate are joined through the sites in between. -/
theorem linked_line (x : Site d) (i : Fin d) (s t : ℤ)
    (h : ∀ m, (s ≤ m ∧ m ≤ t) ∨ (t ≤ m ∧ m ≤ s) → Function.update x i m ∈ S) :
    Linked Adj S (Function.update x i s) (Function.update x i t) := by
  rcases le_total s t with hst | hst
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
    exact linked_up x i s n fun m h1 h2 ↦ h m (Or.inl ⟨h1, h2⟩)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = t + n := ⟨(s - t).toNat, by omega⟩
    exact (linked_up x i t n fun m h1 h2 ↦ h m (Or.inr ⟨h1, h2⟩)).symm fun _ _ ↦ adj_symm

theorem linked_to {i : Fin d} {t : ℤ}
    (h : ∀ m, (x i ≤ m ∧ m ≤ t) ∨ (t ≤ m ∧ m ≤ x i) → Function.update x i m ∈ S) :
    Linked Adj S x (Function.update x i t) := by
  have h' := linked_line x i (x i) t h
  rwa [Function.update_eq_self] at h'

/-- Two sites are joined if each change of one coordinate, from its value in `x` to its value in
`y`, can be made whatever the other coordinates are. -/
theorem linked_coords (h : ∀ p : Site d, (∀ j, p j = x j ∨ p j = y j) → ∀ k, p k = x k →
    Linked R S p (Function.update p k (y k))) : Linked R S x y := by
  have hp : ∀ (s : Finset (Fin d)) (j : Fin d),
      s.piecewise y x j = x j ∨ s.piecewise y x j = y j := by
    intro s j
    by_cases hj : j ∈ s
    · exact Or.inr (Finset.piecewise_eq_of_mem _ _ _ hj)
    · exact Or.inl (Finset.piecewise_eq_of_notMem _ _ _ hj)
  have key : ∀ s : Finset (Fin d), Linked R S x (s.piecewise y x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.piecewise_empty]
      exact Linked.refl x
    | insert k s hk ih =>
      rw [Finset.piecewise_insert]
      exact ih.trans (h _ (hp s) k (Finset.piecewise_eq_of_notMem _ _ _ hk))
  have h' := key Finset.univ
  rwa [Finset.piecewise_univ] at h'

theorem linked_univ (x y : Site d) : Linked Adj Set.univ x y :=
  linked_coords fun _ _ _ _ ↦ linked_to fun _ _ ↦ Set.mem_univ _

end Stirring.Hull
