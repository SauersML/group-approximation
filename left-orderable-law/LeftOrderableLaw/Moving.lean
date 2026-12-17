/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finset.Insert
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Order.CompleteLattice.Basic

/-!
# One element that moves finitely many intervals

A group `K` acts on a totally ordered set `X` and preserves the order.  Let `J` be a subgroup of `K`
and let `[u i, v i]` be finitely many intervals.  If for each of them some element of `J` moves it
off itself, then one element of `J` moves all of them off themselves (`exists_moving`).

The proof is an induction on the number of intervals.  Let `k` move the last one down, and let `j`
move the others, each enlarged by its image under `k`.  Then `j k` or `j⁻¹ k` moves all of them.

For groups of homeomorphisms of an interval this is Lemma 3.9 of C. Bleak, M. Kassabov and F.
Matucci, *Structure theorems for groups of homeomorphisms of the circle*, Internat. J. Algebra
Comput. 21 (2011), 1007–1036, arXiv:0910.0218.  The proof here is a different one and works on every
totally ordered set.

If `X` is complete and `[u, v]` contains no common fixed point of `J`, then some element of `J`
moves it off itself (`exists_smul_lt`): otherwise the infimum of the orbit of `v` is such a point.
-/

@[expose] public section

set_option autoImplicit false

namespace LeftOrderableLaw

/-! ## Order-preserving actions -/

section Action

variable {K X : Type*} [Group K] [MulAction K X]

/-- The elements of `K` preserve the order. -/
def Monotonic (K X : Type*) [Group K] [MulAction K X] [LE X] : Prop :=
  ∀ (g : K) (x y : X), x ≤ y → g • x ≤ g • y

/-- The point `x` is fixed by all elements of `J`. -/
def Fixed (J : Subgroup K) (x : X) : Prop := ∀ g ∈ J, g • x = x

theorem Monotonic.le_iff [LinearOrder X] (hm : Monotonic K X) (g : K) {x y : X} :
    g • x ≤ g • y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, hm g x y⟩
  have h1 := hm g⁻¹ _ _ h
  rwa [inv_smul_smul, inv_smul_smul] at h1

theorem Monotonic.lt_iff [LinearOrder X] (hm : Monotonic K X) (g : K) {x y : X} :
    g • x < g • y ↔ x < y := by
  rw [← not_le, ← not_le, hm.le_iff g]

theorem Monotonic.lt_inv_smul [LinearOrder X] (hm : Monotonic K X) (g : K) {x y : X} :
    x < g⁻¹ • y ↔ g • x < y := by
  rw [← hm.lt_iff g, smul_inv_smul]

theorem Monotonic.inv_smul_lt [LinearOrder X] (hm : Monotonic K X) (g : K) {x y : X} :
    g⁻¹ • x < y ↔ x < g • y := by
  rw [← hm.lt_iff g, smul_inv_smul]

/-- If no element of `J` moves `x` up, then `x` is fixed. -/
theorem fixed_of_le [LinearOrder X] (hm : Monotonic K X) {J : Subgroup K} {x : X}
    (h : ∀ g ∈ J, g • x ≤ x) : Fixed J x := by
  intro g hg
  refine le_antisymm (h g hg) ?_
  have h1 := hm g _ _ (h g⁻¹ (J.inv_mem hg))
  rwa [smul_inv_smul] at h1

/-- If no element of `J` moves `x` down, then `x` is fixed. -/
theorem fixed_of_ge [LinearOrder X] (hm : Monotonic K X) {J : Subgroup K} {x : X}
    (h : ∀ g ∈ J, x ≤ g • x) : Fixed J x := by
  intro g hg
  refine le_antisymm ?_ (h g hg)
  have h1 := hm g _ _ (h g⁻¹ (J.inv_mem hg))
  rwa [smul_inv_smul] at h1

theorem fixed_sup {J J' : Subgroup K} {x : X} (h : Fixed J x) (h' : Fixed J' x) :
    Fixed (J ⊔ J') x := by
  have h1 : J ⊔ J' ≤ MulAction.stabilizer K x :=
    sup_le (fun g hg ↦ MulAction.mem_stabilizer_iff.mpr (h g hg))
      (fun g hg ↦ MulAction.mem_stabilizer_iff.mpr (h' g hg))
  exact fun g hg ↦ MulAction.mem_stabilizer_iff.mp (h1 hg)

theorem Fixed.mono {J J' : Subgroup K} (hJ : J ≤ J') {x : X} (h : Fixed J' x) : Fixed J x :=
  fun g hg ↦ h g (hJ hg)

end Action

/-! ## The moving element -/

section Moving

variable {K X : Type*} [Group K] [MulAction K X] [LinearOrder X]

/-- The element `g` moves the interval `[u, v]` off itself. -/
def Moves (g : K) (u v : X) : Prop := g • v < u ∨ v < g • u

theorem Moves.inv (hm : Monotonic K X) {g : K} {u v : X} (h : Moves g u v) : Moves g⁻¹ u v := by
  rcases h with h | h
  · exact Or.inr ((hm.lt_inv_smul g).mpr h)
  · exact Or.inl ((hm.inv_smul_lt g).mpr h)

/-- If `g` moves a large interval off itself, then `g k` moves a small one off itself, provided that
the large one contains the small one and its image under `k`. -/
theorem Moves.mul_of_le (hm : Monotonic K X) {g k : K} {u v u' v' : X} (h : Moves g u' v')
    (hu : u' ≤ u) (hv : v ≤ v') (hku : u' ≤ k • u) (hkv : k • v ≤ v') : Moves (g * k) u v := by
  rcases h with h | h
  · left
    rw [mul_smul]
    exact ((hm g _ _ hkv).trans_lt h).trans_le hu
  · right
    rw [mul_smul]
    exact (hv.trans_lt h).trans_le (hm g _ _ hku)

/-- **One element for finitely many intervals.** -/
theorem exists_moving (hm : Monotonic K X) (J : Subgroup K) {ι : Type*} (S : Finset ι) :
    ∀ u v : ι → X, (∀ i ∈ S, ∃ k ∈ J, k • v i < u i) → ∃ j ∈ J, ∀ i ∈ S, Moves j (u i) (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun _ _ _ ↦ ⟨1, J.one_mem, fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
  | insert s S _ ih =>
    intro u v h
    obtain ⟨k, hk, hks⟩ := h s (Finset.mem_insert_self s S)
    have h1 : ∀ i ∈ S, ∃ l ∈ J, l • max (v i) (k • v i) < min (u i) (k • u i) := by
      intro i hi
      obtain ⟨l, hl, hlt⟩ := h i (Finset.mem_insert_of_mem hi)
      obtain ⟨a, ha, hav⟩ : ∃ a ∈ J, max (v i) (k • v i) = a • v i := by
        rcases max_choice (v i) (k • v i) with h2 | h2
        · exact ⟨1, J.one_mem, h2.trans (one_smul K _).symm⟩
        · exact ⟨k, hk, h2⟩
      obtain ⟨b, hb, hbu⟩ : ∃ b ∈ J, min (u i) (k • u i) = b • u i := by
        rcases min_choice (u i) (k • u i) with h2 | h2
        · exact ⟨1, J.one_mem, h2.trans (one_smul K _).symm⟩
        · exact ⟨k, hk, h2⟩
      refine ⟨b * l * a⁻¹, J.mul_mem (J.mul_mem hb hl) (J.inv_mem ha), ?_⟩
      rw [hav, hbu, mul_smul, inv_smul_smul, mul_smul]
      exact (hm.lt_iff b).mpr hlt
    obtain ⟨j, hj, hjS⟩ := ih _ _ h1
    have hS : ∀ g : K, (∀ i ∈ S, Moves g (min (u i) (k • u i)) (max (v i) (k • v i))) →
        ∀ i ∈ S, Moves (g * k) (u i) (v i) := fun g hg i hi ↦
      (hg i hi).mul_of_le hm (min_le_left _ _) (le_max_left _ _) (min_le_right _ _)
        (le_max_right _ _)
    by_cases h2 : Moves (j * k) (u s) (v s)
    · refine ⟨j * k, J.mul_mem hj hk, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with h0 | hi
      · rwa [h0]
      · exact hS j hjS i hi
    · refine ⟨j⁻¹ * k, J.mul_mem (J.inv_mem hj) hk, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with h0 | hi
      · -- `j k` does not move the interval, so `j⁻¹` moves its lower end down
        rw [h0]
        have h3 : u s ≤ (j * k) • v s := not_lt.mp fun h4 ↦ h2 (Or.inl h4)
        have h4 : j⁻¹ • u s ≤ k • v s := by
          have h5 := hm j⁻¹ _ _ h3
          rwa [mul_smul, inv_smul_smul] at h5
        have h5 : u s < j • u s := (hm.inv_smul_lt j).mp (h4.trans_lt hks)
        left
        rw [mul_smul]
        exact (hm.inv_smul_lt j).mpr (hks.trans h5)
      · exact hS j⁻¹ (fun i hi ↦ (hjS i hi).inv hm) i hi

/-- In a complete order an interval without a common fixed point of `J` can be moved off itself. -/
theorem exists_smul_lt {X : Type*} [MulAction K X] [CompleteLinearOrder X] (hm : Monotonic K X)
    (J : Subgroup K) {u v : X} (h : ∀ x, u ≤ x → x ≤ v → ¬ Fixed J x) :
    ∃ k ∈ J, k • v < u := by
  by_contra hne
  have h1 : ∀ k ∈ J, u ≤ k • v := fun k hk ↦ not_lt.mp fun h2 ↦ hne ⟨k, hk, h2⟩
  let p : X := sInf {x | ∃ k ∈ J, k • v = x}
  have h2 : ∀ k ∈ J, p ≤ k • v := fun k hk ↦ sInf_le ⟨k, hk, rfl⟩
  refine h p (le_sInf ?_) ?_ (fixed_of_le hm fun g hg ↦ le_sInf ?_)
  · rintro _ ⟨k, hk, rfl⟩
    exact h1 k hk
  · have h3 := h2 1 J.one_mem
    rwa [one_smul] at h3
  · rintro _ ⟨k, hk, rfl⟩
    have h3 := hm g _ _ (h2 (g⁻¹ * k) (J.mul_mem (J.inv_mem hg) hk))
    rwa [mul_smul, smul_inv_smul] at h3

end Moving

end LeftOrderableLaw
