/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ContractingGroup.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Filter
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Disjoint
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Amenable groups have finite sets that are almost invariant

`exists_folner`: let `T` be a finite subset of an amenable group and `δ > 0`. Then there is a nonempty finite set `A`
such that for every `g` in `T` fewer than `δ |A|` elements `a` of `A` have `g a` outside `A`. This is a theorem of
Følner. The proof, with growing finite sets and Hall's marriage theorem, is due to W. A. Deuber, M. Simonovits and V. T. Sós.

* If there is no such set, then every nonempty finite set `L` becomes larger by the factor `1 + δ` when it is multiplied
  with `K`, the set `T` together with `1` (`pow_mul_card_le`). So some power `W` of `K` makes every finite set at least
  twice as large.
* By Hall's marriage theorem there is then an injective map `f` from two copies of the group to the group such that
  `f (g, b)` lies in `W g`.
* For an invariant measure this is impossible: each of the two copies has measure `1`, `f` moves it in finitely many
  pieces by left translations, and the images are disjoint (`no_double`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise

namespace ContractingGroup

/-! ### Finite additivity -/

section Measure

variable {G : Type} [Group G]

theorem InvariantMean.measure_empty (m : InvariantMean G) : m.measure ∅ = 0 := by
  have h := m.additive ∅ ∅ (Set.disjoint_empty ∅)
  rw [Set.union_empty] at h
  linarith

theorem InvariantMean.measure_le_one (m : InvariantMean G) (A : Set G) : m.measure A ≤ 1 := by
  have h := m.additive A Aᶜ disjoint_compl_right
  rw [Set.union_compl_self, m.measure_univ] at h
  linarith [m.nonneg Aᶜ]

/-- The measure of a finite disjoint union. -/
theorem InvariantMean.measure_union (m : InvariantMean G) {ι : Type} (A : ι → Set G) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, x ∈ A i → x ∉ A j) :
    m.measure {x | ∃ i ∈ s, x ∈ A i} = ∑ i ∈ s, m.measure (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : {x | ∃ i ∈ (∅ : Finset ι), x ∈ A i} = (∅ : Set G) := by
      refine Set.ext fun x => ⟨fun hx => ?_, fun hx => absurd hx (Set.notMem_empty x)⟩
      obtain ⟨i, hi, _⟩ := hx
      exact absurd hi (Finset.notMem_empty i)
    rw [h1, m.measure_empty, Finset.sum_empty]
  | insert i s hi ih =>
    have h1 : {x | ∃ j ∈ insert i s, x ∈ A j} = A i ∪ {x | ∃ j ∈ s, x ∈ A j} := by
      refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨j, hj, hx⟩ := hx
        rcases Finset.mem_insert.1 hj with h2 | h2
        · refine Set.mem_union_left _ ?_
          rw [← h2]
          exact hx
        · exact Set.mem_union_right _ ⟨j, h2, hx⟩
      · rcases (Set.mem_union _ _ _).1 hx with h2 | h2
        · exact ⟨i, Finset.mem_insert_self i s, h2⟩
        · obtain ⟨j, hj, hx⟩ := h2
          exact ⟨j, Finset.mem_insert_of_mem hj, hx⟩
    have h2 : Disjoint (A i) {x | ∃ j ∈ s, x ∈ A j} := by
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨j, hj, hxj⟩ := hx'
      have hij : i ≠ j := fun hij => hi (by rw [hij]; exact hj)
      exact h i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) hij x hx hxj
    rw [h1, m.additive _ _ h2, Finset.sum_insert hi,
      ih fun j hj k hk => h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)]

/-- Two copies of a group with an invariant measure do not fit into the group, if every point is moved by one of
finitely many left translations. -/
theorem no_double (m : InvariantMean G) (W : Finset G) (f : G × Bool → G) (hf : Function.Injective f)
    (hW : ∀ g b, f (g, b) * g⁻¹ ∈ W) : False := by
  -- the points of the copy `b` that are moved by `w`, and where they go
  obtain ⟨S, hS⟩ : ∃ S : Bool × G → Set G, ∀ p x, x ∈ S p ↔ f (x, p.1) = p.2 * x :=
    ⟨fun p => {x | f (x, p.1) = p.2 * x}, fun _ _ => Iff.rfl⟩
  have h1 : ∀ b : Bool, ∑ w ∈ W, m.measure (S (b, w)) = 1 := by
    intro b
    have h2 : m.measure {x | ∃ w ∈ W, x ∈ S (b, w)} = ∑ w ∈ W, m.measure (S (b, w)) := by
      refine m.measure_union (fun w => S (b, w)) W fun w _ w' _ hww' x hx hx' => hww' ?_
      have h4 : f (x, b) = w * x := (hS (b, w) x).1 hx
      have h5 : f (x, b) = w' * x := (hS (b, w') x).1 hx'
      exact mul_right_cancel (h4.symm.trans h5)
    have h3 : {x | ∃ w ∈ W, x ∈ S (b, w)} = (Set.univ : Set G) := by
      refine Set.ext fun x => ⟨fun _ => Set.mem_univ x, fun _ => ?_⟩
      exact ⟨f (x, b) * x⁻¹, hW x b, (hS _ x).2 (inv_mul_cancel_right (f (x, b)) x).symm⟩
    rw [← h2, h3, m.measure_univ]
  have h2 : ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ W, m.measure ((fun x => p.2 * x) '' S p) ≤ 1 := by
    have h2 : m.measure {y | ∃ p ∈ (Finset.univ : Finset Bool) ×ˢ W, y ∈ (fun x => p.2 * x) '' S p} =
        ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ W, m.measure ((fun x => p.2 * x) '' S p) := by
      refine m.measure_union (fun p : Bool × G => (fun x => p.2 * x) '' S p) _ ?_
      intro p _ p' _ hpp' y hy hy'
      obtain ⟨x, hx, hxy⟩ := hy
      obtain ⟨x', hx', hxy'⟩ := hy'
      have h3 : p.2 * x = y := hxy
      have h4 : p'.2 * x' = y := hxy'
      have h5 := (hS p x).1 hx
      have h6 := (hS p' x').1 hx'
      have h7 : (x, p.1) = (x', p'.1) := hf (by rw [h5, h6, h3, h4])
      have h8 : x = x' := congrArg Prod.fst h7
      have h9 : p.1 = p'.1 := congrArg Prod.snd h7
      have h10 : p.2 = p'.2 := by
        rw [← h4, ← h8] at h3
        exact mul_right_cancel h3
      exact hpp' (Prod.ext h9 h10)
    rw [← h2]
    exact m.measure_le_one _
  have h3 : ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ W, m.measure ((fun x => p.2 * x) '' S p) = 2 := by
    have h4 : ∀ b ∈ (Finset.univ : Finset Bool), ∑ w ∈ W, m.measure ((fun x => w * x) '' S (b, w)) = 1 := by
      intro b _
      refine (Finset.sum_congr rfl fun w _ => ?_).trans (h1 b)
      exact m.invariant w (S (b, w))
    have h5 : ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ W, m.measure ((fun x => p.2 * x) '' S p) =
        ∑ b ∈ (Finset.univ : Finset Bool), ∑ w ∈ W, m.measure ((fun x => w * x) '' S (b, w)) :=
      Finset.sum_product _ _ _
    rw [h5, Finset.sum_congr rfl h4, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    norm_num
  rw [h3] at h2
  norm_num at h2

end Measure

/-! ### Sets that grow -/

section Grow

variable {G : Type} [Group G] [DecidableEq G]

/-- The elements of `A` that leave `A` under the left translation by `g`. -/
def boundary (A : Finset G) (g : G) : Finset G := A.filter fun a => g * a ∉ A

theorem mem_boundary {A : Finset G} {g a : G} : a ∈ boundary A g ↔ a ∈ A ∧ g * a ∉ A := Finset.mem_filter

/-- `K L` contains `L` and the elements by which `g L` differs from `L`. -/
theorem card_add_boundary_le {K : Finset G} (h1 : 1 ∈ K) {g : G} (hg : g ∈ K) (L : Finset G) :
    L.card + (boundary L g).card ≤ (K * L).card := by
  have h2 : L ∪ (boundary L g).image (fun a => g * a) ⊆ K * L := by
    intro x hx
    rcases Finset.mem_union.1 hx with h3 | h3
    · exact Finset.mem_mul.2 ⟨1, h1, x, h3, one_mul x⟩
    · obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 h3
      exact Finset.mem_mul.2 ⟨g, hg, a, (mem_boundary.1 ha).1, hax⟩
  have h3 : Disjoint L ((boundary L g).image fun a => g * a) := by
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 hx'
    have h4 : g * a = x := hax
    exact (mem_boundary.1 ha).2 (by rw [h4]; exact hx)
  have h4 := Finset.card_le_card h2
  rwa [Finset.card_union_eq_card_add_card.2 h3, Finset.card_image_of_injective _ (mul_right_injective g)] at h4

theorem pow_mul_card_le {K : Finset G} (h1 : 1 ∈ K) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ L : Finset G, L.Nonempty → ∃ g ∈ K, δ * (L.card : ℝ) ≤ (boundary L g).card) {F : Finset G}
    (hF : F.Nonempty) (n : ℕ) : (1 + δ) ^ n * (F.card : ℝ) ≤ (K ^ n * F).card := by
  induction n with
  | zero => exact le_of_eq (by rw [pow_zero, pow_zero, one_mul, one_mul])
  | succ n ih =>
    have hL : (K ^ n * F).Nonempty := Finset.Nonempty.mul ⟨1, Finset.one_mem_pow h1⟩ hF
    obtain ⟨g, hg, h2⟩ := h _ hL
    have h3 : (((K ^ n * F).card : ℕ) : ℝ) + ((boundary (K ^ n * F) g).card : ℝ) ≤ ((K * (K ^ n * F)).card : ℝ) := by
      exact_mod_cast card_add_boundary_le h1 hg (K ^ n * F)
    have h4 : K ^ (n + 1) * F = K * (K ^ n * F) := by rw [pow_succ', mul_assoc]
    have h5 := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 1 + δ by linarith)
    have h6 : (1 + δ) ^ (n + 1) * (F.card : ℝ) = (1 + δ) * ((1 + δ) ^ n * F.card) := by ring
    rw [h4, h6]
    linarith

/-- **Almost invariant finite sets in amenable groups.** -/
theorem exists_folner (hG : IsAmenable G) (T : Finset G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : Finset G, A.Nonempty ∧ ∀ g ∈ T, ((boundary A g).card : ℝ) < δ * A.card := by
  obtain ⟨m⟩ := hG
  by_contra hcon
  obtain ⟨K, hK⟩ : ∃ K : Finset G, K = insert 1 T := ⟨_, rfl⟩
  have h1 : (1 : G) ∈ K := by
    rw [hK]
    exact Finset.mem_insert_self 1 T
  have h : ∀ L : Finset G, L.Nonempty → ∃ g ∈ K, δ * (L.card : ℝ) ≤ (boundary L g).card := by
    intro L hL
    by_contra h2
    refine hcon ⟨L, hL, fun g hg => not_le.1 fun h3 => h2 ⟨g, ?_, h3⟩⟩
    rw [hK]
    exact Finset.mem_insert_of_mem hg
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 : ℝ) (show (1 : ℝ) < 1 + δ by linarith)
  have h2 : ∀ F : Finset G, 2 * F.card ≤ (K ^ n * F).card := by
    intro F
    rcases F.eq_empty_or_nonempty with hF | hF
    · rw [hF, Finset.card_empty, Nat.mul_zero]
      exact Nat.zero_le _
    · have h3 := pow_mul_card_le h1 hδ.le h hF n
      have h4 := mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg (α := ℝ) F.card)
      have h5 : (2 : ℝ) * (F.card : ℝ) ≤ ((K ^ n * F).card : ℝ) := h4.trans h3
      exact_mod_cast h5
  have h3 : ∀ s : Finset (G × Bool), s.card ≤ (s.biUnion fun p => (K ^ n).image fun w => w * p.1).card := by
    intro s
    have h4 : s ⊆ s.image Prod.fst ×ˢ (Finset.univ : Finset Bool) := fun p hp =>
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ _⟩
    have h5 := Finset.card_le_card h4
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h5
    have h6 : K ^ n * s.image Prod.fst ⊆ s.biUnion fun p => (K ^ n).image fun w => w * p.1 := by
      intro x hx
      obtain ⟨w, hw, g, hg, hwg⟩ := Finset.mem_mul.1 hx
      obtain ⟨p, hp, hpg⟩ := Finset.mem_image.1 hg
      refine Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨w, hw, ?_⟩⟩
      show w * p.1 = x
      rw [hpg, hwg]
    have h7 := h2 (s.image Prod.fst)
    have h8 := Finset.card_le_card h6
    omega
  obtain ⟨f, hf, hfW⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 h3
  refine no_double m (K ^ n) f hf fun g b => ?_
  obtain ⟨w, hw, hwg⟩ := Finset.mem_image.1 (hfW (g, b))
  have h4 : w * g = f (g, b) := hwg
  rw [← h4, mul_inv_cancel_right]
  exact hw

end Grow

end ContractingGroup
