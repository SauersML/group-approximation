/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# Weakly contractible sets, and unions of open sets

A set `s` in a space is *weakly contractible* if it is not empty and every continuous map from the
boundary of a cube `[-1, 1]^ι` to `s` extends to a map from the cube to `s`.

* `WeaklyContractible.iUnion`: if all finite non-empty intersections of a family of open sets are
  weakly contractible, then the union is weakly contractible.
* `WeaklyContractible.of_homotopy`: a set that is dominated by a weakly contractible one is weakly
  contractible.
* `WeaklyContractible.of_compact`: it is enough to look at compact subsets.

The proof of the first statement cuts a cube into small cubes.  The cells of the grid are indexed by
integer vectors `c`: in a direction with `c i` even the cell is the point `c i`, in a direction with
`c i` odd it is the interval from `c i - 1` to `c i + 1`.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Metric Topology

/-- A set `s` is *weakly contractible*: it is not empty, and every continuous map from the boundary
of a cube to `s` extends to the cube.  The norm on `ι → ℝ` is the maximum norm. -/
def WeaklyContractible {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  s.Nonempty ∧ ∀ (ι : Type) [Fintype ι] (f : (ι → ℝ) → X),
    ContinuousOn f (sphere 0 1) → MapsTo f (sphere 0 1) s →
      ∃ g : (ι → ℝ) → X, ContinuousOn g (closedBall 0 1) ∧ MapsTo g (closedBall 0 1) s ∧
        EqOn g f (sphere 0 1)

/-! ## The maximum norm -/

section Norm

variable {κ : Type*} [Fintype κ] {u : κ → ℝ} {r : ℝ}

theorem norm_le_iff_abs (hr : 0 ≤ r) : ‖u‖ ≤ r ↔ ∀ k, |u k| ≤ r := by
  have h : ‖u‖ ≤ r ↔ ∀ k, ‖u k‖ ≤ r := pi_norm_le_iff_of_nonneg hr
  simpa only [Real.norm_eq_abs] using h

theorem le_norm_iff_abs (hr : 0 < r) : r ≤ ‖u‖ ↔ ∃ k, r ≤ |u k| := by
  have h : ‖u‖ < r ↔ ∀ k, ‖u k‖ < r := pi_norm_lt_iff hr
  constructor
  · intro hu
    by_contra hne
    refine absurd (h.2 fun k => ?_) (not_lt.2 hu)
    rw [Real.norm_eq_abs]
    exact lt_of_not_ge fun hk => hne ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact hk.trans (norm_le_pi_norm u k)

end Norm

/-! ## The cells of the grid -/

section Cells

variable {ι : Type*}

/-- half the width of the cells with coordinate `n` -/
noncomputable def width (n : ℤ) : ℝ := if Odd n then 1 else 0

theorem width_odd {n : ℤ} (h : Odd n) : width n = 1 := if_pos h

theorem width_even {n : ℤ} (h : ¬ Odd n) : width n = 0 := if_neg h

theorem width_nonneg (n : ℤ) : 0 ≤ width n := by
  by_cases h : Odd n
  · rw [width_odd h]; exact zero_le_one
  · rw [width_even h]

theorem width_le_one (n : ℤ) : width n ≤ 1 := by
  by_cases h : Odd n
  · rw [width_odd h]
  · rw [width_even h]; exact zero_le_one

/-- the closed cell with index `c` -/
def cell (c : ι → ℤ) : Set (ι → ℝ) := {x | ∀ i, |x i - c i| ≤ width (c i)}

/-- the boundary of the cell with index `c` -/
def rim (c : ι → ℤ) : Set (ι → ℝ) := {x | x ∈ cell c ∧ ∃ i, Odd (c i) ∧ |x i - c i| = 1}

/-- the cell `d` is a face of the cell `c` -/
def Face (d c : ι → ℤ) : Prop := ∀ i, d i = c i ∨ (Odd (c i) ∧ |d i - c i| = 1)

theorem eq_of_mem_cell {c : ι → ℤ} {x : ι → ℝ} (hx : x ∈ cell c) {i : ι} (h : ¬ Odd (c i)) :
    x i = c i := by
  have h1 := hx i
  rw [width_even h] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

theorem isClosed_cell (c : ι → ℤ) : IsClosed (cell c) := by
  have h : cell c = ⋂ i, {x : ι → ℝ | |x i - c i| ≤ width (c i)} := by
    ext x
    exact ⟨fun hx => mem_iInter.2 fun i => hx i, fun hx i => mem_iInter.1 hx i⟩
  rw [h]
  exact isClosed_iInter fun i =>
    isClosed_le ((continuous_apply i).sub continuous_const).abs continuous_const

theorem not_odd_of_face {a b : ℤ} (ha : Odd a) (h : |b - a| = 1) : ¬ Odd b := by
  rintro ⟨k, hk⟩
  obtain ⟨l, hl⟩ := ha
  rcases abs_cases (b - a) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

theorem Face.refl (c : ι → ℤ) : Face c c := fun _ => Or.inl rfl

theorem Face.trans {d c e : ι → ℤ} (h1 : Face d c) (h2 : Face c e) : Face d e := by
  intro i
  rcases h1 i with h | ⟨ho, h⟩
  · rw [h]
    exact h2 i
  · rcases h2 i with h' | ⟨ho', h'⟩
    · right
      rw [← h']
      exact ⟨ho, h⟩
    · exact absurd ho (not_odd_of_face ho' h')

theorem Face.cell_subset {d c : ι → ℤ} (h : Face d c) : cell d ⊆ cell c := by
  intro x hx i
  rcases h i with h' | ⟨ho, h'⟩
  · have h1 := hx i
    rwa [h'] at h1
  · rw [width_odd ho, eq_of_mem_cell hx (not_odd_of_face ho h')]
    have h1 : |(d i : ℝ) - (c i : ℝ)| = 1 := by exact_mod_cast h'
    exact h1.le

theorem Face.abs_le {d c : ι → ℤ} (h : Face d c) {i : ι} {N : ℤ} (hc : |c i| ≤ 2 * N) :
    |d i| ≤ 2 * N := by
  rcases h i with h' | ⟨ho, h'⟩
  · rwa [h']
  · obtain ⟨k, hk⟩ := ho
    have h1 := _root_.abs_le.1 hc
    have h2 := _root_.abs_le.1 h'.le
    exact _root_.abs_le.2 ⟨by omega, by omega⟩

theorem Face.le_abs {d c : ι → ℤ} (h : Face d c) {i : ι} {N : ℤ} (hc : 2 * N ≤ |c i|) :
    2 * N ≤ |d i| := by
  rcases h i with h' | ⟨ho, h'⟩
  · rwa [h']
  · obtain ⟨k, hk⟩ := ho
    have h2 := _root_.abs_le.1 h'.le
    rcases _root_.le_abs.1 hc with h1 | h1
    · exact _root_.le_abs.2 (Or.inl (by omega))
    · exact _root_.le_abs.2 (Or.inr (by omega))

theorem abs_le_of_mem_cell {c : ι → ℤ} {x : ι → ℝ} (hx : x ∈ cell c) {i : ι} {N : ℤ}
    (h : |c i| ≤ 2 * N) : |x i| ≤ 2 * (N : ℝ) := by
  by_cases ho : Odd (c i)
  · have h1 := hx i
    rw [width_odd ho] at h1
    obtain ⟨k, hk⟩ := ho
    have h2 := abs_le.1 h
    have h3 : -(2 * N) + 1 ≤ c i := by omega
    have h4 : c i + 1 ≤ 2 * N := by omega
    have h5 : -(2 * (N : ℝ)) + 1 ≤ c i := by exact_mod_cast h3
    have h6 : (c i : ℝ) + 1 ≤ 2 * N := by exact_mod_cast h4
    have h7 := abs_le.1 h1
    exact abs_le.2 ⟨by linarith [h7.1], by linarith [h7.2]⟩
  · rw [eq_of_mem_cell hx ho]
    exact_mod_cast h

theorem le_abs_of_mem_cell {c : ι → ℤ} {x : ι → ℝ} (hx : x ∈ cell c) {i : ι} {N : ℤ}
    (h : 2 * N ≤ |c i|) : 2 * (N : ℝ) ≤ |x i| := by
  by_cases ho : Odd (c i)
  · have h1 := hx i
    rw [width_odd ho] at h1
    obtain ⟨k, hk⟩ := ho
    have h7 := abs_le.1 h1
    rcases le_abs.1 h with h2 | h2
    · have h3 : 2 * N + 1 ≤ c i := by omega
      have h4 : 2 * (N : ℝ) + 1 ≤ c i := by exact_mod_cast h3
      exact le_abs.2 (Or.inl (by linarith [h7.1]))
    · have h3 : 2 * N + 1 ≤ -c i := by omega
      have h4 : 2 * (N : ℝ) + 1 ≤ -c i := by exact_mod_cast h3
      exact le_abs.2 (Or.inr (by linarith [h7.2]))
  · rw [eq_of_mem_cell hx ho]
    exact_mod_cast h

/-- Every real number lies in a cell of the line; bounds by even integers carry over. -/
theorem exists_int_cell (t : ℝ) : ∃ n : ℤ, |t - n| ≤ width n ∧
    ∀ N : ℤ, (|t| ≤ 2 * (N : ℝ) → |n| ≤ 2 * N) ∧ (2 * (N : ℝ) ≤ |t| → 2 * N ≤ |n|) := by
  obtain ⟨k, h1, h2⟩ : ∃ k : ℤ, (k : ℝ) ≤ t / 2 ∧ t / 2 < k + 1 :=
    ⟨⌊t / 2⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  by_cases h : t = 2 * (k : ℝ)
  · have hc : t = ((2 * k : ℤ) : ℝ) := by rw [h]; push_cast; ring
    refine ⟨2 * k, ?_, fun N => ?_⟩
    · have ho : ¬ Odd (2 * k) := by
        rintro ⟨l, hl⟩
        omega
      rw [width_even ho, hc]
      exact le_of_eq (by rw [sub_self, abs_zero])
    · rw [hc]
      constructor
      · intro h'
        exact_mod_cast h'
      · intro h'
        exact_mod_cast h'
  · have h3 : 2 * (k : ℝ) < t := lt_of_le_of_ne (by linarith) (Ne.symm h)
    have h4 : t < 2 * (k : ℝ) + 2 := by linarith
    refine ⟨2 * k + 1, ?_, fun N => ⟨fun h5 => ?_, fun h5 => ?_⟩⟩
    · rw [width_odd ⟨k, rfl⟩]
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have h6 := abs_le.1 h5
      have h7 : (k : ℝ) < N := by linarith [h6.2]
      have h8 : -(N : ℝ) < k + 1 := by linarith [h6.1]
      have h7' : k < N := by exact_mod_cast h7
      have h8' : -N < k + 1 := by exact_mod_cast h8
      exact abs_le.2 ⟨by omega, by omega⟩
    · rcases le_abs.1 h5 with h6 | h6
      · have h7 : (N : ℝ) < k + 1 := by linarith
        have h7' : N < k + 1 := by exact_mod_cast h7
        exact le_abs.2 (Or.inl (by omega))
      · have h7 : (k : ℝ) < -N := by linarith
        have h7' : k < -N := by exact_mod_cast h7
        exact le_abs.2 (Or.inr (by omega))

theorem exists_mem_cell (x : ι → ℝ) : ∃ c : ι → ℤ, x ∈ cell c ∧
    ∀ i, ∀ N : ℤ, (|x i| ≤ 2 * (N : ℝ) → |c i| ≤ 2 * N) ∧ (2 * (N : ℝ) ≤ |x i| → 2 * N ≤ |c i|) := by
  choose c h1 h2 using fun i => exists_int_cell (x i)
  exact ⟨c, h1, h2⟩

theorem exists_face_of_mem_rim {c : ι → ℤ} {x : ι → ℝ} (hx : x ∈ rim c) :
    ∃ d, Face d c ∧ d ≠ c ∧ x ∈ cell d := by
  classical
  obtain ⟨hx, i, ho, hi⟩ := hx
  obtain ⟨e, he, hxe⟩ : ∃ e : ℤ, |e| = 1 ∧ x i = ((c i + e : ℤ) : ℝ) := by
    rcases abs_cases (x i - c i) with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨1, abs_one, by push_cast; linarith⟩
    · exact ⟨-1, by rw [abs_neg, abs_one], by push_cast; linarith⟩
  refine ⟨Function.update c i (c i + e), fun j => ?_, fun h => ?_, fun j => ?_⟩
  · by_cases hj : j = i
    · right
      rw [hj, Function.update_self, add_sub_cancel_left]
      exact ⟨ho, he⟩
    · left
      exact Function.update_of_ne hj _ _
  · have h1 := congrFun h i
    rw [Function.update_self] at h1
    have h2 : e = 0 := by omega
    rw [h2, abs_zero] at he
    exact zero_ne_one he
  · by_cases hj : j = i
    · rw [hj, Function.update_self, hxe, sub_self, abs_zero]
      exact width_nonneg _
    · rw [Function.update_of_ne hj]
      exact hx j

theorem mem_rim_of_mem_cell {c d : ι → ℤ} {x : ι → ℝ} (hx : x ∈ cell c) (hd : x ∈ cell d)
    (h : ¬ Face c d) : x ∈ rim c := by
  refine ⟨hx, by_contra fun hne => h fun i => ?_⟩
  have h2 := hd i
  by_cases hc : Odd (c i)
  · have h1 : |x i - c i| < 1 := by
      refine lt_of_le_of_ne ?_ fun h1 => hne ⟨i, hc, h1⟩
      have h1 := hx i
      rwa [width_odd hc] at h1
    by_cases hd' : Odd (d i)
    · left
      rw [width_odd hd'] at h2
      have a1 := abs_lt.1 h1
      have a2 := abs_le.1 h2
      have h3 : |(c i : ℝ) - (d i : ℝ)| < 2 :=
        abs_lt.2 ⟨by linarith [a1.1, a1.2, a2.1, a2.2], by linarith [a1.1, a1.2, a2.1, a2.2]⟩
      have h4 : |c i - d i| < 2 := by exact_mod_cast h3
      have h5 := abs_lt.1 h4
      obtain ⟨k, hk⟩ := hc
      obtain ⟨l, hl⟩ := hd'
      omega
    · exfalso
      rw [eq_of_mem_cell hd hd'] at h1
      have h4 : |d i - c i| < 1 := by exact_mod_cast h1
      have h5 := abs_lt.1 h4
      have h6 : d i = c i := by omega
      rw [h6] at hd'
      exact hd' hc
  · rw [eq_of_mem_cell hx hc] at h2
    by_cases hd' : Odd (d i)
    · right
      rw [width_odd hd'] at h2
      have h4 : |c i - d i| ≤ 1 := by exact_mod_cast h2
      have h5 := abs_le.1 h4
      have h6 : c i ≠ d i := fun h => hc (by rw [h]; exact hd')
      refine ⟨hd', ?_⟩
      rcases abs_cases (c i - d i) with ⟨h7, _⟩ | ⟨h7, _⟩ <;> omega
    · left
      rw [width_even hd'] at h2
      have h3 : (c i : ℝ) = (d i : ℝ) := sub_eq_zero.1 (abs_nonpos_iff.1 h2)
      exact_mod_cast h3

/-- the dimension of a cell -/
def cellDim [Fintype ι] (c : ι → ℤ) : ℕ := (Finset.univ.filter fun i => Odd (c i)).card

theorem Face.cellDim_lt [Fintype ι] {d c : ι → ℤ} (h : Face d c) (hne : d ≠ c) :
    cellDim d < cellDim c := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hsub : (Finset.univ.filter fun i => Odd (d i)) ⊆ Finset.univ.filter fun i => Odd (c i) := by
    intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases h j with h' | ⟨ho, _⟩
    · rwa [h'] at hj'
    · exact ho
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨i, ?_, fun hd => ?_⟩)
  · rcases h i with h' | ⟨ho, _⟩
    · exact absurd h' hi
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ho⟩
  · rcases h i with h' | ⟨ho, h'⟩
    · exact hi h'
    · exact not_odd_of_face ho h' (Finset.mem_filter.1 hd).2

end Cells

/-! ## Extension over cells -/

section Extension

variable {X : Type*} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- A map from the boundary of a cell to a weakly contractible set extends to the cell. -/
theorem exists_extension_cell {s : Set X} (hs : WeaklyContractible s) (c : ι → ℤ)
    (f : (ι → ℝ) → X) (hf : ContinuousOn f (rim c)) (hfs : MapsTo f (rim c) s) :
    ∃ g : (ι → ℝ) → X, ContinuousOn g (cell c) ∧ MapsTo g (cell c) s ∧ EqOn g f (rim c) := by
  classical
  let e : ({i // Odd (c i)} → ℝ) → (ι → ℝ) :=
    fun u i => if h : Odd (c i) then (c i : ℝ) + u ⟨i, h⟩ else (c i : ℝ)
  let q : (ι → ℝ) → ({i // Odd (c i)} → ℝ) := fun x k => x k.1 - (c k.1 : ℝ)
  have e_odd : ∀ u i, ∀ h : Odd (c i), e u i = (c i : ℝ) + u ⟨i, h⟩ := fun u i h => dif_pos h
  have e_even : ∀ u i, ¬ Odd (c i) → e u i = (c i : ℝ) := fun u i h => dif_neg h
  have he : Continuous e := by
    refine continuous_pi fun i => ?_
    by_cases h : Odd (c i)
    · have h1 : (fun u => e u i) = fun u => (c i : ℝ) + u ⟨i, h⟩ := funext fun u => e_odd u i h
      rw [h1]
      exact continuous_const.add (continuous_apply _)
    · have h1 : (fun u => e u i) = fun _ => (c i : ℝ) := funext fun u => e_even u i h
      rw [h1]
      exact continuous_const
  have hq : Continuous q := continuous_pi fun k => (continuous_apply k.1).sub continuous_const
  have hsph : MapsTo e (sphere 0 1) (rim c) := by
    intro u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    have hu2 := (norm_le_iff_abs zero_le_one).1 hu1.le
    obtain ⟨k, hk⟩ := (le_norm_iff_abs one_pos).1 hu1.ge
    refine ⟨fun i => ?_, k.1, k.2, ?_⟩
    · by_cases h : Odd (c i)
      · rw [e_odd u i h, width_odd h, add_sub_cancel_left]
        exact hu2 _
      · rw [e_even u i h, width_even h, sub_self, abs_zero]
    · rw [e_odd u k.1 k.2, add_sub_cancel_left]
      exact le_antisymm (hu2 _) hk
  have hball : MapsTo q (cell c) (closedBall 0 1) := by
    intro x hx
    refine mem_closedBall_zero_iff.2 ((norm_le_iff_abs zero_le_one).2 fun k => ?_)
    have h1 := hx k.1
    rwa [width_odd k.2] at h1
  have hrim : MapsTo q (rim c) (sphere 0 1) := by
    intro x hx
    refine mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 (hball hx.1)) ?_)
    obtain ⟨i, ho, hi⟩ := hx.2
    exact (le_norm_iff_abs one_pos).2 ⟨⟨i, ho⟩, hi.ge⟩
  have heq : ∀ x ∈ cell c, e (q x) = x := by
    intro x hx
    funext i
    by_cases h : Odd (c i)
    · rw [e_odd _ i h]
      exact add_sub_cancel _ _
    · rw [e_even _ i h, eq_of_mem_cell hx h]
  obtain ⟨g, hg, hgs, hgf⟩ := hs.2 {i // Odd (c i)} (f ∘ e) (hf.comp he.continuousOn hsph)
    fun u hu => hfs (hsph hu)
  refine ⟨g ∘ q, hg.comp hq.continuousOn hball, fun x hx => hgs (hball hx), fun x hx => ?_⟩
  have h1 : g (q x) = f (e (q x)) := hgf (hrim hx)
  rw [heq x hx.1] at h1
  exact h1

/-- **Carriers.**  Let every cell `c` of a finite complex `K` have a weakly contractible set `Y c`,
larger for larger cells.  A map on a subcomplex `L` that sends each cell `c` to `Y c` extends to such
a map on `K`. -/
theorem exists_carried (Y : (ι → ℤ) → Set X) (hY : ∀ c d, Face d c → Y d ⊆ Y c)
    (K : Finset (ι → ℤ)) (hK : ∀ c ∈ K, ∀ d, Face d c → d ∈ K)
    (hW : ∀ c ∈ K, WeaklyContractible (Y c)) (n : ℕ) :
    ∀ (L : Finset (ι → ℤ)) (f : (ι → ℝ) → X), (K \ L).card = n → L ⊆ K →
      (∀ c ∈ L, ∀ d, Face d c → d ∈ L) → ContinuousOn f (⋃ c ∈ L, cell c) →
      (∀ c ∈ L, MapsTo f (cell c) (Y c)) →
      ∃ g : (ι → ℝ) → X, ContinuousOn g (⋃ c ∈ K, cell c) ∧ (∀ c ∈ K, MapsTo g (cell c) (Y c)) ∧
        EqOn g f (⋃ c ∈ L, cell c) := by
  classical
  induction n with
  | zero =>
    intro L f hn hLK _ hf hfY
    have h : L = K := Finset.Subset.antisymm hLK
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn))
    rw [h] at hf hfY
    exact ⟨f, hf, hfY, fun _ _ => rfl⟩
  | succ n ih =>
    intro L f hn hLK hL hf hfY
    have hne : (K \ L).Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (K \ L) cellDim hne
    have hc' := Finset.mem_sdiff.1 hc
    have hfaces : ∀ d, Face d c → d ≠ c → d ∈ L := fun d hd hdc => by_contra fun hdL =>
      absurd (hmin d (Finset.mem_sdiff.2 ⟨hK c hc'.1 d hd, hdL⟩)) (not_le.2 (hd.cellDim_lt hdc))
    have hrim : rim c ⊆ ⋃ d ∈ L, cell d := by
      intro x hx
      obtain ⟨d, hd, hdc, hxd⟩ := exists_face_of_mem_rim hx
      exact mem_iUnion₂.2 ⟨d, hfaces d hd hdc, hxd⟩
    have hrimY : MapsTo f (rim c) (Y c) := by
      intro x hx
      obtain ⟨d, hd, hdc, hxd⟩ := exists_face_of_mem_rim hx
      exact hY c d hd (hfY d (hfaces d hd hdc) hxd)
    obtain ⟨g, hg, hgY, hgf⟩ :=
      exists_extension_cell (hW c hc'.1) c f (hf.mono hrim) hrimY
    let f' : (ι → ℝ) → X := fun x => if x ∈ cell c then g x else f x
    have h1 : EqOn f' g (cell c) := fun x hx => if_pos hx
    have h2 : EqOn f' f (⋃ d ∈ L, cell d) := by
      intro x hx
      by_cases hxc : x ∈ cell c
      · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hx
        rw [h1 hxc]
        exact hgf (mem_rim_of_mem_cell hxc hxd fun h => hc'.2 (hL d hd c h))
      · exact if_neg hxc
    have hcard : (K \ insert c L).card = n := by
      have h := Finset.card_erase_of_mem hc
      rw [Finset.sdiff_insert]
      omega
    have hsub : insert c L ⊆ K := Finset.insert_subset hc'.1 hLK
    have hclosed : ∀ a ∈ insert c L, ∀ d, Face d a → d ∈ insert c L := by
      intro a ha d hd
      rcases Finset.mem_insert.1 ha with hac | ha
      · rw [hac] at hd
        by_cases h : d = c
        · rw [h]
          exact Finset.mem_insert_self c L
        · exact Finset.mem_insert_of_mem (hfaces d hd h)
      · exact Finset.mem_insert_of_mem (hL a ha d hd)
    have hcont : ContinuousOn f' (⋃ d ∈ insert c L, cell d) := by
      rw [Finset.set_biUnion_insert]
      exact (hg.congr h1).union_of_isClosed (hf.congr h2) (isClosed_cell c)
        (isClosed_biUnion_finset fun d _ => isClosed_cell d)
    have hcarry : ∀ d ∈ insert c L, MapsTo f' (cell d) (Y d) := by
      intro d hd x hx
      rcases Finset.mem_insert.1 hd with hdc | hd
      · rw [hdc] at hx ⊢
        rw [h1 hx]
        exact hgY hx
      · rw [h2 (mem_iUnion₂.2 ⟨d, hd, hx⟩)]
        exact hfY d hd hx
    obtain ⟨k, hk, hkY, hkf⟩ := ih (insert c L) f' hcard hsub hclosed hcont hcarry
    refine ⟨k, hk, hkY, fun x hx => ?_⟩
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hx
    exact (hkf (mem_iUnion₂.2 ⟨d, Finset.mem_insert_of_mem hd, hxd⟩)).trans (h2 hx)

end Extension

/-! ## Unions of open sets -/

section Union

variable {X : Type*} [TopologicalSpace X]

/-- the cells in the region `2 M ≤ ‖x‖ ≤ 4 M` -/
noncomputable def annulusCells (ι : Type) [Fintype ι] (M : ℤ) : Finset (ι → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : ι => Finset.Icc (-(4 * M)) (4 * M)).filter fun c => ∃ i, 2 * M ≤ |c i|

variable {ι : Type} [Fintype ι]

theorem mem_annulusCells {M : ℤ} {c : ι → ℤ} :
    c ∈ annulusCells ι M ↔ (∀ i, |c i| ≤ 2 * (2 * M)) ∧ ∃ i, 2 * M ≤ |c i| := by
  classical
  unfold annulusCells
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine and_congr_left fun _ => forall_congr' fun i => ?_
  rw [Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩

theorem annulusCells_face {M : ℤ} {c : ι → ℤ} (hc : c ∈ annulusCells ι M) {d : ι → ℤ}
    (hd : Face d c) : d ∈ annulusCells ι M := by
  obtain ⟨h1, i, hi⟩ := mem_annulusCells.1 hc
  exact mem_annulusCells.2 ⟨fun j => hd.abs_le (h1 j), i, hd.le_abs hi⟩

theorem norm_of_mem_annulusCells {M : ℤ} (hM : 0 < (M : ℝ)) {c : ι → ℤ}
    (hc : c ∈ annulusCells ι M) {x : ι → ℝ} (hx : x ∈ cell c) :
    2 * (M : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 4 * (M : ℝ) := by
  obtain ⟨h1, i, hi⟩ := mem_annulusCells.1 hc
  refine ⟨(le_norm_iff_abs (by linarith)).2 ⟨i, le_abs_of_mem_cell hx hi⟩,
    (norm_le_iff_abs (by linarith)).2 fun j => ?_⟩
  have h2 := abs_le_of_mem_cell hx (h1 j)
  push_cast at h2
  linarith

/-- the cells on the inner and on the outer boundary of the region `2 M ≤ ‖x‖ ≤ 4 M` -/
noncomputable def annulusRim (ι : Type) [Fintype ι] (M : ℤ) : Finset (ι → ℤ) := by
  classical
  exact (annulusCells ι M).filter fun c => (∃ i, 2 * (2 * M) ≤ |c i|) ∨ ∀ i, |c i| ≤ 2 * M

theorem mem_annulusRim {M : ℤ} {c : ι → ℤ} : c ∈ annulusRim ι M ↔
    c ∈ annulusCells ι M ∧ ((∃ i, 2 * (2 * M) ≤ |c i|) ∨ ∀ i, |c i| ≤ 2 * M) := by
  classical
  unfold annulusRim
  exact Finset.mem_filter

theorem annulusRim_face {M : ℤ} {c : ι → ℤ} (hc : c ∈ annulusRim ι M) {d : ι → ℤ}
    (hd : Face d c) : d ∈ annulusRim ι M := by
  obtain ⟨h1, h2⟩ := mem_annulusRim.1 hc
  refine mem_annulusRim.2 ⟨annulusCells_face h1 hd, ?_⟩
  rcases h2 with ⟨i, hi⟩ | h2
  · exact Or.inl ⟨i, hd.le_abs hi⟩
  · exact Or.inr fun i => hd.abs_le (h2 i)

theorem norm_of_mem_annulusRim {M : ℤ} (hM : 0 < (M : ℝ)) {c : ι → ℤ}
    (hc : c ∈ annulusRim ι M) {x : ι → ℝ} (hx : x ∈ cell c) :
    ‖x‖ = 4 * (M : ℝ) ∨ ‖x‖ = 2 * (M : ℝ) := by
  obtain ⟨h1, h2⟩ := mem_annulusRim.1 hc
  have h3 := norm_of_mem_annulusCells hM h1 hx
  rcases h2 with ⟨i, hi⟩ | h2
  · left
    refine le_antisymm h3.2 ((le_norm_iff_abs (by linarith)).2 ⟨i, ?_⟩)
    have h4 := le_abs_of_mem_cell hx hi
    push_cast at h4
    linarith
  · right
    exact le_antisymm ((norm_le_iff_abs (by linarith)).2 fun i => abs_le_of_mem_cell hx (h2 i)) h3.1

/-- The cells fill the region, and the cells of the boundary fill the boundary. -/
theorem exists_annulusCell {M : ℤ} (hM : 0 < (M : ℝ)) {x : ι → ℝ} (h1 : 2 * (M : ℝ) ≤ ‖x‖)
    (h2 : ‖x‖ ≤ 4 * (M : ℝ)) : ∃ c ∈ annulusCells ι M, x ∈ cell c ∧
      ((‖x‖ = 4 * (M : ℝ) ∨ ‖x‖ = 2 * (M : ℝ)) → c ∈ annulusRim ι M) := by
  obtain ⟨c, hc, hN⟩ := exists_mem_cell x
  have hK : c ∈ annulusCells ι M := by
    obtain ⟨i, hi⟩ := (le_norm_iff_abs (by linarith)).1 h1
    refine mem_annulusCells.2 ⟨fun j => (hN j (2 * M)).1 ?_, i, (hN i M).2 hi⟩
    have h3 := (norm_le_iff_abs (by linarith)).1 h2 j
    push_cast
    linarith
  refine ⟨c, hK, hc, fun h => mem_annulusRim.2 ⟨hK, ?_⟩⟩
  rcases h with h | h
  · left
    obtain ⟨i, hi⟩ := (le_norm_iff_abs (by linarith)).1 h.ge
    refine ⟨i, (hN i (2 * M)).2 ?_⟩
    push_cast
    linarith
  · right
    exact fun i => (hN i M).1 ((norm_le_iff_abs (by linarith)).1 h.le i)

/-- A map from the boundary of the cube to a union of open sets, extended radially, sends each cell
of a fine grid to one of the sets. -/
theorem exists_fine_grid {α : Type*} (O : α → Set X) (hO : ∀ a, IsOpen (O a)) (f : (ι → ℝ) → X)
    (hf : ContinuousOn f (sphere 0 1)) (hfs : MapsTo f (sphere 0 1) (⋃ a, O a)) :
    ∃ (M : ℤ) (F : (ι → ℝ) → X), 0 < (M : ℝ) ∧
      ContinuousOn F {x | 2 * (M : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 4 * (M : ℝ)} ∧
      (∀ d ∈ annulusCells ι M, ∃ a, MapsTo F (cell d) (O a)) ∧
      ∀ z ∈ sphere (0 : ι → ℝ) 1, F ((4 * (M : ℝ)) • z) = f z := by
  have hpos : ∀ z ∈ {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, 0 < ‖z‖ := fun z hz =>
    lt_of_lt_of_le (by norm_num) hz.1
  have hunit : MapsTo (fun z : ι → ℝ => ‖z‖⁻¹ • z) {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
      (sphere 0 1) := by
    intro z hz
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos z hz).ne']
  have hcomp : IsCompact {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    refine (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset ?_
      fun z hz => mem_closedBall_zero_iff.2 hz.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hsmul : ContinuousOn (fun z : ι → ℝ => ‖z‖⁻¹ • z) {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    (continuous_norm.continuousOn.inv₀ fun z hz => (hpos z hz).ne').smul continuousOn_id
  have hG : ContinuousOn (fun z : ι → ℝ => f (‖z‖⁻¹ • z)) {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    hf.comp hsmul hunit
  choose V hVo hV using fun a => continuousOn_iff'.1 hG (O a) (hO a)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hcomp hVo (by
    intro z hz
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hfs (hunit hz))
    have h1 : z ∈ (fun z : ι → ℝ => f (‖z‖⁻¹ • z)) ⁻¹' O a ∩ {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      ⟨ha, hz⟩
    rw [hV a] at h1
    exact mem_iUnion.2 ⟨a, h1.1⟩)
  obtain ⟨M, hM⟩ := exists_int_gt (1 / δ)
  have hM0 : 0 < (M : ℝ) := lt_trans (by positivity) hM
  have hR : 0 < 4 * (M : ℝ) := by linarith
  have hRδ : (4 * (M : ℝ))⁻¹ < δ := by
    rw [inv_lt_comm₀ hR hδ, ← one_div]
    linarith
  have hnorm : ∀ x : ι → ℝ, ‖(4 * (M : ℝ))⁻¹ • x‖ = ‖x‖ / (4 * (M : ℝ)) := by
    intro x
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, div_eq_inv_mul]
  have hRA : MapsTo (fun x : ι → ℝ => (4 * (M : ℝ))⁻¹ • x)
      {x | 2 * (M : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 4 * (M : ℝ)} {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    intro x hx
    have h1 : 1 / 2 ≤ ‖(4 * (M : ℝ))⁻¹ • x‖ := by
      rw [hnorm, le_div_iff₀ hR]
      linarith [hx.1]
    have h2 : ‖(4 * (M : ℝ))⁻¹ • x‖ ≤ 1 := by
      rw [hnorm, div_le_one hR]
      exact hx.2
    exact ⟨h1, h2⟩
  refine ⟨M, fun x => f (‖(4 * (M : ℝ))⁻¹ • x‖⁻¹ • ((4 * (M : ℝ))⁻¹ • x)), hM0,
    hG.comp (continuous_const_smul _).continuousOn hRA, fun d hd => ?_, fun z hz => ?_⟩
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ι → ℝ, ∀ i, x₀ i = d i := ⟨fun i => d i, fun _ => rfl⟩
    have hx₀d : x₀ ∈ cell d := by
      intro i
      rw [hx₀, sub_self, abs_zero]
      exact width_nonneg _
    obtain ⟨a, ha⟩ := hball _ (hRA (norm_of_mem_annulusCells hM0 hd hx₀d))
    have ha' : ball ((4 * (M : ℝ))⁻¹ • x₀) δ ⊆ V a := ha
    refine ⟨a, fun y hy => ?_⟩
    have hyA := hRA (norm_of_mem_annulusCells hM0 hd hy)
    have hyV : (4 * (M : ℝ))⁻¹ • y ∈ V a := by
      refine ha' ?_
      have h1 : ‖y - x₀‖ ≤ 1 := (norm_le_iff_abs zero_le_one).2 fun i => by
        rw [Pi.sub_apply, hx₀]
        exact (hy i).trans (width_le_one _)
      rw [mem_ball, dist_eq_norm, ← smul_sub, hnorm, div_eq_inv_mul]
      calc (4 * (M : ℝ))⁻¹ * ‖y - x₀‖ ≤ (4 * (M : ℝ))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hR.le)
        _ < δ := by rwa [mul_one]
    have h2 : (4 * (M : ℝ))⁻¹ • y ∈
        (fun z : ι → ℝ => f (‖z‖⁻¹ • z)) ⁻¹' O a ∩ {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
      rw [hV a]
      exact ⟨hyV, hyA⟩
    exact h2.1
  · have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have h1 : (4 * (M : ℝ))⁻¹ • ((4 * (M : ℝ)) • z) = z := inv_smul_smul₀ hR.ne' z
    show f (‖(4 * (M : ℝ))⁻¹ • ((4 * (M : ℝ)) • z)‖⁻¹ •
      ((4 * (M : ℝ))⁻¹ • ((4 * (M : ℝ)) • z))) = f z
    rw [h1, hz1, inv_one, one_smul]

/-- **The union theorem.**  If every finite non-empty intersection of sets of a family of open sets is
weakly contractible (so not empty), then the union is weakly contractible. -/
theorem WeaklyContractible.iUnion {α : Type*} [Nonempty α] (O : α → Set X)
    (hO : ∀ a, IsOpen (O a))
    (h : ∀ t : Finset α, t.Nonempty → WeaklyContractible (⋂ a ∈ t, O a)) :
    WeaklyContractible (⋃ a, O a) := by
  classical
  have a₀ : α := Classical.arbitrary α
  refine ⟨?_, fun ι _ f hf hfs => ?_⟩
  · obtain ⟨x, hx⟩ := (h {a₀} (Finset.singleton_nonempty a₀)).1
    exact ⟨x, mem_iUnion.2 ⟨a₀, mem_iInter₂.1 hx a₀ (Finset.mem_singleton_self a₀)⟩⟩
  obtain ⟨M, F, hM, hFc, hF, hFf⟩ := exists_fine_grid O hO f hf hfs
  choose! a ha using hF
  -- the carrier of a cell: the intersection of the sets chosen for all larger cells
  let T : (ι → ℤ) → Finset α := fun c => ((annulusCells ι M).filter fun d => Face c d).image a
  have hT : ∀ c d, d ∈ annulusCells ι M → Face c d → a d ∈ T c := fun c d hd hcd =>
    Finset.mem_image_of_mem a (Finset.mem_filter.2 ⟨hd, hcd⟩)
  have hT' : ∀ c, ∀ b ∈ T c, ∃ d ∈ annulusCells ι M, Face c d ∧ a d = b := by
    intro c b hb
    obtain ⟨d, hd, hdb⟩ := Finset.mem_image.1 hb
    exact ⟨d, (Finset.mem_filter.1 hd).1, (Finset.mem_filter.1 hd).2, hdb⟩
  have hY : ∀ c d, Face d c → (⋂ b ∈ T d, O b) ⊆ ⋂ b ∈ T c, O b := by
    intro c d hd x hx
    refine mem_iInter₂.2 fun b hb => ?_
    obtain ⟨e, he, hce, rfl⟩ := hT' c b hb
    exact mem_iInter₂.1 hx _ (hT d e he (hd.trans hce))
  -- a point in all the sets that were chosen
  obtain ⟨p, hp⟩ := (h (insert a₀ ((annulusCells ι M).image a)) (Finset.insert_nonempty _ _)).1
  have hpO : ∀ d ∈ annulusCells ι M, p ∈ O (a d) := fun d hd =>
    mem_iInter₂.1 hp (a d) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a hd))
  have hpU : p ∈ ⋃ b, O b :=
    mem_iUnion.2 ⟨a₀, mem_iInter₂.1 hp a₀ (Finset.mem_insert_self _ _)⟩
  -- the given map on the outer boundary, constant on the inner boundary
  let f₀ : (ι → ℝ) → X := fun x => if ‖x‖ ≤ 3 * (M : ℝ) then p else F x
  have hf₀in : ∀ x : ι → ℝ, ‖x‖ = 2 * (M : ℝ) → f₀ x = p := fun x hx => if_pos (by linarith)
  have hf₀out : ∀ x : ι → ℝ, ‖x‖ = 4 * (M : ℝ) → f₀ x = F x := fun x hx => if_neg (by linarith)
  have hcont : ContinuousOn f₀ (⋃ c ∈ annulusRim ι M, cell c) := by
    have h1 : ContinuousOn f₀ (sphere (0 : ι → ℝ) (4 * (M : ℝ))) := by
      refine ContinuousOn.congr (hFc.mono ?_) fun x hx => hf₀out x (mem_sphere_zero_iff_norm.1 hx)
      intro x hx
      have hx' := mem_sphere_zero_iff_norm.1 hx
      have h3 : 2 * (M : ℝ) ≤ ‖x‖ := by linarith
      exact ⟨h3, hx'.le⟩
    have h2 : ContinuousOn f₀ (sphere (0 : ι → ℝ) (2 * (M : ℝ))) :=
      continuousOn_const.congr fun x hx => hf₀in x (mem_sphere_zero_iff_norm.1 hx)
    refine (h1.union_of_isClosed h2 isClosed_sphere isClosed_sphere).mono fun x hx => ?_
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    rcases norm_of_mem_annulusRim hM hc hxc with h3 | h3
    · exact Or.inl (mem_sphere_zero_iff_norm.2 h3)
    · exact Or.inr (mem_sphere_zero_iff_norm.2 h3)
  have hcarry : ∀ c ∈ annulusRim ι M, MapsTo f₀ (cell c) (⋂ b ∈ T c, O b) := by
    intro c hc x hx
    refine mem_iInter₂.2 fun b hb => ?_
    obtain ⟨d, hd, hcd, rfl⟩ := hT' c b hb
    rcases norm_of_mem_annulusRim hM hc hx with h3 | h3
    · rw [hf₀out x h3]
      exact ha d hd (hcd.cell_subset hx)
    · rw [hf₀in x h3]
      exact hpO d hd
  obtain ⟨g, hg, hgY, hgf⟩ := exists_carried (fun c => ⋂ b ∈ T c, O b) hY (annulusCells ι M)
    (fun c hc d hd => annulusCells_face hc hd)
    (fun c hc => h (T c) ⟨a c, hT c c hc (Face.refl c)⟩) _ (annulusRim ι M) f₀ rfl
    (fun c hc => (mem_annulusRim.1 hc).1) (fun c hc d hd => annulusRim_face hc hd) hcont hcarry
  have hscale : ∀ z : ι → ℝ, ‖(4 * (M : ℝ)) • z‖ = 4 * (M : ℝ) * ‖z‖ := by
    intro z
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have hcell : ∀ z : ι → ℝ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 → ∃ c ∈ annulusCells ι M,
      (4 * (M : ℝ)) • z ∈ cell c ∧ ((‖z‖ = 1 ∨ ‖z‖ = 1 / 2) → c ∈ annulusRim ι M) := by
    intro z h1 h2
    obtain ⟨c, hc, hzc, hrim⟩ := exists_annulusCell (x := (4 * (M : ℝ)) • z) hM
      (by rw [hscale]; nlinarith) (by rw [hscale]; nlinarith)
    refine ⟨c, hc, hzc, fun h3 => hrim ?_⟩
    rw [hscale]
    rcases h3 with h3 | h3
    · left
      rw [h3, mul_one]
    · right
      rw [h3]
      ring
  -- the extension: `g` near the boundary, constant inside
  let k : (ι → ℝ) → X := fun z => if 1 / 2 ≤ ‖z‖ then g ((4 * (M : ℝ)) • z) else p
  have hkout : EqOn k (fun z => g ((4 * (M : ℝ)) • z)) {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    fun z hz => if_pos hz.1
  have hkin : EqOn k (fun _ => p) (closedBall 0 (1 / 2)) := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.1 hz
    by_cases h1 : 1 / 2 ≤ ‖z‖
    · have h2 : ‖z‖ = 1 / 2 := le_antisymm hz' h1
      have h3 : k z = g ((4 * (M : ℝ)) • z) := if_pos h1
      obtain ⟨c, _, hzc, hrim⟩ := hcell z h1 (by linarith)
      rw [h3, hgf (mem_iUnion₂.2 ⟨c, hrim (Or.inr h2), hzc⟩)]
      refine hf₀in _ ?_
      rw [hscale, h2]
      ring
    · exact if_neg h1
  refine ⟨k, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : ContinuousOn k {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
      refine ContinuousOn.congr ?_ hkout
      refine hg.comp (continuous_const_smul _).continuousOn fun z hz => ?_
      obtain ⟨c, hc, hzc, _⟩ := hcell z hz.1 hz.2
      exact mem_iUnion₂.2 ⟨c, hc, hzc⟩
    have h2 : ContinuousOn k (closedBall 0 (1 / 2)) := continuousOn_const.congr hkin
    have h3 : IsClosed {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    refine (h1.union_of_isClosed h2 h3 isClosed_closedBall).mono fun z hz => ?_
    have hz' := mem_closedBall_zero_iff.1 hz
    rcases le_total (1 / 2) ‖z‖ with h4 | h4
    · exact Or.inl ⟨h4, hz'⟩
    · exact Or.inr (mem_closedBall_zero_iff.2 h4)
  · have hz' := mem_closedBall_zero_iff.1 hz
    by_cases h1 : 1 / 2 ≤ ‖z‖
    · obtain ⟨c, hc, hzc, _⟩ := hcell z h1 hz'
      have h3 : k z = g ((4 * (M : ℝ)) • z) := if_pos h1
      rw [h3]
      exact mem_iUnion.2 ⟨a c, mem_iInter₂.1 (hgY c hc hzc) _ (hT c c hc (Face.refl c))⟩
    · have h3 : k z = p := if_neg h1
      rw [h3]
      exact hpU
  · have hz' := mem_sphere_zero_iff_norm.1 hz
    have h1 : 1 / 2 ≤ ‖z‖ := by rw [hz']; norm_num
    have h3 : k z = g ((4 * (M : ℝ)) • z) := if_pos h1
    obtain ⟨c, _, hzc, hrim⟩ := hcell z h1 hz'.le
    rw [h3, hgf (mem_iUnion₂.2 ⟨c, hrim (Or.inl hz'), hzc⟩),
      hf₀out ((4 * (M : ℝ)) • z) (by rw [hscale, hz', mul_one])]
    exact hFf z hz

/-- Two open sets. -/
theorem WeaklyContractible.union {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (h1 : WeaklyContractible A) (h2 : WeaklyContractible B) (h3 : WeaklyContractible (A ∩ B)) :
    WeaklyContractible (A ∪ B) := by
  have h : ∀ t : Finset Bool, t.Nonempty →
      WeaklyContractible (⋂ b ∈ t, (fun b : Bool => bif b then A else B) b) := by
    intro t ht
    by_cases ha : true ∈ t <;> by_cases hb : false ∈ t
    · have e : (⋂ b ∈ t, (fun b : Bool => bif b then A else B) b) = A ∩ B := by
        ext x
        rw [mem_iInter₂]
        refine ⟨fun hx => ⟨hx true ha, hx false hb⟩, fun hx b _ => ?_⟩
        cases b
        · exact hx.2
        · exact hx.1
      rw [e]
      exact h3
    · have e : (⋂ b ∈ t, (fun b : Bool => bif b then A else B) b) = A := by
        ext x
        rw [mem_iInter₂]
        refine ⟨fun hx => hx true ha, fun hx b hbt => ?_⟩
        cases b
        · exact absurd hbt hb
        · exact hx
      rw [e]
      exact h1
    · have e : (⋂ b ∈ t, (fun b : Bool => bif b then A else B) b) = B := by
        ext x
        rw [mem_iInter₂]
        refine ⟨fun hx => hx false hb, fun hx b hbt => ?_⟩
        cases b
        · exact hx
        · exact absurd hbt ha
      rw [e]
      exact h2
    · obtain ⟨b, hbt⟩ := ht
      cases b
      · exact absurd hbt hb
      · exact absurd hbt ha
  have h4 := WeaklyContractible.iUnion (fun b : Bool => bif b then A else B)
    (fun b => by cases b; exacts [hB, hA]) h
  have e : (⋃ b, (fun b : Bool => bif b then A else B) b) = A ∪ B := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨b, hb⟩
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
    · rintro (hx | hx)
      · exact ⟨true, hx⟩
      · exact ⟨false, hx⟩
  rwa [e] at h4

end Union

/-! ## Other ways to prove that a set is weakly contractible -/

section Transfer

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A set that is dominated by a weakly contractible one is weakly contractible: `ψ ∘ φ` is homotopic
to the identity of `s`, inside `s`. -/
theorem WeaklyContractible.of_homotopy {s : Set X} {t : Set Y} (ht : WeaklyContractible t)
    (φ : X → Y) (ψ : Y → X) (hφ : ContinuousOn φ s) (hφt : MapsTo φ s t) (hψ : ContinuousOn ψ t)
    (hψs : MapsTo ψ t s) (H : ℝ × X → X) (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ s))
    (hHs : MapsTo H (Icc (0 : ℝ) 1 ×ˢ s) s) (H0 : ∀ x ∈ s, H (0, x) = x)
    (H1 : ∀ x ∈ s, H (1, x) = ψ (φ x)) : WeaklyContractible s := by
  classical
  refine ⟨(ht.1.image ψ).mono (image_subset_iff.2 hψs), fun ι _ f hf hfs => ?_⟩
  obtain ⟨g, hg, hgt, hgf⟩ := ht.2 ι (φ ∘ f) (hφ.comp hf hfs) fun z hz => hφt (hfs hz)
  let k : (ι → ℝ) → X := fun z =>
    if ‖z‖ ≤ 1 / 2 then ψ (g ((2 : ℝ) • z)) else H (2 - 2 * ‖z‖, f (‖z‖⁻¹ • z))
  have hin : ∀ z ∈ closedBall (0 : ι → ℝ) (1 / 2), (2 : ℝ) • z ∈ closedBall (0 : ι → ℝ) 1 := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.1 hz
    refine mem_closedBall_zero_iff.2 ?_
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith
  have hpos : ∀ z ∈ {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, 0 < ‖z‖ := fun z hz =>
    lt_of_lt_of_le (by norm_num) hz.1
  have hunit : MapsTo (fun z : ι → ℝ => ‖z‖⁻¹ • z) {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
      (sphere 0 1) := by
    intro z hz
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos z hz).ne']
  have hmem : MapsTo (fun z : ι → ℝ => (2 - 2 * ‖z‖, f (‖z‖⁻¹ • z)))
      {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} (Icc 0 1 ×ˢ s) := by
    intro z hz
    have h1 : 0 ≤ 2 - 2 * ‖z‖ := by linarith [hz.2]
    have h2 : 2 - 2 * ‖z‖ ≤ 1 := by linarith [hz.1]
    exact ⟨⟨h1, h2⟩, hfs (hunit hz)⟩
  have hkout : EqOn k (fun z => H (2 - 2 * ‖z‖, f (‖z‖⁻¹ • z)))
      {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    intro z hz
    by_cases h1 : ‖z‖ ≤ 1 / 2
    · have h2 : ‖z‖ = 1 / 2 := le_antisymm h1 hz.1
      have h3 : k z = ψ (g ((2 : ℝ) • z)) := if_pos h1
      have h4 : ‖z‖⁻¹ • z = (2 : ℝ) • z := by
        rw [h2]
        norm_num
      have h5 : (2 : ℝ) • z ∈ sphere (0 : ι → ℝ) 1 := by
        rw [← h4]
        exact hunit hz
      have h6 : 2 - 2 * ‖z‖ = 1 := by
        rw [h2]
        norm_num
      show k z = H (2 - 2 * ‖z‖, f (‖z‖⁻¹ • z))
      have h7 : g ((2 : ℝ) • z) = φ (f ((2 : ℝ) • z)) := hgf h5
      rw [h3, h4, h6, H1 _ (hfs h5), h7]
    · exact if_neg h1
  refine ⟨k, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : ContinuousOn k (closedBall 0 (1 / 2)) := by
      refine ContinuousOn.congr (hψ.comp (hg.comp (continuous_const_smul (2 : ℝ)).continuousOn hin)
        fun z hz => hgt (hin z hz)) fun z hz => ?_
      exact if_pos (mem_closedBall_zero_iff.1 hz)
    have h2 : ContinuousOn k {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
      refine ContinuousOn.congr (hH.comp (ContinuousOn.prodMk ?_ ?_) hmem) hkout
      · exact (continuous_const.sub (continuous_const.mul continuous_norm)).continuousOn
      · exact hf.comp ((continuous_norm.continuousOn.inv₀ fun z hz => (hpos z hz).ne').smul
          continuousOn_id) hunit
    have h3 : IsClosed {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    refine (h1.union_of_isClosed h2 isClosed_closedBall h3).mono fun z hz => ?_
    have hz' := mem_closedBall_zero_iff.1 hz
    rcases le_total ‖z‖ (1 / 2) with h4 | h4
    · exact Or.inl (mem_closedBall_zero_iff.2 h4)
    · exact Or.inr ⟨h4, hz'⟩
  · have hz' := mem_closedBall_zero_iff.1 hz
    rcases le_total ‖z‖ (1 / 2) with h4 | h4
    · have h3 : k z = ψ (g ((2 : ℝ) • z)) := if_pos h4
      rw [h3]
      exact hψs (hgt (hin z (mem_closedBall_zero_iff.2 h4)))
    · rw [hkout ⟨h4, hz'⟩]
      exact hHs (hmem ⟨h4, hz'⟩)
  · have hz' := mem_sphere_zero_iff_norm.1 hz
    have h4 : 1 / 2 ≤ ‖z‖ := by rw [hz']; norm_num
    rw [hkout ⟨h4, hz'.le⟩]
    show H (2 - 2 * ‖z‖, f (‖z‖⁻¹ • z)) = f z
    have h5 : (2 : ℝ) - 2 * 1 = 0 := by norm_num
    rw [hz', inv_one, one_smul, h5]
    exact H0 _ (hfs hz)

/-- The image of a weakly contractible set under an embedding is weakly contractible. -/
theorem WeaklyContractible.image {s : Set X} (hs : WeaklyContractible s) {e : X → Y}
    (he : IsInducing e) : WeaklyContractible (e '' s) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hs.1
  refine ⟨hs.1.image e, fun ι _ f hf hfs => ?_⟩
  have h1 : ∀ z : ι → ℝ, ∃ x ∈ s, z ∈ sphere (0 : ι → ℝ) 1 → e x = f z := by
    intro z
    by_cases hz : z ∈ sphere (0 : ι → ℝ) 1
    · obtain ⟨x, hx, hxz⟩ := hfs hz
      exact ⟨x, hx, fun _ => hxz⟩
    · exact ⟨x₀, hx₀, fun h => absurd h hz⟩
  choose f' hf's hf' using h1
  have h2 : ContinuousOn f' (sphere 0 1) :=
    he.continuousOn_iff.2 (hf.congr fun z hz => hf' z hz)
  obtain ⟨g, hg, hgs, hgf⟩ := hs.2 ι f' h2 fun z _ => hf's z
  refine ⟨e ∘ g, he.continuous.comp_continuousOn hg, fun z hz => mem_image_of_mem e (hgs hz),
    fun z hz => ?_⟩
  show e (g z) = f z
  rw [hgf hz, hf' z hz]

/-- It is enough that every compact subset of `s` lies in a weakly contractible subset of `s`. -/
theorem WeaklyContractible.of_compact {s : Set X}
    (h : ∀ K ⊆ s, IsCompact K → ∃ t ⊆ s, K ⊆ t ∧ WeaklyContractible t) : WeaklyContractible s := by
  constructor
  · obtain ⟨t, hts, _, ht⟩ := h ∅ (empty_subset s) isCompact_empty
    exact ht.1.mono hts
  · intro ι _ f hf hfs
    obtain ⟨t, hts, hKt, ht⟩ := h (f '' sphere 0 1) (image_subset_iff.2 hfs)
      ((isCompact_sphere (0 : ι → ℝ) 1).image_of_continuousOn hf)
    obtain ⟨g, hg, hgt, hgf⟩ := ht.2 ι f hf fun z hz => hKt (mem_image_of_mem f hz)
    exact ⟨g, hg, fun z hz => hts (hgt hz), hgf⟩

end Transfer

end AsphericalHopfQuestion.Aspherical
