/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.ClusterExpansion.LinkedSets
public import ColdIsingPlusStart.Ising.Contours
public import ColdIsingPlusStart.Ising.Grid
public import ColdIsingPlusStart.Ising.Torus.Defs
public import ColdIsingPlusStart.Ising.Torus.Roll

/-!
# Small islands on the torus

Two bonds of the torus are *near* if they belong to one unit square.  Take a configuration, and
divide the set of its bonds with unequal spins into components.  A component with few bonds is the
boundary of a set of sites in a small cube, an *island*.  A component with many bonds need not be a
boundary: it can wind around the torus.

For the proof the torus is unrolled at a site `v`: the point `x` of `ℤ^d` lies above the site
`roll v x` (see `Ising/Torus/Roll`).  Then the results of `Ising/Contours` about finite sets of
bonds of `ℤ^d` apply.

* `exists_isle`: a component with `k` bonds is the boundary of an island, if `2 * k + 3 ≤ n`.
* `ground m σ x` is the spin at `x`, with all islands taken away whose boundary has fewer than `m`
  bonds.  It is an element of `ZMod 2`, and `0` stands for plus.
* `bd_ground`: `ground m σ` changes exactly at the bonds of the components with at least `m` bonds.
* `Short m σ`: there is no such component.  Then `ground m σ` is constant, by `ground_const`.
* `ground_congr`: `ground m σ x` depends only on the spins in a cube of radius `2 * m + 1`.
* `exists_shield`: if `σ` is short and its ground is plus, then each site lies in a small set of
  sites whose neighbours outside the set are all plus.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Torus

open LinkedSets

noncomputable section

variable {d n : ℕ}

/-! ## 1. Boxes and cubes -/

section Cube

theorem add_mem_box {r s : ℕ} {x y : Contours.Site d} (hx : x ∈ box d r) (hy : y ∈ box d s) :
    x + y ∈ box d (r + s) := by
  refine mem_box.2 fun i ↦ ?_
  have h₁ := mem_box.1 hx i
  have h₂ := mem_box.1 hy i
  rw [Pi.add_apply]
  omega

theorem neg_mem_box {r : ℕ} {x : Contours.Site d} (hx : x ∈ box d r) : -x ∈ box d r := by
  refine mem_box.2 fun i ↦ ?_
  have h₁ := mem_box.1 hx i
  rw [Pi.neg_apply]
  omega

theorem single_mem_box (i : Fin d) : (Pi.single i 1 : Contours.Site d) ∈ box d 1 := by
  refine mem_box.2 fun j ↦ ?_
  by_cases h : j = i
  · rw [h, Pi.single_eq_same]
    omega
  · rw [Pi.single_eq_of_ne h]
    omega

theorem sub_lt_of_mem_box {r s : ℕ} {x y : Contours.Site d} (hx : x ∈ box d r) (hy : y ∈ box d s)
    (h : r + s < n) (i : Fin d) : |x i - y i| < (n : ℤ) := by
  have h₁ := mem_box.1 hx i
  have h₂ := mem_box.1 hy i
  rw [abs_lt]
  omega

theorem roll_neg_single (v : Site d n) (x : Contours.Site d) (i : Fin d) :
    roll v (x + -(Pi.single i 1 : Contours.Site d)) = roll v x - (Pi.single i 1 : Site d n) := by
  have h := roll_single v (x + -(Pi.single i 1 : Contours.Site d)) i
  rw [neg_add_cancel_right] at h
  rw [h]
  unfold tip
  rw [add_sub_cancel_right]

theorem cube_trans {u v w : Site d n} {r s : ℕ} (hv : v ∈ cube u r) (hw : w ∈ cube v s) :
    w ∈ cube u (r + s) := by
  obtain ⟨x, hx, e⟩ := mem_cube.1 hv
  obtain ⟨y, hy, e'⟩ := mem_cube.1 hw
  refine mem_cube.2 ⟨x + y, add_mem_box hx hy, ?_⟩
  rw [roll_add, e, e']

theorem cube_symm {v w : Site d n} {r : ℕ} (h : w ∈ cube v r) : v ∈ cube w r := by
  obtain ⟨x, hx, e⟩ := mem_cube.1 h
  refine mem_cube.2 ⟨-x, neg_mem_box hx, ?_⟩
  rw [← e, ← roll_add, add_neg_cancel, roll_zero]

theorem tip_mem_cube (e : Bond d n) : tip e ∈ cube e.1 1 := by
  have h : (0 : Contours.Site d) + (Pi.single e.2 1 : Contours.Site d) ∈ box d 1 := by
    rw [zero_add]
    exact single_mem_box e.2
  exact mem_cube.2 ⟨_, h, (roll_single e.1 0 e.2).trans
    (congrArg (fun w ↦ tip (w, e.2)) (roll_zero e.1))⟩

/-- If `n` is large, there is a site far away from `v`. -/
theorem exists_far (hd : 1 ≤ d) (v : Site d n) {r : ℕ} (hn : 2 * r + 1 < n) :
    ∃ x, v ∉ cube x r := by
  have hr : (fun _ ↦ ((r + 1 : ℕ) : ℤ) : Contours.Site d) ∈ box d (r + 1) :=
    mem_box.2 fun _ ↦ ⟨neg_le_self (Int.natCast_nonneg (r + 1)), le_rfl⟩
  refine ⟨roll v fun _ ↦ ((r + 1 : ℕ) : ℤ), fun h ↦ ?_⟩
  obtain ⟨z, hz, e⟩ := mem_cube.1 (cube_symm h)
  have h₁ : z = fun _ ↦ ((r + 1 : ℕ) : ℤ) :=
    roll_inj (sub_lt_of_mem_box hz hr (by omega)) e
  have h₂ : ((r + 1 : ℕ) : ℤ) ≤ r := by
    have h₃ := (mem_box.1 hz ⟨0, hd⟩).2
    rw [h₁] at h₃
    exact h₃
  exact absurd (Int.ofNat_le.1 h₂) (Nat.not_succ_le_self r)

/-- A function on the torus that does not change from a site to its neighbours is constant. -/
theorem eq_of_step [NeZero n] {α : Type*} {f : Site d n → α}
    (h : ∀ x i, f (x + (Pi.single i 1 : Site d n)) = f x) (x y : Site d n) : f x = f y := by
  have h₁ : ∀ (x : Site d n) (i : Fin d) (k : ℕ),
      f (x + (Pi.single i (k : ZMod n) : Site d n)) = f x := by
    intro x i k
    induction k with
    | zero => rw [Nat.cast_zero, Pi.single_zero, add_zero]
    | succ k ih => rw [Nat.cast_add, Nat.cast_one, Pi.single_add, ← add_assoc, h, ih]
  have h₂ : ∀ s : Finset (Fin d),
      f (x + ∑ i ∈ s, (Pi.single i ((y - x) i) : Site d n)) = f x := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, add_zero]
    | insert i s hi ih =>
      have h₃ := h₁ (x + ∑ i ∈ s, (Pi.single i ((y - x) i) : Site d n)) i ((y - x) i).val
      rw [ZMod.natCast_zmod_val] at h₃
      rw [Finset.sum_insert hi, add_comm (Pi.single i ((y - x) i) : Site d n), ← add_assoc, h₃, ih]
  have h₃ := h₂ Finset.univ
  rw [Finset.univ_sum_single, add_sub_cancel] at h₃
  exact h₃.symm

end Cube

/-! ## 2. Near bonds -/

section Near

/-- The bond of the torus below a bond of `ℤ^d`. -/
def rollBond (v : Site d n) (b : Contours.Bond d) : Bond d n :=
  (roll v b.1, b.2)

theorem rollBond_zero (e : Bond d n) : rollBond e.1 ((0 : Contours.Site d), e.2) = e :=
  Prod.ext (roll_zero e.1) rfl

/-- The bonds near `e`: those that belong to one unit square with `e`. -/
def near (e : Bond d n) : Finset (Bond d n) :=
  (Contours.near ((0 : Contours.Site d), e.2)).image (rollBond e.1)

theorem mem_near {e e' : Bond d n} : e' ∈ near e ↔
    ∃ b ∈ Contours.near ((0 : Contours.Site d), e.2), rollBond e.1 b = e' := by
  unfold near
  exact Finset.mem_image

theorem square_add (z : Contours.Site d) {u : Contours.Site d} {i j : Fin d} {b : Contours.Bond d}
    (h : b ∈ Contours.square u i j) :
    ((b.1 + z, b.2) : Contours.Bond d) ∈ Contours.square (u + z) i j := by
  have e : ∀ k : Fin d, u + z + (Pi.single k 1 : Contours.Site d) =
      u + (Pi.single k 1 : Contours.Site d) + z := fun k ↦ add_right_comm _ _ _
  rcases Contours.mem_square.1 h with h | h | h | h
  · exact Contours.mem_square.2 (Or.inl (by rw [h]))
  · exact Contours.mem_square.2 (Or.inr (Or.inl (by rw [h, e])))
  · exact Contours.mem_square.2 (Or.inr (Or.inr (Or.inl (by rw [h]))))
  · exact Contours.mem_square.2 (Or.inr (Or.inr (Or.inr (by rw [h, e]))))

/-- The relation `near` in `ℤ^d` does not change if both bonds are moved. -/
theorem near_add (z : Contours.Site d) {b b' : Contours.Bond d} (h : b' ∈ Contours.near b) :
    ((b'.1 + z, b'.2) : Contours.Bond d) ∈ Contours.near ((b.1 + z, b.2) : Contours.Bond d) := by
  obtain ⟨u, i, j, hij, h₁, h₂⟩ := Contours.mem_near.1 h
  exact Contours.mem_near.2 ⟨u + z, i, j, hij, square_add z h₁, square_add z h₂⟩

/-- Near bonds of `ℤ^d` lie above near bonds of the torus. -/
theorem near_roll (v : Site d n) {b b' : Contours.Bond d} (h : b' ∈ Contours.near b) :
    rollBond v b' ∈ near (rollBond v b) := by
  refine mem_near.2 ⟨(b'.1 + -b.1, b'.2), ?_, ?_⟩
  · have h₁ := near_add (-b.1) h
    rw [add_neg_cancel] at h₁
    exact h₁
  · refine Prod.ext ?_ rfl
    change roll (roll v b.1) (b'.1 + -b.1) = roll v b'.1
    rw [← roll_add, add_comm b'.1 (-b.1), add_neg_cancel_left]

theorem near_symm (e e' : Bond d n) (h : e' ∈ near e) : e ∈ near e' := by
  obtain ⟨b, hb, rfl⟩ := mem_near.1 h
  have h₁ := near_roll e.1 (Contours.near_symm _ _ hb)
  rwa [rollBond_zero] at h₁

theorem near_refl (hd : 2 ≤ d) (e : Bond d n) : e ∈ near e := by
  have h := near_roll e.1 (Contours.near_refl hd ((0 : Contours.Site d), e.2))
  rwa [rollBond_zero] at h

/-- At most `8 * d` bonds are near a given one. -/
theorem card_near_le (e : Bond d n) : (near e).card ≤ 8 * d := by
  unfold near
  exact Finset.card_image_le.trans (Contours.card_near_le _)

theorem square_start {u : Contours.Site d} {i j : Fin d} {b : Contours.Bond d}
    (h : b ∈ Contours.square u i j) (k : Fin d) : u k ≤ b.1 k ∧ b.1 k ≤ u k + 1 := by
  have e : ∀ l : Fin d, u k ≤ (u + (Pi.single l 1 : Contours.Site d)) k ∧
      (u + (Pi.single l 1 : Contours.Site d)) k ≤ u k + 1 := by
    intro l
    rw [Pi.add_apply]
    by_cases hl : k = l
    · rw [hl, Pi.single_eq_same]
      exact ⟨(lt_add_one (u l)).le, le_rfl⟩
    · rw [Pi.single_eq_of_ne hl, add_zero]
      exact ⟨le_rfl, (lt_add_one (u k)).le⟩
  rcases Contours.mem_square.1 h with h | h | h | h
  · rw [h]
    exact ⟨le_rfl, (lt_add_one (u k)).le⟩
  · rw [h]
    exact e i
  · rw [h]
    exact ⟨le_rfl, (lt_add_one (u k)).le⟩
  · rw [h]
    exact e j

/-- Near bonds of `ℤ^d` start at points that differ by at most one in each coordinate. -/
theorem near_start {b b' : Contours.Bond d} (h : b' ∈ Contours.near b) (k : Fin d) :
    |b'.1 k - b.1 k| ≤ 1 := by
  obtain ⟨u, i, j, _, h₁, h₂⟩ := Contours.mem_near.1 h
  have h₃ := square_start h₁ k
  have h₄ := square_start h₂ k
  exact abs_le.2 ⟨by linarith [h₃.2, h₄.1], by linarith [h₃.1, h₄.2]⟩

theorem near_mem_cube {e e' : Bond d n} (h : e' ∈ near e) : e'.1 ∈ cube e.1 1 := by
  obtain ⟨b, hb, rfl⟩ := mem_near.1 h
  refine mem_cube.2 ⟨b.1, mem_box.2 fun k ↦ ?_, rfl⟩
  have h₁ : |b.1 k - 0| ≤ 1 := near_start hb k
  rw [sub_zero, abs_le] at h₁
  omega

/-- A connected set of `k` bonds lies in a cube of radius `k` around each of its bonds. -/
theorem linked_mem_cube {A : Finset (Bond d n)} (hA : Linked near A) {a : Bond d n} (ha : a ∈ A) :
    ∀ e ∈ A, e.1 ∈ cube a.1 A.card := by
  have h : ∀ r : ℕ, (∀ e ∈ A, e.1 ∈ cube a.1 r) ∨
      r + 1 ≤ (A.filter fun e ↦ e.1 ∈ cube a.1 r).card := by
    intro r
    induction r with
    | zero =>
      exact Or.inr (Nat.succ_le_of_lt
        (Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, self_mem_cube _ _⟩⟩))
    | succ r ih =>
      have hm : ∀ e : Bond d n, e.1 ∈ cube a.1 r → e.1 ∈ cube a.1 (r + 1) :=
        fun e he ↦ cube_mono _ (Nat.le_succ r) he
      rcases ih with ih | ih
      · exact Or.inl fun e he ↦ hm e (ih e he)
      by_cases hall : ∀ e ∈ A, e.1 ∈ cube a.1 (r + 1)
      · exact Or.inl hall
      obtain ⟨c, hc, hc'⟩ : ∃ c ∈ A, c.1 ∉ cube a.1 (r + 1) := by
        by_contra hcon
        exact hall fun e he ↦ by_contra fun h' ↦ hcon ⟨e, he, h'⟩
      obtain ⟨u, hu, v, hv, huv⟩ := hA (A.filter fun e ↦ e.1 ∈ cube a.1 r)
        (Finset.filter_subset _ _) ⟨a, Finset.mem_filter.2 ⟨ha, self_mem_cube _ _⟩⟩
        ⟨c, Finset.mem_sdiff.2 ⟨hc, fun h' ↦ hc' (hm c (Finset.mem_filter.1 h').2)⟩⟩
      have hu' := Finset.mem_sdiff.1 hu
      have h₁ : u.1 ∈ cube a.1 (r + 1) :=
        cube_trans (Finset.mem_filter.1 hv).2 (near_mem_cube (near_symm _ _ huv))
      have h₂ : (A.filter fun e ↦ e.1 ∈ cube a.1 r) ⊆ A.filter fun e ↦ e.1 ∈ cube a.1 (r + 1) :=
        fun e he ↦ Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 he).1, hm e (Finset.mem_filter.1 he).2⟩
      refine Or.inr (Nat.succ_le_of_lt (ih.trans_lt (Finset.card_lt_card ?_)))
      exact (Finset.ssubset_iff_of_subset h₂).2 ⟨u, Finset.mem_filter.2 ⟨hu'.1, h₁⟩, hu'.2⟩
  rcases h A.card with h | h
  · exact h
  · exact absurd (h.trans (Finset.card_filter_le _ _)) (Nat.not_succ_le_self _)

end Near

/-! ## 3. Spins as elements of `ZMod 2` -/

section Spin

/-- The spin as an element of `ZMod 2`: `0` for plus and `1` for minus. -/
def spin : Bool → ZMod 2
  | true => 0
  | false => 1

theorem spin_add_ne_zero : ∀ s t : Bool, spin s + spin t ≠ 0 ↔ s ≠ t := by decide

theorem spin_not : ∀ s : Bool, spin (!s) = spin s + 1 := by decide

theorem spin_injective : ∀ s t : Bool, spin s = spin t → s = t := by decide

/-- The change of a function along a bond. -/
def bd (f : Site d n → ZMod 2) (e : Bond d n) : ZMod 2 :=
  f e.1 + f (tip e)

theorem bd_roll (f : Site d n → ZMod 2) (v : Site d n) (b : Contours.Bond d) :
    bd f (rollBond v b) = Contours.bd (fun x ↦ f (roll v x)) b := by
  change f (roll v b.1) + f (tip (roll v b.1, b.2)) =
    f (roll v b.1) + f (roll v (b.1 + (Pi.single b.2 1 : Contours.Site d)))
  rw [roll_single]

variable [NeZero n]

theorem mem_unequal {σ : Config d n} {e : Bond d n} : e ∈ unequal σ ↔ σ e.1 ≠ σ (tip e) := by
  unfold unequal
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ e, h⟩⟩

theorem mem_unequal_iff_bd {σ : Config d n} {e : Bond d n} :
    e ∈ unequal σ ↔ bd (fun x ↦ spin (σ x)) e ≠ 0 :=
  mem_unequal.trans (spin_add_ne_zero _ _).symm

theorem unequal_mirror (σ : Config d n) : unequal (mirror σ) = unequal σ := by
  have h : ∀ s t : Bool, (!s) ≠ (!t) ↔ s ≠ t := by decide
  exact Finset.ext fun e ↦
    (mem_unequal.trans (h (σ e.1) (σ (tip e)))).trans mem_unequal.symm

end Spin

/-! ## 4. Islands -/

section Island

/-- `A` is the boundary of `V`, and `V` lies in a cube whose radius is the number of bonds
in `A`. -/
def Isle (A : Finset (Bond d n)) (V : Finset (Site d n)) : Prop :=
  (∀ e, bd (Contours.ind V) e = Contours.ind A e) ∧ ∃ v, V ⊆ cube v A.card

theorem Isle.mem_or_mem {A : Finset (Bond d n)} {V : Finset (Site d n)} (h : Isle A V)
    {e : Bond d n} (he : e ∈ A) : e.1 ∈ V ∨ tip e ∈ V := by
  by_contra hcon
  rw [not_or] at hcon
  have h₁ := h.1 e
  unfold bd at h₁
  rw [Contours.ind_of_notMem hcon.1, Contours.ind_of_notMem hcon.2, Contours.ind_of_mem he,
    add_zero] at h₁
  exact Contours.one_ne h₁.symm

/-- Two sites of an island are close to each other. -/
theorem Isle.close {A : Finset (Bond d n)} {V : Finset (Site d n)} (h : Isle A V) {x y : Site d n}
    (hx : x ∈ V) (hy : y ∈ V) : y ∈ cube x (A.card + A.card) := by
  obtain ⟨v, hv⟩ := h.2
  exact cube_trans (cube_symm (hv hx)) (hv hy)

/-- The boundary of an island is close to each site of the island. -/
theorem Isle.bond_close {A : Finset (Bond d n)} {V : Finset (Site d n)} (h : Isle A V)
    {x : Site d n} (hx : x ∈ V) {e : Bond d n} (he : e ∈ A) :
    e.1 ∈ cube x (A.card + A.card + 1) := by
  rcases h.mem_or_mem he with h₁ | h₁
  · exact cube_mono _ (Nat.le_succ _) (h.close hx h₁)
  · exact cube_trans (h.close hx h₁) (cube_symm (tip_mem_cube e))

variable [NeZero n]

/-- **A small component of the set of the bonds with unequal spins is the boundary of an
island.** -/
theorem exists_isle (hd : 2 ≤ d) {σ : Config d n} {A : Finset (Bond d n)}
    (hA : A ∈ parts near (unequal σ)) (hn : 2 * A.card + 3 ≤ n) : ∃ V, Isle A V := by
  obtain ⟨hAσ, ⟨a, ha⟩, hlink, hapart⟩ := mem_parts.1 hA
  have hspread := linked_mem_cube hlink ha
  obtain ⟨k, hk⟩ : ∃ k, k = A.card := ⟨_, rfl⟩
  rw [← hk] at hn hspread
  -- the unrolled configuration
  obtain ⟨f, hf⟩ : ∃ f : Contours.Site d → ZMod 2, f = fun x ↦ spin (σ (roll a.1 x)) := ⟨_, rfl⟩
  have hf' : ∀ b, Contours.bd f b = bd (fun x ↦ spin (σ x)) (rollBond a.1 b) := by
    intro b
    rw [bd_roll, hf]
  -- the bonds above `A` in a box that is a little larger than necessary
  obtain ⟨B, hB⟩ : ∃ B : Finset (Contours.Bond d), B =
      (box d (k + 1) ×ˢ (Finset.univ : Finset (Fin d))).filter fun b ↦ rollBond a.1 b ∈ A :=
    ⟨_, rfl⟩
  have hmem : ∀ b, b ∈ B ↔ b.1 ∈ box d (k + 1) ∧ rollBond a.1 b ∈ A := by
    intro b
    rw [hB, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, Finset.mem_univ _⟩, h.2⟩⟩
  have hsmall : ∀ b ∈ B, b.1 ∈ box d k := by
    intro b hb
    have h := (hmem b).1 hb
    obtain ⟨z, hz, e⟩ := mem_cube.1 (hspread _ h.2)
    have h₁ : z = b.1 := roll_inj (sub_lt_of_mem_box hz h.1 (by omega)) e
    rwa [h₁] at hz
  have hiso : Contours.Isolated (Contours.bd f) B := by
    intro b hb
    have h := (hmem b).1 hb
    refine ⟨?_, fun b' hb' hnot ↦ ?_⟩
    · rw [hf']
      exact mem_unequal_iff_bd.1 (hAσ h.2)
    · have hbox : b'.1 ∈ box d (k + 1) := by
        have h₁ : b'.1 - b.1 ∈ box d 1 := by
          refine mem_box.2 fun i ↦ ?_
          have h₁ := abs_le.1 (near_start hb' i)
          rw [Pi.sub_apply]
          omega
        have h₂ := add_mem_box (hsmall b hb) h₁
        rwa [add_sub_cancel] at h₂
      rw [hf']
      by_contra hne
      exact hapart _ h.2 _ (Finset.mem_sdiff.2 ⟨mem_unequal_iff_bd.2 hne, fun h' ↦
        hnot ((hmem b').2 ⟨hbox, h'⟩)⟩) (near_roll a.1 hb')
  -- fill it in `ℤ^d`
  obtain ⟨W, hW⟩ := Contours.exists_filling hd
    (Contours.closed_isolated (Contours.closed_bd f) hiso)
  have hWbox : W ⊆ box d k := by
    refine Contours.subset_of_touch (Contours.escapes_box (0 : ZMod 2) (-(k : ℤ)) (k : ℤ))
      fun b hb ↦ Or.inl ?_
    rw [hW] at hb
    exact hsmall b hb
  have hV : ∀ x ∈ box d (k + 1 + 1),
      Contours.ind (W.image (roll a.1)) (roll a.1 x) = Contours.ind W x := by
    intro x hx
    by_cases h : x ∈ W
    · rw [Contours.ind_of_mem h, Contours.ind_of_mem (Finset.mem_image_of_mem (roll a.1) h)]
    · have h' : roll a.1 x ∉ W.image (roll a.1) := by
        intro h'
        obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h'
        have h₁ : y = x := roll_inj (sub_lt_of_mem_box (hWbox hy) hx (by omega)) e
        rw [h₁] at hy
        exact h hy
      rw [Contours.ind_of_notMem h, Contours.ind_of_notMem h']
  refine ⟨W.image (roll a.1), fun e ↦ ?_, a.1, ?_⟩
  · by_cases he : ∃ x ∈ box d (k + 1), roll a.1 x = e.1
    · obtain ⟨x, hx, hxe⟩ := he
      have e₁ : e = rollBond a.1 (x, e.2) := Prod.ext hxe.symm rfl
      have h₁ : bd (Contours.ind (W.image (roll a.1))) (rollBond a.1 (x, e.2)) =
          Contours.ind B (x, e.2) := by
        rw [bd_roll, ← hW, Contours.ind_bdry]
        change Contours.ind (W.image (roll a.1)) (roll a.1 x) +
            Contours.ind (W.image (roll a.1))
              (roll a.1 (x + (Pi.single e.2 1 : Contours.Site d))) =
          Contours.ind W x + Contours.ind W (x + (Pi.single e.2 1 : Contours.Site d))
        rw [hV x (box_mono (Nat.le_succ _) hx), hV _ (add_mem_box hx (single_mem_box e.2))]
      have h₂ : Contours.ind B (x, e.2) = Contours.ind A (rollBond a.1 (x, e.2)) := by
        by_cases h : rollBond a.1 (x, e.2) ∈ A
        · rw [Contours.ind_of_mem h, Contours.ind_of_mem ((hmem _).2 ⟨hx, h⟩)]
        · rw [Contours.ind_of_notMem h, Contours.ind_of_notMem fun h' ↦ h ((hmem _).1 h').2]
      have h₃ := h₁.trans h₂
      rwa [← e₁] at h₃
    · have h₁ : e ∉ A := by
        intro h
        obtain ⟨z, hz, e₁⟩ := mem_cube.1 (hspread e h)
        exact he ⟨z, box_mono (Nat.le_succ k) hz, e₁⟩
      have h₂ : e.1 ∉ W.image (roll a.1) := by
        intro h
        obtain ⟨y, hy, e₁⟩ := Finset.mem_image.1 h
        exact he ⟨y, box_mono (Nat.le_succ k) (hWbox hy), e₁⟩
      have h₃ : tip e ∉ W.image (roll a.1) := by
        intro h
        obtain ⟨y, hy, e₁⟩ := Finset.mem_image.1 h
        refine he ⟨_, add_mem_box (hWbox hy) (neg_mem_box (single_mem_box e.2)), ?_⟩
        rw [roll_neg_single, e₁]
        unfold tip
        rw [add_sub_cancel_right]
      unfold bd
      rw [Contours.ind_of_notMem h₁, Contours.ind_of_notMem h₂, Contours.ind_of_notMem h₃,
        add_zero]
  · rw [← hk]
    exact Finset.image_subset_image hWbox

open scoped Classical in
/-- The island with the boundary `A`, if there is one. -/
def isle (A : Finset (Bond d n)) : Finset (Site d n) :=
  if h : ∃ V, Isle A V then h.choose else ∅

theorem isle_spec {A : Finset (Bond d n)} (h : ∃ V, Isle A V) : Isle A (isle A) := by
  unfold isle
  rw [dite_eq_left h]
  exact h.choose_spec

end Island

/-! ## 5. The ground -/

section Ground

variable [NeZero n]

/-- The components with fewer than `m` bonds of the set of the bonds with unequal spins. -/
def small (m : ℕ) (σ : Config d n) : Finset (Finset (Bond d n)) :=
  (parts near (unequal σ)).filter fun A ↦ A.card < m

/-- The components with at least `m` bonds. -/
def large (m : ℕ) (σ : Config d n) : Finset (Finset (Bond d n)) :=
  (parts near (unequal σ)).filter fun A ↦ m ≤ A.card

theorem mem_small {m : ℕ} {σ : Config d n} {A : Finset (Bond d n)} :
    A ∈ small m σ ↔ A ∈ parts near (unequal σ) ∧ A.card < m := by
  unfold small
  exact Finset.mem_filter

theorem mem_large {m : ℕ} {σ : Config d n} {A : Finset (Bond d n)} :
    A ∈ large m σ ↔ A ∈ parts near (unequal σ) ∧ m ≤ A.card := by
  unfold large
  exact Finset.mem_filter

theorem small_subset (m : ℕ) (σ : Config d n) : small m σ ⊆ parts near (unequal σ) :=
  fun _ hA ↦ (mem_small.1 hA).1

theorem isle_of_small (hd : 2 ≤ d) {m : ℕ} (hn : 2 * m + 1 ≤ n) {σ : Config d n}
    {A : Finset (Bond d n)} (hA : A ∈ small m σ) : Isle A (isle A) := by
  have h := mem_small.1 hA
  exact isle_spec (exists_isle hd h.1 (by omega))

/-- The spin at `x`, with the small islands taken away; `0` stands for plus. -/
def ground (m : ℕ) (σ : Config d n) (x : Site d n) : ZMod 2 :=
  spin (σ x) + ∑ A ∈ small m σ, Contours.ind (isle A) x

/-- A sum over components is a sum over small and large ones. -/
theorem sum_small_add_large {M : Type*} [AddCommMonoid M] (m : ℕ) (σ : Config d n)
    (g : Finset (Bond d n) → M) : ∑ A ∈ parts near (unequal σ), g A =
      ∑ A ∈ small m σ, g A + ∑ A ∈ large m σ, g A := by
  have h : (parts near (unequal σ)).filter (fun A ↦ ¬ A.card < m) = large m σ := by
    unfold large
    exact Finset.filter_congr fun A _ ↦ not_lt
  rw [← h]
  exact (Finset.sum_filter_add_sum_filter_not (parts near (unequal σ)) (fun A ↦ A.card < m) g).symm

omit [NeZero n] in
/-- Different components have no bond in common. -/
theorem sum_ind {B : Finset (Bond d n)} {F : Finset (Finset (Bond d n))} (hF : F ⊆ parts near B)
    (e : Bond d n) : ∑ A ∈ F, Contours.ind A e = Contours.ind (F.biUnion id) e := by
  by_cases he : e ∈ F.biUnion id
  · obtain ⟨A, hA, heA⟩ := Finset.mem_biUnion.1 he
    have heA' : e ∈ A := heA
    refine (Finset.sum_eq_single A (fun A' hA' hne ↦ ?_) fun h ↦ absurd hA h).trans
      ((Contours.ind_of_mem heA').trans (Contours.ind_of_mem he).symm)
    refine Contours.ind_of_notMem fun h ↦ hne ?_
    exact (part_subset near_symm (hF hA') (hF hA) h heA').antisymm
      (part_subset near_symm (hF hA) (hF hA') heA' h)
  · rw [Contours.ind_of_notMem he]
    exact Finset.sum_eq_zero fun A hA ↦ Contours.ind_of_notMem fun h ↦
      he (Finset.mem_biUnion.2 ⟨A, hA, h⟩)

theorem sum_ind_parts (σ : Config d n) (e : Bond d n) :
    ∑ A ∈ parts near (unequal σ), Contours.ind A e = bd (fun x ↦ spin (σ x)) e := by
  rw [sum_ind (Finset.Subset.refl _), biUnion_parts near_symm]
  exact Contours.eq_ind (fun _ ↦ mem_unequal_iff_bd) e

/-- **The ground changes exactly at the bonds of the large components.** -/
theorem bd_ground (hd : 2 ≤ d) {m : ℕ} (hn : 2 * m + 1 ≤ n) (σ : Config d n) (e : Bond d n) :
    bd (ground m σ) e = ∑ A ∈ large m σ, Contours.ind A e := by
  have h₁ : ∑ A ∈ small m σ, Contours.ind A e =
      ∑ A ∈ small m σ, Contours.ind (isle A) e.1 +
        ∑ A ∈ small m σ, Contours.ind (isle A) (tip e) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A hA ↦ ((isle_of_small hd hn hA).1 e).symm
  have h₂ := (sum_ind_parts σ e).symm.trans (sum_small_add_large m σ fun A ↦ Contours.ind A e)
  unfold bd at h₂
  unfold bd ground
  linear_combination h₂ - h₁ + (∑ A ∈ small m σ, Contours.ind A e) * Contours.two_eq_zero

/-- No connected set of bonds with unequal spins has `m` or more elements. -/
def Short (m : ℕ) (σ : Config d n) : Prop :=
  ∀ A ⊆ unequal σ, Linked near A → A.card < m

theorem Short.mono {m : ℕ} {σ τ : Config d n} (h : Short m σ) (hs : unequal τ ⊆ unequal σ) :
    Short m τ :=
  fun A hA ↦ h A (hA.trans hs)

theorem Short.mirrored {m : ℕ} {σ : Config d n} (h : Short m σ) : Short m (mirror σ) :=
  h.mono fun e he ↦ by rwa [unequal_mirror] at he

theorem Short.large_eq_empty {m : ℕ} {σ : Config d n} (h : Short m σ) : large m σ = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun A hA ↦ ?_
  have h₁ := mem_large.1 hA
  have h₂ := mem_parts.1 h₁.1
  exact absurd (h A h₂.1 h₂.2.2.1) (not_lt.2 h₁.2)

/-- A configuration that is not short has a large component. -/
theorem large_nonempty {m : ℕ} (hm : 1 ≤ m) {σ : Config d n} (h : ¬ Short m σ) :
    (large m σ).Nonempty := by
  by_contra hcon
  refine h fun A hA hl ↦ ?_
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hm.trans hc))
  obtain ⟨B, hB, haB⟩ := exists_part near_symm (hA ha)
  exact hcon ⟨B, mem_large.2 ⟨hB, hc.trans (Finset.card_le_card
    (subset_part near_symm hB hl hA haB ha))⟩⟩

/-- **The ground of a short configuration is constant.** -/
theorem ground_const (hd : 2 ≤ d) {m : ℕ} (hn : 2 * m + 1 ≤ n) {σ : Config d n} (h : Short m σ)
    (x y : Site d n) : ground m σ x = ground m σ y := by
  refine eq_of_step (f := ground m σ) (fun x i ↦ ?_) x y
  have h₁ := bd_ground hd hn σ (x, i)
  rw [h.large_eq_empty, Finset.sum_empty] at h₁
  exact (Contours.eq_of_add_eq_zero h₁).symm

theorem ground_mirror (m : ℕ) (σ : Config d n) (x : Site d n) :
    ground m (mirror σ) x = ground m σ x + 1 := by
  have h : small m (mirror σ) = small m σ := by
    unfold small
    rw [unequal_mirror]
  unfold ground
  rw [h]
  change spin (!σ x) + _ = _
  rw [spin_not, add_right_comm]

/-- If the ground is plus at a site and the spin is minus, the site lies on an island. -/
theorem exists_mem_isle {m : ℕ} {σ : Config d n} {x : Site d n} (h : ground m σ x = 0)
    (hx : σ x = false) : ∃ A ∈ small m σ, x ∈ isle A := by
  by_contra hcon
  have h₁ : ∑ A ∈ small m σ, Contours.ind (isle A) x = 0 :=
    Finset.sum_eq_zero fun A hA ↦ Contours.ind_of_notMem fun hi ↦ hcon ⟨A, hA, hi⟩
  unfold ground at h
  rw [hx, h₁, add_zero] at h
  exact Contours.one_ne h

/-- An island at `x` stays the same if spins far away from `x` are changed. -/
theorem mem_small_congr (hd : 2 ≤ d) {m : ℕ} (hn : 2 * m + 1 ≤ n) {σ τ : Config d n}
    {x : Site d n} (h : ∀ y ∈ cube x (2 * m + 1), σ y = τ y) {A : Finset (Bond d n)}
    (hA : A ∈ small m σ) (hx : x ∈ isle A) : A ∈ small m τ := by
  have hA' := mem_small.1 hA
  have hc := hA'.2
  have hp := mem_parts.1 hA'.1
  have hin : ∀ a ∈ A, ∀ e ∈ near a, e ∈ unequal σ ↔ e ∈ unequal τ := by
    intro a ha e he
    have h₁ := cube_trans ((isle_of_small hd hn hA).bond_close hx ha) (near_mem_cube he)
    have h₂ := cube_trans h₁ (tip_mem_cube e)
    rw [mem_unequal, mem_unequal, h _ (cube_mono _ (by omega) h₁),
      h _ (cube_mono _ (by omega) h₂)]
  refine mem_small.2 ⟨mem_parts.2 ⟨fun e he ↦ (hin e he e (near_refl hd e)).1 (hp.1 he), hp.2.1,
    hp.2.2.1, fun a ha e he hae ↦ ?_⟩, hA'.2⟩
  have he' := Finset.mem_sdiff.1 he
  exact hp.2.2.2 a ha e (Finset.mem_sdiff.2 ⟨(hin a ha e hae).2 he'.1, he'.2⟩) hae

/-- **The ground at `x` depends only on the spins near `x`.** -/
theorem ground_congr (hd : 2 ≤ d) {m : ℕ} (hn : 2 * m + 1 ≤ n) {σ τ : Config d n} {x : Site d n}
    (h : ∀ y ∈ cube x (2 * m + 1), σ y = τ y) : ground m σ x = ground m τ x := by
  have h₁ : ∀ ρ : Config d n, ∑ A ∈ small m ρ, Contours.ind (isle A) x =
      (((small m ρ).filter fun A ↦ x ∈ isle A).card : ZMod 2) :=
    fun ρ ↦ Finset.sum_boole (fun A ↦ x ∈ isle A) (small m ρ)
  have h₂ : (small m σ).filter (fun A ↦ x ∈ isle A) =
      (small m τ).filter fun A ↦ x ∈ isle A := by
    refine Finset.ext fun A ↦ ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
    · have hA' := Finset.mem_filter.1 hA
      exact Finset.mem_filter.2 ⟨mem_small_congr hd hn h hA'.1 hA'.2, hA'.2⟩
    · have hA' := Finset.mem_filter.1 hA
      exact Finset.mem_filter.2
        ⟨mem_small_congr hd hn (fun y hy ↦ (h y hy).symm) hA'.1 hA'.2, hA'.2⟩
  unfold ground
  rw [h₁, h₁, h₂, h x (self_mem_cube x _)]

/-- **Shields.**  In a short configuration whose ground is plus, each site `v` lies in a set `S` of
sites near `v` such that all neighbours of `S` outside `S` are plus. -/
theorem exists_shield (hd : 2 ≤ d) {m : ℕ} (hn : 2 * m + 1 ≤ n) {σ : Config d n}
    (h : ∀ x, ground m σ x = 0) (v : Site d n) :
    ∃ S : Finset (Site d n), v ∈ S ∧ S ⊆ cube v (2 * m) ∧
      ∀ e : Bond d n, (e.1 ∈ S → tip e ∉ S → σ (tip e) = true) ∧
        (tip e ∈ S → e.1 ∉ S → σ e.1 = true) := by
  classical
  -- `v` and the minus sites that lie on the same islands as a minus site beside `v`
  obtain ⟨S, hS⟩ : ∃ S : Finset (Site d n), ∀ x, x ∈ S ↔ x = v ∨ (σ x = false ∧
      ∃ w ∈ cube v 1, σ w = false ∧ ∀ A ∈ small m σ, x ∈ isle A ↔ w ∈ isle A) := by
    refine ⟨Finset.univ.filter fun x ↦ x = v ∨ (σ x = false ∧
      ∃ w ∈ cube v 1, σ w = false ∧ ∀ A ∈ small m σ, x ∈ isle A ↔ w ∈ isle A), fun x ↦ ?_⟩
    rw [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ x, h⟩⟩
  -- two minus sites beside each other lie on the same islands
  have hsame : ∀ e : Bond d n, σ e.1 = false → σ (tip e) = false → ∀ A ∈ small m σ,
      e.1 ∈ isle A ↔ tip e ∈ isle A := by
    intro e h₁ h₂ A hA
    have he : e ∉ A := fun he ↦ mem_unequal.1 ((mem_parts.1 (small_subset m σ hA)).1 he)
      (h₁.trans h₂.symm)
    have h₃ := (isle_of_small hd hn hA).1 e
    rw [Contours.ind_of_notMem he] at h₃
    have h₄ : Contours.ind (isle A) e.1 = Contours.ind (isle A) (tip e) :=
      Contours.eq_of_add_eq_zero h₃
    rw [← Contours.ind_ne_zero, h₄, Contours.ind_ne_zero]
  -- one step from `S` to a minus site stays in `S`
  have hstep : ∀ x y : Site d n, x ∈ S → y ∈ cube x 1 → σ y = false →
      (σ x = false → ∀ A ∈ small m σ, y ∈ isle A ↔ x ∈ isle A) → y ∈ S := by
    intro x y hx hxy hy hA
    rcases (hS x).1 hx with rfl | ⟨hx', w, hw, hw', hwA⟩
    · exact (hS y).2 (Or.inr ⟨hy, y, hxy, hy, fun _ _ ↦ Iff.rfl⟩)
    · exact (hS y).2 (Or.inr ⟨hy, w, hw, hw', fun A hA' ↦ (hA hx' A hA').trans (hwA A hA')⟩)
  refine ⟨S, (hS v).2 (Or.inl rfl), fun x hx ↦ ?_, fun e ↦ ⟨fun h₁ h₂ ↦ ?_, fun h₁ h₂ ↦ ?_⟩⟩
  · rcases (hS x).1 hx with rfl | ⟨_, w, hw, hw', hwA⟩
    · exact self_mem_cube _ _
    · obtain ⟨A, hA, hwi⟩ := exists_mem_isle (h w) hw'
      have h₁ := (mem_small.1 hA).2
      exact cube_mono _ (by omega)
        (cube_trans hw ((isle_of_small hd hn hA).close hwi ((hwA A hA).2 hwi)))
  · by_contra hs
    rw [Bool.not_eq_true] at hs
    exact h₂ (hstep e.1 (tip e) h₁ (tip_mem_cube e) hs fun h₃ A hA ↦ (hsame e h₃ hs A hA).symm)
  · by_contra hs
    rw [Bool.not_eq_true] at hs
    exact h₂ (hstep (tip e) e.1 h₁ (cube_symm (tip_mem_cube e)) hs fun h₃ A hA ↦
      hsame e hs h₃ A hA)

end Ground

end

end ColdIsing.Torus
