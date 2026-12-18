/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Contours

/-!
# Paths of equal spins, and the contours they cross

A configuration of the Ising model with a boundary condition is an interface together with contours
(`Contours.sum_split`).  Everything here holds in every dimension `d ≥ 2`; the height of a site is
one of its coordinates.

* `exists_height`, `card_height`: a linked set of plaquettes has a plaquette at each height between
  two of its heights, so it has at least as many plaquettes as heights.
* `ind_filling_eq`, `exists_surround`: a site of `V` lies inside a component of the boundary of `V`,
  and a path in `V` stays inside the same component.  The steps of a path go between sites of one
  unit square, diagonals included.
* `notMem_of_not_joined`: if no path of minus spins leads from a site where the boundary condition
  is minus, too, to a height in `T`, then the interface alone has no minus spin there.  The same
  with plus.
* `exists_long_contour`: if such a path exists although the interface alone has no minus spin at the
  heights in `T`, then a contour crosses these heights.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.TrueLaw

open Contours LinkedSets

variable {d : ℕ}

/-! ## 1. Heights of linked sets of plaquettes -/

section Heights

theorem single_bounds (i k : Fin d) :
    0 ≤ (Pi.single i 1 : Site d) k ∧ (Pi.single i 1 : Site d) k ≤ 1 := by
  by_cases h : k = i
  · rw [h, Pi.single_eq_same]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [Pi.single_eq_of_ne h]
    exact ⟨le_rfl, zero_le_one⟩

theorem height_square (k : Fin d) {u : Site d} {i j : Fin d} {b : Bond d}
    (h : b ∈ square u i j) : u k ≤ b.1 k ∧ b.1 k ≤ u k + 1 := by
  have hi := single_bounds i k
  have hj := single_bounds j k
  rcases mem_square.1 h with e | e | e | e
  · rw [e]
    exact ⟨le_rfl, (lt_add_one (u k)).le⟩
  · rw [e]
    change u k ≤ u k + (Pi.single i 1 : Site d) k ∧ u k + (Pi.single i 1 : Site d) k ≤ u k + 1
    constructor <;> omega
  · rw [e]
    exact ⟨le_rfl, (lt_add_one (u k)).le⟩
  · rw [e]
    change u k ≤ u k + (Pi.single j 1 : Site d) k ∧ u k + (Pi.single j 1 : Site d) k ≤ u k + 1
    constructor <;> omega

theorem height_near (k : Fin d) {b b' : Bond d} (h : b' ∈ near b) : b'.1 k ≤ b.1 k + 1 := by
  obtain ⟨u, i, j, _, h₁, h₂⟩ := mem_near.1 h
  have h₃ := (height_square k h₁).1
  have h₄ := (height_square k h₂).2
  linarith

/-- A linked set of plaquettes has a plaquette at each height between two of its heights. -/
theorem exists_height (k : Fin d) {A : Finset (Bond d)} (hA : Linked near A) {a b : Bond d}
    (ha : a ∈ A) (hb : b ∈ A) {s : ℤ} (has : a.1 k ≤ s) (hsb : s ≤ b.1 k) :
    ∃ c ∈ A, c.1 k = s := by
  by_contra hcon
  have hne : ∀ c ∈ A, c.1 k ≠ s := fun c hc e ↦ hcon ⟨c, hc, e⟩
  obtain ⟨a', ha', b', hb', hab⟩ := hA (A.filter fun c ↦ s < c.1 k) (Finset.filter_subset _ _)
    ⟨b, Finset.mem_filter.2 ⟨hb, lt_of_le_of_ne hsb (hne b hb).symm⟩⟩
    ⟨a, Finset.mem_sdiff.2 ⟨ha, fun h ↦ absurd (Finset.mem_filter.1 h).2 (not_lt.2 has)⟩⟩
  have h₁ := Finset.mem_sdiff.1 ha'
  have h₂ : a'.1 k ≤ s := by
    by_contra h
    exact h₁.2 (Finset.mem_filter.2 ⟨h₁.1, not_le.1 h⟩)
  have h₃ : a'.1 k < s := lt_of_le_of_ne h₂ (hne a' h₁.1)
  have h₄ : s < b'.1 k := (Finset.mem_filter.1 hb').2
  have h₅ := height_near k hab
  omega

/-- A linked set of plaquettes has at least as many plaquettes as heights. -/
theorem card_height (k : Fin d) {A : Finset (Bond d)} (hA : Linked near A) {a b : Bond d}
    (ha : a ∈ A) (hb : b ∈ A) : b.1 k - a.1 k + 1 ≤ (A.card : ℤ) := by
  have h : Finset.Icc (a.1 k) (b.1 k) ⊆ A.image fun c ↦ c.1 k := by
    intro s hs
    have hs' := Finset.mem_Icc.1 hs
    obtain ⟨c, hc, e⟩ := exists_height k hA ha hb hs'.1 hs'.2
    exact Finset.mem_image.2 ⟨c, hc, e⟩
  have h₁ := (Finset.card_le_card h).trans Finset.card_image_le
  rw [Int.card_Icc] at h₁
  omega

/-- The boundary of a finite set has, at the height of each site of the set, a plaquette between two
sites of this height. -/
theorem exists_side (hd : 2 ≤ d) (k : Fin d) {W : Finset (Site d)} {x : Site d} (hx : x ∈ W) :
    ∃ b ∈ bdry W, b.1 k = x k ∧ b.2 ≠ k := by
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  obtain ⟨i, hi⟩ := exists_ne k
  by_contra hcon
  have hstep : ∀ n : ℕ, ind W (x + (Pi.single i (n : ℤ) : Site d)) =
      ind W (x + (Pi.single i (n : ℤ) : Site d) + (Pi.single i 1 : Site d)) := by
    intro n
    refine eq_of_add_eq_zero ?_
    by_contra hne
    exact hcon ⟨(x + (Pi.single i (n : ℤ) : Site d), i), mem_bdry.2 hne,
      add_single_ne x (Ne.symm hi) (n : ℤ), hi⟩
  obtain ⟨R, _, hR⟩ := exists_bound W
  obtain ⟨n, hn⟩ := exists_large R (x i)
  have h₁ : ind W x = ind W (x + (Pi.single i (n : ℤ) : Site d)) :=
    const_line (φ := ind W) (k := i) (x := x) hstep n
  rw [ind_of_mem hx] at h₁
  have h₂ : x + (Pi.single i (n : ℤ) : Site d) ∈ W := by
    refine ind_ne_zero.1 ?_
    rw [← h₁]
    exact one_ne
  have h₃ := (le_abs_self _).trans (hR _ h₂ i)
  rw [add_single_same] at h₃
  exact absurd hn (not_lt.2 h₃)

end Heights

/-! ## 2. Paths of sites, and the contours around them -/

section Paths

/-- The four corners of a unit square of the lattice. -/
def Corner (u : Site d) (i j : Fin d) (x : Site d) : Prop :=
  x = u ∨ x = u + (Pi.single i 1 : Site d) ∨ x = u + (Pi.single j 1 : Site d) ∨
    x = u + (Pi.single i 1 : Site d) + (Pi.single j 1 : Site d)

/-- Two sites are beside each other if they are corners of one unit square. -/
def Beside (x y : Site d) : Prop :=
  ∃ (u : Site d) (i j : Fin d), i ≠ j ∧ Corner u i j x ∧ Corner u i j y

theorem corner_ends {u : Site d} {i j : Fin d} {b : Bond d} (h : b ∈ square u i j) :
    Corner u i j b.1 ∧ Corner u i j (b.1 + (Pi.single b.2 1 : Site d)) := by
  rcases mem_square.1 h with e | e | e | e
  · rw [e]
    exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · rw [e]
    exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))⟩
  · rw [e]
    exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · rw [e]
    exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (add_right_comm _ _ _)))⟩

theorem height_corner (k : Fin d) {u : Site d} {i j : Fin d} (hij : i ≠ j) {x : Site d}
    (h : Corner u i j x) : u k ≤ x k ∧ x k ≤ u k + 1 := by
  have hi := single_bounds i k
  have hj := single_bounds j k
  have hs : (Pi.single i 1 : Site d) k + (Pi.single j 1 : Site d) k ≤ 1 := by
    by_cases hk : k = i
    · have hkj : k ≠ j := fun e ↦ hij (hk.symm.trans e)
      rw [Pi.single_eq_of_ne hkj, add_zero]
      exact hi.2
    · rw [Pi.single_eq_of_ne hk, zero_add]
      exact hj.2
  rcases h with e | e | e | e
  · rw [e]
    exact ⟨le_rfl, (lt_add_one (u k)).le⟩
  · rw [e]
    change u k ≤ u k + (Pi.single i 1 : Site d) k ∧ u k + (Pi.single i 1 : Site d) k ≤ u k + 1
    constructor <;> omega
  · rw [e]
    change u k ≤ u k + (Pi.single j 1 : Site d) k ∧ u k + (Pi.single j 1 : Site d) k ≤ u k + 1
    constructor <;> omega
  · rw [e]
    change u k ≤ u k + (Pi.single i 1 : Site d) k + (Pi.single j 1 : Site d) k ∧
      u k + (Pi.single i 1 : Site d) k + (Pi.single j 1 : Site d) k ≤ u k + 1
    constructor <;> omega

theorem height_beside (k : Fin d) {x y : Site d} (h : Beside x y) :
    x k ≤ y k + 1 ∧ y k ≤ x k + 1 := by
  obtain ⟨u, i, j, hij, hx, hy⟩ := h
  have h₁ := height_corner k hij hx
  have h₂ := height_corner k hij hy
  constructor <;> omega

theorem bd_add (f g : Site d → ZMod 2) (b : Bond d) :
    bd (fun x ↦ f x + g x) b = bd f b + bd g b := by
  change f b.1 + g b.1 + (f (b.1 + (Pi.single b.2 1 : Site d)) +
      g (b.1 + (Pi.single b.2 1 : Site d))) =
    f b.1 + f (b.1 + (Pi.single b.2 1 : Site d)) +
      (g b.1 + g (b.1 + (Pi.single b.2 1 : Site d)))
  ring

/-- If no plaquette of a unit square belongs to the boundary of `f`, then `f` is constant on its
corners. -/
theorem eq_of_corner {f : Site d → ZMod 2} {u : Site d} {i j : Fin d}
    (h : ∀ b ∈ square u i j, bd f b = 0) {x : Site d} (hx : Corner u i j x) : f x = f u := by
  have h₁ : f u + f (u + (Pi.single i 1 : Site d)) = 0 := h (u, i) (mem_square.2 (Or.inl rfl))
  have h₂ : f (u + (Pi.single i 1 : Site d)) +
      f (u + (Pi.single i 1 : Site d) + (Pi.single j 1 : Site d)) = 0 :=
    h (u + (Pi.single i 1 : Site d), j) (mem_square.2 (Or.inr (Or.inl rfl)))
  have h₃ : f u + f (u + (Pi.single j 1 : Site d)) = 0 :=
    h (u, j) (mem_square.2 (Or.inr (Or.inr (Or.inl rfl))))
  rcases hx with e | e | e | e
  · rw [e]
  · rw [e]
    exact (eq_of_add_eq_zero h₁).symm
  · rw [e]
    exact (eq_of_add_eq_zero h₃).symm
  · rw [e]
    exact ((eq_of_add_eq_zero h₁).trans (eq_of_add_eq_zero h₂)).symm

/-- **A step inside `V` does not cross a component of the boundary of `V`**, diagonal steps
included. -/
theorem ind_filling_eq {V W : Finset (Site d)} (hW : bdry W ∈ parts near (bdry V)) {x y : Site d}
    (hxy : Beside x y) (hx : x ∈ V) (hy : y ∈ V) : ind W x = ind W y := by
  obtain ⟨u, i, j, hij, hcx, hcy⟩ := hxy
  by_cases hm : ∃ a ∈ bdry W, a ∈ square u i j
  · obtain ⟨a, ha, ha'⟩ := hm
    have h : ∀ b ∈ square u i j, bd (fun z ↦ ind W z + ind V z) b = 0 := by
      intro b hb
      rw [bd_add (ind W) (ind V) b, ← ind_bdry W b, ← ind_bdry V b, ind_part hW hij ha ha' hb,
        ← two_mul, two_eq_zero, zero_mul]
    have h₁ : ind W x + ind V x = ind W y + ind V y :=
      (eq_of_corner h hcx).trans (eq_of_corner h hcy).symm
    rw [ind_of_mem hx, ind_of_mem hy] at h₁
    exact add_right_cancel h₁
  · have h : ∀ b ∈ square u i j, bd (ind W) b = 0 := by
      intro b hb
      rw [← ind_bdry]
      exact ind_of_notMem fun hb' ↦ hm ⟨b, hb', hb⟩
    exact (eq_of_corner h hcx).trans (eq_of_corner h hcy).symm

/-- A set of plaquettes is the sum of its components. -/
theorem sum_parts (B : Finset (Bond d)) (b : Bond d) :
    ∑ A ∈ parts near B, ind A b = ind B b := by
  by_cases hb : b ∈ B
  · obtain ⟨A, hA, hbA⟩ := exists_part near_symm hb
    rw [ind_of_mem hb, ← ind_of_mem hbA]
    refine Finset.sum_eq_single A (fun A' hA' hne ↦ ?_) fun h ↦ absurd hA h
    refine ind_of_notMem fun hbA' ↦ hne ?_
    exact (part_subset near_symm hA' hA hbA' hbA).antisymm
      (part_subset near_symm hA hA' hbA hbA')
  · rw [ind_of_notMem hb]
    exact Finset.sum_eq_zero fun _ hA ↦ ind_of_notMem fun h ↦ hb ((mem_parts.1 hA).1 h)

/-- **Each site of `V` lies inside a component of the boundary of `V`.** -/
theorem exists_surround (hd : 2 ≤ d) {V : Finset (Site d)} {x : Site d} (hx : x ∈ V) :
    ∃ W : Finset (Site d), bdry W ∈ parts near (bdry V) ∧ x ∈ W := by
  have h₀ : ∀ A ∈ parts near (bdry V), ∃ W : Finset (Site d), bdry W = A := fun A hA ↦
    exists_filling hd (closed_iff_parts.1 (closed_bdry V) A hA)
  choose! F hF using h₀
  by_contra hcon
  have hcon' : ∀ A ∈ parts near (bdry V), x ∉ F A := by
    intro A hA hxA
    refine hcon ⟨F A, ?_, hxA⟩
    rw [hF A hA]
    exact hA
  have hz : ∀ y, ind V y - ∑ A ∈ parts near (bdry V), ind (F A) y = 0 := by
    refine eq_zero_of_grad (one_le_two.trans hd)
      (f := fun y ↦ ind V y - ∑ A ∈ parts near (bdry V), ind (F A) y)
      (S := V ∪ (parts near (bdry V)).biUnion F) (fun y hy ↦ ?_) (fun b ↦ ?_)
    · rw [Finset.mem_union, not_or] at hy
      have h₁ : ∑ A ∈ parts near (bdry V), ind (F A) y = 0 := Finset.sum_eq_zero fun A hA ↦
        ind_of_notMem fun h ↦ hy.2 (Finset.mem_biUnion.2 ⟨A, hA, h⟩)
      have h₂ : ind V y - ∑ A ∈ parts near (bdry V), ind (F A) y = 0 := by
        rw [ind_of_notMem hy.1, h₁, sub_zero]
      exact h₂
    · have h₁ : ∀ A ∈ parts near (bdry V), ind A b =
          ind (F A) b.1 + ind (F A) (b.1 + (Pi.single b.2 1 : Site d)) := by
        intro A hA
        have h₂ := ind_bdry (F A) b
        rw [hF A hA] at h₂
        exact h₂
      have h₃ : ind V b.1 + ind V (b.1 + (Pi.single b.2 1 : Site d)) =
          ∑ A ∈ parts near (bdry V), ind (F A) b.1 +
            ∑ A ∈ parts near (bdry V), ind (F A) (b.1 + (Pi.single b.2 1 : Site d)) :=
        calc ind V b.1 + ind V (b.1 + (Pi.single b.2 1 : Site d))
            = ind (bdry V) b := (ind_bdry V b).symm
          _ = ∑ A ∈ parts near (bdry V), ind A b := (sum_parts _ _).symm
          _ = ∑ A ∈ parts near (bdry V),
              (ind (F A) b.1 + ind (F A) (b.1 + (Pi.single b.2 1 : Site d))) :=
            Finset.sum_congr rfl h₁
          _ = _ := Finset.sum_add_distrib
      have h₄ : ind V (b.1 + (Pi.single b.2 1 : Site d)) -
          ∑ A ∈ parts near (bdry V), ind (F A) (b.1 + (Pi.single b.2 1 : Site d)) -
          (ind V b.1 - ∑ A ∈ parts near (bdry V), ind (F A) b.1) = 0 := by
        linear_combination h₃ -
          (ind V b.1 - ∑ A ∈ parts near (bdry V), ind (F A) b.1) * two_eq_zero
      exact h₄
  have h := hz x
  have h₁ : ∑ A ∈ parts near (bdry V), ind (F A) x = 0 :=
    Finset.sum_eq_zero fun A hA ↦ ind_of_notMem (hcon' A hA)
  rw [ind_of_mem hx, h₁, sub_zero] at h
  exact one_ne h

end Paths

/-! ## 3. Paths of equal spins from a site where the boundary condition agrees -/

section Joined

/-- A step between two sites with the spin `c`. -/
def Step (σ : Site d → ZMod 2) (c : ZMod 2) (x y : Site d) : Prop :=
  Beside x y ∧ σ x = c ∧ σ y = c

/-- The site `x` is joined by a path of spins `c` to a site where the boundary condition is `c`,
too. -/
def Joined (η σ : Site d → ZMod 2) (c : ZMod 2) (x : Site d) : Prop :=
  ∃ y, η y = c ∧ σ y = c ∧ Relation.ReflTransGen (Step σ c) y x

/-- The boundary of the symmetric difference. -/
theorem bdry_symmDiff (V W : Finset (Site d)) :
    bdry (symmDiff V W) = symmDiff (bdry V) (bdry W) := by
  refine ext_ind fun b ↦ ?_
  have e : ind (symmDiff V W) = fun z ↦ ind V z + ind W z := funext (ind_symmDiff V W)
  rw [ind_symmDiff, ind_bdry, ind_bdry, ind_bdry, e, bd_add (ind V) (ind W) b]

theorem add_add_one_of_ne : ∀ a c : ZMod 2, a ≠ c → a + c + 1 = 0 := by decide

theorem self_add_add_one : ∀ c : ZMod 2, c + c + 1 = 1 := by decide

theorem add_one_of_ne : ∀ a c : ZMod 2, a ≠ c → a + 1 = c := by decide

theorem add_eq_one_of_ne : ∀ a b c : ZMod 2, a ≠ c → a + b = c → b = 1 := by decide

open scoped Classical in
/-- **An interface that reaches the heights in `T` forces a path of equal spins.**  Let `spins η U`
be an interface without bubbles and `∂V` a set of contours far from it.  If the boundary condition
is not `c` at the heights in `T`, and no path of spins `c` leads there from a site where the
boundary condition is `c`, too, then the interface alone leaves the spins at these heights as in the
boundary condition. -/
theorem notMem_of_not_joined (hd : 2 ≤ d) (k : Fin d) {η : Site d → ZMod 2}
    {U V : Finset (Site d)} {c : ZMod 2} {T : ℤ → Prop} (hU : NoBubble (bd (spins η U)))
    (hV : Far (bd (spins η U)) (bdry V)) (hη : ∀ x : Site d, T (x k) → η x ≠ c)
    (hT : ∀ x : Site d, T (x k) → ¬ Joined η (spins η (symmDiff U V)) c x) :
    ∀ x ∈ U, ¬ T (x k) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = spins η (symmDiff U V) := ⟨_, rfl⟩
  have hσ' : σ = spins (spins η U) V := by rw [hσ, spins_spins]
  rw [← hσ] at hT
  -- the spins `c` that are not joined to a site where the boundary condition is `c`, too
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Site d), ∀ x, x ∈ Q ↔ σ x = c ∧ ¬ Joined η σ c x := by
    refine ⟨(symmDiff U V).filter fun x ↦ σ x = c ∧ ¬ Joined η σ c x, fun x ↦ ?_⟩
    rw [Finset.mem_filter]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    by_contra hx
    refine h.2 ⟨x, ?_, h.1, Relation.ReflTransGen.refl⟩
    have h₁ := h.1
    rw [hσ] at h₁
    change η x + ind (symmDiff U V) x = c at h₁
    rwa [ind_of_notMem hx, add_zero] at h₁
  have hind : ∀ x, (σ x = c → x ∈ Q) → ind Q x = σ x + c + 1 := by
    intro x hx
    by_cases h : σ x = c
    · rw [ind_of_mem (hx h), h, self_add_add_one]
    · rw [ind_of_notMem fun h' ↦ h ((hQ x).1 h').1, add_add_one_of_ne _ _ h]
  -- in a unit square that meets `Q`, all spins `c` belong to `Q`
  have hbd : ∀ a ∈ bdry Q, ∀ b ∈ near a, bd σ b = ind (bdry Q) b := by
    intro a ha b hb
    obtain ⟨u, i, j, hij, h₁, h₂⟩ := mem_near.1 hb
    obtain ⟨w, hw, hwQ⟩ : ∃ w, Corner u i j w ∧ w ∈ Q := by
      rcases mem_or_mem ha with h | h
      · exact ⟨_, (corner_ends h₁).1, h⟩
      · exact ⟨_, (corner_ends h₁).2, h⟩
    have hsq : ∀ z, Corner u i j z → ind Q z = σ z + c + 1 := by
      intro z hz
      refine hind z fun hzc ↦ ?_
      by_contra hzQ
      have hw' := (hQ w).1 hwQ
      have hjz : Joined η σ c z := by
        by_contra h
        exact hzQ ((hQ z).2 ⟨hzc, h⟩)
      obtain ⟨y, hy, hy', hp⟩ := hjz
      exact hw'.2 ⟨y, hy, hy', hp.tail ⟨⟨u, i, j, hij, hz, hw⟩, hzc, hw'.1⟩⟩
    have e₁ := hsq _ (corner_ends h₂).1
    have e₂ := hsq _ (corner_ends h₂).2
    rw [ind_bdry]
    change σ b.1 + σ (b.1 + (Pi.single b.2 1 : Site d)) =
      ind Q b.1 + ind Q (b.1 + (Pi.single b.2 1 : Site d))
    rw [e₁, e₂]
    linear_combination -(c + 1) * two_eq_zero
  have hiso : Isolated (bd σ) (bdry Q) := by
    intro a ha
    refine ⟨?_, fun b hb hbQ ↦ ?_⟩
    · rw [hbd a ha a (near_refl hd a), ind_of_mem ha]
      exact one_ne
    · rw [hbd a ha b hb, ind_of_notMem hbQ]
  have hsub : bdry Q ⊆ bdry V := by
    refine isolated_subset hd hU hV ?_
    rw [← hσ']
    exact hiso
  -- at the heights in `T` the interface is the set `V ∆ Q`, up to a constant
  have hval : ∀ x : Site d, T (x k) → spins η U x = ind (symmDiff V Q) x + c + 1 := by
    intro x hx
    have h₁ : ind Q x = σ x + c + 1 := hind x fun hxc ↦ (hQ x).2 ⟨hxc, hT x hx⟩
    have h₂ : σ x = spins η U x + ind V x := congrFun hσ' x
    rw [ind_symmDiff, h₁, h₂]
    linear_combination -(ind V x + c + 1) * two_eq_zero
  intro x hxU hx
  have hxV : x ∈ symmDiff V Q := by
    refine ind_ne_zero.1 fun h₀ ↦ ?_
    have h₁ := hval x hx
    rw [h₀] at h₁
    change η x + ind U x = 0 + c + 1 at h₁
    rw [ind_of_mem hxU, add_one_of_ne _ _ (hη x hx)] at h₁
    have h₂ : (1 : ZMod 2) = 0 := by linear_combination -h₁
    exact one_ne h₂
  obtain ⟨b, hb, hbx, hbk⟩ := exists_side hd k hxV
  have hbV : b ∈ bdry V := by
    by_contra h
    rw [bdry_symmDiff] at hb
    rcases Finset.mem_symmDiff.1 hb with h' | h'
    · exact h h'.1
    · exact h (hsub h'.1)
  have hb' : (b.1 + (Pi.single b.2 1 : Site d)) k = x k := by
    rw [add_single_ne b.1 (Ne.symm hbk), hbx]
  have h₁ := hval b.1 (by rw [hbx]; exact hx)
  have h₂ := hval (b.1 + (Pi.single b.2 1 : Site d)) (by rw [hb']; exact hx)
  have h₃ : spins η U b.1 + spins η U (b.1 + (Pi.single b.2 1 : Site d)) = 0 :=
    hV b hbV b (near_refl hd b)
  have h₄ : ind (symmDiff V Q) b.1 +
      ind (symmDiff V Q) (b.1 + (Pi.single b.2 1 : Site d)) = 1 := by
    have h₅ := ind_bdry (symmDiff V Q) b
    rw [ind_of_mem hb] at h₅
    exact h₅.symm
  rw [h₁, h₂] at h₃
  have h₆ : (1 : ZMod 2) = 0 := by linear_combination h₃ - h₄ - (c + 1) * two_eq_zero
  exact one_ne h₆

/-- **A path of spins `c` from a site where the boundary condition is `c`, too, crosses the heights
in `T` inside one contour**, if the boundary condition is not `c` at these heights and the interface
alone leaves the spins there as in the boundary condition.  The contour has a plaquette at
the height of the end of the path and one at the height of a site `z` with a neighbour outside
`T`. -/
theorem exists_long_contour (hd : 2 ≤ d) (k : Fin d) {η : Site d → ZMod 2}
    {U V : Finset (Site d)} {c : ZMod 2} {T : ℤ → Prop} (hη : ∀ x : Site d, T (x k) → η x ≠ c)
    (hU : ∀ x ∈ U, ¬ T (x k)) {x : Site d} (hx : T (x k))
    (hj : Joined η (spins η (symmDiff U V)) c x) :
    ∃ A ∈ parts near (bdry V), (∃ b ∈ A, b.1 k = x k) ∧
      ∃ z z' : Site d, T (z k) ∧ ¬ T (z' k) ∧ Beside z' z ∧ ∃ b ∈ A, b.1 k = z k := by
  obtain ⟨y, hy, _, hp⟩ := hj
  -- at the heights in `T` the spins `c` belong to `V`
  have hmem : ∀ z : Site d, T (z k) → spins η (symmDiff U V) z = c → z ∈ V := by
    intro z hz hzc
    refine ind_ne_zero.1 ?_
    rw [← spins_spins] at hzc
    change η z + ind U z + ind V z = c at hzc
    rw [ind_of_notMem fun h ↦ hU z h hz, add_zero] at hzc
    rw [add_eq_one_of_ne _ _ _ (hη z hz) hzc]
    exact one_ne
  have hyT : ¬ T (y k) := fun h ↦ hη y h hy
  have hxc : spins η (symmDiff U V) x = c := by
    rcases Relation.ReflTransGen.cases_tail hp with e | ⟨w, _, hw⟩
    · exact absurd hx (by rw [e]; exact hyT)
    · exact hw.2.2
  obtain ⟨W, hW, hxW⟩ := exists_surround hd (hmem x hx hxc)
  have key : T (x k) → x ∈ W → ∃ z z' : Site d, T (z k) ∧ ¬ T (z' k) ∧ Beside z' z ∧ z ∈ W := by
    clear hx hxc hxW
    induction hp with
    | refl => exact fun h _ ↦ absurd h hyT
    | @tail v w _ hvw ih =>
      intro hw hwW
      by_cases hv : T (v k)
      · refine ih hv (ind_ne_zero.1 ?_)
        rw [ind_filling_eq hW hvw.1 (hmem v hv hvw.2.1) (hmem w hw hvw.2.2), ind_of_mem hwW]
        exact one_ne
      · exact ⟨w, v, hw, hv, hvw.1, hwW⟩
  obtain ⟨z, z', hz, hz', hzz, hzW⟩ := key hx hxW
  obtain ⟨b, hb, hbx, _⟩ := exists_side hd k hxW
  obtain ⟨b', hb', hbz, _⟩ := exists_side hd k hzW
  exact ⟨bdry W, hW, ⟨b, hb, hbx⟩, z, z', hz, hz', hzz, b', hb', hbz⟩

/-- Let the interface `U` have nothing above `s`.  If a path of equal spins leads from below to a
height above `t`, then one contour has a plaquette at the height `s + 1` and more than `t - s`
plaquettes. -/
theorem exists_contour_up (hd : 2 ≤ d) (k : Fin d) {η : Site d → ZMod 2} {U V : Finset (Site d)}
    {c : ZMod 2} {s t : ℤ} (hst : s ≤ t) (hη : ∀ x : Site d, s < x k → η x ≠ c)
    (hU : ∀ x ∈ U, x k ≤ s) {x : Site d} (hx : t < x k)
    (hj : Joined η (spins η (symmDiff U V)) c x) :
    ∃ A ∈ parts near (bdry V), (∃ b ∈ A, b.1 k = s + 1) ∧ t - s < (A.card : ℤ) := by
  obtain ⟨A, hA, ⟨b, hb, hbx⟩, z, z', hz, hz', hzz, b', hb', hbz⟩ :=
    exists_long_contour hd k (T := fun a ↦ s < a) hη (fun x hx ↦ not_lt.2 (hU x hx))
      (hst.trans_lt hx) hj
  have h₁ := (height_beside k hzz).2
  have h₂ : z' k ≤ s := not_lt.1 hz'
  have h₃ : s < z k := hz
  have h₄ := card_height k (mem_parts.1 hA).2.2.1 hb' hb
  exact ⟨A, hA, ⟨b', hb', by omega⟩, by omega⟩

/-- The same downwards: one contour has a plaquette at the height `s` and more than `s - t`
plaquettes. -/
theorem exists_contour_down (hd : 2 ≤ d) (k : Fin d) {η : Site d → ZMod 2}
    {U V : Finset (Site d)} {c : ZMod 2} {s t : ℤ} (hst : t ≤ s)
    (hη : ∀ x : Site d, x k ≤ s → η x ≠ c) (hU : ∀ x ∈ U, s < x k) {x : Site d} (hx : x k ≤ t)
    (hj : Joined η (spins η (symmDiff U V)) c x) :
    ∃ A ∈ parts near (bdry V), (∃ b ∈ A, b.1 k = s) ∧ s - t < (A.card : ℤ) := by
  obtain ⟨A, hA, ⟨b, hb, hbx⟩, z, z', hz, hz', hzz, b', hb', hbz⟩ :=
    exists_long_contour hd k (T := fun a ↦ a ≤ s) hη (fun x hx ↦ not_le.2 (hU x hx))
      (hx.trans hst) hj
  have h₁ := (height_beside k hzz).1
  have h₂ : s < z' k := not_le.1 hz'
  have h₃ : z k ≤ s := hz
  have h₄ := card_height k (mem_parts.1 hA).2.2.1 hb hb'
  exact ⟨A, hA, ⟨b', hb', by omega⟩, by omega⟩

end Joined

end ColdIsing.TrueLaw
