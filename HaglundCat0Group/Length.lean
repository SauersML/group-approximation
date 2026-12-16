/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HaglundCat0Group.Comparison
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# The number of stable letters

For an HNN extension with stable letter `t`, `tlen g` is the number of letters `t` and `t⁻¹` in a
reduced word for `g`. The distance `tlen (g⁻¹ h)` is the distance of the vertices `g G` and `h G` of
the Bass-Serre tree. This file proves the four-point condition for it. The proof compares normal
forms: if two words end with the same `k` letters and no more, then `tlen (g h⁻¹)` is the sum of the
lengths minus `2 k`.

A word is stored with its last letter first: `ev [(u₁, g₁), …, (uₙ, gₙ)]` is
`t^uₙ gₙ ⋯ t^u₁ g₁`.
-/

@[expose] public section

set_option autoImplicit false

namespace HaglundCat0Group

open HNNExtension HNNExtension.NormalWord

/-! ### Common beginnings of lists -/

section Lcp

variable {L : Type*}

open Classical in
/-- The length of the longest common beginning of two lists. -/
noncomputable def lcp : List L → List L → ℕ
  | a :: x, b :: y => if a = b then lcp x y + 1 else 0
  | [], _ => 0
  | _ :: _, [] => 0

theorem lcp_nil_left (y : List L) : lcp [] y = 0 := by
  cases y <;> rfl

theorem lcp_nil_right (x : List L) : lcp x [] = 0 := by
  cases x <;> rfl

theorem lcp_cons_self (a : L) (x y : List L) : lcp (a :: x) (a :: y) = lcp x y + 1 := by
  rw [lcp, if_pos rfl]

theorem lcp_cons_ne {a b : L} (h : a ≠ b) (x y : List L) : lcp (a :: x) (b :: y) = 0 := by
  rw [lcp, if_neg h]

theorem lcp_comm (x : List L) : ∀ y : List L, lcp x y = lcp y x := by
  induction x with
  | nil => intro y; rw [lcp_nil_left, lcp_nil_right]
  | cons a x ih =>
    intro y
    cases y with
    | nil => rw [lcp_nil_left, lcp_nil_right]
    | cons b y =>
      by_cases h : a = b
      · subst h
        rw [lcp_cons_self, lcp_cons_self, ih y]
      · rw [lcp_cons_ne h, lcp_cons_ne (Ne.symm h)]

theorem lcp_le_left (x : List L) : ∀ y : List L, lcp x y ≤ x.length := by
  induction x with
  | nil => intro y; rw [lcp_nil_left]; exact Nat.zero_le _
  | cons a x ih =>
    intro y
    cases y with
    | nil => rw [lcp_nil_right]; exact Nat.zero_le _
    | cons b y =>
      by_cases h : a = b
      · subst h
        rw [lcp_cons_self, List.length_cons]
        exact Nat.succ_le_succ (ih y)
      · rw [lcp_cons_ne h]
        exact Nat.zero_le _

theorem lcp_le_right (x y : List L) : lcp x y ≤ y.length := by
  rw [lcp_comm]
  exact lcp_le_left y x

theorem lcp_ultra (x : List L) :
    ∀ y w : List L, lcp x y ≤ lcp x w ∨ lcp y w ≤ lcp x w := by
  induction x with
  | nil => intro y w; left; rw [lcp_nil_left]; exact Nat.zero_le _
  | cons a x ih =>
    intro y w
    cases y with
    | nil => left; rw [lcp_nil_right]; exact Nat.zero_le _
    | cons b y =>
      by_cases h : a = b
      · subst h
        cases w with
        | nil => right; rw [lcp_nil_right]; exact Nat.zero_le _
        | cons c w =>
          by_cases h' : a = c
          · subst h'
            rw [lcp_cons_self, lcp_cons_self, lcp_cons_self]
            exact (ih y w).imp Nat.succ_le_succ Nat.succ_le_succ
          · right; rw [lcp_cons_ne h']; exact Nat.zero_le _
      · left; rw [lcp_cons_ne h]; exact Nat.zero_le _

end Lcp

/-! ### Reduced words -/

section Words

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)

/-- The element of a word, last letter first. -/
def ev : List (ℤˣ × G) → HNNExtension G A B φ
  | [] => 1
  | a :: x => ev x * (t ^ (a.1 : ℤ) * of a.2)

variable (A B) in
/-- The word has no part `t^u g t^(-u)` with `g` in the associated subgroup of `u`. -/
def Red (x : List (ℤˣ × G)) : Prop :=
  x.IsChain fun a b => b.2 ∈ toSubgroup A B b.1 → b.1 = a.1

theorem red_nil : Red A B ([] : List (ℤˣ × G)) := List.isChain_nil

theorem red_cons {a : ℤˣ × G} {x : List (ℤˣ × G)} :
    Red A B (a :: x) ↔ (∀ b ∈ x.head?, b.2 ∈ toSubgroup A B b.1 → b.1 = a.1) ∧ Red A B x :=
  List.isChain_cons

theorem prod_reverse (x : List (ℤˣ × G)) :
    (x.reverse.map fun a => (t ^ (a.1 : ℤ) * of a.2 : HNNExtension G A B φ)).prod = ev φ x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.map_singleton,
      List.prod_singleton]
    rfl

variable (G A B) in
/-- Some choice of transversals. -/
noncomputable def trans : TransversalPair G A B := Classical.choice inferInstance

/-- The number of stable letters in a reduced word for `g`. -/
noncomputable def tlen (g : HNNExtension G A B φ) : ℕ :=
  (NormalWord.equiv φ (trans G A B) g).toList.length

theorem tlen_prod (w : ReducedWord G A B) : tlen φ (w.prod φ) = w.toList.length := by
  have h : (NormalWord.equiv φ (trans G A B) (w.prod φ)).toReducedWord.prod φ = w.prod φ :=
    (NormalWord.equiv φ (trans G A B)).symm_apply_apply (w.prod φ)
  have h2 := congrArg List.length (ReducedWord.map_fst_eq_and_of_prod_eq φ h).1
  rwa [List.length_map, List.length_map] at h2

theorem tlen_ev (x : List (ℤˣ × G)) (hx : Red A B x) (p q : G) :
    tlen φ (of p * ev φ x * of q) = x.length := by
  cases x with
  | nil =>
    have h := tlen_prod φ (A := A) (B := B) ⟨p * q, [], List.isChain_nil⟩
    have e : ReducedWord.prod φ (⟨p * q, [], List.isChain_nil⟩ : ReducedWord G A B) =
        of p * ev φ [] * of q := by
      simp only [ReducedWord.prod, ev, List.map_nil, List.prod_nil, mul_one, map_mul]
    rw [← e, h]
  | cons a x =>
    have hx' : Red A B ((a.1, a.2 * q) :: x) :=
      red_cons.mpr ⟨(red_cons.mp hx).1, (red_cons.mp hx).2⟩
    have hc := List.isChain_reverse.mpr hx'
    have h := tlen_prod φ (A := A) (B := B) ⟨p, ((a.1, a.2 * q) :: x).reverse, hc⟩
    have e : ReducedWord.prod φ
        (⟨p, ((a.1, a.2 * q) :: x).reverse, hc⟩ : ReducedWord G A B) =
        of p * ev φ (a :: x) * of q := by
      change of p * (((a.1, a.2 * q) :: x).reverse.map
        fun a => (t ^ (a.1 : ℤ) * of a.2 : HNNExtension G A B φ)).prod = _
      rw [prod_reverse]
      simp only [ev, map_mul, mul_assoc]
    rw [← e, h, List.length_reverse, List.length_cons, List.length_cons]

theorem units_cases (u v : ℤˣ) : u = v ∨ u = -v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp

theorem units_ne_neg (v : ℤˣ) : -v ≠ v := by
  rcases Int.units_eq_one_or v with rfl | rfl <;> decide

/-- Two words may be joined, the second one inverted, if no cancellation starts where they meet. -/
theorem tlen_join (y : List (ℤˣ × G)) : ∀ (x : List (ℤˣ × G)) (r p q : G), Red A B x → Red A B y →
    (∀ a ∈ x.head?, ∀ b ∈ y.head?, a.1 = b.1 → a.2 * p * b.2⁻¹ ∉ toSubgroup A B a.1) →
    tlen φ (of r * ev φ x * of p * (ev φ y)⁻¹ * of q) = x.length + y.length := by
  induction y with
  | nil =>
    intro x r p q hx _ _
    have e : (of r * ev φ x * of p * (ev φ [])⁻¹ * of q : HNNExtension G A B φ) =
        of r * ev φ x * of (p * q) := by
      simp only [ev, inv_one, mul_one, map_mul, mul_assoc]
    rw [e, tlen_ev φ x hx, List.length_nil, add_zero]
  | cons b y ih =>
    intro x r p q hx hy hj
    have hy' := red_cons.mp hy
    have hneg : ∀ c ∈ y.head?, (-b.1 : ℤˣ) = c.1 → (1 : G) * 1 * c.2⁻¹ ∉ toSubgroup A B (-b.1) := by
      intro c hc hbc hmem
      rw [one_mul, one_mul, inv_mem_iff, hbc] at hmem
      exact units_ne_neg b.1 (hbc.trans (hy'.1 c hc hmem))
    have ht : ((t ^ (b.1 : ℤ))⁻¹ : HNNExtension G A B φ) = t ^ ((-b.1 : ℤˣ) : ℤ) := by
      rw [← zpow_neg, Units.val_neg]
    cases x with
    | nil =>
      have k := ih [(-b.1, 1)] (r * p * b.2⁻¹) 1 q (List.isChain_singleton _) hy'.2 (by
        intro a ha c hc hac
        obtain rfl : a = (-b.1, 1) := by simpa [eq_comm] using ha
        exact hneg c hc hac)
      have e : (of r * ev φ [] * of p * (ev φ (b :: y))⁻¹ * of q : HNNExtension G A B φ) =
          of (r * p * b.2⁻¹) * ev φ [(-b.1, 1)] * of 1 * (ev φ y)⁻¹ * of q := by
        simp only [ev, map_mul, map_inv, mul_inv_rev, ht, map_one, mul_one, one_mul, mul_assoc]
      rw [e, k, List.length_singleton, List.length_nil, List.length_cons]
      omega
    | cons a x =>
      have hx' := red_cons.mp hx
      have hr : Red A B ((-b.1, 1) :: (a.1, a.2 * p * b.2⁻¹) :: x) := by
        refine red_cons.mpr ⟨?_, red_cons.mpr hx'⟩
        intro c hc hmem
        obtain rfl : c = (a.1, a.2 * p * b.2⁻¹) := by simpa [eq_comm] using hc
        rcases units_cases a.1 b.1 with h | h
        · exact absurd hmem (hj a (by simp) b (by simp) h)
        · exact h
      have k := ih ((-b.1, 1) :: (a.1, a.2 * p * b.2⁻¹) :: x) r 1 q hr hy'.2 (by
        intro d hd c hc hac
        obtain rfl : d = (-b.1, 1) := by simpa [eq_comm] using hd
        exact hneg c hc hac)
      have e : (of r * ev φ (a :: x) * of p * (ev φ (b :: y))⁻¹ * of q : HNNExtension G A B φ) =
          of r * ev φ ((-b.1, 1) :: (a.1, a.2 * p * b.2⁻¹) :: x) * of 1 * (ev φ y)⁻¹ * of q := by
        simp only [ev, map_mul, map_inv, mul_inv_rev, ht, map_one, mul_one, one_mul, mul_assoc]
      rw [e, k, List.length_cons, List.length_cons, List.length_cons, List.length_cons]
      omega

/-! ### Normal forms -/

/-- The normal form of `g`, last letter first, without the first group element. -/
noncomputable def nf (g : HNNExtension G A B φ) : List (ℤˣ × G) :=
  (NormalWord.equiv φ (trans G A B) g).toList.reverse

theorem nf_length (g : HNNExtension G A B φ) : (nf φ g).length = tlen φ g := by
  rw [nf, List.length_reverse, tlen]

theorem nf_red (g : HNNExtension G A B φ) : Red A B (nf φ g) :=
  List.isChain_reverse.mpr (NormalWord.equiv φ (trans G A B) g).chain

theorem nf_mem (g : HNNExtension G A B φ) (a : ℤˣ × G) (ha : a ∈ nf φ g) :
    a.2 ∈ (trans G A B).set a.1 :=
  (NormalWord.equiv φ (trans G A B) g).mem_set a.1 a.2 (List.mem_reverse.mp ha)

theorem exists_head (g : HNNExtension G A B φ) : ∃ p : G, g = of p * ev φ (nf φ g) := by
  refine ⟨(NormalWord.equiv φ (trans G A B) g).head, ?_⟩
  have h : (NormalWord.equiv φ (trans G A B) g).toReducedWord.prod φ = g :=
    (NormalWord.equiv φ (trans G A B)).symm_apply_apply g
  have h2 := prod_reverse φ (nf φ g)
  rw [nf, List.reverse_reverse] at h2
  rw [nf, ← h2]
  exact h.symm

theorem eq_of_mem_transversal {u : ℤˣ} {g h : G} (hg : g ∈ (trans G A B).set u)
    (hh : h ∈ (trans G A B).set u) (hgh : g * h⁻¹ ∈ toSubgroup A B u) : g = h := by
  have k := ((trans G A B).compl u).1 (a₁ := (⟨1, (toSubgroup A B u).one_mem⟩, ⟨g, hg⟩))
    (a₂ := (⟨g * h⁻¹, hgh⟩, ⟨h, hh⟩)) (by
      change 1 * g = g * h⁻¹ * h
      rw [one_mul, inv_mul_cancel_right])
  exact congrArg (fun x => (x.2 : G)) k

/-- The length of `g h⁻¹` in terms of normal forms. -/
theorem tlen_ev_inv (x : List (ℤˣ × G)) : ∀ (y : List (ℤˣ × G)) (r q : G), Red A B x → Red A B y →
    (∀ a ∈ x, a.2 ∈ (trans G A B).set a.1) → (∀ a ∈ y, a.2 ∈ (trans G A B).set a.1) →
    tlen φ (of r * ev φ x * (ev φ y)⁻¹ * of q) + 2 * lcp x y = x.length + y.length := by
  induction x with
  | nil =>
    intro y r q hx hy _ _
    have k := tlen_join φ y [] r 1 q hx hy (by simp)
    rw [map_one, mul_one] at k
    rw [k, lcp_nil_left, Nat.mul_zero, Nat.add_zero]
  | cons a x ih =>
    intro y r q hx hy mx my
    cases y with
    | nil =>
      have k := tlen_join φ [] (a :: x) r 1 q hx hy (by simp)
      rw [map_one, mul_one] at k
      rw [k, lcp_nil_right, Nat.mul_zero, Nat.add_zero]
    | cons b y =>
      by_cases hab : a = b
      · subst hab
        have k := ih y r q (red_cons.mp hx).2 (red_cons.mp hy).2
          (fun c hc => mx c (List.mem_cons_of_mem _ hc))
          (fun c hc => my c (List.mem_cons_of_mem _ hc))
        have e : (of r * ev φ (a :: x) * (ev φ (a :: y))⁻¹ * of q : HNNExtension G A B φ) =
            of r * ev φ x * (ev φ y)⁻¹ * of q := by
          simp only [ev]
          group
        rw [e, lcp_cons_self, List.length_cons, List.length_cons]
        omega
      · have k := tlen_join φ (b :: y) (a :: x) r 1 q hx hy (by
          intro c hc d hd hcd hmem
          obtain rfl : c = a := by simpa [eq_comm] using hc
          obtain rfl : d = b := by simpa [eq_comm] using hd
          rw [mul_one] at hmem
          have m1 := mx c List.mem_cons_self
          have m2 := my d List.mem_cons_self
          rw [← hcd] at m2
          exact hab (Prod.ext hcd (eq_of_mem_transversal m1 m2 hmem)))
        rw [map_one, mul_one] at k
        rw [k, lcp_cons_ne hab, Nat.mul_zero, Nat.add_zero]

/-! ### The distance -/

/-- `tlen (g⁻¹ h)` through the normal forms of `g⁻¹` and `h⁻¹`. -/
theorem tlen_inv_mul (g h : HNNExtension G A B φ) :
    tlen φ (g⁻¹ * h) + 2 * lcp (nf φ g⁻¹) (nf φ h⁻¹) = tlen φ g⁻¹ + tlen φ h⁻¹ := by
  obtain ⟨r, hr⟩ := exists_head φ g⁻¹
  obtain ⟨s, hs⟩ := exists_head φ h⁻¹
  have k := tlen_ev_inv φ (nf φ g⁻¹) (nf φ h⁻¹) r s⁻¹ (nf_red φ _) (nf_red φ _) (nf_mem φ _)
    (nf_mem φ _)
  have e : (of r * ev φ (nf φ g⁻¹) * (ev φ (nf φ h⁻¹))⁻¹ * of s⁻¹ : HNNExtension G A B φ) =
      g⁻¹ * h := by
    rw [← hr, mul_assoc, map_inv, ← mul_inv_rev, ← hs, inv_inv]
  rw [e, nf_length, nf_length] at k
  exact k

theorem tlen_one : tlen φ (1 : HNNExtension G A B φ) = 0 := by
  have h := tlen_ev φ ([] : List (ℤˣ × G)) (red_nil (A := A) (B := B)) 1 1
  rwa [map_one, one_mul, mul_one] at h

theorem tlen_inv (g : HNNExtension G A B φ) : tlen φ g⁻¹ = tlen φ g := by
  have h1 := tlen_inv_mul φ g 1
  have h2 := tlen_inv_mul φ 1 g
  rw [mul_one] at h1
  rw [inv_one, one_mul, tlen_one, lcp_comm] at h2
  rw [inv_one, tlen_one] at h1
  omega

/-- The vertices of the tree, with repetitions: `g` stands for the coset `g G`. -/
structure Vertex where
  /-- The group element. -/
  val : HNNExtension G A B φ

/-- The vertex of a group element. -/
def vtx (g : HNNExtension G A B φ) : Vertex φ := ⟨g⟩

theorem tlen_triangle (g h k : HNNExtension G A B φ) :
    tlen φ (g⁻¹ * k) ≤ tlen φ (g⁻¹ * h) + tlen φ (h⁻¹ * k) := by
  have h1 := tlen_inv_mul φ g h
  have h2 := tlen_inv_mul φ h k
  have h3 := tlen_inv_mul φ g k
  have l1 := lcp_le_right (nf φ g⁻¹) (nf φ h⁻¹)
  have l2 := lcp_le_left (nf φ h⁻¹) (nf φ k⁻¹)
  rw [nf_length] at l1 l2
  rcases lcp_ultra (nf φ g⁻¹) (nf φ h⁻¹) (nf φ k⁻¹) with u | u <;> omega

noncomputable instance : PseudoMetricSpace (Vertex φ) where
  dist g h := (tlen φ (g.val⁻¹ * h.val) : ℝ)
  dist_self g := by
    rw [inv_mul_cancel, tlen_one, Nat.cast_zero]
  dist_comm g h := by
    change (tlen φ (g.val⁻¹ * h.val) : ℝ) = (tlen φ (h.val⁻¹ * g.val) : ℝ)
    rw [← tlen_inv φ (g.val⁻¹ * h.val), mul_inv_rev, inv_inv]
  dist_triangle g h k := by
    change (tlen φ (g.val⁻¹ * k.val) : ℝ) ≤
      (tlen φ (g.val⁻¹ * h.val) : ℝ) + (tlen φ (h.val⁻¹ * k.val) : ℝ)
    exact_mod_cast tlen_triangle φ g.val h.val k.val

theorem dist_vtx (g h : HNNExtension G A B φ) :
    dist (vtx φ g) (vtx φ h) = (tlen φ (g⁻¹ * h) : ℝ) := rfl

theorem tlen_four (x y w k : HNNExtension G A B φ) :
    tlen φ (x⁻¹ * y) + tlen φ (w⁻¹ * k) ≤ tlen φ (x⁻¹ * w) + tlen φ (y⁻¹ * k) ∨
      tlen φ (x⁻¹ * y) + tlen φ (w⁻¹ * k) ≤ tlen φ (x⁻¹ * k) + tlen φ (y⁻¹ * w) := by
  have a := tlen_inv_mul φ x y
  have b := tlen_inv_mul φ w k
  have c := tlen_inv_mul φ x w
  have d := tlen_inv_mul φ y k
  have e := tlen_inv_mul φ x k
  have f := tlen_inv_mul φ y w
  have u1 := lcp_ultra (nf φ x⁻¹) (nf φ w⁻¹) (nf φ y⁻¹)
  have u2 := lcp_ultra (nf φ x⁻¹) (nf φ k⁻¹) (nf φ y⁻¹)
  have u3 := lcp_ultra (nf φ w⁻¹) (nf φ x⁻¹) (nf φ k⁻¹)
  have u4 := lcp_ultra (nf φ w⁻¹) (nf φ y⁻¹) (nf φ k⁻¹)
  rw [lcp_comm (nf φ w⁻¹) (nf φ y⁻¹)] at u1 u4
  rw [lcp_comm (nf φ k⁻¹) (nf φ y⁻¹)] at u2
  rw [lcp_comm (nf φ w⁻¹) (nf φ x⁻¹)] at u3
  omega

theorem fourPoint_vertex : FourPoint (Vertex φ) := by
  intro x y w k
  change (tlen φ (x.val⁻¹ * y.val) : ℝ) + (tlen φ (w.val⁻¹ * k.val) : ℝ) ≤
    max ((tlen φ (x.val⁻¹ * w.val) : ℝ) + (tlen φ (y.val⁻¹ * k.val) : ℝ))
      ((tlen φ (x.val⁻¹ * k.val) : ℝ) + (tlen φ (y.val⁻¹ * w.val) : ℝ))
  rw [le_max_iff]
  exact_mod_cast tlen_four φ x.val y.val w.val k.val

theorem tlen_mul_le (g h : HNNExtension G A B φ) : tlen φ (g * h) ≤ tlen φ g + tlen φ h := by
  have k := tlen_triangle φ g⁻¹ 1 h
  rwa [inv_inv, mul_one, inv_one, one_mul] at k

/-! ### Small lengths and single steps -/

theorem tlen_of (p : G) : tlen φ (of p : HNNExtension G A B φ) = 0 := by
  have h := tlen_ev φ ([] : List (ℤˣ × G)) (red_nil (A := A) (B := B)) p 1
  rwa [map_one, mul_one, ev, mul_one] at h

theorem exists_of_tlen_eq_zero {g : HNNExtension G A B φ} (h : tlen φ g = 0) :
    ∃ p : G, g = of p := by
  obtain ⟨p, hp⟩ := exists_head φ g
  rw [← nf_length, List.length_eq_zero_iff] at h
  rw [h, ev, mul_one] at hp
  exact ⟨p, hp⟩

theorem tlen_of_mul (p : G) (g : HNNExtension G A B φ) : tlen φ (of p * g) = tlen φ g := by
  apply le_antisymm
  · have h := tlen_mul_le φ (of p) g
    rwa [tlen_of, zero_add] at h
  · have h := tlen_mul_le φ (of p⁻¹) (of p * g)
    rwa [tlen_of, zero_add, map_inv, inv_mul_cancel_left] at h

theorem tlen_mul_of (g : HNNExtension G A B φ) (p : G) : tlen φ (g * of p) = tlen φ g := by
  rw [← tlen_inv, mul_inv_rev, ← map_inv, tlen_of_mul, tlen_inv]

theorem tlen_t : tlen φ (t : HNNExtension G A B φ) = 1 := by
  have h := tlen_ev φ [((1 : ℤˣ), (1 : G))] (List.isChain_singleton _ : Red A B _) 1 1
  rw [map_one, one_mul, mul_one, ev, ev, map_one, mul_one, one_mul, Units.val_one, zpow_one] at h
  exact h

/-- A nonempty reduced word ends with one letter `t` or `t⁻¹` and an element of `G`. -/
theorem exists_last {g : HNNExtension G A B φ} {n : ℕ} (h : tlen φ g = n + 1) :
    ∃ (g' : HNNExtension G A B φ) (p : G), tlen φ g' = n ∧ (g = g' * t * of p ∨
      g = g' * t⁻¹ * of p) := by
  obtain ⟨r, hr⟩ := exists_head φ g
  have hl := nf_length φ g
  have hred := nf_red φ g
  rw [h] at hl
  cases hx : nf φ g with
  | nil => rw [hx] at hl; exact absurd hl (by simp)
  | cons a x =>
    rw [hx] at hl hr hred
    refine ⟨of r * ev φ x, a.2, ?_, ?_⟩
    · have k := tlen_ev φ x (red_cons.mp hred).2 r 1
      rw [map_one, mul_one] at k
      rw [k]
      simpa using hl
    · rw [ev] at hr
      rcases Int.units_eq_one_or a.1 with h1 | h1
      · left
        rw [hr, h1, Units.val_one, zpow_one]
        simp only [mul_assoc]
      · right
        rw [hr, h1, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
        simp only [mul_assoc]

/-- The vertices on the way from `1` to `g`. -/
theorem exists_between (n : ℕ) : ∀ (g : HNNExtension G A B φ), tlen φ g = n → ∀ k ≤ n,
    ∃ h : HNNExtension G A B φ, tlen φ h = k ∧ tlen φ (h⁻¹ * g) + k = n := by
  induction n with
  | zero =>
    intro g hg k hk
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact ⟨1, tlen_one φ, by rw [inv_one, one_mul, hg]⟩
  | succ n ih =>
    intro g hg k hk
    rcases Nat.lt_or_ge n k with h | h
    · obtain rfl : k = n + 1 := by omega
      exact ⟨g, hg, by rw [inv_mul_cancel, tlen_one, zero_add]⟩
    · obtain ⟨g', p, h1, h2⟩ := exists_last φ hg
      obtain ⟨h', h3, h4⟩ := ih g' h1 k h
      refine ⟨h', h3, ?_⟩
      have u1 : tlen φ g ≤ tlen φ h' + tlen φ (h'⁻¹ * g) := by
        have := tlen_mul_le φ h' (h'⁻¹ * g)
        rwa [mul_inv_cancel_left] at this
      have u2 : tlen φ (h'⁻¹ * g) ≤ tlen φ (h'⁻¹ * g') + 1 := by
        rcases h2 with rfl | rfl
        · have := tlen_mul_le φ (h'⁻¹ * g') (t * of p)
          rw [tlen_mul_of, tlen_t] at this
          simpa only [mul_assoc] using this
        · have := tlen_mul_le φ (h'⁻¹ * g') (t⁻¹ * of p)
          rw [tlen_mul_of, tlen_inv, tlen_t] at this
          simpa only [mul_assoc] using this
      omega

/-! ### The height -/

/-- The number of letters `t` minus the number of letters `t⁻¹`. -/
def height : HNNExtension G A B φ →* Multiplicative ℤ :=
  HNNExtension.lift 1 (Multiplicative.ofAdd 1) fun _ => by
    rw [MonoidHom.one_apply, MonoidHom.one_apply, one_mul, mul_one]

/-- An element of finite order and of length at most 1 has length 0: the group acts on the tree
without inversions. -/
theorem tlen_eq_zero_of_le_one {g : HNNExtension G A B φ} (hg : IsOfFinOrder g)
    (h : tlen φ g ≤ 1) : tlen φ g = 0 := by
  by_contra hne
  have h1 : tlen φ g = 0 + 1 := by omega
  obtain ⟨g', p, h2, h3⟩ := exists_last φ h1
  obtain ⟨q, rfl⟩ := exists_of_tlen_eq_zero φ h2
  have hof : ∀ p : G, height φ (of p) = 1 := fun p => HNNExtension.lift_of ..
  have ht : height φ t = Multiplicative.ofAdd 1 := HNNExtension.lift_t ..
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  have h4 : height φ g ^ n = 1 := by rw [← map_pow, hgn, map_one]
  have h5 : (n : ℤ) = 0 := by
    rcases h3 with h3 | h3
    · rw [h3, map_mul, map_mul, hof, hof, ht, one_mul, mul_one, ← ofAdd_nsmul] at h4
      have h6 : n • (1 : ℤ) = 0 := Multiplicative.ofAdd.injective h4
      simpa using h6
    · rw [h3, map_mul, map_mul, map_inv, hof, hof, ht, one_mul, mul_one, ← ofAdd_neg,
        ← ofAdd_nsmul] at h4
      have h6 : n • (-1 : ℤ) = 0 := Multiplicative.ofAdd.injective h4
      simpa using h6
  omega

end Words

end HaglundCat0Group
