/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BrinNvKazhdan.Brick

/-!
# Exchanges of two disjoint bricks

`exch p a` exchanges the bricks `p` and `a` by prefix replacement and fixes every other point. It is an involution in
`nV`; for bricks that are not disjoint it is `1`, so that it is defined for all addresses.

* `exch_left`, `exch_right`, `exch_of_not`: its action; `eq_exch`: these determine it;
* `exch_conj`: conjugation by an element that replaces prefixes on both bricks;
* `exch_split`: an exchange is the product of the exchanges of the matching halves on any tape;
* `exch_mem_of_refine`: a subgroup contains an exchange if it contains the exchanges of all matching small pieces;
* `exch_small`: an exchange with short words fixes a brick with longer words, or moves it off itself.
-/

@[expose] public section

set_option autoImplicit false

namespace BrinNvKazhdan

noncomputable section

variable {n : ℕ}

open Classical in
/-- The map exchanging two bricks by prefix replacement and fixing every other point. -/
def exchFun (p a : Address n) (x : Cube n) : Cube n :=
  if x ∈ brick p then fill a (rests (fun i ↦ (p i).length) x)
  else if x ∈ brick a then fill p (rests (fun i ↦ (a i).length) x)
  else x

theorem exchFun_left (p a : Address n) (u : Cube n) : exchFun p a (fill p u) = fill a u := by
  rw [exchFun, ite_eq_left (fill_mem_brick p u), rests_fill fun _ ↦ rfl]

theorem exchFun_right {p a : Address n} (h : Disjoint (brick p) (brick a)) (u : Cube n) :
    exchFun p a (fill a u) = fill p u := by
  rw [exchFun, ite_eq_right (Set.disjoint_right.1 h (fill_mem_brick a u)), ite_eq_left (fill_mem_brick a u),
    rests_fill fun _ ↦ rfl]

theorem exchFun_of_not {p a : Address n} {x : Cube n} (h1 : x ∉ brick p) (h2 : x ∉ brick a) :
    exchFun p a x = x := by
  rw [exchFun, ite_eq_right h1, ite_eq_right h2]

theorem exchFun_involutive {p a : Address n} (h : Disjoint (brick p) (brick a)) (x : Cube n) :
    exchFun p a (exchFun p a x) = x := by
  by_cases h1 : x ∈ brick p
  · obtain ⟨u, rfl⟩ := h1
    rw [exchFun_left, exchFun_right h]
  · by_cases h2 : x ∈ brick a
    · obtain ⟨u, rfl⟩ := h2
      rw [exchFun_right h, exchFun_left]
    · rw [exchFun_of_not h1 h2, exchFun_of_not h1 h2]

/-- The exchange of two disjoint bricks as a permutation. -/
def exchPerm (p a : Address n) (h : Disjoint (brick p) (brick a)) : Equiv.Perm (Cube n) where
  toFun := exchFun p a
  invFun := exchFun p a
  left_inv := exchFun_involutive h
  right_inv := exchFun_involutive h

theorem exchPerm_mem {p a : Address n} (h : Disjoint (brick p) (brick a)) :
    exchPerm p a h ∈ brinV n := by
  refine mem_brinV_of_local fun x ↦ ?_
  by_cases h1 : x ∈ brick p
  · exact ⟨p, a, h1, fun u ↦ exchFun_left p a u⟩
  · by_cases h2 : x ∈ brick a
    · exact ⟨a, p, h2, fun u ↦ exchFun_right h u⟩
    · obtain ⟨c, u, hc, rfl⟩ := exists_fill (fun i ↦ (p i).length + (a i).length) x
      have hx := fill_mem_brick c u
      have s1 : brick c ⊆ brick p ∨ Disjoint (brick c) (brick p) :=
        brick_subset_or_disjoint fun i ↦ by
          rw [hc i]
          exact Nat.le_add_right _ _
      have s2 : brick c ⊆ brick a ∨ Disjoint (brick c) (brick a) :=
        brick_subset_or_disjoint fun i ↦ by
          rw [hc i]
          exact Nat.le_add_left _ _
      have k1 := s1.resolve_left fun hs ↦ h1 (hs hx)
      have k2 := s2.resolve_left fun hs ↦ h2 (hs hx)
      exact ⟨c, c, hx, fun v ↦ exchFun_of_not (Set.disjoint_left.1 k1 (fill_mem_brick c v))
        (Set.disjoint_left.1 k2 (fill_mem_brick c v))⟩

open Classical in
/-- **The exchange** of the bricks `p` and `a`, an element of `nV`; it is `1` when the two bricks are not disjoint. -/
def exch (p a : Address n) : brinV n :=
  if h : Disjoint (brick p) (brick a) then ⟨exchPerm p a h, exchPerm_mem h⟩ else 1

theorem exch_apply {p a : Address n} (h : Disjoint (brick p) (brick a)) (x : Cube n) :
    (exch p a).1 x = exchFun p a x := by
  rw [exch, dite_eq_left h]
  rfl

theorem exch_of_not_disjoint {p a : Address n} (h : ¬ Disjoint (brick p) (brick a)) :
    exch p a = 1 := by
  rw [exch, dite_eq_right h]

theorem exch_left {p a : Address n} (h : Disjoint (brick p) (brick a)) :
    ReplacesPrefixes (exch p a).1 p a :=
  fun u ↦ (exch_apply h _).trans (exchFun_left p a u)

theorem exch_right {p a : Address n} (h : Disjoint (brick p) (brick a)) :
    ReplacesPrefixes (exch p a).1 a p :=
  fun u ↦ (exch_apply h _).trans (exchFun_right h u)

theorem exch_of_not {p a : Address n} {x : Cube n} (h1 : x ∉ brick p) (h2 : x ∉ brick a) :
    (exch p a).1 x = x := by
  by_cases h : Disjoint (brick p) (brick a)
  · rw [exch_apply h, exchFun_of_not h1 h2]
  · rw [exch_of_not_disjoint h]
    rfl

/-- An exchange fixes every brick disjoint from both of its bricks. -/
theorem exch_fixes {p a c : Address n} (h1 : Disjoint (brick c) (brick p))
    (h2 : Disjoint (brick c) (brick a)) : ReplacesPrefixes (exch p a).1 c c :=
  fun u ↦ exch_of_not (Set.disjoint_left.1 h1 (fill_mem_brick c u))
    (Set.disjoint_left.1 h2 (fill_mem_brick c u))

/-- An exchange is an involution. -/
theorem exch_mul_self (p a : Address n) : exch p a * exch p a = 1 := by
  by_cases h : Disjoint (brick p) (brick a)
  · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    show (exch p a).1 ((exch p a).1 x) = x
    rw [exch_apply h, exch_apply h, exchFun_involutive h]
  · rw [exch_of_not_disjoint h, mul_one]

theorem exch_inv (p a : Address n) : (exch p a)⁻¹ = exch p a :=
  inv_eq_of_mul_eq_one_left (exch_mul_self p a)

/-- An exchange is determined by its action on and off its two bricks. -/
theorem eq_exch {p a : Address n} (h : Disjoint (brick p) (brick a)) {g : brinV n}
    (h1 : ReplacesPrefixes g.1 p a) (h2 : ReplacesPrefixes g.1 a p)
    (h3 : ∀ x, x ∉ brick p → x ∉ brick a → g.1 x = x) : g = exch p a := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  by_cases hx1 : x ∈ brick p
  · obtain ⟨u, rfl⟩ := hx1
    rw [h1 u, exch_left h u]
  · by_cases hx2 : x ∈ brick a
    · obtain ⟨u, rfl⟩ := hx2
      rw [h2 u, exch_right h u]
    · rw [h3 x hx1 hx2, exch_of_not hx1 hx2]

theorem exch_comm (p a : Address n) : exch p a = exch a p := by
  by_cases h : Disjoint (brick p) (brick a)
  · exact eq_exch h.symm (exch_right h) (exch_left h) fun x h1 h2 ↦ exch_of_not h2 h1
  · rw [exch_of_not_disjoint h, exch_of_not_disjoint fun h' ↦ h h'.symm]

/-- Conjugating an exchange by an element which replaces prefixes on both bricks. -/
theorem exch_conj {g : brinV n} {p a p' a' : Address n} (h1 : ReplacesPrefixes g.1 p p')
    (h2 : ReplacesPrefixes g.1 a a') : g * exch p a * g⁻¹ = exch p' a' := by
  have hiff : Disjoint (brick p') (brick a') ↔ Disjoint (brick p) (brick a) := by
    rw [← h1.image_brick, ← h2.image_brick]
    exact Set.disjoint_image_iff g.1.injective
  by_cases h : Disjoint (brick p) (brick a)
  · refine eq_exch (hiff.2 h) ((h1.inv.comp (exch_left h)).comp h2)
      ((h2.inv.comp (exch_right h)).comp h1) fun x hx1 hx2 ↦ ?_
    have h3 : g.1 (g.1⁻¹ x) = x := g.1.apply_symm_apply x
    have h4 : g.1⁻¹ x ∉ brick p := by
      rintro ⟨u, hu⟩
      exact hx1 ⟨u, by rw [← h1 u, hu, h3]⟩
    have h5 : g.1⁻¹ x ∉ brick a := by
      rintro ⟨u, hu⟩
      exact hx2 ⟨u, by rw [← h2 u, hu, h3]⟩
    show g.1 ((exch p a).1 (g.1⁻¹ x)) = x
    rw [exch_of_not h4 h5, h3]
  · rw [exch_of_not_disjoint h, exch_of_not_disjoint fun h' ↦ h (hiff.1 h'), mul_one, mul_inv_cancel]

/-- An exchange lies in a subgroup as soon as its conjugate by an element of the subgroup does. -/
theorem exch_mem_of_conj {K : Subgroup (brinV n)} {g : brinV n} (hg : g ∈ K) {p a p' a' : Address n}
    (h1 : ReplacesPrefixes g.1 p p') (h2 : ReplacesPrefixes g.1 a a') (h : exch p' a' ∈ K) :
    exch p a ∈ K := by
  rw [← exch_conj h1 h2] at h
  exact (K.mul_mem_cancel_left hg).1 ((K.mul_mem_cancel_right (K.inv_mem hg)).1 h)

/-- An element which preserves the two bricks of an exchange, with their labels, commutes with it. -/
theorem commute_exch {g : brinV n} {p a : Address n} (h1 : ReplacesPrefixes g.1 p p)
    (h2 : ReplacesPrefixes g.1 a a) : Commute g (exch p a) :=
  mul_inv_eq_iff_eq_mul.1 (exch_conj h1 h2)

/-! ### Cutting an exchange into pieces -/

/-- A prefix replacement can be tested on the two halves of a brick, cut on any tape. -/
theorem ReplacesPrefixes.glue {f : Equiv.Perm (Cube n)} {p a : Address n} (i : Fin n)
    (h : ∀ e : Bool, ReplacesPrefixes f (p ++ one i [e]) (a ++ one i [e])) :
    ReplacesPrefixes f p a := by
  intro u
  obtain ⟨w, v, hw, rfl⟩ := exists_fill_one i 1 u
  obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 hw
  rw [← fill_append, ← fill_append]
  exact h e v

theorem disjoint_halves (i : Fin n) (p : Address n) :
    Disjoint (brick (p ++ one i [false])) (brick (p ++ one i [true])) :=
  (disjoint_append_iff p).2 (disjoint_one i (by decide))

/-- An exchange is the product of the exchanges of the matching halves, cut on any tape. -/
theorem exch_split (i : Fin n) {p a : Address n} (h : Disjoint (brick p) (brick a)) :
    exch p a = exch (p ++ one i [false]) (a ++ one i [false]) *
      exch (p ++ one i [true]) (a ++ one i [true]) := by
  have d : ∀ x y : Bool, Disjoint (brick (p ++ one i [x])) (brick (a ++ one i [y])) :=
    fun x y ↦ disjoint_append h _ _
  have dp := disjoint_halves i p
  have da := disjoint_halves i a
  refine (eq_exch h (ReplacesPrefixes.glue i ?_) (ReplacesPrefixes.glue i ?_) fun x h1 h2 ↦ ?_).symm
  · rintro (_ | _)
    · exact (exch_fixes dp (d _ _)).comp (exch_left (d _ _))
    · exact (exch_left (d _ _)).comp (exch_fixes (d _ _).symm da.symm)
  · rintro (_ | _)
    · exact (exch_fixes (d _ _).symm da).comp (exch_right (d _ _))
    · exact (exch_right (d _ _)).comp (exch_fixes dp.symm (d _ _))
  · have h3 : ∀ y : Bool, (exch (p ++ one i [y]) (a ++ one i [y])).1 x = x := fun y ↦
      exch_of_not (fun h4 ↦ h1 (brick_append_subset _ _ h4)) fun h4 ↦ h2 (brick_append_subset _ _ h4)
    show (exch (p ++ one i [false]) (a ++ one i [false])).1
      ((exch (p ++ one i [true]) (a ++ one i [true])).1 x) = x
    rw [h3, h3]

/-- **Refinement.** A subgroup contains an exchange if it contains the exchanges of all matching pieces with at least
`N` more letters on every tape. -/
theorem exch_mem_of_refine {K : Subgroup (brinV n)} (N : ℕ) {p a : Address n}
    (h : ∀ c : Address n, (∀ i, N ≤ (c i).length) → exch (p ++ c) (a ++ c) ∈ K) : exch p a ∈ K := by
  by_cases hd : Disjoint (brick p) (brick a)
  swap
  · rw [exch_of_not_disjoint hd]
    exact K.one_mem
  have key : ∀ (t : ℕ) (c : Address n), ∑ i, (N - (c i).length) = t →
      exch (p ++ c) (a ++ c) ∈ K := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro c hc
      by_cases hN : ∀ i, N ≤ (c i).length
      · exact h c hN
      · obtain ⟨i, hi⟩ := not_forall.1 hN
        have hlt : ∀ e : Bool, ∑ j, (N - ((c ++ one i [e] : Address n) j).length) < t := by
          intro e
          rw [← hc]
          refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
          · rw [append_apply, List.length_append]
            omega
          · rw [append_apply, List.length_append, one_self, List.length_singleton]
            omega
        have hm : ∀ e : Bool, exch (p ++ c ++ one i [e]) (a ++ c ++ one i [e]) ∈ K := by
          intro e
          rw [address_append_assoc, address_append_assoc]
          exact ih _ (hlt e) _ rfl
        rw [exch_split i (disjoint_append hd c c)]
        exact K.mul_mem (hm false) (hm true)
  have h0 := key _ (fun _ ↦ []) rfl
  rwa [address_append_nil, address_append_nil] at h0

/-- An exchange with words no longer than those of a brick fixes that brick or moves it by one prefix replacement to a
disjoint one. -/
theorem exch_small {p a c : Address n} (hp : ∀ i, (p i).length ≤ (c i).length)
    (ha : ∀ i, (a i).length ≤ (c i).length) :
    ReplacesPrefixes (exch p a).1 c c ∨
      ∃ c', ReplacesPrefixes (exch p a).1 c c' ∧ Disjoint (brick c) (brick c') := by
  by_cases hd : Disjoint (brick p) (brick a)
  · by_cases h1 : Disjoint (brick c) (brick p)
    · by_cases h2 : Disjoint (brick c) (brick a)
      · exact Or.inl (exch_fixes h1 h2)
      · obtain ⟨s, rfl⟩ := exists_append_of_not_disjoint h2 ha
        exact Or.inr ⟨p ++ s, (exch_right hd).append s, disjoint_append hd.symm s s⟩
    · obtain ⟨s, rfl⟩ := exists_append_of_not_disjoint h1 hp
      exact Or.inr ⟨a ++ s, (exch_left hd).append s, disjoint_append hd s s⟩
  · left
    rw [exch_of_not_disjoint hd]
    exact replacesPrefixes_one c

end

end BrinNvKazhdan
