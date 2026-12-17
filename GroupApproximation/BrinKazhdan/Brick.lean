import GroupApproximation.BrinKazhdan.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order

/-!
# Bricks in the `n`-th power of the Cantor set

* `brick p` is the set of points `p u` that begin with the word `p i` on every tape `i`;
* `brick_subset_or_disjoint`: a brick with longer addresses lies inside a given brick or is disjoint from it;
* `one i w` is the address with the word `w` on tape `i` and nothing on the other tapes;
* `ReplacesPrefixes.append`, `.inv`, `.comp`: the calculus of prefix replacements;
* `exists_depth`: by compactness, an element of `nV` replaces prefixes on **every** brick whose words are all long
  enough.
-/

set_option autoImplicit false

namespace GroupApproximation
namespace BrinKazhdan

variable {n : ℕ}

/-! ### Addresses -/

theorem address_append_assoc (p q r : Address n) : p ++ q ++ r = p ++ (q ++ r) :=
  funext fun i ↦ List.append_assoc (p i) (q i) (r i)

theorem address_append_nil (p : Address n) : p ++ (fun _ ↦ [] : Address n) = p :=
  funext fun i ↦ List.append_nil (p i)

/-- The address with the word `w` on tape `i` and nothing on the other tapes. -/
def one (i : Fin n) (w : List Bool) : Address n := fun j ↦ if j = i then w else []

theorem one_self (i : Fin n) (w : List Bool) : one i w i = w := if_pos rfl

theorem one_of_ne {i j : Fin n} (h : j ≠ i) (w : List Bool) : one i w j = [] := if_neg h

theorem one_append (i : Fin n) (v w : List Bool) : one i v ++ one i w = one i (v ++ w) := by
  funext j
  by_cases h : j = i
  · subst h
    rw [append_apply, one_self, one_self, one_self]
  · rw [append_apply, one_of_ne h, one_of_ne h, one_of_ne h, List.append_nil]

theorem length_one (i : Fin n) (w : List Bool) (j : Fin n) :
    (one i w j).length = if j = i then w.length else 0 := by
  by_cases h : j = i
  · rw [if_pos h, h, one_self]
  · rw [if_neg h, one_of_ne h, List.length_nil]

theorem fill_one_self (i : Fin n) (w : List Bool) (u : Cube n) :
    fill (one i w) u i = prepend w (u i) :=
  congrArg (fun v ↦ prepend v (u i)) (one_self i w)

theorem fill_one_of_ne {i j : Fin n} (h : j ≠ i) (w : List Bool) (u : Cube n) :
    fill (one i w) u j = u j :=
  (congrArg (fun v ↦ prepend v (u j)) (one_of_ne h w)).trans (prepend_nil (u j))

/-- The finitely many addresses with prescribed lengths. -/
noncomputable def cells (M : Fin n → ℕ) : Finset (Address n) :=
  Fintype.piFinset fun i ↦ (List.finite_length_eq Bool (M i)).toFinset

theorem mem_cells {M : Fin n → ℕ} {p : Address n} : p ∈ cells M ↔ ∀ i, (p i).length = M i := by
  rw [cells, Fintype.mem_piFinset]
  exact forall_congr' fun i ↦ Set.Finite.mem_toFinset _

/-! ### Reading an address off a point -/

/-- The first `M i` letters on each tape `i`. -/
def firsts (M : Fin n → ℕ) (x : Cube n) : Address n := fun i ↦ List.ofFn fun k : Fin (M i) ↦ x i k

/-- The tails that remain when the first `M i` letters are deleted on each tape `i`. -/
def rests (M : Fin n → ℕ) (x : Cube n) : Cube n := fun i k ↦ x i (k + M i)

theorem rests_fill {M : Fin n → ℕ} {p : Address n} (hp : ∀ i, (p i).length = M i) (u : Cube n) :
    rests M (fill p u) = u := by
  funext i k
  have hk : ¬ k + M i < (p i).length := by
    rw [hp i]
    omega
  show prepend (p i) (u i) (k + M i) = u i k
  rw [prepend_of_not_lt _ _ hk, hp i, Nat.add_sub_cancel]

theorem firsts_fill {M : Fin n → ℕ} {p : Address n} (hp : ∀ i, (p i).length = M i) (u : Cube n) :
    firsts M (fill p u) = p := by
  funext i
  refine List.ext_getElem ?_ fun k h1 h2 ↦ ?_
  · rw [firsts, List.length_ofFn, hp i]
  · show (List.ofFn fun k : Fin (M i) ↦ fill p u i k)[k]'h1 = (p i)[k]
    rw [List.getElem_ofFn]
    exact prepend_of_lt (p i) (u i) h2

theorem fill_injective (p : Address n) : Function.Injective (fill p) := by
  intro u v h
  have h1 := congrArg (rests fun i ↦ (p i).length) h
  rwa [rests_fill (fun _ ↦ rfl), rests_fill (fun _ ↦ rfl)] at h1

/-! ### Bricks -/

/-- The brick with address `p`: all points `p u`. -/
def brick (p : Address n) : Set (Cube n) := {x | ∃ u, fill p u = x}

theorem fill_mem_brick (p : Address n) (u : Cube n) : fill p u ∈ brick p := ⟨u, rfl⟩

theorem mem_brick_iff {p : Address n} {x : Cube n} :
    x ∈ brick p ↔ ∀ (i : Fin n) (k : Fin (p i).length), x i k = (p i)[(k : ℕ)] := by
  constructor
  · rintro ⟨u, rfl⟩ i k
    exact prepend_of_lt (p i) (u i) k.2
  · intro h
    refine ⟨rests (fun i ↦ (p i).length) x, funext fun i ↦ funext fun k ↦ ?_⟩
    by_cases hk : k < (p i).length
    · exact (prepend_of_lt _ _ hk).trans (h i ⟨k, hk⟩).symm
    · refine (prepend_of_not_lt _ _ hk).trans ?_
      show x i (k - (p i).length + (p i).length) = x i k
      rw [Nat.sub_add_cancel (Nat.le_of_not_lt hk)]

/-- A point lies in the brick `one i w` when its tape `i` begins with `w`. -/
theorem exists_fill_one (i : Fin n) (N : ℕ) (x : Cube n) :
    ∃ (w : List Bool) (u : Cube n), w.length = N ∧ x = fill (one i w) u := by
  obtain ⟨p, u, hp, rfl⟩ := exists_fill (fun j ↦ if j = i then N else 0) x
  refine ⟨p i, u, (hp i).trans (if_pos rfl), ?_⟩
  have h : one i (p i) = p := by
    funext j
    by_cases hj : j = i
    · rw [hj, one_self]
    · rw [one_of_ne hj]
      exact (List.eq_nil_of_length_eq_zero ((hp j).trans (if_neg hj))).symm
  rw [h]

theorem brick_append (p s : Address n) : brick (p ++ s) = fill p '' brick s := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨fill s u, fill_mem_brick s u, (fill_append p s u).symm⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, fill_append p s u⟩

theorem brick_append_subset (p s : Address n) : brick (p ++ s) ⊆ brick p := by
  rintro _ ⟨u, rfl⟩
  exact ⟨fill s u, (fill_append p s u).symm⟩

theorem disjoint_append {p a : Address n} (h : Disjoint (brick p) (brick a)) (s t : Address n) :
    Disjoint (brick (p ++ s)) (brick (a ++ t)) :=
  Disjoint.mono (brick_append_subset p s) (brick_append_subset a t) h

theorem disjoint_append_left {p a : Address n} (h : Disjoint (brick p) (brick a)) (s : Address n) :
    Disjoint (brick (p ++ s)) (brick a) :=
  Disjoint.mono (brick_append_subset p s) (le_refl _) h

theorem disjoint_append_right {p a : Address n} (h : Disjoint (brick p) (brick a)) (t : Address n) :
    Disjoint (brick p) (brick (a ++ t)) :=
  Disjoint.mono (le_refl _) (brick_append_subset a t) h

/-- Two bricks inside one brick are disjoint when their relative addresses give disjoint bricks. -/
theorem disjoint_append_iff (p : Address n) {s t : Address n} :
    Disjoint (brick (p ++ s)) (brick (p ++ t)) ↔ Disjoint (brick s) (brick t) := by
  rw [brick_append, brick_append]
  exact Set.disjoint_image_iff (fill_injective p)

/-- Two finite words neither of which continues the other. -/
abbrev Apart (v w : List Bool) : Prop := ¬ v <+: w ∧ ¬ w <+: v

/-- Bricks are disjoint when their addresses are apart on one tape. -/
theorem disjoint_of_apart {p a : Address n} (i : Fin n) (h : Apart (p i) (a i)) :
    Disjoint (brick p) (brick a) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have h1 : prepend (a i) (v i) = prepend (p i) (u i) := congrFun hv i
  rcases le_total (a i).length (p i).length with hl | hl
  · exact h.2 (prefix_of_prepend_eq h1 hl)
  · exact h.1 (prefix_of_prepend_eq h1.symm hl)

theorem disjoint_one (i : Fin n) {v w : List Bool} (h : Apart v w) :
    Disjoint (brick (one i v)) (brick (one i w)) := by
  refine disjoint_of_apart i ?_
  rw [one_self, one_self]
  exact h

/-- If a brick meets another one with longer words, then its address is continued by that of the other. -/
theorem exists_append_of_not_disjoint {p c : Address n} (h : ¬ Disjoint (brick c) (brick p))
    (hl : ∀ i, (p i).length ≤ (c i).length) : ∃ s : Address n, p ++ s = c := by
  obtain ⟨x, ⟨u, hu⟩, ⟨v, hv⟩⟩ := Set.not_disjoint_iff.1 h
  exact exists_append_of_fill_eq (hv.trans hu.symm) hl

theorem brick_subset_or_disjoint {p c : Address n} (hl : ∀ i, (p i).length ≤ (c i).length) :
    brick c ⊆ brick p ∨ Disjoint (brick c) (brick p) := by
  by_cases h : Disjoint (brick c) (brick p)
  · exact Or.inr h
  · obtain ⟨s, rfl⟩ := exists_append_of_not_disjoint h hl
    exact Or.inl (brick_append_subset p s)

/-! ### Prefix replacements -/

theorem ReplacesPrefixes.append {f : Equiv.Perm (Cube n)} {p a : Address n}
    (h : ReplacesPrefixes f p a) (s : Address n) : ReplacesPrefixes f (p ++ s) (a ++ s) := by
  intro u
  rw [fill_append, fill_append]
  exact h _

theorem ReplacesPrefixes.inv {f : Equiv.Perm (Cube n)} {p a : Address n}
    (h : ReplacesPrefixes f p a) : ReplacesPrefixes f⁻¹ a p := by
  intro u
  rw [← h u]
  exact f.symm_apply_apply _

/-- First `g` replaces `p` by `a`, then `f` replaces `a` by `c`. -/
theorem ReplacesPrefixes.comp {f g : Equiv.Perm (Cube n)} {p a c : Address n}
    (hg : ReplacesPrefixes g p a) (hf : ReplacesPrefixes f a c) : ReplacesPrefixes (f * g) p c := by
  intro u
  rw [Equiv.Perm.mul_apply, hg u, hf u]

/-- The same for elements of `nV`. -/
theorem ReplacesPrefixes.mul {f g : brinV n} {p a c : Address n} (hg : ReplacesPrefixes g.1 p a)
    (hf : ReplacesPrefixes f.1 a c) : ReplacesPrefixes (f * g).1 p c :=
  hg.comp hf

theorem replacesPrefixes_one (p : Address n) : ReplacesPrefixes (1 : Equiv.Perm (Cube n)) p p :=
  fun _ ↦ rfl

theorem ReplacesPrefixes.image_brick {f : Equiv.Perm (Cube n)} {p a : Address n}
    (h : ReplacesPrefixes f p a) : f '' brick p = brick a := by
  ext y
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, (h u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨fill p u, fill_mem_brick p u, h u⟩

/-- A permutation which replaces prefixes near every point belongs to `nV`. -/
theorem mem_brinV_of_local {f : Equiv.Perm (Cube n)}
    (h : ∀ x : Cube n, ∃ p a, x ∈ brick p ∧ ReplacesPrefixes f p a) : f ∈ brinV n := by
  show IsLocalReplacement f
  intro x
  obtain ⟨p, a, ⟨u, hu⟩, hf⟩ := h x
  exact ⟨p, a, u, hu.symm, hf⟩

/-- Two elements of `nV` are equal when they replace the same prefixes near every point. -/
theorem brinV_ext {f g : brinV n}
    (h : ∀ x : Cube n, ∃ p a, x ∈ brick p ∧ ReplacesPrefixes f.1 p a ∧ ReplacesPrefixes g.1 p a) :
    f = g := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  obtain ⟨p, a, ⟨u, rfl⟩, hf, hg⟩ := h x
  rw [hf u, hg u]

theorem mul_apply (f g : brinV n) (x : Cube n) : (f * g).1 x = f.1 (g.1 x) := rfl

/-! ### Compactness -/

theorem isOpen_brick (p : Address n) : IsOpen (brick p) := by
  have h : brick p =
      ⋂ i : Fin n, ⋂ k : Fin (p i).length, {x : Cube n | x i k = (p i)[(k : ℕ)]} := by
    ext x
    simp only [mem_brick_iff, Set.mem_iInter, Set.mem_setOf_eq]
  rw [h]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun k ↦ ?_
  have h1 : Continuous fun y : Tape ↦ y (k : ℕ) := continuous_apply (k : ℕ)
  have h2 : Continuous fun x : Cube n ↦ x i := continuous_apply i
  exact (isOpen_discrete {(p i)[(k : ℕ)]}).preimage (h1.comp h2)

/-- **Compactness.** For an element `f` of `nV` there is a depth `N` such that `f` replaces prefixes on every brick
whose words all have at least `N` letters. -/
theorem exists_depth (f : brinV n) :
    ∃ N : ℕ, ∀ p : Address n, (∀ i, N ≤ (p i).length) → ∃ a, ReplacesPrefixes f.1 p a := by
  have h : ∀ x : Cube n, ∃ p a, x ∈ brick p ∧ ReplacesPrefixes f.1 p a := by
    intro x
    obtain ⟨p, a, u, hx, h⟩ := (show IsLocalReplacement f.1 from f.2) x
    exact ⟨p, a, ⟨u, hx.symm⟩, h⟩
  choose p a hx hf using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : Cube n ↦ brick (p x))
    (fun x ↦ isOpen_brick _) (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hx x⟩)
  refine ⟨t.sup fun x ↦ Finset.univ.sup fun i ↦ (p x i).length, fun c hc ↦ ?_⟩
  obtain ⟨x, hxt, hxm⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (fill c fun _ _ ↦ false)))
  obtain ⟨u, hu⟩ := hxm
  have hl : ∀ i, (p x i).length ≤ (c i).length := by
    intro i
    have h1 : (p x i).length ≤ Finset.univ.sup fun i ↦ (p x i).length :=
      Finset.le_sup (f := fun i ↦ (p x i).length) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun i ↦ (p x i).length) ≤
        t.sup fun x ↦ Finset.univ.sup fun i ↦ (p x i).length :=
      Finset.le_sup (f := fun x ↦ Finset.univ.sup fun i ↦ (p x i).length) hxt
    exact (h1.trans h2).trans (hc i)
  obtain ⟨s, rfl⟩ := exists_append_of_fill_eq hu hl
  exact ⟨a x ++ s, (hf x).append s⟩

end BrinKazhdan
end GroupApproximation
