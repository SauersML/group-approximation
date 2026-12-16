import GroupApproximation.BooneHigman.V.Cantor
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Bounds.Basic

/-!
# Brin's group `2V` as prefix replacements on two tapes

A point of the square is a pair of binary streams.  A permutation of the square belongs to `2V` when some
dyadic grid is moved cell by cell, each cell by one replacement of the prefixes on the two tapes.

* `MapsRect f p q a b` says that `f (p u, q v) = (a u, b v)` for all tails `u`, `v`;
* `HasDepth f N` says that every cell of the `2^N` by `2^N` grid is moved by one prefix replacement;
* `brinTwoV` is the subgroup of the permutations which have a depth.

The file follows the one-tape file `BooneHigman/V/Group.lean`.
-/

namespace GroupApproximation
namespace TwoTapes

open BooneHigman

/-- A binary tape. -/
abbrev Tape := Cantor Bool

/-- A pair of binary tapes. -/
abbrev Square := Tape × Tape

/-! ### Splitting a tape -/

/-- Every tape splits into its first `N` bits and a tail. -/
theorem exists_prepend (N : ℕ) (x : Tape) : ∃ (p : List Bool) (u : Tape), p.length = N ∧
    prepend p u = x :=
  ⟨firstWord N x, dropN N x, length_firstWord N x, prepend_firstWord N x⟩

theorem firstWord_prepend {N : ℕ} {p : List Bool} (hp : p.length = N) (u : Tape) :
    firstWord N (prepend p u) = p := by
  have h1 : prepend (firstWord N (prepend p u)) (dropN N (prepend p u)) = prepend p u :=
    prepend_firstWord N (prepend p u)
  have h2 : firstWord N (prepend p u) <+: p :=
    prefix_of_prepend_eq h1 (by rw [length_firstWord, hp])
  exact h2.eq_of_length (by rw [length_firstWord, hp])

theorem dropN_prepend_of_length {N : ℕ} {p : List Bool} (hp : p.length = N) (u : Tape) :
    dropN N (prepend p u) = u := by
  subst hp
  exact dropN_prepend p u

/-! ### Prefix replacements on both tapes -/

/-- `f` replaces the prefixes `p`,`q` by `a`,`b` and leaves both tails alone. -/
def MapsRect (f : Equiv.Perm Square) (p q a b : List Bool) : Prop :=
  ∀ u v, f (prepend p u, prepend q v) = (prepend a u, prepend b v)

theorem MapsRect.unique {f : Equiv.Perm Square} {p q a b a' b' : List Bool}
    (h : MapsRect f p q a b) (h' : MapsRect f p q a' b') : a = a' ∧ b = b' :=
  ⟨prepend_injective_word fun u ↦
      (Prod.mk.inj ((h u fun _ ↦ false).symm.trans (h' u fun _ ↦ false))).1,
    prepend_injective_word fun v ↦
      (Prod.mk.inj ((h (fun _ ↦ false) v).symm.trans (h' (fun _ ↦ false) v))).2⟩

theorem MapsRect.append {f : Equiv.Perm Square} {p q a b : List Bool} (h : MapsRect f p q a b)
    (c d : List Bool) : MapsRect f (p ++ c) (q ++ d) (a ++ c) (b ++ d) := by
  intro u v
  rw [prepend_append p c u, prepend_append q d v, prepend_append a c u, prepend_append b d v]
  exact h _ _

theorem MapsRect.inv {f : Equiv.Perm Square} {p q a b : List Bool} (h : MapsRect f p q a b) :
    MapsRect f⁻¹ a b p q := by
  intro u v
  rw [← h u v]
  exact f.symm_apply_apply _

theorem MapsRect.comp {f g : Equiv.Perm Square} {p q a b c d : List Bool}
    (hg : MapsRect g p q a b) (hf : MapsRect f a b c d) : MapsRect (f * g) p q c d := by
  intro u v
  rw [Equiv.Perm.mul_apply, hg u v, hf u v]

theorem mapsRect_one (p q : List Bool) : MapsRect (1 : Equiv.Perm Square) p q p q :=
  fun _ _ ↦ rfl

/-! ### Depth -/

/-- every cell of the N by N dyadic grid is moved by one prefix replacement -/
def HasDepth (f : Equiv.Perm Square) (N : ℕ) : Prop :=
  ∀ p q : List Bool, p.length = N → q.length = N → ∃ a b, MapsRect f p q a b

theorem hasDepth_one (N : ℕ) : HasDepth (1 : Equiv.Perm Square) N :=
  fun p q _ _ ↦ ⟨p, q, mapsRect_one p q⟩

/-- A table on a grid refines to every finer grid. -/
theorem HasDepth.mono {f : Equiv.Perm Square} {N M : ℕ} (h : HasDepth f N) (hNM : N ≤ M) :
    HasDepth f M := by
  intro p q hp hq
  obtain ⟨a, b, hab⟩ := h (p.take N) (q.take N)
    (by simp only [List.length_take, hp]; omega) (by simp only [List.length_take, hq]; omega)
  refine ⟨a ++ p.drop N, b ++ q.drop N, ?_⟩
  have h' := hab.append (p.drop N) (q.drop N)
  rwa [List.take_append_drop, List.take_append_drop] at h'

theorem HasDepth.mul {f g : Equiv.Perm Square} {N M : ℕ} (hf : HasDepth f N)
    (hg : HasDepth g M) : HasDepth (f * g) (M + N) := by
  intro p q hp hq
  obtain ⟨a, b, hab⟩ := hg (p.take M) (q.take M)
    (by simp only [List.length_take, hp]; omega) (by simp only [List.length_take, hq]; omega)
  have hg' : MapsRect g p q (a ++ p.drop M) (b ++ q.drop M) := by
    have h' := hab.append (p.drop M) (q.drop M)
    rwa [List.take_append_drop, List.take_append_drop] at h'
  have ha : N ≤ (a ++ p.drop M).length := by
    simp only [List.length_append, List.length_drop, hp]; omega
  have hb : N ≤ (b ++ q.drop M).length := by
    simp only [List.length_append, List.length_drop, hq]; omega
  obtain ⟨c, d, hcd⟩ := hf ((a ++ p.drop M).take N) ((b ++ q.drop M).take N)
    (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
  have hf' : MapsRect f (a ++ p.drop M) (b ++ q.drop M)
      (c ++ (a ++ p.drop M).drop N) (d ++ (b ++ q.drop M).drop N) := by
    have h' := hcd.append ((a ++ p.drop M).drop N) ((b ++ q.drop M).drop N)
    rwa [List.take_append_drop, List.take_append_drop] at h'
  exact ⟨_, _, hg'.comp hf'⟩

/-- The target prefixes of the finitely many cells of a grid can be chosen, with bounded length. -/
theorem HasDepth.exists_targets {f : Equiv.Perm Square} {N : ℕ} (h : HasDepth f N) :
    ∃ (a b : List Bool → List Bool → List Bool) (M : ℕ), ∀ p q : List Bool,
      p.length = N → q.length = N →
        MapsRect f p q (a p q) (b p q) ∧ (a p q).length ≤ M ∧ (b p q).length ≤ M := by
  have h' : ∀ p q : List Bool, p.length = N → q.length = N → ∃ a b, MapsRect f p q a b := h
  choose! a b hab using h'
  have hfin : ({l : List Bool | l.length = N} ×ˢ {l : List Bool | l.length = N}).Finite :=
    (finite_words_length_eq N).prod (finite_words_length_eq N)
  obtain ⟨M, hM⟩ := (hfin.image fun r : List Bool × List Bool ↦
    max (a r.1 r.2).length (b r.1 r.2).length).bddAbove
  refine ⟨a, b, M, fun p q hp hq ↦ ⟨hab p q hp hq, ?_⟩⟩
  have hle : max (a p q).length (b p q).length ≤ M :=
    hM ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

theorem HasDepth.exists_inv {f : Equiv.Perm Square} {N : ℕ} (h : HasDepth f N) :
    ∃ M, HasDepth f⁻¹ M := by
  obtain ⟨a, b, M, hab⟩ := h.exists_targets
  refine ⟨M, fun c d hc hd ↦ ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, f x = (prepend c fun _ ↦ false, prepend d fun _ ↦ false) :=
    f.surjective _
  obtain ⟨p, u, hp, hu⟩ := exists_prepend N x.1
  obtain ⟨q, v, hq, hv⟩ := exists_prepend N x.2
  obtain ⟨hm, hla, hlb⟩ := hab p q hp hq
  have h1 : (prepend (a p q) u, prepend (b p q) v) =
      ((prepend c fun _ ↦ false, prepend d fun _ ↦ false) : Square) := by
    rw [← hm u v, hu, hv]
    exact hx
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  obtain ⟨c', hc'⟩ := prefix_of_prepend_eq h2 (hla.trans_eq hc.symm)
  obtain ⟨d', hd'⟩ := prefix_of_prepend_eq h3 (hlb.trans_eq hd.symm)
  have h4 := hm.inv.append c' d'
  rw [hc', hd'] at h4
  exact ⟨_, _, h4⟩

/-! ### The group -/

/-- **Brin's group `2V`**: the permutations of the square which move every cell of some dyadic grid by
one prefix replacement on each tape. -/
def brinTwoV : Subgroup (Equiv.Perm Square) where
  carrier := {f | ∃ N, HasDepth f N}
  one_mem' := ⟨0, hasDepth_one 0⟩
  mul_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨M + N, hN.mul hM⟩
  inv_mem' := by
    rintro a ⟨N, hN⟩
    exact hN.exists_inv

theorem mem_brinTwoV {f : Equiv.Perm Square} : f ∈ brinTwoV ↔ ∃ N, HasDepth f N := Iff.rfl

/-- Two elements of `2V` are equal when they act alike. -/
theorem twoV_ext {g h : brinTwoV} (H : ∀ u v : Tape, g.1 (u, v) = h.1 (u, v)) : g = h :=
  Subtype.ext (Equiv.ext fun x ↦ H x.1 x.2)

end TwoTapes
end GroupApproximation
