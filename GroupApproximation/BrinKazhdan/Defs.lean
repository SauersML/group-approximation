import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Brin's groups `nV` and Kazhdan's property (T): the definitions

R. Sauer and E. Schesler, with an appendix by F. Fournier-Facio, *Higher Brin-Thompson groups are Kazhdan*,
arXiv:2610.09524v2 (2026), prove in Theorem 1.1 that `nV` has property (T) for all sufficiently large `n`, and ask
in Question 1.3 whether `2V` has it. The theorem of this folder is

> for every `n ≥ 2` the group `nV` has property (T): `∀ n, 2 ≤ n → HasPropertyT (brinV n)`.

It is proved in `BrinKazhdan/PropertyT.lean`. Each `n` gets a Kazhdan pair of its own; nothing is said about
constants that serve all `n`. For `n = 1` the statement is false: `brinV 1` is Thompson's group `V`, which has the
Haagerup property (D. Farley), and an infinite discrete group with that property does not have (T).

## The group

M. G. Brin, *Higher dimensional Thompson groups*, Geom. Dedicata 108 (2004) 163-192 (arXiv:math/0406046), defines `2V`
in Sections 2.1-2.4 and `nV` in Section 4.1 by pairs of numbered patterns, that is, partitions of the cube obtained by
repeated halving, and lets it act on the `n`-th power of the Cantor set. In the words of Sauer and Schesler,
Section 5.1, it is the group of homeomorphisms of that power "that are locally given by the coordinate-wise action of
elements of" `Vⁿ`. Near a given point an element of `V` replaces one finite prefix by another. So near every point an
element of `nV` replaces a finite prefix on each of the `n` tapes, and leaves the `n` infinite tails as they are: this
is `IsLocalReplacement`. That the two definitions agree is the theorem `mem_brinV_iff_patterns` in
`BrinKazhdan/Patterns.lean`.

* The elements are taken as permutations. A permutation that is locally a prefix replacement is continuous, and so is
  its inverse, so these are the homeomorphisms with the same property.
* By compactness finitely many bricks suffice, and one grid of cubes with `2 ^ N` pieces on each tape can be used for
  the source (`exists_depth` in `BrinKazhdan/Brick.lean`). Such a grid is a pattern. The images of its pieces form a
  partition into bricks which for `n ≥ 3` need not come from repeated halving; cutting all pieces further until the
  images form a grid too gives a pair of patterns, as in Brin's definition.

## Property (T)

`HasPropertyT` is Kazhdan's property for a discrete group in the form of a Kazhdan pair: B. Bekka, P. de la Harpe and
A. Valette, *Kazhdan's Property (T)*, Cambridge University Press (2008), Definitions 1.1.1 and 1.1.3.
-/

set_option autoImplicit false

namespace GroupApproximation
namespace BrinKazhdan

/-! ### Tapes and prefixes -/

/-- A tape: an infinite binary sequence, that is, a point of the Cantor set `{0,1}^ℕ`. -/
abbrev Tape := ℕ → Bool

/-- A point of the `n`-th power of the Cantor set: `n` tapes. -/
abbrev Cube (n : ℕ) := Fin n → Tape

/-- The address of a brick: one finite word for each of the `n` tapes. -/
abbrev Address (n : ℕ) := Fin n → List Bool

/-- The infinite sequence `w x`: first the letters of the finite word `w`, then the sequence `x`. -/
def prepend (w : List Bool) (x : Tape) : Tape := fun k ↦
  if h : k < w.length then w[k] else x (k - w.length)

/-- The point `p u`: on each tape `i` first the word `p i`, then the infinite tail `u i`. The points `p u`, for all
`u`, form the brick with address `p`. -/
def fill {n : ℕ} (p : Address n) (u : Cube n) : Cube n := fun i ↦ prepend (p i) (u i)

/-! ### The group -/

/-- `f` replaces the prefixes `p` by the prefixes `a`: it sends `p u` to `a u`, whatever the infinite tails `u` are.
-/
def ReplacesPrefixes {n : ℕ} (f : Equiv.Perm (Cube n)) (p a : Address n) : Prop :=
  ∀ u : Cube n, f (fill p u) = fill a u

/-- Every point `x` of the cube lies in some brick on which `f` is a prefix replacement. -/
def IsLocalReplacement {n : ℕ} (f : Equiv.Perm (Cube n)) : Prop :=
  ∀ x : Cube n, ∃ (p a : Address n) (u : Cube n), x = fill p u ∧ ReplacesPrefixes f p a

theorem prepend_of_lt (w : List Bool) (x : Tape) {k : ℕ} (hk : k < w.length) :
    prepend w x k = w[k] := by
  rw [prepend, dif_pos hk]

theorem prepend_of_not_lt (w : List Bool) (x : Tape) {k : ℕ} (hk : ¬ k < w.length) :
    prepend w x k = x (k - w.length) := by
  rw [prepend, dif_neg hk]

theorem prepend_nil (x : Tape) : prepend [] x = x := by
  funext k
  exact prepend_of_not_lt [] x (Nat.not_lt_zero k)

theorem prepend_append (a b : List Bool) (x : Tape) :
    prepend (a ++ b) x = prepend a (prepend b x) := by
  funext k
  have hl : (a ++ b).length = a.length + b.length := List.length_append
  by_cases hk : k < a.length
  · have h1 : k < (a ++ b).length := by omega
    rw [prepend_of_lt _ _ h1, prepend_of_lt _ _ hk]
    exact List.getElem_append_left hk
  · rw [prepend_of_not_lt _ _ hk]
    by_cases hm : k - a.length < b.length
    · have h1 : k < (a ++ b).length := by omega
      rw [prepend_of_lt _ _ h1, prepend_of_lt _ _ hm]
      exact List.getElem_append_right (by omega)
    · have h1 : ¬ k < (a ++ b).length := by omega
      rw [prepend_of_not_lt _ _ h1, prepend_of_not_lt _ _ hm]
      congr 1
      omega

/-- If one sequence begins with `c` and with the longer word `w`, then `w` begins with `c`. -/
theorem prefix_of_prepend_eq {c w : List Bool} {x y : Tape} (h : prepend c x = prepend w y)
    (hl : c.length ≤ w.length) : c <+: w := by
  refine List.prefix_iff_getElem.mpr ⟨hl, fun k hk ↦ ?_⟩
  have hc := congrFun h k
  rwa [prepend_of_lt _ _ hk, prepend_of_lt _ _ (lt_of_lt_of_le hk hl)] at hc

/-- Every sequence splits into its first `N` letters and a tail. -/
theorem exists_prepend (N : ℕ) (x : Tape) :
    ∃ (w : List Bool) (y : Tape), w.length = N ∧ x = prepend w y := by
  have hl : (List.ofFn fun i : Fin N ↦ x i).length = N := List.length_ofFn
  refine ⟨List.ofFn fun i : Fin N ↦ x i, fun k ↦ x (k + N), hl, funext fun k ↦ ?_⟩
  by_cases hk : k < (List.ofFn fun i : Fin N ↦ x i).length
  · rw [prepend_of_lt _ _ hk, List.getElem_ofFn]
  · rw [prepend_of_not_lt _ _ hk]
    show x k = x (k - (List.ofFn fun i : Fin N ↦ x i).length + N)
    congr 1
    omega

/-- Addresses are written one behind the other tape by tape. -/
instance {n : ℕ} : Append (Address n) := ⟨fun p s i ↦ p i ++ s i⟩

theorem append_apply {n : ℕ} (p s : Address n) (i : Fin n) :
    (p ++ s : Address n) i = p i ++ s i := rfl

theorem fill_append {n : ℕ} (p s : Address n) (u : Cube n) :
    fill (p ++ s) u = fill p (fill s u) :=
  funext fun i ↦ prepend_append (p i) (s i) (u i)

/-- Every point splits into an address with prescribed lengths and `n` tails. -/
theorem exists_fill {n : ℕ} (N : Fin n → ℕ) (x : Cube n) :
    ∃ (p : Address n) (u : Cube n), (∀ i, (p i).length = N i) ∧ x = fill p u := by
  have h : ∀ i, ∃ (w : List Bool) (y : Tape), w.length = N i ∧ x i = prepend w y := fun i ↦
    exists_prepend (N i) (x i)
  choose p u hp hu using h
  exact ⟨p, u, hp, funext hu⟩

/-- If a point lies in the bricks `c` and `w`, and `w` is longer on every tape, then `w` continues `c`. -/
theorem exists_append_of_fill_eq {n : ℕ} {c w : Address n} {x y : Cube n} (h : fill c x = fill w y)
    (hl : ∀ i, (c i).length ≤ (w i).length) : ∃ s : Address n, c ++ s = w := by
  have h' : ∀ i, ∃ t, c i ++ t = w i := fun i ↦ prefix_of_prepend_eq (congrFun h i) (hl i)
  choose s hs using h'
  exact ⟨s, funext hs⟩

theorem IsLocalReplacement.mul {n : ℕ} {f g : Equiv.Perm (Cube n)} (hf : IsLocalReplacement f)
    (hg : IsLocalReplacement g) : IsLocalReplacement (f * g) := by
  intro x
  obtain ⟨p, a, u, rfl, hg'⟩ := hg x
  obtain ⟨c, c', v, hy, hf'⟩ := hf (g (fill p u))
  obtain ⟨s, u, hs, rfl⟩ := exists_fill (fun i ↦ (c i).length) u
  rw [hg' _, ← fill_append a s u] at hy
  obtain ⟨k, hk⟩ := exists_append_of_fill_eq hy.symm fun i ↦ by
    rw [append_apply, List.length_append, hs i]
    exact Nat.le_add_left _ _
  refine ⟨p ++ s, c' ++ k, u, (fill_append p s u).symm, fun y ↦ ?_⟩
  rw [Equiv.Perm.mul_apply, fill_append p s y, hg' _, ← fill_append a s y, ← hk, fill_append c k y,
    hf' _, ← fill_append c' k y]

theorem IsLocalReplacement.inv {n : ℕ} {f : Equiv.Perm (Cube n)} (hf : IsLocalReplacement f) :
    IsLocalReplacement f⁻¹ := by
  intro y
  obtain ⟨p, a, u, hx, hf'⟩ := hf (f⁻¹ y)
  refine ⟨a, p, u, ?_, fun v ↦ ?_⟩
  · rw [← hf' u, ← hx]
    exact (f.apply_symm_apply y).symm
  · rw [← hf' v]
    exact f.symm_apply_apply _

theorem isLocalReplacement_one {n : ℕ} : IsLocalReplacement (1 : Equiv.Perm (Cube n)) := fun x ↦
  ⟨fun _ ↦ [], fun _ ↦ [], x, funext fun i ↦ (prepend_nil (x i)).symm, fun _ ↦ rfl⟩

/-- **Brin's group `nV`**: the permutations of the `n`-th power of the Cantor set which near every point replace a
finite prefix on each of the `n` tapes, with composition. -/
def brinV (n : ℕ) : Subgroup (Equiv.Perm (Cube n)) where
  carrier := {f | IsLocalReplacement f}
  mul_mem' := by
    intro f g hf hg
    exact IsLocalReplacement.mul (f := f) (g := g) hf hg
  one_mem' := isLocalReplacement_one
  inv_mem' := by
    intro f hf
    exact IsLocalReplacement.inv (f := f) hf

/-! ### Property (T) -/

/-- A Kazhdan pair `(Q, ε)` for a discrete group `G` (Bekka, de la Harpe and Valette, *Kazhdan's Property (T)*,
Definitions 1.1.1 and 1.1.3): `ε > 0`, and every unitary representation of `G` on a complex Hilbert space
that has a unit vector moved by less than `ε` by each element of the finite set `Q` has a nonzero
invariant vector. -/
def IsKazhdanPair (G : Type) [Group G] (Q : Finset G) (ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
      ∀ ρ : G →* (E ≃ₗᵢ[ℂ] E), ∀ x : E, ‖x‖ = 1 →
        (∀ q ∈ Q, ‖ρ q x - x‖ < ε) →
          ∃ y : E, y ≠ 0 ∧ ∀ g : G, ρ g y = y

/-- Kazhdan's property (T) for a discrete group: some finite set `Q` and some `ε` form a Kazhdan pair.
(The definition asks for a compact set `Q`; the compact subsets of a discrete group are the finite ones.) -/
def HasPropertyT (G : Type) [Group G] : Prop :=
  ∃ (Q : Finset G) (ε : ℝ), IsKazhdanPair G Q ε

end BrinKazhdan
end GroupApproximation
