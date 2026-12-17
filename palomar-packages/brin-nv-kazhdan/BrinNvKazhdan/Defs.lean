/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The definitions of the statement

The shared block repeats the definitions of the Challenge byte for byte: the group `nV` as the permutations of the
`n`-th power of the Cantor set that are locally prefix replacements, Kazhdan's property (T), and the two hypotheses of
the criterion, `CheapCopies` and `SpreadingFamily`. It stands in a file of its own because the whole proof uses it.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `BrinNvKazhdan/Challenge.lean` and `BrinNvKazhdan/Defs.lean`)

set_option autoImplicit false

namespace BrinNvKazhdan

/-! ### The groups `nV` -/

/-- A tape: an infinite binary sequence, that is, a point of the Cantor set `{0,1}^ℕ`. -/
abbrev Tape := ℕ → Bool

/-- A point of the `n`-th power of the Cantor set: `n` tapes. -/
abbrev Cube (n : ℕ) := Fin n → Tape

/-- The address of a brick: one finite word for each of the `n` tapes. -/
abbrev Address (n : ℕ) := Fin n → List Bool

/-- The infinite sequence `w x`: first the letters of the finite word `w`, then the sequence `x`. -/
def prepend (w : List Bool) (x : Tape) : Tape := fun k ↦
  if h : k < w.length then w[k] else x (k - w.length)

/-- The point `p u`: on each tape `i` first the word `p i`, then the infinite tail `u i`. The points `p u`, for all `u`,
form the brick with address `p`. -/
def fill {n : ℕ} (p : Address n) (u : Cube n) : Cube n := fun i ↦ prepend (p i) (u i)

/-- `f` replaces the prefixes `p` by the prefixes `a`: it sends `p u` to `a u`, whatever the infinite tails `u` are. Thus
`f` maps the brick with address `p` onto the brick with address `a`. -/
def ReplacesPrefixes {n : ℕ} (f : Equiv.Perm (Cube n)) (p a : Address n) : Prop :=
  ∀ u : Cube n, f (fill p u) = fill a u

/-- Every point `x` of the cube lies in some brick on which `f` is a prefix replacement. By compactness finitely many of
these bricks cover the cube. -/
def IsLocalReplacement {n : ℕ} (f : Equiv.Perm (Cube n)) : Prop :=
  ∀ x : Cube n, ∃ (p a : Address n) (u : Cube n), x = fill p u ∧ ReplacesPrefixes f p a

theorem prepend_of_lt (w : List Bool) (x : Tape) {k : ℕ} (hk : k < w.length) : prepend w x k = w[k] := by
  rw [prepend, dite_eq_left hk]

theorem prepend_of_not_lt (w : List Bool) (x : Tape) {k : ℕ} (hk : ¬ k < w.length) :
    prepend w x k = x (k - w.length) := by
  rw [prepend, dite_eq_right hk]

theorem prepend_nil (x : Tape) : prepend [] x = x := by
  funext k
  exact prepend_of_not_lt [] x (Nat.not_lt_zero k)

theorem prepend_append (a b : List Bool) (x : Tape) : prepend (a ++ b) x = prepend a (prepend b x) := by
  funext k
  have hl : (a ++ b).length = a.length + b.length := List.length_append
  by_cases hk : k < a.length
  · have h1 : k < (a ++ b).length := by rw [hl]; exact Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
    rw [prepend_of_lt _ _ h1, prepend_of_lt _ _ hk]
    exact List.getElem_append_left hk
  · have h0 : a.length ≤ k := Nat.not_lt.mp hk
    rw [prepend_of_not_lt _ _ hk]
    by_cases hm : k - a.length < b.length
    · have h1 : k < (a ++ b).length := by
        have h2 := Nat.add_lt_add_left hm a.length
        rwa [Nat.add_sub_of_le h0, ← hl] at h2
      rw [prepend_of_lt _ _ h1, prepend_of_lt _ _ hm]
      exact List.getElem_append_right h0
    · have h1 : ¬ k < (a ++ b).length := by
        have h2 := Nat.add_le_add_left (Nat.not_lt.mp hm) a.length
        rw [Nat.add_sub_of_le h0, ← hl] at h2
        exact Nat.not_lt.mpr h2
      rw [prepend_of_not_lt _ _ h1, prepend_of_not_lt _ _ hm, hl, Nat.sub_add_eq]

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
  · have hkn : N ≤ k := by rw [hl] at hk; exact Nat.not_lt.mp hk
    rw [prepend_of_not_lt _ _ hk]
    show x k = x (k - (List.ofFn fun i : Fin N ↦ x i).length + N)
    rw [hl, Nat.sub_add_cancel hkn]

/-- Addresses are written one behind the other tape by tape. -/
instance instAppendAddress {n : ℕ} : Append (Address n) := ⟨fun p s i ↦ p i ++ s i⟩

theorem append_apply {n : ℕ} (p s : Address n) (i : Fin n) : (p ++ s : Address n) i = p i ++ s i := rfl

theorem fill_append {n : ℕ} (p s : Address n) (u : Cube n) : fill (p ++ s) u = fill p (fill s u) :=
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
    rw [append_apply, List.length_append, hs i]; exact Nat.le_add_left _ _
  refine ⟨p ++ s, c' ++ k, u, (fill_append p s u).symm, fun y ↦ ?_⟩
  rw [Equiv.Perm.mul_apply, fill_append p s y, hg' _, ← fill_append a s y, ← hk, fill_append c k y,
    hf' _, ← fill_append c' k y]

theorem IsLocalReplacement.inv {n : ℕ} {f : Equiv.Perm (Cube n)} (hf : IsLocalReplacement f) :
    IsLocalReplacement f⁻¹ := by
  intro y
  obtain ⟨p, a, u, hx, hf'⟩ := hf (f⁻¹ y)
  refine ⟨a, p, u, ?_, fun v ↦ ?_⟩
  · rw [← hf' u, ← hx]; exact (f.apply_symm_apply y).symm
  · rw [← hf' v]; exact f.symm_apply_apply _

theorem isLocalReplacement_one {n : ℕ} : IsLocalReplacement (1 : Equiv.Perm (Cube n)) := fun x ↦
  ⟨fun _ ↦ [], fun _ ↦ [], x, funext fun i ↦ (prepend_nil (x i)).symm, fun _ ↦ rfl⟩

/-- **Brin's group `nV`**: the permutations of the `n`-th power of the Cantor set which near every point replace a finite
prefix on each of the `n` tapes, with composition. -/
def brinV (n : ℕ) : Subgroup (Equiv.Perm (Cube n)) where
  carrier := {f | IsLocalReplacement f}
  mul_mem' := by intro f g hf hg; exact IsLocalReplacement.mul (f := f) (g := g) hf hg
  one_mem' := isLocalReplacement_one
  inv_mem' := by intro f hf; exact IsLocalReplacement.inv (f := f) hf

/-! ### Property (T) -/

/-- A Kazhdan pair `(Q, ε)` for a discrete group `G` (Bekka–de la Harpe–Valette, *Kazhdan's Property (T)*,
Definitions 1.1.1 and 1.1.3): `ε > 0`, and every unitary representation of `G` on a complex Hilbert space that has a unit
vector moved by less than `ε` by each element of the finite set `Q` has a nonzero invariant vector. -/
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

/-! ### The vocabulary of the criterion -/

/-- `g` is a word of length at most `n` in the family `gen`: a product of at most `n` of the elements `gen i`, in any
order and with repetitions, but without inverses. (The elements `k s` below are their own inverses.) -/
def WordLE {ι G : Type*} [Monoid G] (gen : ι → G) (n : ℕ) (g : G) : Prop :=
  ∃ w : List ι, w.length ≤ n ∧ (w.map gen).prod = g

/-- The family `k` with one more member `g`, which gets the label `none`. -/
def withExtra {G σ : Type*} (g : G) (k : σ → G) : Option σ → G := fun o ↦ o.elim g k

/-- **Cheap copies.** All `k s` can be copied to `2 ^ m` places, and running one `k s` in all places at once costs only
about `m` letters.

In detail: for every `m` there are elements `a i s`, "the copy of `k s` at the address `i`", for each binary word `i` of
length `m` and each `s`, and elements `T i`, such that
* every copy has order at most two;
* copies at different addresses commute;
* `T i` carries the copies at the address `i` to the originals: `k s = T i * a i s * (T i)⁻¹`, for all `s` at once;
* every copy is a word in the elements `k`, of whatever length;
* for each `s` the product of the `2 ^ m` copies of `k s` is a word of length at most `C * (m + 1)` in the elements `k`.
  (The order of the factors does not matter, because the copies commute.)

It follows that every `k s` has order at most two. -/
def CheapCopies {G σ : Type*} [Group G] (k : σ → G) (C : ℕ) : Prop :=
  ∀ m : ℕ, ∃ (a : (Fin m → Bool) → σ → G) (T : (Fin m → Bool) → G),
    (∀ i s, a i s * a i s = 1) ∧
    (∀ i j, i ≠ j → ∀ s t, Commute (a i s) (a j t)) ∧
    (∀ i s, k s * T i = T i * a i s) ∧
    (∀ i s, ∃ n, WordLE k n (a i s)) ∧
    ∀ s, WordLE k (C * (m + 1)) (((Finset.univ : Finset (Fin m → Bool)).toList.map fun i ↦ a i s).prod)

/-- **A spreading family** for one more element `g` over the elements `k s`. It lets an average over `2 ^ r` places absorb
what `g` does to a vector.

In detail: for every `r` there are elements `q i`, one for each binary word `i` of length `r`, such that
* `q i` is a word of length at most `C * (r + 1)` in `g` and the elements `k s`;
* `(q i)⁻¹ * g * q i` is such a short word in the elements `k s` alone;
* each `k s` either commutes with all `q i`, or it has a correction `τ i` at each place, of order at most two and again
  such a short word in the elements `k s`, with these properties: `τ i * k s` commutes with `q i`, while `τ i` commutes
  with `q j` and with `τ j` for all `j ≠ i`. So `k s` disturbs the place `i` only through `τ i`, and different places do
  not see each other. -/
def SpreadingFamily {G σ : Type*} [Group G] (g : G) (k : σ → G) (C : ℕ) : Prop :=
  ∀ r : ℕ, ∃ q : (Fin r → Bool) → G,
    (∀ i, WordLE (withExtra g k) (C * (r + 1)) (q i)) ∧
    (∀ i, WordLE k (C * (r + 1)) ((q i)⁻¹ * g * q i)) ∧
    ∀ s, (∀ i, Commute (k s) (q i)) ∨ ∃ τ : (Fin r → Bool) → G,
      (∀ i, τ i * τ i = 1) ∧ (∀ i, WordLE k (C * (r + 1)) (τ i)) ∧
      (∀ i, Commute (τ i * k s) (q i)) ∧
      ∀ i j, i ≠ j → Commute (τ i) (q j) ∧ Commute (τ i) (τ j)

-- END SHARED BLOCK

end BrinNvKazhdan
