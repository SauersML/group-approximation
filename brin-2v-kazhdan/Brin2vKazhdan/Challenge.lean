/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Pi

/-!
# A criterion for property (T), and the Brin–Thompson group `2V`

R. Sauer and E. Schesler, with an appendix by F. Fournier-Facio, *Higher Brin–Thompson groups are
Kazhdan*, arXiv:2610.09524v2 (10 October 2026), Section 1, Question 1.3, verbatim:

> **Question 1.3.** Does the Brin–Thompson group 2V have property (T)?

Their Theorem 1.1 says that `nV` has property (T) for all sufficiently large `n`; it gives no bound for `n`,
so it does not decide the case `n = 2`. The second theorem below, `hasPropertyT_brinTwoV`, answers the question: **yes**.

The first theorem, `hasPropertyT_of_cheapCopies`, is the criterion behind the answer. It is about any group and can be used
for others. Its two hypotheses are about words in the generators only; no representation occurs in them. The proof of the
second theorem consists of checking them for `2V`. Both are proved in `Brin2vKazhdan/Solution.lean`.

## Vocabulary

Groups, subgroups, permutations, complex Hilbert spaces and surjective linear isometries (`E ≃ₗᵢ[ℂ] E`, the
unitary operators) are Mathlib's. The rest is defined in the shared block. The nine short lemmas in it stand there only
because Lean wants a proof that the elements of `2V` form a subgroup before `brinTwoV` can be written down; nothing in
them has to be trusted.

* `brinTwoV` is the group `2V` of M. G. Brin, *Higher dimensional Thompson groups*, Geom. Dedicata 108 (2004)
  163–192 (arXiv:math/0406046), Sections 2.1–2.4, in the notation of Sauer and Schesler, Section 5.1: "The
  Brin–Thompson group nV is the group of homeomorphisms of ℭⁿ that are locally given by the coordinate-wise
  action of elements of Vⁿ, where V is Thompson's group with its standard action on" the Cantor set `ℭ`. For
  `n = 2` this says: near every point the map is one prefix replacement `(p u, q v) ↦ (a u, b v)`, where `p`,
  `q`, `a`, `b` are finite binary words and `u`, `v` are the infinite tails (`IsLocalReplacement`).
* `HasPropertyT` is Kazhdan's property (T) in the form of a Kazhdan pair: B. Bekka, P. de la Harpe and
  A. Valette, *Kazhdan's Property (T)*, Cambridge University Press (2008), Definitions 1.1.1 and 1.1.3.
* `CheapCopies` and `SpreadingFamily` are the hypotheses of the criterion. They are ours. For finitely many elements `k s`
  the first says that one `k s` can be run in `2 ^ m` places at once by a word of length linear in `m`. The second says how
  one more generator `g` can be averaged away. Each text at the definition goes through the conditions one by one.

## Scope, mismatches and limitations

* Brin defines `2V` by pairs of numbered patterns, that is, partitions of the square obtained by repeated
  halving. Sauer and Schesler also describe it by arbitrary finite partitions into dyadic rectangles, each
  mapped by one prefix replacement onto a dyadic rectangle. In dimension two every such partition is a pattern.
  All of this gives the group defined here: a finite partition yields the local condition at once, and in the
  other direction the square is compact, so finitely many rectangles suffice, and they can be refined to a
  grid of `2^N` by `2^N` cells. The equivalence of the local condition with a table on such a grid is proved in
  `Brin2vKazhdan/ModelTests.lean`; the comparison with patterns and arbitrary partitions is the argument given here.
* The elements are taken as permutations of the square, not as homeomorphisms. Nothing changes: a
  permutation that is locally a prefix replacement is continuous, and so is its inverse.
* The groups carry the discrete topology, as is implicit in the question. Its compact subsets are the finite ones, so the
  Kazhdan set in `HasPropertyT` is a `Finset`, and every homomorphism to the unitary group is continuous.
* The Hilbert spaces in `IsKazhdanPair` range over `Type` and need not be separable. Nothing is lost by the
  universe: the closed span of the orbit of an almost invariant vector is an invariant subspace, and for a
  group in `Type` it is isometric to a Hilbert space in `Type`.
* The book calls a vector `ξ` `(Q, ε)`-invariant when the supremum of `‖π(x)ξ − ξ‖` over `x ∈ Q` is less than
  `ε‖ξ‖`. Here `ξ` is a unit vector and the strict bound is asked for each `x ∈ Q`; by scaling, and since `Q` is
  finite, this is the same.
* A Kazhdan pair is shown to exist; no explicit pair is given. The second theorem is about `n = 2` only.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml` for how it was made.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `Brin2vKazhdan/Challenge.lean` and `Brin2vKazhdan/Defs.lean`)

set_option autoImplicit false

namespace Brin2vKazhdan

/-! ### The group `2V` -/

/-- A tape: an infinite binary sequence, that is, a point of the Cantor set `{0,1}^ℕ`. -/
abbrev Tape := ℕ → Bool

/-- A point of the square `{0,1}^ℕ × {0,1}^ℕ` of the Cantor set. -/
abbrev Square := Tape × Tape

/-- The infinite sequence `w x`: first the letters of the finite word `w`, then the sequence `x`. -/
def prepend (w : List Bool) (x : Tape) : Tape := fun n ↦
  if h : n < w.length then w[n] else x (n - w.length)

/-- `f` replaces the prefixes `p` and `q` by `a` and `b`: it sends `(p u, q v)` to `(a u, b v)`,
whatever the infinite tails `u` and `v` are. Thus `f` maps the dyadic rectangle with address `(p, q)`
onto the one with address `(a, b)` by the prefix replacement from `(p, q)` to `(a, b)`. -/
def ReplacesPrefixes (f : Equiv.Perm Square) (p q a b : List Bool) : Prop :=
  ∀ u v : Tape, f (prepend p u, prepend q v) = (prepend a u, prepend b v)

/-- Every point `x` of the square lies in some dyadic rectangle on which `f` is a prefix replacement.
By compactness finitely many of these rectangles cover the square. -/
def IsLocalReplacement (f : Equiv.Perm Square) : Prop :=
  ∀ x : Square, ∃ (p q a b : List Bool) (u v : Tape),
    x = (prepend p u, prepend q v) ∧ ReplacesPrefixes f p q a b

theorem prepend_of_lt (w : List Bool) (x : Tape) {n : ℕ} (hn : n < w.length) :
    prepend w x n = w[n] := by
  rw [prepend, dite_eq_left hn]

theorem prepend_of_not_lt (w : List Bool) (x : Tape) {n : ℕ} (hn : ¬ n < w.length) :
    prepend w x n = x (n - w.length) := by
  rw [prepend, dite_eq_right hn]

theorem prepend_nil (x : Tape) : prepend [] x = x := by
  funext n
  exact prepend_of_not_lt [] x (Nat.not_lt_zero n)

theorem prepend_append (a b : List Bool) (x : Tape) :
    prepend (a ++ b) x = prepend a (prepend b x) := by
  funext n
  have hl : (a ++ b).length = a.length + b.length := List.length_append
  by_cases hn : n < a.length
  · have h1 : n < (a ++ b).length := by
      rw [hl]
      exact Nat.lt_of_lt_of_le hn (Nat.le_add_right _ _)
    rw [prepend_of_lt _ _ h1, prepend_of_lt _ _ hn]
    exact List.getElem_append_left hn
  · have h0 : a.length ≤ n := Nat.not_lt.mp hn
    rw [prepend_of_not_lt _ _ hn]
    by_cases hm : n - a.length < b.length
    · have h1 : n < (a ++ b).length := by
        have h2 := Nat.add_lt_add_left hm a.length
        rw [Nat.add_sub_of_le h0, ← hl] at h2
        exact h2
      rw [prepend_of_lt _ _ h1, prepend_of_lt _ _ hm]
      exact List.getElem_append_right h0
    · have h1 : ¬ n < (a ++ b).length := by
        have h2 := Nat.add_le_add_left (Nat.not_lt.mp hm) a.length
        rw [Nat.add_sub_of_le h0, ← hl] at h2
        exact Nat.not_lt.mpr h2
      rw [prepend_of_not_lt _ _ h1, prepend_of_not_lt _ _ hm, hl, Nat.sub_add_eq]

/-- If one sequence begins with `c` and with the longer word `w`, then `w` begins with `c`. -/
theorem prefix_of_prepend_eq {c w : List Bool} {x y : Tape} (h : prepend c x = prepend w y)
    (hl : c.length ≤ w.length) : c <+: w := by
  refine List.prefix_iff_getElem.mpr ⟨hl, fun n hn ↦ ?_⟩
  have hc := congrFun h n
  rwa [prepend_of_lt _ _ hn, prepend_of_lt _ _ (lt_of_lt_of_le hn hl)] at hc

/-- Every sequence splits into its first `n` letters and a tail. -/
theorem exists_prepend (n : ℕ) (x : Tape) :
    ∃ (w : List Bool) (y : Tape), w.length = n ∧ x = prepend w y := by
  have hl : (List.ofFn fun i : Fin n ↦ x i).length = n := List.length_ofFn
  refine ⟨List.ofFn fun i : Fin n ↦ x i, fun k ↦ x (k + n), hl, funext fun k ↦ ?_⟩
  by_cases hk : k < (List.ofFn fun i : Fin n ↦ x i).length
  · rw [prepend_of_lt _ _ hk, List.getElem_ofFn]
  · have hkn : n ≤ k := by
      rw [hl] at hk
      exact Nat.not_lt.mp hk
    rw [prepend_of_not_lt _ _ hk]
    show x k = x (k - (List.ofFn fun i : Fin n ↦ x i).length + n)
    rw [hl, Nat.sub_add_cancel hkn]

theorem IsLocalReplacement.mul {f g : Equiv.Perm Square} (hf : IsLocalReplacement f)
    (hg : IsLocalReplacement g) : IsLocalReplacement (f * g) := by
  intro x
  obtain ⟨p, q, a, b, u, v, rfl, hg'⟩ := hg x
  obtain ⟨c, d, c', d', u', v', hy, hf'⟩ := hf (g (prepend p u, prepend q v))
  obtain ⟨s, u, hs, rfl⟩ := exists_prepend c.length u
  obtain ⟨t, v, ht, rfl⟩ := exists_prepend d.length v
  rw [hg' _ _, ← prepend_append a s u, ← prepend_append b t v] at hy
  obtain ⟨h1, h2⟩ := Prod.mk.inj hy
  obtain ⟨k, hk⟩ := prefix_of_prepend_eq h1.symm (by
    rw [List.length_append, hs]; exact Nat.le_add_left _ _)
  obtain ⟨l, hl⟩ := prefix_of_prepend_eq h2.symm (by
    rw [List.length_append, ht]; exact Nat.le_add_left _ _)
  refine ⟨p ++ s, q ++ t, c' ++ k, d' ++ l, u, v, ?_, fun y z ↦ ?_⟩
  · rw [prepend_append, prepend_append]
  · rw [Equiv.Perm.mul_apply, prepend_append p s y, prepend_append q t z, hg' _ _,
      ← prepend_append a s y, ← prepend_append b t z, ← hk, ← hl, prepend_append c k y,
      prepend_append d l z, hf' _ _, ← prepend_append c' k y, ← prepend_append d' l z]

theorem IsLocalReplacement.inv {f : Equiv.Perm Square} (hf : IsLocalReplacement f) :
    IsLocalReplacement f⁻¹ := by
  intro y
  obtain ⟨p, q, a, b, u, v, hx, hf'⟩ := hf (f⁻¹ y)
  refine ⟨a, b, p, q, u, v, ?_, fun s t ↦ ?_⟩
  · rw [← hf' u v, ← hx]
    exact (f.apply_symm_apply y).symm
  · rw [← hf' s t]
    exact f.symm_apply_apply _

theorem isLocalReplacement_one : IsLocalReplacement 1 := fun x ↦
  ⟨[], [], [], [], x.1, x.2, Prod.ext (prepend_nil x.1).symm (prepend_nil x.2).symm, fun _ _ ↦ rfl⟩

/-- **The Brin–Thompson group `2V`**: the permutations of the square of the Cantor set that are locally
prefix replacements on both tapes, with composition. -/
def brinTwoV : Subgroup (Equiv.Perm Square) where
  carrier := {f | IsLocalReplacement f}
  mul_mem' := by
    intro f g hf hg
    exact IsLocalReplacement.mul (f := f) (g := g) hf hg
  one_mem' := isLocalReplacement_one
  inv_mem' := by
    intro f hf
    exact IsLocalReplacement.inv (f := f) hf

/-! ### Property (T) -/

/-- A Kazhdan pair `(Q, ε)` for a discrete group `G` (Bekka–de la Harpe–Valette, *Kazhdan's Property (T)*,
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

/-! ### The vocabulary of the criterion -/

/-- `g` is a word of length at most `n` in the family `gen`: a product of at most `n` of the elements `gen i`, in any
order and with repetitions, but without inverses. (The elements `k s` below are their own inverses.) -/
def WordLE {ι G : Type*} [Monoid G] (gen : ι → G) (n : ℕ) (g : G) : Prop :=
  ∃ w : List ι, w.length ≤ n ∧ (w.map gen).prod = g

/-- The family `k` with one more member `g`, which gets the label `none`. -/
def withExtra {G σ : Type*} (g : G) (k : σ → G) : Option σ → G := fun o ↦ o.elim g k

/-- **Cheap copies.** All `k s` can be copied to `2 ^ m` places, and running one `k s` in all places at once costs only
about `m` letters, not `2 ^ m`.

In detail: for every `m` there are elements `a i s`, "the copy of `k s` at the address `i`", for each binary word `i` of
length `m` and each `s`, and elements `T i`, such that
* every copy is an involution;
* copies at different addresses commute;
* `T i` carries the copies at the address `i` to the originals: `k s = T i * a i s * (T i)⁻¹`, for all `s` at once;
* every copy is a word in the elements `k`, of whatever length;
* for each `s` the product of the `2 ^ m` copies of `k s` is a word of length at most `C * (m + 1)` in the elements `k`.
  (The order of the factors does not matter, because the copies commute.)

It follows that every `k s` is an involution. -/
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
* each `k s` either commutes with all `q i`, or it has a correction `τ i` at each place: an involution, again a short word
  in the elements `k s`, such that `τ i * k s` commutes with `q i`, while `τ i` commutes with `q j` and with `τ j` for all
  `j ≠ i`. So `k s` disturbs the place `i` only through `τ i`, and different places do not see each other. -/
def SpreadingFamily {G σ : Type*} [Group G] (g : G) (k : σ → G) (C : ℕ) : Prop :=
  ∀ r : ℕ, ∃ q : (Fin r → Bool) → G,
    (∀ i, WordLE (withExtra g k) (C * (r + 1)) (q i)) ∧
    (∀ i, WordLE k (C * (r + 1)) ((q i)⁻¹ * g * q i)) ∧
    ∀ s, (∀ i, Commute (k s) (q i)) ∨ ∃ τ : (Fin r → Bool) → G,
      (∀ i, τ i * τ i = 1) ∧ (∀ i, WordLE k (C * (r + 1)) (τ i)) ∧
      (∀ i, Commute (τ i * k s) (q i)) ∧
      ∀ i j, i ≠ j → Commute (τ i) (q j) ∧ Commute (τ i) (τ j)

-- END SHARED BLOCK

/-- **A criterion for property (T).** Let a group be generated by finitely many elements `k s` and one more element `g`. If
the elements `k s` have cheap copies and `g` has a spreading family over them, then the group has property (T). -/
theorem hasPropertyT_of_cheapCopies {G : Type} [Group G] {σ : Type*} [Finite σ] [Nonempty σ] {g : G} {k : σ → G}
    {C C' : ℕ} (hk : CheapCopies k C) (hg : SpreadingFamily g k C')
    (hgen : Subgroup.closure (insert g (Set.range k)) = ⊤) : HasPropertyT G := by
  sorry

/-- **Question 1.3 of Sauer and Schesler has a positive answer**: the Brin–Thompson group `2V` has Kazhdan's
property (T). -/
theorem hasPropertyT_brinTwoV : HasPropertyT brinTwoV := by
  sorry

end Brin2vKazhdan
