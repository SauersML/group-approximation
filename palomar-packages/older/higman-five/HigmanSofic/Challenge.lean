/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Cyclic amalgams of `BS(1,m)`, `m ≥ 2`, of length at least five are sofic

M. Kassabov, V. Kuperberg and T. Riley, *Soficity and variations on Higman's
group*, J. Comb. Algebra 3 (2019), no. 1, 41–70, arXiv:1712.07191v1,
Section 6.3, page 21 of the arXiv PDF, verbatim:

> We do not know whether Hig_k(BS(1,m)) is sofic for k ≥ 4.

The introduction (page 4) says it too: "where soficity of Hig_k(G,φ) remains
unknown for m ≥ 2".

The theorem below is a partial answer to this open point, which the authors state
as a remark and not as a numbered problem: for every `k ≥ 5` and every `m ≥ 2` the
groups are sofic. The case `k = 4`, the length of Higman's own group, stays open.

## Why these groups

In 2019, when no non-sofic group was known, the source called Higman's group
(`k = 4`, `m = 2`) a candidate, because it contains a free group and has no
nontrivial finite quotients. Non-sofic groups have been constructed since (OpenAI,
"Nonsofic groups exist", August 2026; H. Sandhu and A. Thom, arXiv:2610.24836v1).
For Higman's group the question is still open (S. P. Fisher, G. Gardam and
P. Sánchez-Peralta, arXiv:2611.34571v1, introduction). Higman's groups with `k ≥ 5` generators (`m = 2`) have no
nontrivial finite quotients either (I. Soroko and N. Vaskou, arXiv:2604.27526v2,
Section 1). The source splits the groups with `k ≥ 4` as amalgams over a free
group of rank two. That subgroup is not amenable, so the theorem that amalgams of
sofic groups over amenable subgroups are sofic does not apply to this splitting.
The statement for `k ≥ 5` is of interest as it stands: for `m ≥ 2` it settles every
length in the quoted sentence except the shortest, for groups that are not amenable
and, for `m = 2`, not residually finite.

## Vocabulary

* In the source `x^y = y⁻¹ x y`, Section 6.3 has `BS(1,m) = ⟨a, b | a^b = a^m⟩`,
  and `φ : ⟨b⟩ → ⟨a⟩` sends `b` to `a`.
* The source's `Hig_k(G, φ) = ⟨G, t | t^k = 1, b^t = φ(b)⟩` is
  `RotationGroup k m`: generators `a, b, t`, relations `b⁻¹ a b = a^m`,
  `t^k = 1`, `t⁻¹ b t = a`.
* `CyclicGroup k m` is the source's cyclic amalgam (`Hig_k` with a bar), in the
  convention `b^a = b^m` of its Section 1: generators `a_i` for `i` modulo `k`,
  relations `a_i⁻¹ a_(i+1) a_i = a_(i+1)^m`. For `m = 2` these are Higman's
  groups. (The convention `a^b = a^m` gives the same group with `i` replaced by
  `-i`.) It is a subgroup of index `k` in `RotationGroup k m`.
* `IsSofic` is condition (2) of Proposition 2.2 of the source: a map from the
  group to the permutations of a finite set that is multiplicative on `S` up to
  `δ` and moves more than the proportion `1 - δ` of the points for every
  nontrivial element of `S`.

## Scope, mismatches and limitations

* The source asks for almost multiplicativity only when `g`, `h` and `g * h` lie
  in `S`; here it is asked for all `g`, `h` in `S`. This is formally stronger,
  and it is equivalent after enlarging `S`.
* The case `k = 4` is not decided here, and `m ≤ -2` is not treated. For
  `1 ≤ k ≤ 3` and `m ≥ 2` both groups are finite (Section 6.3 of the source).
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and
  `formalization.yaml` for how it was made.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `HigmanSofic/Challenge.lean` and `HigmanSofic/Solution.lean`)

set_option autoImplicit false

namespace HigmanSofic

/-- The normalized Hamming distance of two permutations of an `n`-element set:
the proportion of points at which they differ. -/
noncomputable def hammingDistance {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun x => σ x ≠ τ x).card : ℝ) / n

/-- A group is sofic if every finite subset has arbitrarily good approximations
by permutations of finite nonempty sets. -/
def IsSofic (G : Type) [Group G] : Prop :=
  ∀ (S : Finset G) (δ : ℝ), 0 < δ →
    ∃ (n : ℕ) (ψ : G → Equiv.Perm (Fin n)), 0 < n ∧
      (∀ g ∈ S, ∀ h ∈ S, hammingDistance (ψ g * ψ h) (ψ (g * h)) < δ) ∧
      ∀ g ∈ S, g ≠ 1 → 1 - δ < hammingDistance (ψ g) 1

/-- The relators `a_i⁻¹ a_(i+1) a_i a_(i+1)^(-m)`, with `i` modulo `k`. -/
def cyclicRelators (k m : ℕ) : Set (FreeGroup (ZMod k)) :=
  Set.range fun i : ZMod k =>
    (FreeGroup.of i)⁻¹ * FreeGroup.of (i + 1) * FreeGroup.of i *
      (FreeGroup.of (i + 1) ^ m)⁻¹

/-- `⟨ a_i (i mod k) | a_i⁻¹ a_(i+1) a_i = a_(i+1)^m ⟩`. -/
abbrev CyclicGroup (k m : ℕ) : Type :=
  PresentedGroup (cyclicRelators k m)

/-- Names for the three generators of `Hig_k(BS(1,m), φ)`. -/
inductive Gen
  | a
  | b
  | t

/-- The relators of `⟨ a, b, t | b⁻¹ a b = a^m, t^k = 1, t⁻¹ b t = a ⟩`. -/
def rotationRelators (k m : ℕ) : Set (FreeGroup Gen) :=
  {(FreeGroup.of Gen.b)⁻¹ * FreeGroup.of Gen.a * FreeGroup.of Gen.b * (FreeGroup.of Gen.a ^ m)⁻¹,
    FreeGroup.of Gen.t ^ k,
    (FreeGroup.of Gen.t)⁻¹ * FreeGroup.of Gen.b * FreeGroup.of Gen.t * (FreeGroup.of Gen.a)⁻¹}

/-- `Hig_k(BS(1,m), φ) = ⟨ a, b, t | b⁻¹ a b = a^m, t^k = 1, t⁻¹ b t = a ⟩`. -/
abbrev RotationGroup (k m : ℕ) : Type :=
  PresentedGroup (rotationRelators k m)

-- END SHARED BLOCK

/-- For all `k ≥ 5` and `m ≥ 2` the group `Hig_k(BS(1,m), φ)` of Kassabov,
Kuperberg and Riley is sofic, and so is the cyclic amalgam
`⟨ a_i (i mod k) | a_i⁻¹ a_(i+1) a_i = a_(i+1)^m ⟩`. -/
theorem main_result (k m : ℕ) (hk : 5 ≤ k) (hm : 2 ≤ m) :
    IsSofic (RotationGroup k m) ∧ IsSofic (CyclicGroup k m) := by
  sorry

end HigmanSofic
