import Mathlib

/-!
# Every number above 0 and up to 1 is the spectral radius of a group: the printed problem

M. Kassabov and I. Pak, *Monotone parameters on Cayley graphs of finitely generated groups*,
https://arxiv.org/abs/2404.10870v2 (Groups Geom. Dyn. 20 (2026), 1493-1521). Page 15, Section 7.4,
verbatim:

> As in the introduction, let `X_{ρ,k} ⊂ (0,1]` denote the set of spectral radii of marked groups
> with `k` generators, and let `X_ρ := ∪ X_{ρ,k}`.
>
> Open Problem 7.1. We have: `X_ρ = (0,1]`.
>
> Between ourselves, we disagree whether one should believe or disbelieve this claim. While our
> results seem to suggest a positive answer, they give no intuition whether `X_ρ` is closed or
> dense.

Page 2, Section 1.3, verbatim:

> The spectral radius `ρ(G,S)` is defined as: `ρ(G,S) := limsup_{n → ∞} (1/|S|) c(n)^{1/n}`, where
> the cogrowth sequence `{c(n) = c(G,S;n)}` is the number of words in the alphabet `S` which are
> equal to the identity `e` in `G`. [...] Notably, it is open whether every `α ∈ (0,1]` is a
> spectral radius of some finitely generated group, cf. [BLM23, Question 4.2].

**The answer is yes.**

## Conventions of the paper

* Section 2.1: "Throughout the paper, all generating sets will be finite and symmetric:
  `S = S⁻¹`." Section 2.2: "Whenever we mention a group `G`, we mean a pair `(G,S)` where
  `S = {s₁, …, s_k}` is a ordered symmetric generating set of `G` of size `k`. [...] We call these
  marked groups". Section 2.2 adds that marked groups can be thought of as epimorphisms `F_k ↠ G`, and
  Section 3.3 uses the trivial group in this way. So an element may stand in the list several times, and
  `1` may be a generator. `openProblem71` uses this convention: a generating set is a list
  `s : Fin k → G`, and `|S|` is its length `k`. A reader may prefer sets without repetition and without
  `1`; `exists_spectralRadius_eq` gives such a set for every number, so the answer is the same in both
  readings.
* We ask for at least one generator. (With the empty list, the trivial group would get the number
  `0`, which the paper excludes by writing `X_{ρ,k} ⊂ (0,1]`.)
* A group with a finite generating set is countable, so it is no restriction that `G` runs through
  the groups in the lowest universe `Type`.

## A fixed number of generators, and the question of Bell, Liu and Mishna

The proof gives an interval of spectral radii for every number `k ≥ 465920` of generators, again for sets
without repetition and without `1` (`exists_interval_card`). It also shows that no number from some `y₀`
on is an example for the question [BLM23, Question 4.2] cited above: J. Bell, H. Liu, M. Mishna, *Cogrowth
series for free products of finite groups*, https://arxiv.org/abs/2110.00089, page 17, verbatim:

> Question 4.2. Does there exist `α ∈ [2√2, ∞)` that cannot be realized as `1/ρ_{G,S}` for some
> finitely generated group `G` and finite symmetric generating set `S`?

There `ρ_{G,S}` is the radius of convergence of `∑ c(n) zⁿ`, so `1/ρ_{G,S} = limsup c(n)^{1/n}`, which
is `|S| ρ(G,S)` in the notation used here. `exists_card_mul_spectralRadius_eq` says that every number
from some `y₀` on is realized. It says nothing about the numbers between `2√2` and `y₀`.
-/

open Filter

namespace SpectralRadii

variable {G ι : Type*} [Group G]

/-- The finite list `s` of elements of `G` is symmetric, `S = S⁻¹` (inverses are counted with
the same multiplicity), and generates `G`. -/
structure IsSymmGen (s : ι → G) : Prop where
  symm : ∃ τ : Equiv.Perm ι, ∀ i, s (τ i) = (s i)⁻¹
  gen : Subgroup.closure (Set.range s) = ⊤

open scoped Classical in
/-- The cogrowth sequence `c(n)`: the number of words `w` of length `n` in the alphabet `S` whose
product `s_{w 1} s_{w 2} ⋯ s_{w n}` is `1`. -/
noncomputable def cogrowth [Fintype ι] (s : ι → G) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin n → ι => (List.ofFn fun j => s (w j)).prod = 1).card

/-- The spectral radius `ρ(G,S) = limsup (1/|S|) c(n)^{1/n}`. (The terms lie between `0` and `1`,
so the upper limit in `ℝ` is the usual one.) -/
noncomputable def spectralRadius [Fintype ι] (s : ι → G) : ℝ :=
  limsup (fun n : ℕ => 1 / (Fintype.card ι : ℝ) * (cogrowth s n : ℝ) ^ (1 / (n : ℝ))) atTop

/-- `X_{ρ,k}`: the set of spectral radii of groups with a symmetric list of `k` generators. -/
def XRhoK (k : ℕ) : Set ℝ :=
  {r | ∃ (G : Type) (_ : Group G) (s : Fin k → G), IsSymmGen s ∧ spectralRadius s = r}

/-- `X_ρ`: the union of the sets `X_{ρ,k}` for `k ≥ 1`. -/
def XRho : Set ℝ := {r | ∃ k : ℕ, 1 ≤ k ∧ r ∈ XRhoK k}

end SpectralRadii
