import Mathlib

/-!
# Inverse limits of effective subshifts and factors of effective systems: the statement

**The printed question.** S. Barbieri, L. Poirier, *A remark on inverse limits of effective
subshifts*, https://arxiv.org/abs/2506.00183v2, Question 5.2, page 9, verbatim:

> Let G be a group with decidable word problem and decidable domino problem. Is every wEDS on G
> a topological factor of some EDS?

For all groups it was asked before in S. Barbieri, N. Carrasco-Vargas, C. Rojas, *Effective
dynamical systems beyond dimension zero and factors of SFTs*, https://arxiv.org/abs/2401.07973v2,
Question 8.12, page 38, verbatim:

> Is it true that any WEDS is the topological factor of some EDS?

**The answer.** For a group with decidable word problem it is yes if the group is finite and no
if it is infinite; the domino problem plays no role. Theorem A of the first paper gives the
answer no for groups with *undecidable* domino problem. The question above is about the groups
that are left, "such as `ℤ`"; the authors write (Section 2) that "to our current knowledge, the only
finitely generated groups known to have decidable domino problem are the virtually free groups". So
the infinite virtually free groups are the known groups for which the answer below is not in that
paper. We found no earlier answer for them. No human expert has reviewed this.

This file contains the definitions and the statement only, with the printed words beside them.
"[BP]" is the first paper, "[BCR]" the second one.
-/

namespace EffectiveDynamics

/-! ### Words, the word problem, the domino problem -/

/-- A word in `k` letters and their formal inverses. The pair `(i, true)` stands for the letter
`i`, and `(i, false)` for its inverse. -/
abbrev Word (k : ℕ) := List (Fin k × Bool)

/-- The element of `G` that a letter or the inverse of a letter stands for. -/
def letterValue {G : Type*} [Group G] {k : ℕ} (s : Fin k → G) (p : Fin k × Bool) : G :=
  if p.2 then s p.1 else (s p.1)⁻¹

/-- The element of `G` that a word represents. -/
def wordValue {G : Type*} [Group G] {k : ℕ} (s : Fin k → G) (w : Word k) : G :=
  (w.map (letterValue s)).prod

/-- **Decidable word problem.** [BP], Section 2: "For a finitely generated group `G` and a finite
set of generators `S ⊂ G`, the word problem is the language
`WP_S(G) = {w ∈ S* : w represents the identity in G}`. We say that a group has decidable word
problem if `WP_S(G)` is a decidable language." The property contains that `G` is finitely
generated. -/
def HasDecidableWordProblem (G : Type*) [Group G] : Prop :=
  ∃ (k : ℕ) (s : Fin k → G), Subgroup.closure (Set.range s) = ⊤ ∧
    ComputablePred fun w : Word k => wordValue s w = 1

/-- **Decidable domino problem.** [BP], Definition 2.3: "there is an algorithm which on input a
finite set of patterns `F` decides whether the subshift `X_F` is nonempty". The input is the
number `m` of colours and a finite list of patterns. A pattern is a finite list of pairs `(w, a)`,
which means "at the place `w` stands the colour `a`". -/
def HasDecidableDominoProblem (G : Type*) [Group G] : Prop :=
  ∃ (k : ℕ) (s : Fin k → G), Subgroup.closure (Set.range s) = ⊤ ∧
    ComputablePred fun q : ℕ × List (List (Word k × ℕ)) =>
      ∃ x : G → ℕ, (∀ g, x g < q.1) ∧
        ∀ p ∈ q.2, ∀ g, ¬ ∀ c ∈ p, x (g * wordValue s c.1) = c.2

/-! ### Effective dynamical systems -/

/-- **A computable metric space.** [BCR], Definition 3.1: "a triple `(X, d, S)`, where `(X, d)` is a
separable metric space and `S = {s_i : i ≥ 0}` a countable dense subset of `X`, such that there
exists an algorithm which, upon input `(i, j, n)`, outputs `r ∈ ℚ` such that
`|d(s_i, s_j) - r| ≤ 2^(-n)`." The rational number is given as a pair `(a, b)`, which stands for
`a / (b + 1)`. Negative numbers are not needed, because distances are not negative. -/
structure ComputableMetric (M : Type*) [MetricSpace M] where
  /-- the sequence `s_0, s_1, …` -/
  pt : ℕ → M
  dense : DenseRange pt
  /-- the algorithm -/
  approx : ℕ × ℕ × ℕ → ℕ × ℕ
  computable_approx : Computable approx
  abs_sub_le : ∀ i j n,
    |dist (pt i) (pt j) - ((approx (i, j, n)).1 : ℝ) / ((approx (i, j, n)).2 + 1)| ≤ (1 / 2) ^ n

/-- The number `(i, a, b)` of a basic ball: centre `s_i`, radius `(a + 1) / (b + 1)`. -/
abbrev BallIndex := ℕ × ℕ × ℕ

namespace ComputableMetric

variable {M : Type*} [MetricSpace M] (C : ComputableMetric M)

/-- "The balls centered on elements of `S` with rational radii are called basic balls." -/
def ball (b : BallIndex) : Set M :=
  Metric.ball (C.pt b.1) (((b.2.1 : ℝ) + 1) / ((b.2.2 : ℝ) + 1))

/-- **Recursively compact.** [BCR], Definition 3.7: "A compact set `K ⊂ X` is said to be
recursively compact if the inclusion `K ⊂ U_I`, where `I` is some finite subset of `ℕ`, is
semi-decidable." Here `U_I` is the union of the basic balls with numbers in `I`. -/
def IsRecursivelyCompact (K : Set M) : Prop :=
  IsCompact K ∧ REPred fun l : List BallIndex => K ⊆ ⋃ b ∈ l, C.ball b

/-- **Computable maps.** [BCR], Section 3.1: "For any `Y ⊂ X`, we say `f : Y → X'` is computable
if there exists an algorithm which, given as input some integer `m`, enumerates a set `I_m` such
that `f⁻¹(B'_m) = U_{I_m} ∩ Y`." Here `Y = K`, and the values lie in `K` too. -/
def IsComputableOn (K : Set M) (f : K → K) : Prop :=
  ∃ I : BallIndex × BallIndex → Prop, REPred I ∧
    ∀ (m : BallIndex) (x : K), (f x : M) ∈ C.ball m ↔ ∃ b, I (m, b) ∧ (x : M) ∈ C.ball b

end ComputableMetric

/-- **An effective dynamical system (EDS).** [BP], Section 1: "We say that an action of a finitely
generated group `G ↷ X` is an effective dynamical system (EDS), if it is topologically conjugate
to an action of `G` on a recursively compact subset of a computable metric space, in such a way
that every generator of `G` acts through computable maps." This is [BCR], Definition 3.25. The
space can have any dimension. (`M : Type` is no restriction, because a separable metric space has
at most as many points as the real line.) -/
def IsEDS (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X] : Prop :=
  ∃ (M : Type) (_ : MetricSpace M) (C : ComputableMetric M) (K : Set M) (φ : X ≃ₜ K)
    (S : Finset G), C.IsRecursivelyCompact K ∧ Subgroup.closure (S : Set G) = ⊤ ∧
      ∀ g ∈ S, C.IsComputableOn K fun y => φ (g • φ.symm y)

/-! ### Subshifts, inverse limits, factors -/

/-- **A subshift** with the colours `0, …, m - 1`: "a closed and `G`-invariant subset of `A^G`",
where `G` acts by `(g x)(h) = x(g⁻¹ h)`. -/
structure Subshift (G : Type*) [Group G] (m : ℕ) where
  /-- the set of configurations -/
  carrier : Set (G → Fin m)
  isClosed : IsClosed carrier
  shift_mem : ∀ g : G, ∀ x ∈ carrier, (fun h => x (g⁻¹ * h)) ∈ carrier

namespace Subshift

variable {G : Type*} [Group G] {m : ℕ}

/-- The shift action of `G` on a subshift, `(g x)(h) = x(g⁻¹ h)`. -/
instance (Y : Subshift G m) : MulAction G Y.carrier where
  smul g x := ⟨fun h => x.1 (g⁻¹ * h), Y.shift_mem g x.1 x.2⟩
  one_smul x := Subtype.ext <| funext fun h => by
    change x.1 (1⁻¹ * h) = x.1 h
    rw [inv_one, one_mul]
  mul_smul a b x := Subtype.ext <| funext fun h => by
    change x.1 ((a * b)⁻¹ * h) = x.1 (b⁻¹ * (a⁻¹ * h))
    rw [mul_inv_rev, mul_assoc]

/-- **An effective subshift.** [BP], Definition 2.7: "A subshift `X ⊂ A^G` is called effective
if the left shift action `G ↷ X` is an EDS." -/
def IsEffective (Y : Subshift G m) : Prop :=
  IsEDS G Y.carrier

end Subshift

/-- **A sequence of subshifts** `… → Y_2 → Y_1 → Y_0` with topological factor maps. -/
structure SubshiftTower (G : Type*) [Group G] where
  /-- the number of colours of `Y_n` -/
  colours : ℕ → ℕ
  /-- the subshift `Y_n` -/
  space : ∀ n, Subshift G (colours n)
  /-- the map `Y_{n+1} → Y_n` -/
  map : ∀ n, (space (n + 1)).carrier → (space n).carrier
  continuous_map : ∀ n, Continuous (map n)
  surjective_map : ∀ n, Function.Surjective (map n)
  map_smul : ∀ n (g : G) (x : (space (n + 1)).carrier), map n (g • x) = g • map n x

namespace SubshiftTower

variable {G : Type*} [Group G] (T : SubshiftTower G)

/-- **The inverse limit**, "`{(x_n) ∈ ∏ X_n : x_n = π_n(x_{n+1}) for every n}` endowed with the
pointwise action of `G`". -/
def limit : Set (∀ n, (T.space n).carrier) :=
  {x | ∀ n, T.map n (x (n + 1)) = x n}

/-- The pointwise action on the inverse limit. -/
instance : MulAction G T.limit where
  smul g x := ⟨fun n => g • x.1 n, fun n => by
    change T.map n (g • x.1 (n + 1)) = g • x.1 n
    rw [T.map_smul, x.2 n]⟩
  one_smul x := Subtype.ext <| funext fun n => one_smul G (x.1 n)
  mul_smul a b x := Subtype.ext <| funext fun n => mul_smul a b (x.1 n)

end SubshiftTower

/-- **A weakly effective dynamical system (wEDS)**: an action that is "topologically conjugate to
the inverse limit of a sequence of effective subshifts" ([BP], proof of Theorem 4.1; the same in
[BP], Proposition 2.11, and in [BCR], after Definition 8.4). The sequence is not asked to be
uniform: each `Y_n` has a program, but there need not be one program for all of them.

[BP] define a wEDS as an action on a zero-dimensional space that is conjugate to an inverse limit of
EDS. The form used here is the one of [BCR]. That both are equivalent is [BP], Proposition 2.11; it
is quoted here and not proved. The answer "no" does not depend on it, because an inverse limit of
effective subshifts is a wEDS in both senses. The answer "yes" for finite groups is proved here for
inverse limits of effective subshifts; for the definition of [BP] it needs Proposition 2.11. -/
def IsWEDS (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X] : Prop :=
  ∃ T : SubshiftTower G, (∀ n, (T.space n).IsEffective) ∧
    ∃ φ : X ≃ₜ T.limit, ∀ (g : G) (x : X), φ (g • x) = g • φ x

/-- **A topological factor map**: continuous, onto, and it respects the action. -/
structure IsFactorMap (G : Type*) [Group G] {U X : Type*} [TopologicalSpace U]
    [TopologicalSpace X] [MulAction G U] [MulAction G X] (f : U → X) : Prop where
  continuous : Continuous f
  surjective : Function.Surjective f
  map_smul : ∀ (g : G) (u : U), f (g • u) = g • f u

/-- The sentence of Question 5.2 for one group `G`: "every wEDS on `G` is a topological factor of
some EDS". -/
def EveryWEDSIsFactorOfEDS (G : Type) [Group G] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [MulAction G X], IsWEDS G X →
    ∃ (U : Type) (_ : TopologicalSpace U) (_ : MulAction G U), IsEDS G U ∧
      ∃ f : U → X, IsFactorMap G f

/-!
### The theorems

They are proved in `Main.lean`. The answer to the printed question, with both printed hypotheses:

    theorem question_5_2 (G : Type) [Group G] (hG : HasDecidableWordProblem G)
        (_hD : HasDecidableDominoProblem G) : EveryWEDSIsFactorOfEDS G ↔ Finite G

The literal answer; the group of integers is a counterexample (`Integers.lean`):

    theorem question_5_2_no : ¬ ∀ (G : Type) [Group G], HasDecidableWordProblem G →
        HasDecidableDominoProblem G → EveryWEDSIsFactorOfEDS G

The hypothesis on the domino problem is not used in the first theorem:

    theorem everyWEDSIsFactorOfEDS_iff_finite (G : Type) [Group G]
        (hG : HasDecidableWordProblem G) : EveryWEDSIsFactorOfEDS G ↔ Finite G

The example behind "no". Its inverse limit is not empty, so it is not excluded for a trivial reason:

    theorem exists_tower_not_factor (G : Type) [Group G] [Infinite G]
        (hG : HasDecidableWordProblem G) :
        ∃ T : SubshiftTower G, (∀ n, (T.space n).IsEffective) ∧ Nonempty T.limit ∧
          ∀ (U : Type) [TopologicalSpace U] [MulAction G U], IsEDS G U →
            ∀ f : U → T.limit, ¬ IsFactorMap G f
-/

end EffectiveDynamics
