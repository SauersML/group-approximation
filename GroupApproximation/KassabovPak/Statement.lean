import Mathlib

/-!
# Two conjectures of Kassabov and Pak on quotients by nonamenable normal subgroups

M. Kassabov and I. Pak, *Monotone parameters on Cayley graphs of finitely generated groups*,
https://arxiv.org/abs/2404.10870v2, p. 13 (Groups Geom. Dyn. 20 (2026), 1493-1521), verbatim:

> Conjecture 6.2. Let `G = ⟨S⟩`, let `N` be a finitely generated normal subgroup of `G`, and
> let `S′` be the projection of `S` onto `G/N`. Then `φ(G, S) < φ(G/N, S′)` if and only if `N`
> is nonamenable.

> Conjecture 6.5. Let `G = ⟨S⟩` and let `N` be a finitely generated normal subgroup of `G`.
> Suppose `N` is nonamenable, and let `S′` be the projection of `S` onto `G/N`. Then
> `σ(G, S) < σ(G/N, S′)`.

Here `φ` is the Cheeger constant and `σ` is the speed of the simple random walk.

**The answer is no, twice.** For a product of two free groups of rank two and a suitable
finite symmetric generating set the two numbers are *equal*, for `φ` and for `σ`.

**What stays open here.** Of Conjecture 6.2 only the "if" half is refuted. Nothing is said below
about amenable `N`, where the conjecture asks for equality.

**Nearest earlier result.** On the same page the authors say that the rate of exponential growth
is not strictly increasing, and point to the notion of growth tightness of R. Grigorchuk and
P. de la Harpe (1997, Section 2). The journal version (p. 1513) names the example, a product
`F_k × F_k` of two free groups: with the free generators of both factors, its balls grow at the
rate of one factor. The group below is the same one, with other generators.

## The direction of the inequality

Both conjectures are printed with `<`, and we read `>`. The same sign stands in the journal
version (pp. 1511-1512). The reasons, all from the same paper:

* p. 2: a parameter `f` is *decreasing* if `f(G/N, S′) ≥ f(G, S)` for all normal `N`, and
  *increasing* if this inequality is reversed, so if `f(G/N, S′) ≤ f(G, S)`. It is *strictly
  increasing* if the inequality is strict whenever `N` is nonamenable, and *sharply increasing*
  if it is strict if and only if `N` is nonamenable.
* Propositions 6.1 and 6.4: `φ` and `σ` are increasing parameters. So, for lists of generators,
  `φ(G, S) < φ(G/N, S′)` and `σ(G, S) < σ(G/N, S′)` never happen (`cheeger_proj_le` and
  `speed_proj_le` prove this in Lean).
* Just before Conjecture 6.2: "one can ask if `φ` is strictly increasing? Perhaps even sharply
  increasing? Unfortunately, this remains open". Conjecture 6.5 is called the "natural analogue
  of Lemma 1.8", and that lemma says `h(G, S) > h(G/N, S′)` for the entropy.

So we read the conjectures as follows: `φ` is sharply increasing and `σ` is strictly
increasing, for finitely generated `N`. These are `Conjecture62` and `Conjecture65` below. The
printed forms are `Conjecture62AsPrinted` and `Conjecture65AsPrinted`. Since the example gives
equality, it refutes all of them. (For lists the printed forms are false for a simpler reason
too: `φ` and `σ` never go up in a quotient.)

## Conventions of the paper

* Section 2: "all generating sets will be finite and symmetric", and `S = {s₁, …, s_k}` is an
  *ordered* generating set of size `k`. So a generating set is a list `s : Fin k → G`, and its
  projection `S′` is the list of the images, again of length `k`; the same element may stand in
  the list several times. This is the convention of the four conjectures above.
* A reader may prefer sets without repetition, so that `S′` is the set of the images. The four
  statements with `Set` in their names use this convention. They are refuted by the same
  examples.
* Other authors do not allow `1` as a generator. In both examples no element of `S` lies in `N`,
  so `1` is neither in `S` nor in `S′`, and this makes no difference.
-/

open Filter Topology

namespace KassabovPak

variable {G ι : Type*} [Group G]

/-- The finite list `s` of elements of `G` is symmetric, `S = S⁻¹` (inverses are counted with
the same multiplicity), and generates `G`. -/
structure IsSymmGen (s : ι → G) : Prop where
  symm : ∃ τ : Equiv.Perm ι, ∀ i, s (τ i) = (s i)⁻¹
  gen : Subgroup.closure (Set.range s) = ⊤

/-- The projection `S′` of the list `S` onto `G/N`. -/
def proj (N : Subgroup G) [N.Normal] (s : ι → G) : ι → G ⧸ N := fun i => (s i : G ⧸ N)

/-! ### The Cheeger constant -/

open scoped Classical in
/-- `|E(X, G ∖ X)|`: the number of edges `(x, x s_i)` of the Cayley graph with `x ∈ X` and
`x s_i ∉ X`. -/
noncomputable def edgeBoundary [Fintype ι] (s : ι → G) (X : Finset G) : ℕ :=
  ((X ×ˢ (Finset.univ : Finset ι)).filter fun p => p.1 * s p.2 ∉ X).card

/-- The Cheeger constant `φ(G, S) = inf |E(X, G ∖ X)| / (k |X|)`, where `k = |S|` and `X` runs
through the nonempty finite subsets of `G`. -/
noncomputable def cheeger [Fintype ι] (s : ι → G) : ℝ :=
  ⨅ X : {X : Finset G // X.Nonempty}, (edgeBoundary s X.1 : ℝ) / (Fintype.card ι * X.1.card)

/-! ### The speed of the simple random walk -/

/-- The distance `|g|` from `1` to `g` in the Cayley graph: the least `n` such that `g` is a
product of `n` generators. -/
noncomputable def wordLength (s : ι → G) (g : G) : ℕ :=
  sInf {n | ∃ l : List ι, l.length = n ∧ (l.map s).prod = g}

/-- The position `x_n = s_{w 1} s_{w 2} ⋯ s_{w n}` of the walk that starts at `1` and takes the
steps `w`. -/
def position (s : ι → G) {n : ℕ} (w : Fin n → ι) : G := ((List.ofFn w).map s).prod

/-- `𝔼 |x_n|` for the simple random walk: all `k ^ n` sequences of `n` steps are equally
likely. -/
noncomputable def meanLength [Fintype ι] (s : ι → G) (n : ℕ) : ℝ :=
  (∑ w : Fin n → ι, (wordLength s (position s w) : ℝ)) / (Fintype.card ι : ℝ) ^ n

/-- The speed `σ(G, S) = lim 𝔼 |x_n| / n`. The limit exists for every finite generating set,
see `tendsto_speed` in `Basic.lean`. -/
noncomputable def speed [Fintype ι] (s : ι → G) : ℝ :=
  limUnder atTop fun n : ℕ => meanLength s n / n

/-! ### Amenable groups -/

/-- A group is amenable if there is a finitely additive probability measure on all its subsets
that is invariant under left multiplication. -/
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∃ m : Set G → ℝ, (∀ A, 0 ≤ m A) ∧ m Set.univ = 1 ∧
    (∀ A B, Disjoint A B → m (A ∪ B) = m A + m B) ∧
    ∀ (g : G) (A : Set G), m ((fun x => g * x) '' A) = m A

/-! ### The conjectures, with the inequality as we read it -/

/-- Conjecture 6.2, as we read it: `φ(G, S) > φ(G/N, S′)` if and only if `N` is
nonamenable. -/
def Conjecture62 : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (s : Fin k → G), IsSymmGen s →
    ∀ (N : Subgroup G) [N.Normal], N.FG →
      (cheeger s > cheeger (proj N s) ↔ ¬ IsAmenable N)

/-- Conjecture 6.5, as we read it: `σ(G, S) > σ(G/N, S′)` if `N` is nonamenable. -/
def Conjecture65 : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (s : Fin k → G), IsSymmGen s →
    ∀ (N : Subgroup G) [N.Normal], N.FG → ¬ IsAmenable N →
      speed s > speed (proj N s)

/-! ### The conjectures, as they are printed -/

/-- Conjecture 6.2, word for word. -/
def Conjecture62AsPrinted : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (s : Fin k → G), IsSymmGen s →
    ∀ (N : Subgroup G) [N.Normal], N.FG →
      (cheeger s < cheeger (proj N s) ↔ ¬ IsAmenable N)

/-- Conjecture 6.5, word for word. -/
def Conjecture65AsPrinted : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (s : Fin k → G), IsSymmGen s →
    ∀ (N : Subgroup G) [N.Normal], N.FG → ¬ IsAmenable N →
      speed s < speed (proj N s)

/-! ### The same for sets without repetition -/

/-- The elements of a finite set, as a list without repetition. -/
def listOf (S : Finset G) : S → G := fun x => x

open scoped Classical in
/-- The projection of a finite set onto `G/N`, as a set: images that agree are counted once. -/
noncomputable def projSet (N : Subgroup G) [N.Normal] (S : Finset G) : Finset (G ⧸ N) :=
  S.image (QuotientGroup.mk : G → G ⧸ N)

/-- Conjecture 6.2, as we read it, for sets without repetition. -/
def Conjecture62Set : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G), IsSymmGen (listOf S) →
    ∀ (N : Subgroup G) [N.Normal], N.FG →
      (cheeger (listOf S) > cheeger (listOf (projSet N S)) ↔ ¬ IsAmenable N)

/-- Conjecture 6.5, as we read it, for sets without repetition. -/
def Conjecture65Set : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G), IsSymmGen (listOf S) →
    ∀ (N : Subgroup G) [N.Normal], N.FG → ¬ IsAmenable N →
      speed (listOf S) > speed (listOf (projSet N S))

/-- Conjecture 6.2, word for word, for sets without repetition. -/
def Conjecture62SetAsPrinted : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G), IsSymmGen (listOf S) →
    ∀ (N : Subgroup G) [N.Normal], N.FG →
      (cheeger (listOf S) < cheeger (listOf (projSet N S)) ↔ ¬ IsAmenable N)

/-- Conjecture 6.5, word for word, for sets without repetition. -/
def Conjecture65SetAsPrinted : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G), IsSymmGen (listOf S) →
    ∀ (N : Subgroup G) [N.Normal], N.FG → ¬ IsAmenable N →
      speed (listOf S) < speed (listOf (projSet N S))

/-! ### What will be proved

`Main.lean` proves the following two statements, and derives from them the negations of all
eight conjectures. -/

/-- A finite symmetric generating set `S` without repetition, and a finitely generated
nonamenable normal subgroup `N` that contains no element of `S`, such that `φ(G, S)` and
`φ(G/N, S′)` are both `1/2`, for both ways to count `S′`. -/
def CheegerExample : Prop :=
  ∃ (G : Type) (_ : Group G) (S : Finset G) (N : Subgroup G) (_ : N.Normal),
    IsSymmGen (listOf S) ∧ (∀ x ∈ S, x ∉ N) ∧ N.FG ∧ ¬ IsAmenable N ∧
      cheeger (listOf S) = 1 / 2 ∧ cheeger (proj N (listOf S)) = 1 / 2 ∧
        cheeger (listOf (projSet N S)) = 1 / 2

/-- The same for the speed. The limits exist and are `1/2`; nothing depends on the value that
`limUnder` takes where there is no limit. -/
def SpeedExample : Prop :=
  ∃ (G : Type) (_ : Group G) (S : Finset G) (N : Subgroup G) (_ : N.Normal),
    IsSymmGen (listOf S) ∧ (∀ x ∈ S, x ∉ N) ∧ N.FG ∧ ¬ IsAmenable N ∧
      Tendsto (fun n : ℕ => meanLength (listOf S) n / n) atTop (𝓝 (1 / 2)) ∧
        Tendsto (fun n : ℕ => meanLength (proj N (listOf S)) n / n) atTop (𝓝 (1 / 2)) ∧
          Tendsto (fun n : ℕ => meanLength (listOf (projSet N S)) n / n) atTop (𝓝 (1 / 2))

end KassabovPak
