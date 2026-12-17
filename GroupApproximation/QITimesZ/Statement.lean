import Mathlib

/-!
# A finitely generated group quasi-isometric to its product with the integers: the statement

M. Bestvina, *Questions in Geometric Group Theory* (version of July 2004), Question 11.6, attributed
there to M. Bridson: "Is `G × Z` quasi-isometric to `G` for `G` = Thompson's group? Any f.g. group?"

We read the second part as: is there any finitely generated group `G` that is quasi-isometric to
`G × ℤ`?  Read as "for every finitely generated group", the answer is no, already for the trivial
group.  The answer to our reading is yes (`Main.lean`).  Nothing is said about the first part, on
Thompson's group (usually `F`).

This file fixes the words and states the theorem.  It proves nothing.

* `wordLength S g` is the length of a shortest word in the elements of `S` and their inverses with
  value `g`, and `wordDist S g h = wordLength S (g⁻¹ h)` is the word metric.
* `IsQuasiIsometry` is the usual definition: distances are kept up to a factor and a constant, and
  every point of the target is near the image.
* `QuasiIsometric G H`: for word metrics of finite generating sets there is a quasi-isometry.  It
  does not matter which finite generating sets one takes, because two word metrics of one group
  differ at most by a constant factor.
* `BridsonQuestion` is the question, in our reading.
* `StrongAnswer` says more: for *all* finite generating sets there is a *bijection* that changes
  distances at most by a constant factor.
-/

namespace QITimesZ

/-- The length of a shortest word in the elements of `S` and their inverses with value `g`.  If
there is no such word, the value is `0`; this does not happen if `S` generates the group. -/
noncomputable def wordLength {G : Type*} [Group G] (S : Set G) (g : G) : ℕ :=
  sInf {n | ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g ∧ w.length = n}

/-- The word metric of `S`.  It is invariant under multiplication from the left. -/
noncomputable def wordDist {G : Type*} [Group G] (S : Set G) (g h : G) : ℕ :=
  wordLength S (g⁻¹ * h)

/-- A map that keeps distances up to a factor `A` and a constant `B`, such that every point of the
target is at distance at most `B` from the image. -/
def IsQuasiIsometry {X Y : Type*} (dX : X → X → ℕ) (dY : Y → Y → ℕ) (f : X → Y) : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧
    (∀ x x', (dX x x' : ℝ) / A - B ≤ dY (f x) (f x') ∧ (dY (f x) (f x') : ℝ) ≤ A * dX x x' + B) ∧
      ∀ y, ∃ x, (dY (f x) y : ℝ) ≤ B

/-- Two groups are quasi-isometric: there is a quasi-isometry for the word metrics of finite
generating sets. -/
def QuasiIsometric (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (S : Finset G) (T : Finset H), Subgroup.closure (S : Set G) = ⊤ ∧
    Subgroup.closure (T : Set H) = ⊤ ∧
      ∃ f : G → H, IsQuasiIsometry (wordDist (S : Set G)) (wordDist (T : Set H)) f

/-- **Bridson's question**, second part, in our reading: is some finitely generated group
quasi-isometric to its product with the integers? -/
def BridsonQuestion : Prop :=
  ∃ (G : Type) (_ : Group G), Group.FG G ∧ QuasiIsometric G (G × Multiplicative ℤ)

/-- The strong form of the answer: for every choice of finite generating sets there is a bijection
that changes distances at most by a constant factor, in both directions. -/
def StrongAnswer : Prop :=
  ∃ (G : Type) (_ : Group G), Group.FG G ∧
    ∀ (S : Finset G) (T : Finset (G × Multiplicative ℤ)), Subgroup.closure (S : Set G) = ⊤ →
      Subgroup.closure (T : Set (G × Multiplicative ℤ)) = ⊤ →
        ∃ (e : G ≃ G × Multiplicative ℤ) (C : ℕ), ∀ x y,
          wordDist (T : Set (G × Multiplicative ℤ)) (e x) (e y) ≤ C * wordDist (S : Set G) x y ∧
            wordDist (S : Set G) x y ≤ C * wordDist (T : Set (G × Multiplicative ℤ)) (e x) (e y)

end QITimesZ
