import GroupApproximation.TwoTapes.Lamps.Text
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Support

/-!
# A move that matrices cannot see: definitions and statements

This file has the definitions and the statements of the paper with this title that do not speak of the hotel.  It has no
proofs.  The hotel, its ten moves and the theorem about it are in `Ten.lean`, `Words.lean` and `Theorem.lean`.

* `Rules S G`: the rules (1) to (4);
* `WorstCase`: from the rules, no imitation whose errors are small in the operator norm sees `c`;
* `AverageCase`: from the rules, no imitation whose errors are small on average sees `c`.  These two together are the sentence
  "More generally, if a countable group has elements that satisfy the rules (1) to (4), then no imitation of it sees `c`";
* `Rooms s σ n l`: `n` rooms and copies, where each `s_+` is a product of at most `l` elements of `S`;
* `CheapCopies`: the theorem "Cheap copies look commutative", which is another way to the average case for the hotel;
* `Priced m c`: the corollary with finitely many relations and one constant.  It says something only if `c` is a product of the
  moves `m` and `c ≠ 1`, so the theorem about the hotel says these two things as well.

What the words of the paper mean here:

* An *imitation* is a sequence `φ : Text.Seq G`: for every `n` a size `φ.d n ≥ 1` and a unitary matrix `φ.map n g` for every
  `g`.  `φ.IsOpModel` says that `φ g * φ k - φ (g * k)` tends to `0` in the operator norm `‖ ‖`, and `φ.IsModel` says
  this for `mnorm`, where `mnorm m ^ 2` is the sum of all `|entry| ^ 2`, divided by the size.
* An imitation does *not see* `g` if `φ g - 1` tends to `0`, for the same norm.
* `S` is a finite type with a map `s` to `G`.  So the elements of `S` may be repeated, which does no harm.
* `A`, the set of all products of elements of `S`, is `Subgroup.closure (Set.range s)`.  This is the same, because each
  `s` is its own inverse.
* As in the paper, `g * k` means: first `k`, then `g`.
-/

namespace GroupApproximation.TwoTapes.Unseen

open Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The copy `p σ b σ p` of `b`. -/
def copyBy {G : Type} [Group G] (σ p b : G) : G := p * (σ * b * σ) * p

/-! ### The rules -/

/-- **The rules (1) to (4)** of the paper.  The rooms `1, 2, 3, …` have the numbers `0, 1, 2, …` here: `p i` is the
`p_{i+1}` of the paper, and `copyBy σ (p i) (s t)` is its `s_{i+1}`. -/
structure Rules (S G : Type) [Group G] where
  /-- the elements of `S` -/
  s : S → G
  /-- `s_+` -/
  plus : S → G
  σ : G
  /-- the switch -/
  x : G
  c : G
  /-- the check of room `0` -/
  z₀ : G
  p : ℕ → G
  /-- (1) copies -/
  copy_mem : ∀ i t, copyBy σ (p i) (s t) ∈ Subgroup.closure (Set.range s)
  plus_mem : ∀ t, plus t ∈ Subgroup.closure (Set.range s)
  z₀_mem : z₀ ∈ Subgroup.closure (Set.range s)
  /-- (2) different rooms -/
  copy_comm : ∀ i j, i ≠ j → ∀ t t', Commute (copyBy σ (p i) (s t)) (copyBy σ (p j) (s t'))
  copy_comm_rest : ∀ i t t', Commute (copyBy σ (p i) (s t)) (plus t' * copyBy σ (p i) (s t'))
  copy_comm_p : ∀ i j, i ≠ j → ∀ t, Commute (copyBy σ (p i) (s t)) (p j)
  copy_comm_x : ∀ i t, Commute (copyBy σ (p i) (s t)) x
  copy_comm_z₀ : ∀ i t, Commute (copyBy σ (p i) (s t)) z₀
  z₀_comm_p : ∀ j, Commute z₀ (p j)
  /-- (3) the switch is noticed -/
  notice : z₀ * x = c * x * z₀
  c_comm : ∀ g, Commute c g
  /-- (4) twice is nothing -/
  c_sq : c * c = 1
  σ_sq : σ * σ = 1
  x_sq : x * x = 1
  z₀_sq : z₀ * z₀ = 1
  p_sq : ∀ i, p i * p i = 1
  s_sq : ∀ t, s t * s t = 1
  plus_sq : ∀ t, plus t * plus t = 1

/-- **The worst case.**  From the rules: no imitation whose errors are small in the operator norm sees `c`. -/
def WorstCase : Prop :=
  ∀ (S G : Type) [Fintype S] [Group G] (R : Rules S G) (φ : Text.Seq G), φ.IsOpModel →
    Tendsto (fun n => ‖(φ.map n R.c : Mat (φ.d n)) - 1‖) atTop (𝓝 0)

/-- **The average case.**  From the rules: no imitation whose errors are small on average sees `c`. -/
def AverageCase : Prop :=
  ∀ (S G : Type) [Fintype S] [Group G] (R : Rules S G) (φ : Text.Seq G), φ.IsModel →
    Tendsto (fun n => mnorm ((φ.map n R.c : Mat (φ.d n)) - 1)) atTop (𝓝 0)

/-! ### Cheap copies look commutative -/

/-- The rooms `0, 1, …, n` and the copies of the theorem "Cheap copies look commutative", where each `s_+` is a product of at
most `l` elements of `S`.  Only `p 0, …, p n` matter. -/
structure Rooms {S G : Type} [Group G] (s : S → G) (σ : G) (n l : ℕ) where
  p : ℕ → G
  /-- `s_+` -/
  plus : S → G
  p_sq : ∀ i ≤ n, p i * p i = 1
  plus_sq : ∀ t, plus t * plus t = 1
  /-- Rooms: `a_i` is in `A` -/
  copy_mem : ∀ i ≤ n, ∀ a ∈ Subgroup.closure (Set.range s), copyBy σ (p i) a ∈ Subgroup.closure (Set.range s)
  /-- Rooms: `p_j` commutes with `a_i` for `i ≠ j` and `j ≥ 1` -/
  p_comm : ∀ i ≤ n, ∀ j, 1 ≤ j → j ≤ n → i ≠ j → ∀ a ∈ Subgroup.closure (Set.range s),
    Commute (p j) (copyBy σ (p i) a)
  /-- Copies: `s_+ s_i` commutes with `a_i` for `i ≥ 1` -/
  rest_comm : ∀ t, ∀ a ∈ Subgroup.closure (Set.range s), ∀ i, 1 ≤ i → i ≤ n →
    Commute (plus t * copyBy σ (p i) (s t)) (copyBy σ (p i) a)
  /-- Price -/
  price : ∀ t, ∃ w : List S, w.length ≤ l ∧ plus t = (w.map s).prod

/-- **Cheap copies look commutative.**  The elements of `S` and `σ` have square `1`, and `A` commutes with `σ A σ`.  For each
`ε > 0` there are a number `n ≥ 1` and `n` rooms with copies, where each `s_+` is a product of at most `ε √n` elements of `S`.
Then any two elements of `A` commute in the limit, in every imitation whose errors are small on average. -/
def CheapCopies : Prop :=
  ∀ (S G : Type) [Fintype S] [Group G] (s : S → G) (σ : G), (∀ t, s t * s t = 1) → σ * σ = 1 →
    (∀ a ∈ Subgroup.closure (Set.range s), ∀ b ∈ Subgroup.closure (Set.range s), Commute a (σ * b * σ)) →
    (∀ ε : ℝ, 0 < ε → ∃ n l : ℕ, 1 ≤ n ∧ (l : ℝ) ≤ ε * √n ∧ Nonempty (Rooms s σ n l)) →
      ∀ φ : Text.Seq G, φ.IsModel →
        ∀ a ∈ Subgroup.closure (Set.range s), ∀ b ∈ Subgroup.closure (Set.range s),
          Tendsto (fun n => mnorm ((φ.map n a : Mat (φ.d n)) * (φ.map n b : Mat (φ.d n))
            - (φ.map n b : Mat (φ.d n)) * (φ.map n a : Mat (φ.d n)))) atTop (𝓝 0)

/-! ### Finitely many relations and one constant -/

/-- **The corollary.**  `m` are the moves that generate the group.  Let `w` be a word in the moves and their inverses whose
product is `c`.  There are finitely many words `r` whose products are `1`, and a number `C`, such that the following is true
in every size `d`, for all unitary matrices in place of the moves and for all permutations of `d` cards in place of the moves:

* `‖ŵ - 1‖` is at most `C` times the greatest `‖r̂ - 1‖`;
* the same is true for the norm `mnorm` of an average vector;
* the number of cards that the product for `w` moves is at most `C` times the greatest number that one of the products for
  `r` moves.

That a number is at most `C` times the greatest of finitely many is said by: for one of them it is at most `C` times this
one. -/
def Priced {I G : Type} [Group G] (m : I → G) (c : G) : Prop :=
  ∀ w : FreeGroup I, FreeGroup.lift m w = c → ∃ (F : Finset (FreeGroup I)) (C : ℝ),
    (∀ r ∈ F, FreeGroup.lift m r = 1) ∧ ∀ d : ℕ,
      (∀ u : I → UMat d, ∃ r ∈ F,
        ‖((FreeGroup.lift u w : UMat d) : Mat d) - 1‖ ≤ C * ‖((FreeGroup.lift u r : UMat d) : Mat d) - 1‖) ∧
      (∀ u : I → UMat d, ∃ r ∈ F,
        mnorm (((FreeGroup.lift u w : UMat d) : Mat d) - 1) ≤ C * mnorm (((FreeGroup.lift u r : UMat d) : Mat d) - 1)) ∧
      ∀ π : I → Equiv.Perm (Fin d), ∃ r ∈ F,
        ((FreeGroup.lift π w).support.card : ℝ) ≤ C * (FreeGroup.lift π r).support.card

end GroupApproximation.TwoTapes.Unseen
