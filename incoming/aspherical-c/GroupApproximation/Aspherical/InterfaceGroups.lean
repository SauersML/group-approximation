import GroupApproximation.Aspherical.Interface
import GroupApproximation.Aspherical.Statement

/-!
# The second page of exact statements: groups, the exchange, reflection (DRAFT)

**Conditional.**  The final theorem of this plan takes `StatementWCover` (in `Interface.lean`) as a
hypothesis: the covering of `W`, the lifts of its mirrors and the lifts of `beta`.  It is not proved
in Lean, and nobody works on it at present.  Do not call the final theorem proved without naming
this hypothesis.

`Interface.lean` states what the parts D, E, F and the first half of G prove.  This file states the
rest.  It proves nothing: every `Statement...` is a proposition.

* `StatementB`: there is a *row*, a group `Γ` with a map to `ℤ` and a subgroup `A`, and a finite flag
  complex for it, with a full subcomplex for `A`.
* `StatementC`: a row stays a row when the generators `t y` are added, that is, in `Cgrp`.
* `StatementBridge`: an acyclic space divided by a free action of an acyclic group is acyclic.
* `IsChamber`: what must be true of the space `W'` after the exchange, its mirrors and its self-map.
  `StatementChamber`: such spaces exist in every large dimension (second half of G, and H).
* `StatementI`: the reflected space is aspherical (Davis).

The group is that of op-knots: `A = ⟨x, y | y₁ y y₁⁻¹ = y²⟩` with `y₁ = x y x⁻¹`, and
`Γ = ⟨A, s | s x s⁻¹ = y⟩`.  Its complex has dimension 2: a circle with three annuli.  Nothing below
uses more about it than `IsRow`.
-/

namespace GroupApproximation.Aspherical

open CategoryTheory Topology
open GroupApproximation.HopfDegreeOne

noncomputable section

/-! ## 1. Acyclic groups and rows -/

/-- The homology of the group with integer coefficients vanishes in positive degree. -/
def IsAcyclicGroup (G : Type) [Group G] : Prop :=
  ∀ n : ℕ, Limits.IsZero (groupHomology (Rep.trivial ℤ G ℤ) (n + 1))

/-- The normal closure, in the subgroup `N`, of the elements of `N` that lie in `S`. -/
def closureIn {Γ : Type} [Group Γ] (N S : Subgroup Γ) : Subgroup N :=
  Subgroup.normalClosure {n : N | (n : Γ) ∈ S}

/-- **A row.**  Let `N` be the kernel of `l : Γ → ℤ`, and `A` a subgroup of `N` with an infinite
cyclic quotient by its commutator subgroup `⁅A, A⁆`.  Kill `⁅A, A⁆` in `N`.  Then nothing else of `A`
dies (`meet`), but every conjugate of `A` by an element of height one dies completely (`next`), and
what dies is an acyclic group (`dead`).

This is the only thing about groups that the geometry uses.  The loop that the self-map forgets is an
element of `A` outside of `⁅A, A⁆`: it survives by `meet`, and its image dies by `next`. -/
structure IsRow {Γ : Type} [Group Γ] (l : Γ →* Multiplicative ℤ) (A : Subgroup Γ) : Prop where
  le : A ≤ l.ker
  onto : ∃ s, l s = Multiplicative.ofAdd 1
  derived : IsAcyclicGroup (⁅A, A⁆ : Subgroup Γ)
  cyclic : ∃ c : A →* Multiplicative ℤ, Function.Surjective c ∧
    ∀ a : A, c a = 1 ↔ (a : Γ) ∈ (⁅A, A⁆ : Subgroup Γ)
  dead : IsAcyclicGroup (closureIn l.ker ⁅A, A⁆)
  meet : ∀ n : l.ker, n ∈ closureIn l.ker ⁅A, A⁆ → (n : Γ) ∈ A → (n : Γ) ∈ (⁅A, A⁆ : Subgroup Γ)
  next : ∀ s, l s = Multiplicative.ofAdd 1 → ∀ a ∈ A, ∀ n : l.ker, (n : Γ) = s * a * s⁻¹ →
    n ∈ closureIn l.ker ⁅A, A⁆

/-- **Part B**, with the complex: a row `Γ, l, A`, a finite graph `G` whose complex of cliques has the
group `Γ` and an acyclic, simply connected universal covering, and a set `V₁` of vertices whose full
subcomplex has the group `A` and such a covering too. -/
def StatementB : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V) (G : SimpleGraph V) (Γ : Type)
    (_ : Group Γ) (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ) (A : Subgroup Γ) (V₁ : Set V),
    IsRow l A ∧ γ.IsUniversal ∧ γ.IsSub A V₁

/-- **Part C.**  A row stays a row in `Cgrp`, and what dies there is not seen by the count `e`. -/
def StatementC : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Γ : Type) [Group Γ]
    (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ) (A : Subgroup Γ), IsRow l A →
      ∃ χ : γ.Cgrp →* Multiplicative ℤ, γ.IsChi l χ ∧ IsRow χ (A.map γ.ofG) ∧
        Function.Injective γ.ofG ∧ (∃ e, γ.IsCount e) ∧
          ∀ e, γ.IsCount e → ∀ n ∈ closureIn χ.ker ⁅A.map γ.ofG, A.map γ.ofG⁆, e (n : γ.Cgrp) = 1

/-- **The bridge from groups to spaces.**  If `Q` acts freely on an acyclic space and `Q` is acyclic,
then the quotient is acyclic. -/
def StatementBridge : Prop :=
  ∀ (Q E X : Type) [Group Q] [TopologicalSpace E] [TopologicalSpace X] [MulAction Q E] (p : E → X),
    IsQuotientCoveringMap p Q → PathConnectedSpace E →
      (∀ i : ℕ, 0 < i → Limits.IsZero (Homology i E)) → IsAcyclicGroup Q →
        ∀ i : ℕ, 0 < i → Limits.IsZero (Homology i X)

/-! ## 2. After the exchange -/

/-- The space `W'` after the exchange, with mirrors `m j = 0` and a self-map `f`.

*Not yet here: the orientation.*  `Reflect m` must have `H_n = ℤ`.  Part K decides in which form it
needs this from F and G (for example charts of `W'` that preserve the local orientation). -/
structure IsChamber (n : ℕ) {W J : Type} [TopologicalSpace W] [Fintype J] [PartialOrder J]
    (m : J → W → ℝ) (f : C(W, W)) : Prop where
  compact : CompactSpace W
  hausdorff : T2Space W
  connected : PathConnectedSpace W
  continuous : ∀ j, Continuous (m j)
  nonneg : ∀ j x, 0 ≤ m j x
  /-- The reflected space is a manifold. -/
  charts : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) (Reflect m))
  /-- Every mirror meets `W'`. -/
  nonempty : ∀ j, ∃ x, m j x = 0
  /-- Mirrors that meet are comparable. -/
  comparable : ∀ i j x, m i x = 0 → m j x = 0 → i ≤ j ∨ j ≤ i
  /-- The universal covering, and the lifts of the mirrors in it, as in `IsWCover.lifts`. -/
  cover : ∃ (N E : Type) (_ : Group N) (_ : TopologicalSpace E) (_ : MulAction N E) (p : E → W),
    IsQuotientCoveringMap p N ∧ IsWeakPoint E ∧
      ∀ (j : J) (s : Finset J), (∀ i ∈ s, i ≤ j) → (∀ i ∈ s, ∀ i' ∈ s, i ≤ i' ∨ i' ≤ i) →
        ∀ x : E, m j (p x) = 0 →
          IsWeakPoint ↥{z : E | z ∈ connectedComponentIn {z | m j (p z) = 0} x ∧
            ∀ i ∈ s, m i (p z) = 0}
  /-- The self-map keeps every mirror. -/
  keeps : ∀ j x, m j x = 0 → m j (f x) = 0
  /-- The self-map forgets a loop. -/
  forgets : ∃ (x : W) (c : Path x x), ¬ c.Homotopic (Path.refl x) ∧
    (c.map f.continuous).Homotopic (Path.refl (f x))
  /-- Over some open set away from the mirrors the self-map is a homeomorphism.  So the reflected map
  has degree one or minus one; in the second case take its square. -/
  sheet : ∃ U : Set W, IsOpen U ∧ U.Nonempty ∧ (∀ j, ∀ x ∈ U, 0 < m j x) ∧
    ∃ e : ↥(f ⁻¹' U) ≃ₜ ↥U, ∀ x, (e x : W) = f x

/-- **The second half of part G, and part H**: chambers exist in every large dimension. -/
def StatementChamber : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (W J : Type) (_ : TopologicalSpace W) (_ : Fintype J)
    (_ : PartialOrder J) (m : J → W → ℝ) (f : C(W, W)), IsChamber n m f

/-! ## 3. Reflection -/

/-- The self-map of the reflected space: keep the signs. -/
def reflectMap {W J : Type} (m : J → W → ℝ) (f : W → W) (q : W × (J → ℝ)) : W × (J → ℝ) :=
  (f q.1, fun j ↦ (SignType.sign (q.2 j) : ℝ) * m j (f q.1))

/-- **Part I**, Davis' theorem in the form needed: the reflected space is aspherical. -/
def StatementI : Prop :=
  ∀ (n : ℕ) (W J : Type) [TopologicalSpace W] [Fintype J] [PartialOrder J] (m : J → W → ℝ)
    (f : C(W, W)), IsChamber n m f → IsAspherical (Reflect m)

end

end GroupApproximation.Aspherical
