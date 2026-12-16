import GroupApproximation.TwoTapes.Energy

/-!
# The interface between the group and the linear algebra

`Rooms` states exactly what Lemma "leave one room out" delivers for one model and what the
contradiction consumes. Nothing here mentions a group. Lists, covariances, good lists and the
test list are those of `Lists`, `Mix` and `Energy`.
-/

namespace GroupApproximation.TwoTapes

open Matrix

/-- Data for both orientations `s : Bool` (the opposite half is `!s`): `m` rooms, tolerance `ε`,
separation `κ`. Room zero is not a label; it only supplies `H` and `B`. -/
structure Rooms (d m : ℕ) (ε κ : ℝ) where
  /-- labels of the internal generators -/
  σ : Type
  [fσ : Fintype σ]
  /-- the internal generators of the half `s` -/
  gen : Bool → σ → UMat d
  /-- the allowed energy, common to both halves -/
  α : ℝ
  hα : 0 ≤ α
  /-- the charts -/
  p : Bool → Fin m → UMat d
  /-- the two switches kept in room zero -/
  H : Bool → UMat d
  B : Bool → UMat d
  /-- the two switches do not commute -/
  sep : ∀ s, κ ≤ mnorm ((H s : Mat d) * (B s : Mat d) - (B s : Mat d) * (H s : Mat d))
  /-- they nearly commute with every good list placed in another room -/
  commH : ∀ s {ι : Type} [Fintype ι] (X : ι → Mat d), Good (gen s) α X → ∀ j,
    lnorm (fun i => (H s : Mat d) * lconj (p s j) X i - lconj (p s j) X i * (H s : Mat d)) ≤ ε
  commB : ∀ s {ι : Type} [Fintype ι] (X : ι → Mat d), Good (gen s) α X → ∀ j,
    lnorm (fun i => (B s : Mat d) * lconj (p s j) X i - lconj (p s j) X i * (B s : Mat d)) ≤ ε
  /-- the test list without room `i`, seen from room `i`, is close to a good list of the
  opposite half, up to the choice of representative -/
  leave : ∀ s {ι : Type} [Fintype ι] (X : ι → Mat d), Good (gen s) α X → ∀ i : Fin m,
    ∃ (μ : Type) (_ : Fintype μ) (E D : μ → Mat d),
      cov E = cov (lconj (p s i)⁻¹
        (testList (lavg fun j : {j : Fin m // j ≠ i} => lconj (p s j) X) (B s))) ∧
      Good (gen (!s)) α D ∧ lnorm (E - D) ≤ ε

attribute [instance] Rooms.fσ

end GroupApproximation.TwoTapes
