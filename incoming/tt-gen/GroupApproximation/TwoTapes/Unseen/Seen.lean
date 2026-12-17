import GroupApproximation.TwoTapes.Lamps.Text

/-!
# MF, hyperlinear and sofic, as in the paper

The paper asks for less than the usual definitions.  For each `g ≠ 1` it wants an imitation that sees this `g`, and the
imitation may depend on `g`.  The usual definitions want one imitation that sees all `g ≠ 1`; they are `Text.MF`,
`Text.Hyperlinear` and `Text.Sofic` in `Lamps/Text.lean`.  So it says more that a group is not MF in the sense of this file than
that it is not MF in the usual sense, and the same for the other two.

* `Paper.MF`, `Paper.Hyperlinear`, `Paper.Sofic`: the three definitions of the paper;
* `Paper.MF.of_text`, `Paper.Hyperlinear.of_text`, `Paper.Sofic.of_text`: they follow from the ones with one imitation;
* `Paper.not_mf`, `Paper.not_hyperlinear`, `Paper.not_sofic`: a group does not have the property if no imitation sees some `c ≠ 1`.
-/

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Unseen.Paper

/-- **MF, as in the paper:** each `g ≠ 1` is seen by an imitation for the operator norm. -/
def MF (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ φ : Text.Seq G, φ.IsOpModel ∧ ¬ Tendsto (fun n => ‖(φ.map n g : Mat (φ.d n)) - 1‖) atTop (𝓝 0)

/-- **Hyperlinear, as in the paper:** each `g ≠ 1` is seen by an imitation for the average norm. -/
def Hyperlinear (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ φ : Text.Seq G, φ.IsModel ∧ ¬ Tendsto (fun n => mnorm ((φ.map n g : Mat (φ.d n)) - 1)) atTop (𝓝 0)

/-- **Sofic, as in the paper:** each `g ≠ 1` is seen by an imitation for the average norm whose matrices only permute the
coordinates. -/
def Sofic (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ φ : Text.Seq G, φ.IsModel ∧
    (∀ n k, ∃ π : Equiv.Perm (Fin (φ.d n)), (φ.map n k : Mat (φ.d n)) = π.permMatrix ℂ) ∧
      ¬ Tendsto (fun n => mnorm ((φ.map n g : Mat (φ.d n)) - 1)) atTop (𝓝 0)

variable {G : Type} [Group G]

/-! ### One imitation for all elements is enough -/

theorem MF.of_text (h : Text.MF G) : MF G := by
  obtain ⟨φ, h1, h2⟩ := h
  intro g hg
  exact ⟨φ, h1, h2 g hg⟩

theorem Hyperlinear.of_text (h : Text.Hyperlinear G) : Hyperlinear G := by
  obtain ⟨φ, h1, h2⟩ := h
  intro g hg
  exact ⟨φ, h1, h2 g hg⟩

theorem Sofic.of_text (h : Text.Sofic G) : Sofic G := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  intro g hg
  exact ⟨φ, h1, h2, h3 g hg⟩

/-! ### An element that nobody sees -/

theorem not_mf {c : G} (hc : c ≠ 1)
    (h : ∀ φ : Text.Seq G, φ.IsOpModel → Tendsto (fun n => ‖(φ.map n c : Mat (φ.d n)) - 1‖) atTop (𝓝 0)) : ¬ MF G := by
  intro h1
  obtain ⟨φ, h2, h3⟩ := h1 c hc
  exact h3 (h φ h2)

theorem not_hyperlinear {c : G} (hc : c ≠ 1)
    (h : ∀ φ : Text.Seq G, φ.IsModel → Tendsto (fun n => mnorm ((φ.map n c : Mat (φ.d n)) - 1)) atTop (𝓝 0)) :
    ¬ Hyperlinear G := by
  intro h1
  obtain ⟨φ, h2, h3⟩ := h1 c hc
  exact h3 (h φ h2)

theorem not_sofic {c : G} (hc : c ≠ 1)
    (h : ∀ φ : Text.Seq G, φ.IsModel → Tendsto (fun n => mnorm ((φ.map n c : Mat (φ.d n)) - 1)) atTop (𝓝 0)) :
    ¬ Sofic G := by
  intro h1
  obtain ⟨φ, h2, _, h3⟩ := h1 c hc
  exact h3 (h φ h2)

end GroupApproximation.TwoTapes.Unseen.Paper
