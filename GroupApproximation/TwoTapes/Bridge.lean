import GroupApproximation.TwoTapes.LeaveOneOut
import GroupApproximation.TwoTapes.Separation

/-!
# From separated models to rooms

A separated asymptotic model, as produced by the failure of the collapse, runs through the filter
`late G`.  Its commutators stay separated, so late stages of it contain rooms of every number and every
tolerance, with one separation constant fixed beforehand.
-/

namespace GroupApproximation
namespace TwoTapes

open Filter Topology

theorem msq_eq_hsSq {d : ℕ} (x : Mat d) : msq x = hsSq x := by
  unfold msq hsSq frobSq
  rw [Fintype.card_fin]

/-- The stages of a separated model respect finitely many products as well as we like. -/
theorem SeparatedModel.tendsto_late {G : Type} [Group G] (M : SeparatedModel G) :
    Tendsto (fun i ↦ (⟨M.d i, M.φ i⟩ : Model G)) M.l (late G) := by
  intro s hs
  obtain ⟨F, δ, hδ, h⟩ := eventually_late.1 (show ∀ᶠ N in late G, N ∈ s from hs)
  have hF : ∀ᶠ i in M.l, ∀ a ∈ F, ∀ b ∈ F,
      hsSq ((M.φ i (a * b)).1 - (M.φ i a).1 * (M.φ i b).1) < δ ^ 2 :=
    (eventually_all_finset F).2 fun a _ ↦ (eventually_all_finset F).2 fun b _ ↦
      (M.mul a b).eventually (gt_mem_nhds (by positivity))
  show ∀ᶠ i in M.l, (⟨M.d i, M.φ i⟩ : Model G) ∈ s
  filter_upwards [hF] with i hi
  refine h ⟨M.d i, M.φ i⟩ fun a ha b hb ↦ ?_
  refine Real.sqrt_le_iff.2 ⟨hδ.le, ?_⟩
  rw [msq_eq_hsSq]
  exact (hi a ha b hb).le

/-- Rooms in every separated model.  The constant `κ` does not depend on the number of rooms or on the
tolerance. -/
theorem SeparatedModel.exists_rooms {G : Type} [Group G] (M : SeparatedModel G) (D : HalfData G)
    {S : Finset G} (hinv : ∀ s ∈ S, s * s = 1) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {h k : G} (hhk : ∀ b, D.half b h * D.half b k ≠ D.half b k * D.half b h) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε →
      ∀ᶠ i in M.l, Nonempty (Rooms (M.d i) m ε κ) := by
  obtain ⟨c, hc, hsep⟩ := M.comm_sep_all hhk
  refine ⟨√c, Real.sqrt_pos.2 hc, fun m ε hm hε ↦ ?_⟩
  -- the generators; the unit is added so that the index type is not empty
  let σ := Option S
  let gen : σ → G := fun x ↦ x.elim 1 Subtype.val
  have hinv' : ∀ x, gen x * gen x = 1 := by
    rintro (_ | ⟨s, hs⟩)
    · exact one_mul 1
    · exact hinv s hs
  have hgen' : Subgroup.closure (Set.range gen) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact Subgroup.closure_mono fun s hs ↦ ⟨some ⟨s, hs⟩, rfl⟩
  filter_upwards [M.tendsto_late.eventually
    (TwoTapes.exists_rooms D gen hinv' hgen' h k hm hε (Real.sqrt_pos.2 hc)), hsep] with i hi hi2
  refine hi fun b ↦ Real.sqrt_le_sqrt ?_
  rw [msq_eq_hsSq]
  exact hi2 b

end TwoTapes
end GroupApproximation
