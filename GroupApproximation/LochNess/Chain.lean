import GroupApproximation.LochNess.Projections

/-!
# Chains of lines

In a chain `X 0, X 1, ..., X (n + 1)` every inner line sees its two neighbours far apart. Then it
sees everything before it at the place of the line just before, and everything after it at the
place of the line just after. This is the usual passage from local to global.

**What this is.** This file belongs to the algebraic half of the index two theorem for the mapping
class group of the Loch Ness monster surface. It is about abstract groups and is not yet a proof
about the surface. The four geometric inputs are assumptions of the final theorem
`exists_index_two_quotient` in `Descent.lean`: the projections with their axioms, the lines with the
elements that move along them, the infinite products over disjoint rings, and the kernel of the map
that forgets the point.
-/

namespace GroupApproximation.LochNess.ProjectionSystem

variable {H Ω S : Type*} [Group H] [MulAction H Ω] [MulAction H S]
  (P : ProjectionSystem H Ω S)

/-- A chain with the `n` inner lines `X 1, ..., X n` and the two ends `X 0` and `X (n + 1)`. -/
structure Chain (n : ℕ) (X : ℕ → Ω) : Prop where
  ne : ∀ j ≤ n, X j ≠ X (j + 1)
  far : ∀ j < n, 2 * P.bound < P.far (X (j + 1)) (X j) (X (j + 2))

variable {P} {n : ℕ} {X : ℕ → Ω}

/-- A line of a chain sees all earlier lines at the place of the line just before it. -/
theorem Chain.left (h : P.Chain n X) (m : ℕ) : ∀ i, i + m ≤ n →
    X i ≠ X (i + m + 1) ∧ P.proj (X (i + m + 1)) (X i) = P.proj (X (i + m + 1)) (X (i + m)) := by
  induction m with
  | zero => exact fun i hi => ⟨h.ne i hi, rfl⟩
  | succ m ih =>
    intro i hi
    obtain ⟨h1, h2⟩ := ih i (by omega)
    have h0 := P.bound_nonneg h1
    have h3 := h.far (i + m) (by omega)
    have h4 : P.bound < P.far (X (i + m + 1)) (X i) (X (i + m + 2)) := by
      unfold ProjectionSystem.far
      rw [h2]
      change P.bound < P.far (X (i + m + 1)) (X (i + m)) (X (i + m + 2))
      linarith
    have h5 : X (i + m + 1) ≠ X (i + m + 2) := h.ne (i + m + 1) (by omega)
    have h6 : X i ≠ X (i + m + 2) := P.ne_of_far h1.symm h4
    exact ⟨h6, P.proj_eq_of_far h1.symm h5 h6 h4⟩

/-- A line of a chain sees all later lines at the place of the line just after it. -/
theorem Chain.right (h : P.Chain n X) (m : ℕ) : ∀ i, i + m ≤ n →
    X i ≠ X (i + m + 1) ∧ P.proj (X i) (X (i + m + 1)) = P.proj (X i) (X (i + 1)) := by
  induction m with
  | zero => exact fun i hi => ⟨h.ne i hi, rfl⟩
  | succ m ih =>
    intro i hi
    have h12 := ih (i + 1) (by omega)
    have e : i + 1 + m + 1 = i + (m + 1) + 1 := by omega
    rw [e] at h12
    obtain ⟨h1, h2⟩ := h12
    have h0 := P.bound_nonneg h1
    have h3 := h.far i (by omega)
    have h4 : P.bound < P.far (X (i + 1)) (X i) (X (i + (m + 1) + 1)) := by
      unfold ProjectionSystem.far
      rw [h2]
      change P.bound < P.far (X (i + 1)) (X i) (X (i + 2))
      linarith
    have h5 : X (i + 1) ≠ X i := (h.ne i (by omega)).symm
    have h6 : X i ≠ X (i + (m + 1) + 1) := P.ne_of_far h5 h4
    refine ⟨h6, P.proj_eq_of_far h1 h5 h6.symm ?_⟩
    rw [P.far_comm]
    exact h4

theorem Chain.proj_first (h : P.Chain n X) {j : ℕ} (hj : j < n) :
    X (j + 1) ≠ X 0 ∧ P.proj (X (j + 1)) (X 0) = P.proj (X (j + 1)) (X j) := by
  have h1 := h.left j 0 (by omega)
  simp only [Nat.zero_add] at h1
  exact ⟨h1.1.symm, h1.2⟩

theorem Chain.proj_last (h : P.Chain n X) {j : ℕ} (hj : j < n) :
    X (j + 1) ≠ X (n + 1) ∧
      P.proj (X (j + 1)) (X (n + 1)) = P.proj (X (j + 1)) (X (j + 2)) := by
  have e : j + 1 + (n - (j + 1)) = n := by omega
  have h1 := h.right (n - (j + 1)) (j + 1) e.le
  rw [e] at h1
  exact h1

/-- Every inner line sees the two ends of the chain far apart. -/
theorem Chain.far_ends (h : P.Chain n X) {j : ℕ} (hj : j < n) :
    2 * P.bound < P.far (X (j + 1)) (X 0) (X (n + 1)) := by
  unfold ProjectionSystem.far
  rw [(h.proj_first hj).2, (h.proj_last hj).2]
  exact h.far j hj

/-- A line outside the chain that sees the two ends far apart lies between two neighbours: it sees
these neighbours as far apart as the ends. -/
theorem Chain.exists_between (h : P.Chain n X) {W : Ω} (hW : ∀ j ≤ n + 1, W ≠ X j)
    (hf : 2 * P.bound < P.far W (X 0) (X (n + 1))) :
    ∃ j ≤ n, P.far W (X j) (X (j + 1)) = P.far W (X 0) (X (n + 1)) := by
  by_contra hcon
  have key : ∀ j ≤ n, P.proj W (X j) = P.proj W (X 0) := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rcases P.before_or_before (h.proj_first hj).1 (h.proj_last hj).1 (hW 0 (by omega))
        (hW (n + 1) le_rfl) (hW (j + 1) (by omega)).symm (h.far_ends hj) hf with hb | hb
      · exact hb.1.symm
      · refine absurd ⟨j, by omega, ?_⟩ hcon
        unfold ProjectionSystem.far
        rw [h1, hb.2]
  refine hcon ⟨n, le_rfl, ?_⟩
  unfold ProjectionSystem.far
  rw [key n le_rfl]

end GroupApproximation.LochNess.ProjectionSystem
