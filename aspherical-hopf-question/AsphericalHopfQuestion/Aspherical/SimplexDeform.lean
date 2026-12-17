/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.SingularSimplex

/-!
# Moving singular simplices to the base point

Suppose that every sphere of dimension below `n` contracts in `X`.  Then all singular simplices of
`X` can be deformed, compatibly with the faces, to simplices that take the points on at most `n`
vertices to the base point (`exists_retraction`).  Simplices that have this property already stay
as they are.

The homotopies are chosen for the simplices of dimension `0, 1, 2, …` in turn.  They run from time
`0` to time `k + 1` on simplices of dimension `k` and stand still before and after.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false

namespace AsphericalHopfQuestion.ZeroHomology

variable {X : Type*} [TopologicalSpace X] {k n : ℕ} {x₀ : X}

/-- Every map of the `k`-simplex that takes the boundary to `x₀` contracts to `x₀`, and the
boundary stays at `x₀`. -/
def SpheresContract (x₀ : X) (k : ℕ) : Prop :=
  ∀ u : C(Simp k, X), (∀ z j, z j = 0 → u z = x₀) →
    ∃ N : C(Simp k × ℝ, X), (∀ z t, t ≤ 0 → N (z, t) = u z) ∧
      (∀ z t, 1 ≤ t → N (z, t) = x₀) ∧ ∀ z j t, z j = 0 → N (z, t) = x₀

/-- Continue a homotopy after the time `T` for one unit of time, so that at the end the points on
at most `n` vertices are at `x₀`.  The boundary points among them have to be there at the time `T`
already (`hF`), because on the boundary nothing moves any more. -/
theorem exists_finish (hk : n ≤ k ∨ SpheresContract x₀ k) (F : C(Simp k × ℝ, X)) (T : ℝ)
    (hF : ∀ (z : Simp k) (j : Fin (k + 1)), used z ≤ n → z j = 0 → F (z, T) = x₀) :
    ∃ H : C(Simp k × ℝ, X), (∀ z t, t ≤ T → H (z, t) = F (z, t)) ∧
      (∀ z t, T + 1 ≤ t → H (z, t) = H (z, T + 1)) ∧
      (∀ z, used z ≤ n → H (z, T + 1) = x₀) ∧
      ∀ z j t, z j = 0 → T ≤ t → H (z, t) = F (z, T) := by
  have hT : T ≤ T + 1 := by linarith
  rcases Nat.lt_or_ge k n with hnk | hnk
  · have hb : ∀ z j, z j = 0 → F (z, T) = x₀ :=
      fun z j hj ↦ hF z j ((used_le hj).trans hnk.le) hj
    obtain ⟨N, hN0, hN1, hNb⟩ := hk.resolve_left (Nat.not_le.2 hnk)
      (F.comp ⟨fun z ↦ (z, T), continuous_id.prodMk continuous_const⟩) hb
    obtain ⟨H, hA, hB⟩ := exists_glue_two (A := {p : Simp k × ℝ | p.2 ≤ T}) (B := {p | T ≤ p.2})
      (isClosed_le continuous_snd continuous_const) (isClosed_le continuous_const continuous_snd)
      (fun p ↦ le_total p.2 T) (f := F) (g := fun p ↦ N (p.1, p.2 - T)) F.continuous
      (N.continuous.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)))
      (fun p h1 h2 ↦ by
        have h3 : p.2 = T := le_antisymm h1 h2
        have h4 : F p = F (p.1, T) := congrArg F (Prod.ext rfl h3)
        exact h4.trans (hN0 p.1 (p.2 - T) (by linarith)).symm)
    refine ⟨H, fun z t ht ↦ hA (z, t) ht, fun z t ht ↦ ?_, fun z _ ↦ ?_, fun z j t hj ht ↦ ?_⟩
    · have h1 : H (z, t) = N (z, t - T) := hB (z, t) (hT.trans ht)
      have h2 : H (z, T + 1) = N (z, T + 1 - T) := hB (z, T + 1) hT
      rw [h1, h2, hN1 z (t - T) (by linarith), hN1 z (T + 1 - T) (by linarith)]
    · have h2 : H (z, T + 1) = N (z, T + 1 - T) := hB (z, T + 1) hT
      rw [h2, hN1 z (T + 1 - T) (by linarith)]
    · have h1 : H (z, t) = N (z, t - T) := hB (z, t) ht
      rw [h1, hNb z j (t - T) hj, hb z j hj]
  · refine ⟨F.comp ⟨fun p ↦ (p.1, min p.2 T),
      continuous_fst.prodMk (continuous_snd.min continuous_const)⟩, fun z t ht ↦ ?_,
      fun z t ht ↦ ?_, fun z hz ↦ ?_, fun z j t _ ht ↦ ?_⟩
    · change F (z, min t T) = _
      rw [min_eq_left ht]
    · change F (z, min t T) = F (z, min (T + 1) T)
      rw [min_eq_right (hT.trans ht), min_eq_right hT]
    · obtain ⟨j, hj⟩ := exists_zero (hz.trans hnk)
      change F (z, min (T + 1) T) = _
      rw [min_eq_right hT, hF z j hz hj]
    · change F (z, min t T) = _
      rw [min_eq_right ht]

/-- Homotopies for all singular simplices of dimension `k`. -/
structure Level (n : ℕ) (x₀ : X) (k : ℕ) where
  /-- The homotopy of a simplex. -/
  H : C(Simp k, X) → C(Simp k × ℝ, X)
  start : ∀ σ z t, t ≤ 0 → H σ (z, t) = σ z
  stop : ∀ σ z t, (k : ℝ) + 1 ≤ t → H σ (z, t) = H σ (z, (k : ℝ) + 1)
  good : ∀ σ z, used z ≤ n → H σ (z, (k : ℝ) + 1) = x₀
  rest : ∀ σ, Good n x₀ σ → ∀ z t, H σ (z, t) = σ z
  meet : ∀ (τ : C(Simp (k + 1), X)) (i j : Fin (k + 2)) (z : Simp (k + 1)) (t : ℝ),
    z i = 0 → z j = 0 → H (face i τ) (del i z, t) = H (face j τ) (del j z, t)

theorem coord_ne_zero (z : Simp 0) (j : Fin (0 + 1)) : z j ≠ 0 := by
  intro hj
  have h1 := stdSimplex.sum_eq_one z
  rw [Fin.sum_univ_succAbove _ j, hj, zero_add] at h1
  simp at h1

theorem exists_level_zero (hS : ∀ j < n, SpheresContract x₀ j) : Nonempty (Level n x₀ 0) := by
  have h : ∀ σ : C(Simp 0, X), ∃ H : C(Simp 0 × ℝ, X), (∀ z t, t ≤ 0 → H (z, t) = σ z) ∧
      (∀ z t, ((0 : ℕ) : ℝ) + 1 ≤ t → H (z, t) = H (z, ((0 : ℕ) : ℝ) + 1)) ∧
      (∀ z, used z ≤ n → H (z, ((0 : ℕ) : ℝ) + 1) = x₀) ∧
      (Good n x₀ σ → ∀ z t, H (z, t) = σ z) := by
    intro σ
    by_cases hσ : Good n x₀ σ
    · exact ⟨σ.comp ⟨Prod.fst, continuous_fst⟩, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
        fun z hz ↦ hσ z hz, fun _ _ _ ↦ rfl⟩
    · obtain ⟨H, h1, h2, h3, -⟩ := exists_finish ((Nat.lt_or_ge 0 n).symm.imp id (hS 0))
        (σ.comp ⟨Prod.fst, continuous_fst⟩) ((0 : ℕ) : ℝ)
        (fun z j _ hj ↦ absurd hj (coord_ne_zero z j))
      exact ⟨H, fun z t ht ↦ h1 z t (by rwa [Nat.cast_zero]), h2, h3, fun h ↦ absurd h hσ⟩
  choose H h1 h2 h3 h4 using h
  refine ⟨⟨H, h1, h2, h3, h4, fun τ i j z t hi hj ↦ ?_⟩⟩
  by_cases hij : i = j
  · rw [hij]
  · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    have h5 : del i z a = 0 := by rw [del_of_zero hi, ha, hj]
    exact absurd h5 (coord_ne_zero (del i z) a)

theorem exists_next (hS : ∀ j < n, SpheresContract x₀ j) (L : Level n x₀ k)
    (σ : C(Simp (k + 1), X)) :
    ∃ H : C(Simp (k + 1) × ℝ, X), (∀ z t, t ≤ 0 → H (z, t) = σ z) ∧
      (∀ z t, ((k + 1 : ℕ) : ℝ) + 1 ≤ t → H (z, t) = H (z, ((k + 1 : ℕ) : ℝ) + 1)) ∧
      (∀ z, used z ≤ n → H (z, ((k + 1 : ℕ) : ℝ) + 1) = x₀) ∧
      (Good n x₀ σ → ∀ z t, H (z, t) = σ z) ∧
      ∀ p u t, H (δ p u, t) = L.H (face p σ) (u, t) := by
  by_cases hσ : Good n x₀ σ
  · exact ⟨σ.comp ⟨Prod.fst, continuous_fst⟩, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun z hz ↦ hσ z hz, fun _ _ _ ↦ rfl, fun p u t ↦ (L.rest _ (hσ.face p) u t).symm⟩
  · obtain ⟨F, hF0, hFb⟩ := exists_extend σ (fun j ↦ L.H (face j σ))
      (fun j u ↦ L.start (face j σ) u 0 le_rfl) (fun i j z t hi hj ↦ L.meet σ i j z t hi hj)
    have hFb' : ∀ j z t, z j = 0 → 0 ≤ t → F (z, t) = L.H (face j σ) (del j z, t) := hFb
    have hT : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
    have hT0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hFT : ∀ (z : Simp (k + 1)) (j : Fin (k + 2)), used z ≤ n → z j = 0 →
        F (z, (k : ℝ) + 1) = x₀ := fun z j hz hj ↦
      (hFb' j z _ hj hT0).trans (L.good _ _ ((used_del hj).trans_le hz))
    obtain ⟨H, h1, h2, h3, h4⟩ :=
      exists_finish ((Nat.lt_or_ge (k + 1) n).symm.imp id (hS (k + 1))) F ((k : ℝ) + 1) hFT
    rw [hT]
    refine ⟨H, fun z t ht ↦ (h1 z t (ht.trans hT0)).trans (hF0 z t ht), h2, h3,
      fun h ↦ absurd h hσ, fun p u t ↦ ?_⟩
    rcases le_total t ((k : ℝ) + 1) with ht | ht
    · rw [h1 _ _ ht]
      rcases le_total t 0 with h0 | h0
      · exact (hF0 _ _ h0).trans (L.start (face p σ) u t h0).symm
      · rw [hFb' p _ t (δ_self p u) h0, del_δ]
    · rw [h4 _ p t (δ_self p u) ht, hFb' p _ _ (δ_self p u) hT0, del_δ]
      exact (L.stop _ u t ht).symm

theorem exists_step (hS : ∀ j < n, SpheresContract x₀ j) (L : Level n x₀ k) :
    ∃ L' : Level n x₀ (k + 1), ∀ σ p u t, L'.H σ (δ p u, t) = L.H (face p σ) (u, t) := by
  choose H h1 h2 h3 h4 h5 using exists_next hS L
  refine ⟨⟨H, h1, h2, h3, h4, fun τ i j z t hi hj ↦ ?_⟩, h5⟩
  by_cases hij : i = j
  · rw [hij]
  · obtain ⟨a, u, ha, e1, e2⟩ := exists_common hij hi hj
    rw [e1, e2, h5, h5, face_face i a τ, ha]

/-- **Moving simplices to the base point.**  If all spheres of dimension below `n` contract, there
are maps `ρ` on the singular simplices of every dimension that commute with the faces, take values
in the simplices with all points on at most `n` vertices at `x₀`, and fix those simplices. -/
theorem exists_retraction (hS : ∀ j < n, SpheresContract x₀ j) :
    ∃ ρ : ∀ k, C(Simp k, X) → C(Simp k, X), (∀ k σ, Good n x₀ (ρ k σ)) ∧
      (∀ k p σ, face p (ρ (k + 1) σ) = ρ k (face p σ)) ∧ ∀ k σ, Good n x₀ σ → ρ k σ = σ := by
  obtain ⟨L0⟩ := exists_level_zero hS
  choose next hnext using fun k (L : Level n x₀ k) ↦ exists_step hS L
  let Λ : ∀ k, Level n x₀ k := fun k ↦ Nat.rec (motive := fun k ↦ Level n x₀ k) L0 next k
  have hΛ : ∀ k σ p u t, (Λ (k + 1)).H σ (δ p u, t) = (Λ k).H (face p σ) (u, t) :=
    fun k ↦ hnext k (Λ k)
  refine ⟨fun k σ ↦ ⟨fun z ↦ (Λ k).H σ (z, (k : ℝ) + 1),
    ((Λ k).H σ).continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun k σ z hz ↦ (Λ k).good σ z hz, fun k p σ ↦ ContinuousMap.ext fun u ↦ ?_,
    fun k σ hσ ↦ ContinuousMap.ext fun z ↦ (Λ k).rest σ hσ z _⟩
  change (Λ (k + 1)).H σ (δ p u, ((k + 1 : ℕ) : ℝ) + 1) = (Λ k).H (face p σ) (u, (k : ℝ) + 1)
  rw [hΛ]
  exact (Λ k).stop _ u _ (by push_cast; linarith)

end AsphericalHopfQuestion.ZeroHomology
