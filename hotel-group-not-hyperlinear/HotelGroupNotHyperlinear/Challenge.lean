/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# A finitely presented group that is not sofic, not hyperlinear and not MF

Are all groups sofic (M. Gromov, B. Weiss), hyperlinear (A. Connes' embedding problem for groups),
or MF? `main_result` gives one finitely presented group that has none of the three properties.

It is not the first: that such groups exist is a theorem of R. Sauer and E. Schesler, with an
appendix by F. Fournier-Facio (arXiv:2610.09524, Theorem 1.4), and groups that are not sofic were
found before by OpenAI. The group here is another one, given by ten generators and finitely many
relations, and the proof is another proof.

The definitions of sofic and hyperlinear are those of V. Pestov, *Hyperlinear and sofic groups: a
brief guide*, Theorems 3.5 and 3.6 with Remark 3.7. The definition of MF is that of J. Carrión,
M. Dadarlat and C. Eckhardt, *On groups with quasidiagonal C*-algebras*, Definition 2.7.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `HotelGroupNotHyperlinear/Challenge.lean` and `HotelGroupNotHyperlinear/Distance.lean`)

set_option autoImplicit false

namespace HotelGroupNotHyperlinear

/-- The normalized Hamming distance: the proportion of points where two permutations differ. -/
noncomputable def permDist {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ) / n

/-- The normalized Hilbert–Schmidt distance of two unitary matrices. -/
noncomputable def hsDist {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) : ℝ :=
  √((∑ i, ∑ j, ‖u.1 i j - v.1 i j‖ ^ 2) / n)

open scoped Matrix.Norms.L2Operator in
/-- The distance of two unitary matrices in the operator norm: the greatest length of `u x - v x`
for vectors `x` of length `1`. -/
noncomputable def opDist {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) : ℝ := ‖u.1 - v.1‖

/-- A group is sofic if there is a `δ > 0` such that every finite subset has arbitrarily good
approximations by permutations of finite sets that keep different elements at distance at least `δ`
(Pestov, Theorem 3.5 and Remark 3.7). The number `δ` depends on the group only. -/
def IsSofic (G : Type) [Group G] : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (θ : G → Equiv.Perm (Fin n)),
    (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → permDist (θ g * θ h) (θ (g * h)) < ε) ∧
      (1 ∈ F → permDist (θ 1) 1 < ε) ∧
        ∀ g ∈ F, ∀ h ∈ F, g ≠ h → δ ≤ permDist (θ g) (θ h)

/-- A group is hyperlinear if there is a `δ > 0` such that every finite subset has arbitrarily good
approximations by unitary matrices that keep different elements at distance at least `δ`, for the
Hilbert–Schmidt distance (Pestov, Theorem 3.6 and Remark 3.7). -/
def IsHyperlinear (G : Type) [Group G] : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (θ : G → Matrix.unitaryGroup (Fin n) ℂ),
      (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → hsDist (θ g * θ h) (θ (g * h)) < ε) ∧
        (1 ∈ F → hsDist (θ 1) 1 < ε) ∧
          ∀ g ∈ F, ∀ h ∈ F, g ≠ h → δ ≤ hsDist (θ g) (θ h)

/-- A countable group is MF if it embeds in the unitary group of `∏ M_{d n}(ℂ) / ⨁ M_{d n}(ℂ)` for a
sequence of sizes `d n ≥ 1` (Carrión, Dadarlat and Eckhardt, Definition 2.7). The sequence
`θ 0 g, θ 1 g, …` represents the image of `g`. The second line says that `g ↦ θ g` respects products
in the quotient, and the last one that only `1` goes to `1`. -/
def IsMF (G : Type) [Group G] : Prop :=
  ∃ (d : ℕ → ℕ) (θ : ∀ n, G → Matrix.unitaryGroup (Fin (d n)) ℂ), (∀ n, 0 < d n) ∧
    (∀ g h, Filter.Tendsto (fun n => opDist (θ n g * θ n h) (θ n (g * h))) Filter.atTop (nhds 0)) ∧
      ∀ g, g ≠ 1 → ¬ Filter.Tendsto (fun n => opDist (θ n g) 1) Filter.atTop (nhds 0)

-- END SHARED BLOCK

namespace HotelGroupNotHyperlinear

/-- There is a finitely presented group that is not sofic, not hyperlinear and not MF. -/
theorem main_result : ∃ (G : Type) (_ : Group G),
    Group.IsFinitelyPresented G ∧ ¬ IsSofic G ∧ ¬ IsHyperlinear G ∧ ¬ IsMF G := by
  sorry

end HotelGroupNotHyperlinear
