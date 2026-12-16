import GroupApproximation.TwoTapes.Cheap.Levels
import GroupApproximation.TwoTapes.Cheap.Low

/-!
# The count

Everything here is about matrices of one size.  Let `P` be the factor that keeps the part near `c = 1`, and call

  `Q v = esqOne s v + 500 ^ 2 * msq (P * v)`

the *noise* of `v`.  This is the square of the length of `quietVec s P v`, a linear function of `v`.  Let `U` be the space of the
eigenvectors of `Q` with eigenvalue at most `l`, and `D` its dimension.

* `D > 0`, by `htest`;
* in some room `i` more than `3/4 D` dimensions of `U` have little energy (`Hotel.exists_room`); call them `U₁`;
* three matrices of `U₁` give one matrix `u = Λ v₀ + x₁ * Λ v₁ + x₂ * Λ v₂` of little energy, and nothing is lost (`hthree`);
  this makes more than `9/4 D` dimensions;
* so there is such a `u ≠ 0` for which `2 D` linear conditions hold: both pieces of `u` away from `c = 1`, one of them after a
  doubling, are orthogonal to `U`.  This is impossible (`hpieces`).
-/

open Filter Matrix
open Module (finrank)
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Cheap

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {σ : Type} [Fintype σ]

/-- The parts of the noise. -/
def noisePart (s : σ → UMat d) (P : Mat d) : Option σ → Mat d →ₗ[ℂ] Mat d
  | none => (500 : ℂ) • mulLin P
  | some t => conjLin (s t) - LinearMap.id

/-- The noise, as one vector. -/
def quietVec (s : σ → UMat d) (P : Mat d) : Mat d →ₗ[ℂ] EuclideanSpace ℂ (Option σ × Fin d × Fin d) :=
  lvec ∘ₗ LinearMap.pi (noisePart s P)

theorem norm_quietVec_sq (s : σ → UMat d) (P v : Mat d) :
    ‖quietVec s P v‖ ^ 2 = esqOne s v + 500 ^ 2 * msq (P * v) := by
  have h1 : ‖quietVec s P v‖ ^ 2 = ∑ o, msq (noisePart s P o v) := norm_lvec_sq fun o => noisePart s P o v
  have h2 : msq (noisePart s P none v) = 500 ^ 2 * msq (P * v) := by
    have h3 : mnorm ((500 : ℂ) • (P * v)) = ‖(500 : ℂ)‖ * mnorm (P * v) := mnorm_csmul _ _
    have h4 : ‖(500 : ℂ)‖ = 500 := by norm_num
    show msq ((500 : ℂ) • (P * v)) = 500 ^ 2 * msq (P * v)
    rw [← mnorm_sq ((500 : ℂ) • (P * v)), h3, h4, mul_pow, mnorm_sq]
  have h5 : ∑ t, msq (noisePart s P (some t) v) = esqOne s v := rfl
  rw [h1, Fintype.sum_option, h2, h5, add_comm]

/-- **The count.**  The hypotheses are what holds in every good model in which `c` is not close to `1`.  They cannot all hold. -/
theorem counting {n : ℕ} (hn : 0 < n) {s : σ → UMat d} {r : Fin n → σ → UMat d} {Λ : Fin n → Mat d →ₗ[ℂ] Mat d}
    {x₁ x₂ τ : UMat d} {g : Fin n → UMat d} {P F₁ F₂ : Mat d} {l c : ℝ} (hl : 0 < l) (hc : c ≤ n * (l / 400000))
    (hsum : ∀ v, esqOne s v ≤ l * msq v → ∑ i, esqOne (r i) (Λ i v) ≤ c * msq v)
    (htest : ∃ v, esqOne s v + 500 ^ 2 * msq (P * v) < l * msq v)
    (hthree : ∀ (i : Fin n) (v₀ v₁ v₂ u : Mat d), u = Λ i v₀ + (x₁ : Mat d) * Λ i v₁ + (x₂ : Mat d) * Λ i v₂ →
      (∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ →
        esqOne s v + 500 ^ 2 * msq (P * v) ≤ l * msq v ∧ esqOne (r i) (Λ i v) ≤ l / 100000 * msq v) →
      mnorm v₀ + mnorm v₁ + mnorm v₂ ≤ 34 * mnorm u ∧
        esqOne s (conjLin (g i) u) + msq (P * conjLin (g i) u) ≤ l / 3 * msq (conjLin (g i) u))
    (hpieces : ∀ w : Mat d, esqOne s w + msq (P * w) ≤ l / 3 * msq w →
      l * msq (F₁ * w) ≤ esqOne s (conjLin τ (F₁ * w)) + 500 ^ 2 * msq (P * conjLin τ (F₁ * w)) →
      l * msq (F₂ * w) ≤ esqOne s (F₂ * w) + 500 ^ 2 * msq (P * (F₂ * w)) → msq w = 0) : False := by
  -- the space `U` of little noise, and the coordinates in its directions
  obtain ⟨κ, hκ, U, π, hdim, hlow', hhigh'⟩ := exists_low (asVec (d := d)) asVec_injective (quietVec s P) l
  have hlow : ∀ v ∈ U, esqOne s v + 500 ^ 2 * msq (P * v) ≤ l * msq v := fun v hv => by
    have h := hlow' v hv
    rwa [norm_quietVec_sq, norm_asVec_sq] at h
  have hhigh : ∀ v, π v = 0 → l * msq v ≤ esqOne s v + 500 ^ 2 * msq (P * v) := fun v hv => by
    have h := hhigh' v hv
    rwa [norm_quietVec_sq, norm_asVec_sq] at h
  have hpos : 0 < finrank ℂ U := by
    rcases Nat.eq_zero_or_pos (finrank ℂ U) with h0 | h0
    · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 (hdim.symm.trans h0)
      obtain ⟨v, hv⟩ := htest
      exact absurd (hhigh v (funext fun k => isEmptyElim k)) (not_le.2 hv)
    · exact h0
  -- a room in which most of `U` has little energy
  obtain ⟨i, U₁, hle, hdim₁, hq⟩ := exists_room hpos hn r Λ (l := 12 * (l / 100000)) (c := c) (by positivity)
    (hc.trans_eq (by ring)) fun v hv => hsum v (by linarith [hlow v hv, msq_nonneg (P * v)])
  have hcard : 2 * Fintype.card κ < 3 * finrank ℂ U₁ := by
    rw [hdim] at hdim₁ hpos
    omega
  -- three matrices of `U₁` and two times `D` conditions
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Mat d × Mat d × Mat d →ₗ[ℂ] Mat d, ∀ v₀ v₁ v₂,
      Ψ (v₀, v₁, v₂) = conjLin (g i) (Λ i v₀ + (x₁ : Mat d) * Λ i v₁ + (x₂ : Mat d) * Λ i v₂) :=
    ⟨conjLin (g i) ∘ₗ (Λ i ∘ₗ LinearMap.fst ℂ (Mat d) (Mat d × Mat d)
      + mulLin (x₁ : Mat d) ∘ₗ Λ i ∘ₗ LinearMap.fst ℂ (Mat d) (Mat d) ∘ₗ LinearMap.snd ℂ (Mat d) (Mat d × Mat d)
      + mulLin (x₂ : Mat d) ∘ₗ Λ i ∘ₗ LinearMap.snd ℂ (Mat d) (Mat d) ∘ₗ LinearMap.snd ℂ (Mat d) (Mat d × Mat d)),
      fun _ _ _ => rfl⟩
  obtain ⟨v₀, h0, v₁, h1, v₂, h2, hne, hp1, hp2⟩ :=
    exists_triple hcard Ψ (π ∘ₗ conjLin τ ∘ₗ mulLin F₁) (π ∘ₗ mulLin F₂)
  rw [hΨ] at hp1 hp2
  obtain ⟨u, hu⟩ : ∃ u, u = Λ i v₀ + (x₁ : Mat d) * Λ i v₁ + (x₂ : Mat d) * Λ i v₂ := ⟨_, rfl⟩
  rw [← hu] at hp1 hp2
  obtain ⟨hlen, hw⟩ := hthree i v₀ v₁ v₂ u hu fun v hv => by
    have hvU : v ∈ U₁ := by
      rcases hv with h | h | h
      · rw [h]; exact h0
      · rw [h]; exact h1
      · rw [h]; exact h2
    exact ⟨hlow v (hle hvU), by linarith [hq v hvU]⟩
  -- the two pieces are orthogonal to `U`, so `u = 0`
  have h3 : l * msq (F₁ * conjLin (g i) u) ≤ esqOne s (conjLin τ (F₁ * conjLin (g i) u))
      + 500 ^ 2 * msq (P * conjLin τ (F₁ * conjLin (g i) u)) := by
    have h4 := hhigh (conjLin τ (F₁ * conjLin (g i) u)) hp1
    have h5 : msq (conjLin τ (F₁ * conjLin (g i) u)) = msq (F₁ * conjLin (g i) u) := msq_conj τ _
    rwa [h5] at h4
  have h6 : msq u = 0 := (msq_conj (g i) u).symm.trans (hpieces _ hw h3 (hhigh (F₂ * conjLin (g i) u) hp2))
  have h7 : mnorm u = 0 := by rw [mnorm, h6, Real.sqrt_zero]
  rw [h7, mul_zero] at hlen
  have a0 := mnorm_nonneg v₀
  have a1 := mnorm_nonneg v₁
  have a2 := mnorm_nonneg v₂
  exact hne ⟨eq_zero_of_mnorm (by linarith), eq_zero_of_mnorm (by linarith), eq_zero_of_mnorm (by linarith)⟩

end

end GroupApproximation.TwoTapes.Cheap
