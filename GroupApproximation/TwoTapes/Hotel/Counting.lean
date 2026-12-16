import GroupApproximation.TwoTapes.Hotel.CountDouble
import GroupApproximation.TwoTapes.Hotel.CountLin

/-!
# First proof: counting quiet matrices

The group of the hotel is not MF.  Call a space of `d × d` matrices *quiet* if `E(v) ^ 2 ≤ l |v| ^ 2` for all its
members `v`, and let `U` be a quiet space of the largest dimension `D`.

* Step 1, `exists_room`: copies are free, so in some room `i` the averages `Λ_i v` are much quieter than needed,
  for all `v` in a space `U₁ ⊆ U` of dimension more than `3 / 4 D` (linear algebra: `CountLin.lean`);
* Step 2, `op_double` in `CountDouble.lean`: a switch hidden in another room doubles this space: the matrices
  `Λ_i v + x' Λ_i w` form a space `U₂` of dimension more than `3 / 2 D`;
* Steps 3 and 4, `op_doubled_quiet` and `op_look` in `CountQuiet.lean`: `U₂` is quiet in room `i`, and what we see
  of it from room `i` is quiet.

So there is a quiet space of dimension more than `3 / 2 D`, but `D` was the largest dimension.

* `counting`: the count in one model, from what the four steps say about every good model;
* `awayOp`: in no model that is good in operator norm the matrix of `c` is near `-1`;
* `not_isOperatorMF`: if `c ≠ 1`, the group is not MF.

The order of the choices is that of the text: `K`, the number `n` of rooms, the averages `Λ_i` (that is `q`), then
`l`, then the error `ε`, then the model, then `U`, and at last the room `i`.
-/

open Filter Matrix
open Module (finrank)
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Matrices as vectors -/

section Vectors

variable {d : ℕ} {σ : Type} [Fintype σ]

/-- A matrix as a vector in a Hilbert space. -/
def asVec : Mat d →ₗ[ℂ] EuclideanSpace ℂ (Unit × Fin d × Fin d) :=
  lvec ∘ₗ LinearMap.pi fun _ : Unit => LinearMap.id

theorem norm_asVec (v : Mat d) : ‖asVec v‖ = mnorm v :=
  (lnorm_eq fun _ : Unit => v).symm.trans (lnorm_unit v)

theorem norm_asVec_sq (v : Mat d) : ‖asVec v‖ ^ 2 = msq v := by rw [norm_asVec, mnorm_sq]

theorem asVec_injective : Function.Injective (asVec (d := d)) :=
  (injective_iff_map_eq_zero (asVec (d := d))).2 fun v h =>
    eq_zero_of_mnorm (by rw [← norm_asVec, h, norm_zero])

/-- The changes of a matrix under a family of moves, as one vector. -/
def dispVec (r : σ → UMat d) : Mat d →ₗ[ℂ] EuclideanSpace ℂ (σ × Fin d × Fin d) :=
  lvec ∘ₗ LinearMap.pi fun t => conjLin (r t) - LinearMap.id

theorem norm_dispVec_sq (r : σ → UMat d) (v : Mat d) : ‖dispVec r v‖ ^ 2 = esqOne r v :=
  norm_lvec_sq fun t => conjLin (r t) v - v

theorem conjLin_injective (u : UMat d) : Function.Injective (conjLin u) :=
  (injective_iff_map_eq_zero (conjLin u)).2 fun v h =>
    eq_zero_of_mnorm (by rw [← mnorm_conjLin u v, h, mnorm_zero])

end Vectors

/-! ### The count in one model -/

section Count

variable {d : ℕ} {σ : Type} [Fintype σ]

/-- The multiples of the matrix `1` form a quiet space, as no move changes them. -/
theorem quiet_one (s : σ → UMat d) {l : ℝ} (hl : 0 ≤ l) :
    ∀ v ∈ Submodule.span ℂ {(1 : Mat d)}, esqOne s v ≤ l * msq v := by
  intro v hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have h1 : ∀ t, conjLin (s t) (c • (1 : Mat d)) = c • (1 : Mat d) := fun t => by
    have h2 : conjLin (s t) (1 : Mat d) = 1 := by
      change (s t : Mat d) * 1 * (s t : Mat d)ᴴ = 1
      rw [Matrix.mul_one, coe_mul_conjTranspose]
    rw [map_smul, h2]
  have h3 : esqOne s (c • (1 : Mat d)) = 0 := Finset.sum_eq_zero fun t _ => by
    rw [h1, sub_self, ← mnorm_sq, mnorm_zero, zero_pow two_ne_zero]
  rw [h3]
  exact mul_nonneg hl (msq_nonneg _)

/-- **Step 1.**  In some room `i` most of `U` is much quieter: `Λ_i v` has a small energy in room `i`, for all `v`
in a subspace of more than `3 / 4` of the dimension. -/
theorem exists_room {U : Submodule ℂ (Mat d)} (hD : 0 < finrank ℂ U) {n : ℕ} (hn : 0 < n)
    (r : Fin n → σ → UMat d) (Λ : Fin n → Mat d →ₗ[ℂ] Mat d) {l c : ℝ} (hl : 0 < l) (hc : c ≤ n * (l / 48))
    (hsum : ∀ v ∈ U, ∑ i, esqOne (r i) (Λ i v) ≤ c * msq v) :
    ∃ (i : Fin n) (U₁ : Submodule ℂ (Mat d)), U₁ ≤ U ∧ 3 * finrank ℂ U < 4 * finrank ℂ U₁ ∧
      ∀ v ∈ U₁, esqOne (r i) (Λ i v) ≤ l / 12 * msq v := by
  obtain ⟨i, U', h1, h2⟩ := exists_quiet_part (asVec ∘ₗ U.subtype) (asVec_injective.comp U.injective_subtype) hn
    (fun i => dispVec (r i) ∘ₗ Λ i ∘ₗ U.subtype) (t := l / 48) (by positivity) hc hD (fun v => by
      have h := hsum v v.2
      simp only [← norm_dispVec_sq, ← norm_asVec_sq] at h
      exact h)
  refine ⟨i, U'.map U.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨v, -, rfl⟩
    exact v.2
  · rw [Submodule.finrank_map_subtype_eq]
    exact h1
  · rintro _ ⟨v, hv, rfl⟩
    have h3 : ‖dispVec (r i) (Λ i (v : Mat d))‖ ^ 2 ≤ 4 * (l / 48) * ‖asVec (v : Mat d)‖ ^ 2 := h2 v hv
    rw [norm_dispVec_sq, norm_asVec_sq] at h3
    exact h3.trans_eq (by rw [U.subtype_apply]; ring)

/-- **The count.**  The hypotheses are what holds in every good model, for all quiet matrices and spaces: `hsum` is
"Copies are free", summed over the rooms, `hdouble` is Step 2, `hroom` is Step 3 and `hlook` is Step 4.  They
cannot all hold in one model. -/
theorem counting (hd : d ≠ 0) {n : ℕ} (hn : 0 < n) {s : σ → UMat d} {r : Fin n → σ → UMat d}
    {Λ : Fin n → Mat d →ₗ[ℂ] Mat d} {x : UMat d} {y : Fin n → UMat d} {l c : ℝ} (hl : 0 < l)
    (hc : c ≤ n * (l / 48))
    (hsum : ∀ v, esqOne s v ≤ l * msq v → ∑ i, esqOne (r i) (Λ i v) ≤ c * msq v)
    (hdouble : ∀ (i : Fin n) (U₁ : Submodule ℂ (Mat d)), (∀ v ∈ U₁, esqOne s v ≤ l * msq v) →
      ∀ m : ℕ, 3 * m < 4 * finrank ℂ U₁ → ∃ U₂ : Submodule ℂ (Mat d), 3 * m < 2 * finrank ℂ U₂ ∧
        ∀ u ∈ U₂, ∃ v ∈ U₁, ∃ w ∈ U₁, u = Λ i v + (x : Mat d) * Λ i w ∧ msq v + msq w ≤ 4 * msq u)
    (hroom : ∀ i v w, esqOne (r i) (Λ i v) ≤ l / 12 * msq v → esqOne (r i) (Λ i w) ≤ l / 12 * msq w →
      msq v + msq w ≤ 4 * msq (Λ i v + (x : Mat d) * Λ i w) →
      esqOne (r i) (Λ i v + (x : Mat d) * Λ i w) ≤ 3 / 4 * l * msq (Λ i v + (x : Mat d) * Λ i w))
    (hlook : ∀ i u, esqOne s (conjLin (y i) u) ≤ esqOne (r i) u + l / 4 * msq u) : False := by
  -- a quiet space of the largest dimension
  have hone := quiet_one s hl.le
  obtain ⟨U, hU, hmax⟩ := exists_max_finrank
    (P := fun U : Submodule ℂ (Mat d) => ∀ v ∈ U, esqOne s v ≤ l * msq v) ⟨_, hone⟩
  have hD : 0 < finrank ℂ U := by
    haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    have h1 := hmax _ hone
    rw [finrank_span_singleton (one_ne_zero : (1 : Mat d) ≠ 0)] at h1
    omega
  -- Steps 1 and 2
  obtain ⟨i, U₁, hle, hdim, hq⟩ := exists_room hD hn r Λ hl hc fun v hv => hsum v (hU v hv)
  obtain ⟨U₂, hdim₂, hpair⟩ := hdouble i U₁ (fun v hv => hU v (hle hv)) _ hdim
  -- Steps 3 and 4
  have hquiet : ∀ v ∈ U₂.map (conjLin (y i)), esqOne s v ≤ l * msq v := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, w, hw, e, h1⟩ := hpair u hu
    rw [e] at h1
    have h2 := hroom i v w (hq v hv) (hq w hw) h1
    rw [← e] at h2
    have h3 := hlook i u
    have h4 : msq (conjLin (y i) u) = msq u := msq_conj (y i) u
    rw [h4]
    linarith
  -- the new space is too large
  have h5 := hmax _ hquiet
  rw [← (Submodule.equivMapOfInjective (conjLin (y i)) (conjLin_injective (y i)) U₂).finrank_eq] at h5
  omega

end Count

/-! ### Good models -/

section Models

variable {S G : Type} [Fintype S] [Group G] (D : Hotel S G)

/-- **In a model that is good in operator norm, the matrix of `c` is not near `-1`.** -/
theorem awayOp (hS : Nonempty S) : Lamps.AwayOp D.c := by
  -- the number of rooms, the averages, the level of quietness, the error
  obtain ⟨K, hK, h⟩ := op_copies_free D hS
  obtain ⟨n, hn⟩ := exists_nat_ge (100 * K + 1)
  have hn0 : 0 < n := by
    have h0 : (0 : ℝ) < n := by linarith
    exact_mod_cast h0
  obtain ⟨q, _, _, h1⟩ := h n
  obtain ⟨l, hl, h2⟩ := op_double D hS n q n
  have hl100 : 0 < l / 100 := by positivity
  have hl4 : 0 < l / 4 := by positivity
  -- the switch is hidden in the next room
  have hk : ∀ i : Fin n, n ≠ (i : ℕ) := fun i => i.2.ne'
  refine awayOp_of_lateOp D.c_sq (fun g => (D.c_comm g).eq) (ε := 1 / 20) (by norm_num) ?_
  filter_upwards [h1 (l / 100) hl100, h2, op_turn D n, op_doubled_quiet D hS n q n hk hl, op_look D n hl4]
    with M m1 m2 m3 m4 m5 hd hc
  have hKl : 0 ≤ K * l := mul_nonneg hK hl.le
  have hnl : (100 * K + 1) * l ≤ n * l := mul_le_mul_of_nonneg_right hn hl.le
  refine counting (s := Lamps.fam M D.s) (r := fun i => Lamps.fam M fun t => D.copy i (D.s t))
    (Λ := fun i => avgLin M.2 (D.Lam q i)) (x := M.2 (D.sw n)) (y := fun i => M.2 (D.σ * D.p i))
    (c := K * l + l / 100) hd hn0 hl (by linarith) (fun v hv => ?_) (m2 (m3 hc)) m4 m5
  refine (m1 v).1.trans ?_
  have h3 := mul_le_mul_of_nonneg_left hv hK
  linarith

/-- If there are no programs, then `c = 1`: the check is trivial and still turns the switch. -/
theorem nonempty_of_ne (hc : D.c ≠ 1) : Nonempty S := by
  by_contra h
  haveI := not_nonempty_iff.1 h
  have hz := D.z_mem
  rw [Set.range_eq_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hz
  have h1 := D.sign
  rw [hz, mul_one, D.σ_sq, one_mul, mul_one] at h1
  exact hc (mul_right_cancel (b := D.x) (by rw [one_mul]; exact h1.symm))

/-- **The group is not MF.** -/
theorem not_isOperatorMF (hc : D.c ≠ 1) : ¬ IsOperatorMF G := (awayOp D (nonempty_of_ne D hc)).not_isOperatorMF hc

end Models

end

end GroupApproximation.TwoTapes.Hotel
