import GroupApproximation.TwoTapes.Hotel.CountDouble
import GroupApproximation.TwoTapes.Hotel.CountLin

/-!
# First proof: counting quiet matrices

The group of the hotel is not MF.  Call a space of `d × d` matrices *quiet* if `E(v) ^ 2 ≤ l |v| ^ 2` for all its
members `v`, and let `U` be a quiet space of the largest dimension `D`.  The numbers are those of the text.

* Step 1, `exists_room`: copies are free, so if there are `n ≥ 6 K` rooms, then in some room `i` the averages `Λ_i v`
  are quieter than needed, `E_i (Λ_i v) ^ 2 ≤ 7 / 10 l |v| ^ 2`, for all `v` in a space `U₁ ⊆ U` of dimension more
  than `3 / 4 D` (linear algebra: `CountLin.lean`);
* Step 2, `op_perp` and `op_double` in `CountDouble.lean`: let `x'` be a switch hidden in another room, `z'` its check
  and `P = (1 + z') / 2`.  Then `P Λ_i v` and `x' P Λ_i w` are nearly perpendicular, so the matrices
  `u = P Λ_i v + x' P Λ_i w` form a space `U₂` of dimension more than `3 / 2 D`;
* Step 3, `op_doubled_quiet` in `CountQuiet.lean`: `E_i (u) ^ 2` is at most `E_i (Λ_i v) ^ 2 + E_i (Λ_i w) ^ 2`, up to a
  small error.  With Steps 1 and 2 this gives `E_i (u) ^ 2 ≤ 9 / 10 l |u| ^ 2` for all `u` in `U₂` (in `counting`);
* Step 4, `op_look` in `CountQuiet.lean`: what we see of `U₂` from room `i` is quiet.

So there is a quiet space of dimension more than `3 / 2 D`, but `D` was the largest dimension.

* `counting`: the count in one model, from what the four steps say about every good model;
* `awayOp_of_free`: if copies are free for `n ≥ 6 K` rooms with the number `K`, then in no model that is good in
  operator norm the matrix of `c` is near `-1`;
* `awayOp`: the same without conditions, as some `K` exists;
* `not_isOperatorMF`: if `c ≠ 1`, the group is not MF.

The order of the choices is that of the text: `K`, the number `n` of rooms, the averages `Λ_i` (that is `q`), then
`l`, then the error `κ`, then the model, then `U`, and at last the room `i`.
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

/-- **Step 1.**  In some room `i` most of `U` is quieter: `E_i (Λ_i v) ^ 2 ≤ 4 t |v| ^ 2` for all `v` in a subspace of
more than `3 / 4` of the dimension.  The proof uses this with `4 t = 7 / 10 l`. -/
theorem exists_room {U : Submodule ℂ (Mat d)} (hD : 0 < finrank ℂ U) {n : ℕ} (hn : 0 < n)
    (r : Fin n → σ → UMat d) (Λ : Fin n → Mat d →ₗ[ℂ] Mat d) {t c : ℝ} (ht : 0 < t) (hc : c ≤ n * t)
    (hsum : ∀ v ∈ U, ∑ i, esqOne (r i) (Λ i v) ≤ c * msq v) :
    ∃ (i : Fin n) (U₁ : Submodule ℂ (Mat d)), U₁ ≤ U ∧ 3 * finrank ℂ U < 4 * finrank ℂ U₁ ∧
      ∀ v ∈ U₁, esqOne (r i) (Λ i v) ≤ 4 * t * msq v := by
  obtain ⟨i, U', h1, h2⟩ := exists_quiet_part (asVec ∘ₗ U.subtype) (asVec_injective.comp U.injective_subtype) hn
    (fun i => dispVec (r i) ∘ₗ Λ i ∘ₗ U.subtype) ht hc hD (fun v => by
      have h := hsum v v.2
      simp only [← norm_dispVec_sq, ← norm_asVec_sq] at h
      exact h)
  refine ⟨i, U'.map U.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨v, -, rfl⟩
    exact v.2
  · rw [Submodule.finrank_map_subtype_eq]
    exact h1
  · rintro _ ⟨v, hv, rfl⟩
    have h3 : ‖dispVec (r i) (Λ i (v : Mat d))‖ ^ 2 ≤ 4 * t * ‖asVec (v : Mat d)‖ ^ 2 := h2 v hv
    rw [norm_dispVec_sq, norm_asVec_sq] at h3
    exact h3

/-- **The count.**  The hypotheses are what holds in every good model, for all quiet matrices and spaces; here `V i`
is `P Λ_i`.  `hsum` is "Copies are free", summed over the rooms, `hdouble` is Step 2, `hroom` is Step 3 and `hlook` is
Step 4.  They cannot all hold in one model. -/
theorem counting (hd : d ≠ 0) {n : ℕ} (hn : 0 < n) {s : σ → UMat d} {r : Fin n → σ → UMat d}
    {Λ V : Fin n → Mat d →ₗ[ℂ] Mat d} {x : UMat d} {y : Fin n → UMat d} {l c : ℝ} (hl : 0 < l)
    (hc : c ≤ n * (7 / 40 * l))
    (hsum : ∀ v, esqOne s v ≤ l * msq v → ∑ i, esqOne (r i) (Λ i v) ≤ c * msq v)
    (hdouble : ∀ (i : Fin n) (U₁ : Submodule ℂ (Mat d)), (∀ v ∈ U₁, esqOne s v ≤ l * msq v) →
      ∃ U₂ : Submodule ℂ (Mat d), finrank ℂ U₂ = 2 * finrank ℂ U₁ ∧
        ∀ u ∈ U₂, ∃ v ∈ U₁, ∃ w ∈ U₁, u = V i v + (x : Mat d) * V i w ∧ 4 / 5 * (msq v + msq w) ≤ msq u)
    (hroom : ∀ i v w, esqOne (r i) (V i v + (x : Mat d) * V i w)
      ≤ esqOne (r i) (Λ i v) + esqOne (r i) (Λ i w) + l / 50 * (msq v + msq w))
    (hlook : ∀ i u, esqOne s (conjLin (y i) u) ≤ esqOne (r i) u + l / 10 * msq u) : False := by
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
  obtain ⟨i, U₁, hle, hdim, hq⟩ := exists_room hD hn r Λ (by positivity) hc fun v hv => hsum v (hU v hv)
  obtain ⟨U₂, hdim₂, hpair⟩ := hdouble i U₁ fun v hv => hU v (hle hv)
  -- Steps 3 and 4
  have hquiet : ∀ v ∈ U₂.map (conjLin (y i)), esqOne s v ≤ l * msq v := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, w, hw, e, h1⟩ := hpair u hu
    have h2 : esqOne (r i) u ≤ 9 / 10 * l * msq u := by
      have h3 := hroom i v w
      rw [← e] at h3
      linarith [hq v hv, hq w hw, mul_le_mul_of_nonneg_left h1 hl.le]
    have h4 : msq (conjLin (y i) u) = msq u := msq_conj (y i) u
    rw [h4]
    linarith [hlook i u]
  -- the new space is too large
  have h5 := hmax _ hquiet
  rw [← (Submodule.equivMapOfInjective (conjLin (y i)) (conjLin_injective (y i)) U₂).finrank_eq] at h5
  omega

end Count

/-! ### Good models -/

section Models

variable {S G : Type} [Fintype S] [Group G] (D : Hotel S G)

/-- "Copies are free" for `n` rooms, with the number `K` and the averages `Λ_i = D.Lam q i`, for all matrices `v` in
every model that is good enough in operator norm, up to `ε |v| ^ 2`. -/
def FreeOne (K : ℝ) (n q : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M in lateOp G, ∀ v : Mat M.1,
    ∑ i : Fin n, esqOne (Lamps.fam M fun t => D.copy i (D.s t)) (avgLin M.2 (D.Lam q i) v)
      ≤ K * esqOne (Lamps.fam M D.s) v + ε * msq v

/-- **The first proof works with every `n ≥ 6 K`.**  If copies are free for `n` rooms with the number `K`, then in
no model that is good in operator norm the matrix of `c` is near `-1`.  The condition `0 < n` follows from the other one
if `K > 0`. -/
theorem awayOp_of_free (hS : Nonempty S) {K : ℝ} (hK : 0 ≤ K) {n q : ℕ} (h : D.FreeOne K n q)
    (hn : 6 * K ≤ n) (hn0 : 0 < n) : Lamps.AwayOp D.c := by
  -- the level of quietness, the error; the switch is hidden in the next room
  obtain ⟨l, hl, h2⟩ := op_double D hS n q n
  obtain ⟨κ, hκ, hκ1, hκl⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 20 ∧ 24 * Fintype.card S * κ ≤ l / 50 := by
    have hc : (0 : ℝ) < 1200 * Fintype.card S + 1 := by positivity
    have h1 := (le_div_iff₀ hc).1 (min_le_right (1 / 20 : ℝ) (l / (1200 * Fintype.card S + 1)))
    have h3 : (0 : ℝ) < min (1 / 20) (l / (1200 * Fintype.card S + 1)) := lt_min (by norm_num) (div_pos hl hc)
    exact ⟨_, h3, min_le_left _ _, by linarith⟩
  have hl120 : 0 < l / 120 := by positivity
  have hl10 : 0 < l / 10 := by positivity
  have hk : ∀ i : Fin n, n ≠ (i : ℕ) := fun i => i.2.ne'
  refine awayOp_of_lateOp D.c_sq (fun g => (D.c_comm g).eq) (ε := κ / 8) (by positivity) ?_
  filter_upwards [h (l / 120) hl120, h2, op_perp D n hκ, op_doubled_quiet D n n hk hκ (hκ1.trans (by norm_num)),
    op_look D n hl10] with M m1 m2 m3 m4 m5 hd hc
  have hp := m3 hc
  have hnl : 6 * K * l ≤ n * l := mul_le_mul_of_nonneg_right hn hl.le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hnl1 : 1 * l ≤ n * l := mul_le_mul_of_nonneg_right hn1 hl.le
  refine counting (s := Lamps.fam M D.s) (r := fun i => Lamps.fam M fun t => D.copy i (D.s t))
    (Λ := fun i => avgLin M.2 (D.Lam q i)) (V := fun i => halfLin (M.2 (D.check n)) ∘ₗ avgLin M.2 (D.Lam q i))
    (x := M.2 (D.sw n)) (y := fun i => M.2 (D.σ * D.p i)) (c := K * l + l / 120) hd hn0 hl (by linarith)
    (fun v hv => ?_) (m2 κ hκ1 hp) (fun i v w => ?_) m5
  · refine (m1 v).trans ?_
    have h3 := mul_le_mul_of_nonneg_left hv hK
    linarith
  · refine (m4 hp i (avgLin M.2 (D.Lam q i) v) (avgLin M.2 (D.Lam q i) w)).trans (add_le_add le_rfl ?_)
    exact mul_le_mul hκl (add_le_add (msq_avgLin_le M.2 (D.isAvg_Lam q i hS) v)
      (msq_avgLin_le M.2 (D.isAvg_Lam q i hS) w)) (add_nonneg (msq_nonneg _) (msq_nonneg _)) (by positivity)

/-- **In a model that is good in operator norm, the matrix of `c` is not near `-1`.** -/
theorem awayOp (hS : Nonempty S) : Lamps.AwayOp D.c := by
  obtain ⟨K, hK, h⟩ := op_copies_free D hS
  obtain ⟨n, hn⟩ := exists_nat_ge (6 * K + 1)
  obtain ⟨q, _, _, h1⟩ := h n
  have hn0 : (0 : ℝ) < n := by linarith
  exact awayOp_of_free D hS hK (fun ε hε => (h1 ε hε).mono fun M hM v => (hM v).1) (by linarith)
    (by exact_mod_cast hn0)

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
