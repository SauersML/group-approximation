import GroupApproximation.TwoTapes.Hotel.FillClose
import GroupApproximation.TwoTapes.Hotel.Patterns
import GroupApproximation.TwoTapes.Hotel.Unbeaten
import GroupApproximation.TwoTapes.Hotel.View

/-!
# Second proof: weighing instead of counting, as in the text

This is the section "The end of the proof" of version 14 of the text, for one model.  `PatternRooms` states what one
good model of the group delivers if it sends `c` close to `-1`: `n` rooms for the copies, and five rooms with a hidden
switch each.  `LatePatterns.lean` proves this, and `no_rooms` shows that it is impossible.

| in the text | in Lean |
|---|---|
| the pattern `x_I`, for a set `I` of the five switches | `x b`, with `b α = true` if `α` is in `I` |
| `Y`, the mixture of the copies `p_j X` | `copies` |
| `Y_i`, the mixture of the `p_j Λ_i X` with `j ≠ i` | `hung` |
| `V_i = σ p_i H(Y_i)`, the view from room `i` | `seen` |
| `V`, the average view, and `V⁺` | `average`, and `fill η` of it |
| `F`, the mixture of the `σ p_i H` | `simple` |
| Claim 1: `V⁺` is quiet | `good_filled` |
| Claim 2: `V⁺` is close to `F` | `lnorm_filled_sub_le` |
| Claim 3: `H` is finer than `Y` | `switches_noticed` |
| the end, from the three claims | `no_rooms` |

Scores in Lean are those of the text times `d`.
-/

open Matrix
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Bounded lists -/

section Lists

variable {d : ℕ} {ι κ A : Type*} [Fintype ι] [Fintype κ] [Fintype A]

theorem bdd_of_cov {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) (hY : Bdd Y) : Bdd X :=
  ⟨by rw [gramR_congr h]; exact hY.1, by rw [gramL_congr h]; exact hY.2⟩

theorem lnorm_congr {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) : lnorm X = lnorm Y := by
  rw [lnorm, lnorm, lsq_eq_gramR, lsq_eq_gramR, gramR_congr h]

/-- `H(Y)` is bounded if `Y` is. -/
theorem bdd_hidden [Nonempty A] (x : A → UMat d) {Y : ι → Mat d} (hY : Bdd Y) : Bdd (hidden x Y) :=
  Bdd.lavg fun e => (bdd_mulu (bdd_cube hY) (x e)).lmul (bdd_cube hY)

theorem lnorm_hidden_sub_le_of_bdd (x : A → UMat d) {Y Y' : ι → Mat d} (hY : Bdd Y) (hY' : Bdd Y') :
    lnorm (hidden x Y - hidden x Y') ≤ 6 * lnorm (Y - Y') := by
  have h := hidden_close (x := x) (x' := x) hY hY' le_rfl fun e => by rw [sub_self, mnorm_zero]
  rwa [zero_add] at h

theorem nonempty_ne [DecidableEq κ] (i : κ) (hκ : 1 < Fintype.card κ) : Nonempty {j : κ // j ≠ i} := by
  haveI := Fintype.one_lt_card_iff_nontrivial.1 hκ
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨⟨j, hj⟩⟩

/-- A mixture of bounded lists without the room `i` is bounded. -/
theorem bdd_drop [DecidableEq κ] {X : κ → ι → Mat d} (hX : ∀ k, Bdd (X k)) (i : κ) (hκ : 1 < Fintype.card κ) :
    Bdd (wcat (dropAmp i) X) := by
  haveI := nonempty_ne i hκ
  exact bdd_of_cov (cov_drop X i) (Bdd.lavg fun j => hX j.1)

/-- If the lists in the rooms change by at most `r`, then so does their mixture without the room `i`. -/
theorem lnorm_drop_sub_le [DecidableEq κ] (X Y : κ → ι → Mat d) (i : κ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k, lnorm (X k - Y k) ≤ r) : lnorm (wcat (dropAmp i) X - wcat (dropAmp i) Y) ≤ r := by
  have e1 : wcat (dropAmp i) X - wcat (dropAmp i) Y = wcat (dropAmp i) fun k => X k - Y k := by
    funext p
    simp only [wcat, lcat, Pi.sub_apply, Pi.smul_apply, smul_sub]
  have e2 : (lavg fun j : {j : κ // j ≠ i} => X j.1 - Y j.1)
      = (lavg fun j : {j : κ // j ≠ i} => X j.1) - lavg fun j : {j : κ // j ≠ i} => Y j.1 := by
    funext p
    simp only [lavg, lcat, Pi.sub_apply, Pi.smul_apply, smul_sub]
  rw [e1, lnorm_congr (cov_drop (fun k => X k - Y k) i), e2]
  exact lnorm_lavg_sub_le hr fun j => h j.1

theorem energy_unit (u : UMat d) (Z : ι → Mat d) : energy (fun _ : Unit => u) Z = lnorm (lconj u Z - Z) := by
  rw [energy, esq, Fintype.sum_unique, lnorm]

/-- A move that disturbs what hangs in the other rooms by at most `r` disturbs their mixture by at most `r`. -/
theorem lnorm_move_drop_le [DecidableEq κ] (u : UMat d) (X : κ → ι → Mat d) (i : κ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j, j ≠ i → lnorm (lconj u (X j) - X j) ≤ r) :
    lnorm (lconj u (wcat (dropAmp i) X) - wcat (dropAmp i) X) ≤ r := by
  rw [← energy_unit]
  exact energy_drop_le _ X i hr fun j hj => by rw [energy_unit]; exact h j hj

end Lists

/-! ### The rooms -/

/-- Data at one term of a model: `n` rooms for the copies, and five rooms with a hidden switch each. -/
structure PatternRooms (S : Type) [Fintype S] (d n : ℕ) (K C ε : ℝ) where
  /-- the programs -/
  g : S → UMat d
  /-- the swap `σ` -/
  u : UMat d
  /-- the swaps `p i` -/
  r : Fin n → UMat d
  /-- the copies of the programs in the room `i` -/
  c : Fin n → S → UMat d
  /-- the patterns: `b α = true` if the switch `α` is used -/
  x : (Fin 5 → Bool) → UMat d
  /-- the checks -/
  w : Fin 5 → UMat d
  /-- the averages `Λ_i` -/
  L : Fin n → Mat d →ₗ[ℂ] Mat d
  u_sq : u * u = 1
  r_sq : ∀ i, r i * r i = 1
  x_herm : ∀ b, (x b : Mat d)ᴴ = (x b : Mat d)
  w_herm : ∀ α, (w α : Mat d)ᴴ = (w α : Mat d)
  L_star : ∀ i m, (L i m)ᴴ = L i mᴴ
  L_bdd : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → Bdd fun j => L i (Z j)
  /-- `Λ_i` hardly moves a quiet list -/
  near : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → lnorm ((fun j => L i (Z j)) - Z) ≤ C * energy g Z + ε
  /-- copies are free -/
  free : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → ∑ i, esq (c i) (fun j => L i (Z j)) ≤ K * esq g Z + ε
  /-- a program, seen through `σ p_i`, does to what hangs in the room `j` what its copy in the room `i` does -/
  hang : ∀ i j, j ≠ i → ∀ (t : S) (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z →
    lnorm (lconj ((u * r i)⁻¹ * g t * (u * r i)) (lconj (r j) Z) - lconj (r j) Z) ≤ lnorm (lconj (c i t) Z - Z) + ε
  /-- a program, seen through `σ p_i`, does not feel the patterns -/
  blind : ∀ i t b, mnorm (((((u * r i)⁻¹ * g t * (u * r i)) * x b * ((u * r i)⁻¹ * g t * (u * r i))⁻¹ : UMat d)
    : Mat d) - (x b : Mat d)) ≤ ε
  /-- the checks hardly move what hangs in the rooms, if it is quiet -/
  check : ∀ α i (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z →
    lnorm (lconj (w α) (lconj (r i) Z) - lconj (r i) Z) ≤ C * energy g Z + ε
  /-- a check notices the patterns that use its switch -/
  minus : ∀ α b, b α = true → mnorm ((w α : Mat d) * (x b : Mat d) * (w α : Mat d) + (x b : Mat d)) ≤ ε
  /-- and no other patterns -/
  plus : ∀ α b, b α = false → mnorm ((w α : Mat d) * (x b : Mat d) * (w α : Mat d) - (x b : Mat d)) ≤ ε

namespace PatternRooms

variable {S : Type} [Fintype S] {d n : ℕ} {K C ε : ℝ} (R : PatternRooms S d n K C ε)

/-! ### The view from a room -/

section view

variable {J : Type} [Fintype J] (X : J → Mat d)

/-- `Λ_i X`: this is `X`, made ready to be looked at from room `i`. -/
def ready (i : Fin n) : J → Mat d := fun k => R.L i (X k)

/-- `Y`: the mixture of the copies `p_j X`. -/
def copies : Fin n × J → Mat d := lavg fun j => lconj (R.r j) X

/-- `Y_i`: what hangs in the rooms when we look from room `i`.  The list `Λ_i X` hangs in all rooms but room `i`. -/
def hung (i : Fin n) : Fin n × J → Mat d := wcat (dropAmp i) fun j => lconj (R.r j) (R.ready X i)

/-- `V_i = σ p_i H(Y_i)`: the view from room `i`. -/
def seen (i : Fin n) : (Fin 5 → Bool) × ((((Fin n × J) × (Fin n × J)) × (Fin n × J))
    × (((Fin n × J) × (Fin n × J)) × (Fin n × J))) → Mat d := lconj (R.u * R.r i) (hidden R.x (R.hung X i))

/-- `V`: the average view. -/
def average : Fin n × ((Fin 5 → Bool) × ((((Fin n × J) × (Fin n × J)) × (Fin n × J))
    × (((Fin n × J) × (Fin n × J)) × (Fin n × J)))) → Mat d := lavg (R.seen X)

/-- `F`: what the rooms would see if `X` itself hung in all rooms. -/
def simple : Fin n × ((Fin 5 → Bool) × ((((Fin n × J) × (Fin n × J)) × (Fin n × J))
    × (((Fin n × J) × (Fin n × J)) × (Fin n × J)))) → Mat d :=
  lavg fun i => lconj (R.u * R.r i) (hidden R.x (R.copies X))

variable {X} (hn : 2 ≤ n)

theorem lsym_ready (hs : LSym X) (i : Fin n) : LSym (R.ready X i) := by
  have e : ladj (R.ready X i) = fun j => R.L i (ladj X j) := funext fun j => R.L_star i (X j)
  rw [LSym, e]
  exact cov_map_congr (R.L i) hs

theorem lsym_hung (hs : LSym X) (i : Fin n) : LSym (R.hung X i) :=
  lsym_wcat fun j => (R.lsym_ready hs i).lconj (R.r j)

theorem lsym_average (hs : LSym X) : LSym (R.average X) :=
  LSym.lavg fun i => (lsym_hidden R.x_herm (R.lsym_hung hs i)).lconj _

theorem bdd_ready (hf : Full X) (i : Fin n) : Bdd (R.ready X i) := R.L_bdd i J X hf.bdd

include hn

theorem one_lt_card : 1 < Fintype.card (Fin n) := by
  rw [Fintype.card_fin]
  omega

theorem nonempty_rooms : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩

theorem full_copies (hf : Full X) : Full (R.copies X) := by
  haveI := nonempty_rooms hn
  exact Full.lavg fun j => hf.lconj (R.r j)

theorem bdd_hung (hf : Full X) (i : Fin n) : Bdd (R.hung X i) :=
  bdd_drop (fun j => (R.bdd_ready hf i).lconj (R.r j)) i (one_lt_card hn)

theorem bdd_average (hf : Full X) : Bdd (R.average X) := by
  haveI := nonempty_rooms hn
  exact Bdd.lavg fun i => (bdd_hidden R.x (R.bdd_hung hn hf i)).lconj _

theorem full_simple (hf : Full X) : Full (R.simple X) := by
  haveI := nonempty_rooms hn
  exact Full.lavg fun i => (full_hidden R.x (R.full_copies hn hf)).lconj _

/-! ### Claim 1: the view is quiet -/

/-- **What `s` does to the view, `s_i` does to the things before we look at them.**  There are six factors `Y_i`, and
the errors of factors add up. -/
theorem lnorm_move_seen_le (hf : Full X) (hε : 0 ≤ ε) (i : Fin n) (t : S) :
    lnorm (lconj (R.g t) (R.seen X i) - R.seen X i)
      ≤ 6 * lnorm (lconj (R.c i t) (R.ready X i) - R.ready X i) + 7 * ε := by
  have h1 : lnorm (lconj ((R.u * R.r i)⁻¹ * R.g t * (R.u * R.r i)) (R.hung X i) - R.hung X i)
      ≤ lnorm (lconj (R.c i t) (R.ready X i) - R.ready X i) + ε :=
    lnorm_move_drop_le _ _ i (add_nonneg (lnorm_nonneg _) hε) fun j hj => R.hang i j hj t J _ (R.bdd_ready hf i)
  have h2 := hidden_close ((R.bdd_hung hn hf i).lconj ((R.u * R.r i)⁻¹ * R.g t * (R.u * R.r i)))
    (R.bdd_hung hn hf i) hε (R.blind i t)
  rw [← lconj_hidden] at h2
  rw [seen, lnorm_carry]
  linarith

/-- The energy of the view from room `i` is at most six times the energy of `Λ_i X` in room `i`, up to a small error. -/
theorem esq_seen_le (hf : Full X) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (i : Fin n) :
    esq R.g (R.seen X i) ≤ 36 * esq (R.c i) (R.ready X i) + 217 * Fintype.card S * ε := by
  have h1 : ∀ t, lsq (lconj (R.g t) (R.seen X i) - R.seen X i)
      ≤ 36 * lsq (lconj (R.c i t) (R.ready X i) - R.ready X i) + 217 * ε := fun t => by
    obtain ⟨a, ha⟩ : ∃ a, a = lnorm (lconj (R.c i t) (R.ready X i) - R.ready X i) := ⟨_, rfl⟩
    have h2 := R.lnorm_move_seen_le hn hf hε i t
    have h3 : a ≤ 2 := by
      rw [ha]
      linarith [lnorm_disp_le (R.c i t) (R.ready X i), (R.bdd_ready hf i).lnorm_le]
    have h4 := pow_le_pow_left₀ (lnorm_nonneg _) h2 2
    rw [← lnorm_sq (lconj (R.c i t) (R.ready X i) - R.ready X i), ← lnorm_sq, ← ha]
    rw [← ha] at h4
    refine h4.trans ?_
    have h5 : a * ε ≤ 2 * ε := mul_le_mul_of_nonneg_right h3 hε
    have h6 : ε * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hε1 hε
    nlinarith [h5, h6]
  calc esq R.g (R.seen X i)
      ≤ ∑ t, (36 * lsq (lconj (R.c i t) (R.ready X i) - R.ready X i) + 217 * ε) := Finset.sum_le_sum fun t _ => h1 t
    _ = 36 * esq (R.c i) (R.ready X i) + 217 * Fintype.card S * ε := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, esq]
        ring

/-- **The many rooms count.**  Together they disturb the copies no more than a fixed amount, and `n` rooms share it. -/
theorem esq_average_le (hf : Full X) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    esq R.g (R.average X) ≤ 36 * (K * esq R.g X + ε) / n + 217 * Fintype.card S * ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) => R.esq_seen_le hn hf hε hε1 i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  have h2 : ∑ i, esq (R.c i) (R.ready X i) ≤ K * esq R.g X + ε := R.free J X hf.bdd
  rw [average, lavg, esq_rsmul, inv_sqrt_card_sq, esq_lcat, Fintype.card_fin]
  calc (n : ℝ)⁻¹ * ∑ i, esq R.g (R.seen X i)
      ≤ (n : ℝ)⁻¹ * (36 * (K * esq R.g X + ε) + n * (217 * Fintype.card S * ε)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hn0.le)
    _ = 36 * (K * esq R.g X + ε) / n + 217 * Fintype.card S * ε := by
        rw [mul_add, inv_mul_cancel_left₀ hn0.ne', div_eq_inv_mul]

/-- **Claim 1.**  If `X` is quiet, then so is `V⁺`. -/
theorem good_filled {η α : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (hα : 0 ≤ α) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hX : Good R.g α X) (hnum : 36 * (K * α ^ 2 + ε) / n + 217 * Fintype.card S * ε ≤ η * α ^ 2) :
    Good R.g α (fill η (R.average X)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hB := R.bdd_average hn hX.2.1
  have hS := R.lsym_average hX.1
  refine ⟨lsym_fill h0 h1 hB hS, full_fill h0 h1 hB hS, ?_⟩
  have h2 : esq R.g X ≤ α ^ 2 := by
    rw [← energy_sq]
    exact pow_le_pow_left₀ (energy_nonneg _ _) hX.2.2 2
  have h3 : 36 * (K * esq R.g X + ε) / n ≤ 36 * (K * α ^ 2 + ε) / n := by
    refine div_le_div_of_nonneg_right ?_ hn0.le
    linarith [mul_le_mul_of_nonneg_left h2 hK]
  have h4 := R.esq_average_le hn hX.2.1 hε hε1
  have h5 : η⁻¹ * esq R.g (R.average X) ≤ η⁻¹ * (η * α ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 h0.le)
  rw [inv_mul_cancel_left₀ h0.ne'] at h5
  exact Real.sqrt_le_iff.2 ⟨hα, (esq_fill_le h0 h1 hB hS R.g).trans h5⟩

/-! ### Claim 2: the view is close to `F` -/

/-- Two small changes lead from `Y` to `Y_i`: we leave out the copy in room `i`, and we replace `X` by `Λ_i X` in the
others. -/
theorem lnorm_hung_sub_le (hf : Full X) {ρ : ℝ} (hρ : C * energy R.g X + ε ≤ ρ) (i : Fin n) :
    lnorm (R.hung X i - R.copies X) ≤ √(2 / n) + ρ := by
  have h1 := R.near i J X hf.bdd
  have hρ0 : 0 ≤ ρ := (lnorm_nonneg _).trans (h1.trans hρ)
  have h2 := lnorm_drop_le (fun j => hf.lconj (R.r j)) i (one_lt_card hn)
  rw [Fintype.card_fin, lnorm_sub_rev] at h2
  have h3 : lnorm (R.hung X i - wcat (dropAmp i) fun j => lconj (R.r j) X) ≤ ρ :=
    lnorm_drop_sub_le _ _ i hρ0 fun j => by
      rw [← lconj_sub, lnorm_lconj]
      exact h1.trans hρ
  have h4 := lnorm_sub_le (R.hung X i) (wcat (dropAmp i) fun j => lconj (R.r j) X) (R.copies X)
  have h5 : lnorm ((wcat (dropAmp i) fun j => lconj (R.r j) X) - R.copies X) ≤ √(2 / n) := h2
  linarith

/-- The average view is close to `F`. -/
theorem lnorm_average_sub_le (hf : Full X) {ρ : ℝ} (hρ : C * energy R.g X + ε ≤ ρ) :
    lnorm (R.average X - R.simple X) ≤ 6 * (√(2 / n) + ρ) := by
  have hρ0 : 0 ≤ ρ := (lnorm_nonneg _).trans ((R.near ⟨0, by omega⟩ J X hf.bdd).trans hρ)
  refine lnorm_lavg_sub_le (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) hρ0)) fun i => ?_
  rw [seen, ← lconj_sub, lnorm_lconj]
  have h1 := lnorm_hidden_sub_le_of_bdd R.x (R.bdd_hung hn hf i) (R.full_copies hn hf).bdd
  linarith [R.lnorm_hung_sub_le hn hf hρ i]

/-- **Claim 2.**  `V⁺` is close to `F`. -/
theorem lnorm_filled_sub_le {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (hd : d ≠ 0) (hf : Full X) {ρ : ℝ}
    (hρ : C * energy R.g X + ε ≤ ρ) (hη : 6 * (√(2 / n) + ρ) ≤ η) :
    lnorm (fill η (R.average X) - pad (R.simple X)) ≤ 2 * √η :=
  lnorm_fill_sub_le_two_sqrt h0 h1 hd (R.full_simple hn hf) (R.bdd_average hn hf)
    ((R.lnorm_average_sub_le hn hf hρ).trans hη)

omit hn

/-- `σ` takes away the `σ` in front of `F`. -/
theorem lconj_simple : lconj R.u (R.simple X) = lavg fun i => lconj (R.r i) (hidden R.x (R.copies X)) := by
  rw [simple, lconj_lavg]
  congr 1
  funext i
  rw [← lconj_mul, ← mul_assoc, R.u_sq, one_mul]

/-! ### Claim 3: the switches are noticed -/

/-- **Claim 3.**  If the checks hardly move `X`, then `H = H(Y)` is finer than `Y`.  Here `v` are the pieces of `Y`. -/
theorem switches_noticed (hf : Full X) {η : ℝ} (hη : η ≤ 1 / 1000) (hεη : ε ≤ η)
    (hρ : C * energy R.g X + ε ≤ η) {ν : Type} [Fintype ν] {v : ν → Mat d} {b : ν → ℝ} (hv : IsOrth v b)
    (hvY : cov v = cov (R.copies X)) :
    d * (4 / 7 - 30 * √η) ≤ sc v b (cov (hidden R.x (R.copies X))) := by
  classical
  refine notice_patterns hv hvY hη R.w_herm (fun α => ?_) (fun α b h => (R.minus α b h).trans hεη)
    fun α b h => (R.plus α b h).trans hεη
  have h1 : ∀ j : Fin n, lnorm (lconj (R.w α) (lconj (R.r j) X) - lconj (R.r j) X) ≤ η := fun j =>
    (R.check α j J X hf.bdd).trans hρ
  have h2 : 0 ≤ η := (mnorm_nonneg _).trans ((R.plus α (fun _ => false) rfl).trans hεη)
  rw [copies, lconj_lavg]
  exact lnorm_lavg_sub_le h2 h1

end view

/-! ### The end, from the three claims -/

/-- With `η = 10⁻¹⁰` the margin of Claim 3 is larger than what Claim 2 costs. -/
theorem margin {η : ℝ} (hη : η = 1 / 10 ^ 10) : 1 / 2 + 6 * √(2 * √η) < 4 / 7 - 30 * √η := by
  have h1 : √η ≤ 1 / 10 ^ 5 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [hη]
    norm_num
  have h2 : √(2 * √η) ≤ 1 / 200 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  linarith

include R in
/-- **The end of the proof.**  Take an unbeaten quiet list `X`.  By Claim 1 the filled view `V⁺` is quiet, so it does
not beat `X`.  By Claim 2 this holds nearly for `F`, too, and so for the average of the rooms.  By Claim 3 this is
wrong. -/
theorem no_rooms {η α : ℝ} (hη : η = 1 / 10 ^ 10) (hn : 2 ≤ n) (hd : d ≠ 0) (hα : 0 ≤ α) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hεη : ε ≤ η) (hρ : 6 * (√(2 / n) + (C * α + ε)) ≤ η)
    (hnum : 36 * (K * α ^ 2 + ε) / n + 217 * Fintype.card S * ε ≤ η * α ^ 2) : False := by
  have h0 : 0 < η := by rw [hη]; norm_num
  have h1 : η ≤ 1 := by rw [hη]; norm_num
  have h2 : η ≤ 1 / 1000 := by rw [hη]; norm_num
  classical
  haveI := nonempty_rooms hn
  -- an unbeaten list
  obtain ⟨ι, _, x, a, hx, hX, hbest⟩ := exists_quiet_unbeaten R.g hα R.u_sq
  have hρx : C * energy R.g x + ε ≤ C * α + ε := add_le_add (mul_le_mul_of_nonneg_left hX.2.2 hC) le_rfl
  have hCα : 0 ≤ C * α := mul_nonneg hC hα
  have hρη : C * energy R.g x + ε ≤ η := by linarith [Real.sqrt_nonneg (2 / (n : ℝ))]
  -- Claims 1 and 2: `F` hardly beats `x`
  have h3 := hbest _ (R.good_filled hn h0 h1 hα hK hε (hεη.trans h1) hX hnum)
  have h4 := R.lnorm_filled_sub_le hn h0 h1 hd hX.2.1 hρx hρ
  have hV : lnorm (lconj R.u (fill η (R.average x))) ≤ 1 := by
    rw [lnorm_lconj]
    exact (full_fill h0 h1 (R.bdd_average hn hX.2.1) (R.lsym_average hX.1)).bdd.lnorm_le
  have hF : lnorm (lconj R.u (pad (R.simple x))) ≤ 1 := by
    rw [lnorm_lconj]
    exact (full_of_cov (cov_pad _) (R.full_simple hn hX.2.1)).bdd.lnorm_le
  have h5 := (abs_le.1 (abs_sc_sub_le hx hV hF)).1
  rw [← lconj_sub, lnorm_lconj, cov_lconj_congr R.u (cov_pad (R.simple x)), R.lconj_simple] at h5
  have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) (by norm_num : (0 : ℝ) ≤ 6))
    (Nat.cast_nonneg (α := ℝ) d)
  -- the mixture `F` scores at least the average
  have h7 := avg_le_sc_lavg hx fun i => lconj (R.r i) (hidden R.x (R.copies x))
  -- `H` against the copy in room `i`
  have hYf := R.full_copies hn hX.2.1
  have hYs : LSym (R.copies x) := LSym.lavg fun j => hX.1.lconj (R.r j)
  obtain ⟨τ, _, w, c, hw, hwH⟩ := exists_orth (lsym_hidden R.x_herm hYs) (full_hidden R.x hYf)
  have h8 : ∀ i, sc x a (cov (lconj (R.r i) (hidden R.x (R.copies x)))) = sc (lconj (R.r i) x) a (cov w) := fun i => by
    have h := sc_lconj (hx.lconj (R.r i)) hw (R.r i)
    rwa [← lconj_mul, R.r_sq, lconj_one, cov_lconj_congr _ hwH] at h
  -- the mixture `Y` in the place of `X`
  obtain ⟨ν, _, v, b, hv, hvY⟩ := exists_orth hYs hYf
  have h9 := sc_lavg_le_avg (fun k => hx.lconj (R.r k)) hv hvY hw
  rw [Finset.sum_congr rfl fun i _ => h8 i] at h7
  -- Claim 3
  have h10 := R.switches_noticed hX.2.1 h2 hεη hρη hv hvY
  rw [← hwH] at h10
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  have h11 := mul_lt_mul_of_pos_left (margin hη) hd'
  linarith

end PatternRooms

end

end GroupApproximation.TwoTapes.Hotel
