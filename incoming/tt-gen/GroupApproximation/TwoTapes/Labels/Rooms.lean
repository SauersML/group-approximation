import GroupApproximation.TwoTapes.Hotel.Weighing
import GroupApproximation.TwoTapes.Labels.View

/-!
# The rooms beat every list

This is the last section of the short text "A group that finite matrices cannot imitate", for one model.  `LabelRooms`
states what one good model of the group delivers if it sends `c` close to `-1`; `Late.lean` proves this, and `no_rooms`
shows that it is impossible.

| in the text | in Lean |
|---|---|
| the pattern `x_I`, for a set `I` of the four switches | `sw b`, with `b α = true` if `α` is in `I` |
| the four checks `w_α` | `ck α` |
| `Y`, the mixture of the `p_j X` | `copies` (in `Weighing.lean`) |
| `Y_i`, the mixture of the `p_j Λ_i X` with `j ≠ i`, and zeros for `j = i` | `hung` (in `Weighing.lean`) |
| `H = H(Y)` | `mixed` |
| `H_i` | `clean` |
| `V`, the mixture of the `σ p_i H_i`, and `V⁺` | `view`, and `fill (1 / 128)` of it |
| `|H_i - H| ≤ 1/100` | `lnorm_clean_sub_le` |
| the average view is quiet | `esq_view_le`, `quiet_filled` |
| `V⁺` beats `X` | `no_rooms` |

The older `PatternRooms` has five switches.  Here the last one is never used.
-/

open Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Labels

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-- What the proof needs from one term of a model. -/
structure LabelRooms (S : Type) [Fintype S] (d n : ℕ) (K C ε : ℝ) extends PatternRooms S d n K C ε where
  /-- the averages `Λ_i` keep the labels honest -/
  L_honest : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d) (v : ι → ℝ), (∀ k, 0 ≤ v k) → Honest Z v →
    Honest (fun k => L i (Z k)) v
  /-- a program, seen through `σ p_i`, does not feel the checks -/
  still : ∀ i t α, mnorm (((((u * r i)⁻¹ * g t * (u * r i)) * w α * ((u * r i)⁻¹ * g t * (u * r i))⁻¹ : UMat d)
    : Mat d) - (w α : Mat d)) ≤ ε

/-- A pattern of four switches, as a pattern of five switches in which the last one is not used. -/
def four (b : Fin 4 → Bool) : Fin 5 → Bool := Fin.snoc (α := fun _ => Bool) b false

theorem four_castSucc (b : Fin 4 → Bool) (α : Fin 4) : four b α.castSucc = b α :=
  Fin.snoc_castSucc (α := fun _ => Bool) false b α

theorem around1_rsmul {d : ℕ} {ι : Type*} (c : ℝ) (x : Mat d) (Y : ι → Mat d) :
    around1 (c • x) Y = c • around1 x Y := by
  funext q
  show cube Y q.1 * (c • x) * cube Y q.2 = c • (cube Y q.1 * x * cube Y q.2)
  rw [Matrix.mul_smul, Matrix.smul_mul]

namespace LabelRooms

variable {S : Type} [Fintype S] {d n M : ℕ} {K C ε : ℝ} (R : LabelRooms S d n K C ε)

/-- The matrix of a pattern of four switches. -/
def sw (b : Fin 4 → Bool) : UMat d := R.x (four b)

/-- The four checks. -/
def ck (α : Fin 4) : UMat d := R.w α.castSucc

theorem sw_herm (b : Fin 4 → Bool) : (R.sw b : Mat d)ᴴ = (R.sw b : Mat d) := R.x_herm _

theorem ck_herm (α : Fin 4) : (R.ck α : Mat d)ᴴ = (R.ck α : Mat d) := R.w_herm _

/-- **The checks tell the patterns apart.** -/
theorem answer_le (b : Fin 4 → Bool) (α : Fin 4) :
    mnorm (sign (b α) • ((R.ck α * R.sw b * (R.ck α)⁻¹ : UMat d) : Mat d) - (R.sw b : Mat d)) ≤ ε := by
  have e : ((R.ck α * R.sw b * (R.ck α)⁻¹ : UMat d) : Mat d) = (R.ck α : Mat d) * (R.sw b : Mat d) * (R.ck α : Mat d) := by
    show (R.ck α : Mat d) * (R.sw b : Mat d) * (R.ck α : Mat d)ᴴ = _
    rw [R.ck_herm]
  rw [e]
  cases h : b α
  · have h1 := R.plus α.castSucc (four b) ((four_castSucc b α).trans h)
    rw [sign, if_neg Bool.false_ne_true, one_smul]
    exact h1
  · have h1 := R.minus α.castSucc (four b) ((four_castSucc b α).trans h)
    have e2 : sign true • ((R.ck α : Mat d) * (R.sw b : Mat d) * (R.ck α : Mat d)) - (R.sw b : Mat d)
        = -(R.sw b : Mat d) - (R.ck α : Mat d) * (R.sw b : Mat d) * (R.ck α : Mat d) := by
      rw [sign, if_pos rfl, neg_one_smul]
      abel
    have e3 : (R.ck α : Mat d) * (R.sw b : Mat d) * (R.ck α : Mat d) - -(R.sw b : Mat d)
        = (R.ck α : Mat d) * (R.sw b : Mat d) * (R.ck α : Mat d) + (R.sw b : Mat d) := sub_neg_eq_add _ _
    rw [e2, mnorm_sub_rev, e3]
    exact h1

/-- The view through `σ p_i` of what a program does. -/
def look (i : Fin n) (t : S) : UMat d := (R.u * R.r i)⁻¹ * R.g t * (R.u * R.r i)

variable {J : Type} [Fintype J] (X : J → Mat d)

/-- `H = H(Y)`. -/
def mixed : (Fin 4 → Bool) × ((((Fin n × J) × (Fin n × J)) × (Fin n × J)) × (((Fin n × J) × (Fin n × J)) × (Fin n × J)))
    → Mat d := lavg fun b => around1 (R.sw b : Mat d) (R.copies X)

/-- `H_i`: the products of the copies and the switches, as the room `i` sees them, after the projections. -/
def clean (i : Fin n) :
    (Fin 4 → Bool) × ((((Fin n × J) × (Fin n × J)) × (Fin n × J)) × (((Fin n × J) × (Fin n × J)) × (Fin n × J))) → Mat d :=
  sifted R.ck R.sw (R.hung X i)

/-- `V`: the mixture of the `σ p_i H_i`. -/
def view : Fin n × ((Fin 4 → Bool) × ((((Fin n × J) × (Fin n × J)) × (Fin n × J))
    × (((Fin n × J) × (Fin n × J)) × (Fin n × J)))) → Mat d := lavg fun i => lconj (R.u * R.r i) (R.clean X i)

variable {X}

/-- The labels of the copies are those of `X`. -/
def copyLab (n : ℕ) (l : J → Fin (M + 1)) : Fin n × J → Fin (M + 1) := fun p => l p.2

/-- The labels of `H`, and of every `H_i`. -/
def cleanLab (n : ℕ) (l : J → Fin (M + 1)) : (Fin 4 → Bool) × ((((Fin n × J) × (Fin n × J)) × (Fin n × J))
    × (((Fin n × J) × (Fin n × J)) × (Fin n × J))) → Fin (M + 1) := fun c => best (copyLab n l) c.2

/-- The labels of `V`. -/
def viewLab (n : ℕ) (l : J → Fin (M + 1)) : Fin n × ((Fin 4 → Bool) × ((((Fin n × J) × (Fin n × J)) × (Fin n × J))
    × (((Fin n × J) × (Fin n × J)) × (Fin n × J)))) → Fin (M + 1) := fun c => cleanLab n l c.2

variable {l : J → Fin (M + 1)} {α : ℝ}

/-! ### Labels -/

theorem labSym_copies (h : LabSym l X) : LabSym (copyLab n l) (R.copies X) := LabSym.lavg fun j => h.lconj (R.r j)

theorem honest_copies (h : Honest X fun k => weight (l k)) : Honest (R.copies X) fun p => weight (copyLab n l p) :=
  honest_lavg fun j => honest_lconj h (R.r j)

theorem labSym_hung (h : LabSym l X) (i : Fin n) : LabSym (copyLab n l) (R.hung X i) :=
  LabSym.wcat (fun j => (h.map (R.L i) (R.L_star i)).lconj (R.r j)) _

theorem honest_hung (h : Honest X fun k => weight (l k)) (i : Fin n) :
    Honest (R.hung X i) fun p => weight (copyLab n l p) :=
  honest_drop (fun j => honest_lconj (R.L_honest i J X _ (fun k => weight_nonneg (l k)) h) (R.r j)) i

theorem labSym_view (h : LabSym l X) : LabSym (viewLab n l) (R.view X) :=
  LabSym.lavg fun i => (labSym_sifted R.ck R.sw_herm (R.labSym_hung h i)).lconj (R.u * R.r i)

/-! ### Gains, room by room -/

/-- What `H` gains against the mixture `Y` is the average of what it gains against the copies `p_i X`. -/
theorem gain_copies_eq : gain (copyLab n l) (R.copies X) (cleanLab n l) (R.mixed X)
    = (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, gain l (lconj (R.r i) X) (cleanLab n l) (R.mixed X) :=
  gain_mix_left l (fun i => lconj (R.r i) X) (cleanLab n l) (R.mixed X)

theorem lconj_view : lconj R.u (R.view X) = TwoTapes.lavg fun i => lconj (R.r i) (R.clean X i) := by
  have h : ∀ i, lconj R.u (lconj (R.u * R.r i) (R.clean X i)) = lconj (R.r i) (R.clean X i) := fun i => by
    rw [← lconj_mul, ← mul_assoc, R.u_sq, one_mul]
  rw [view, lconj_lavg, funext h]

/-- What `V` gains against `X` is the average of what `H_i` gains against `p_i X`. -/
theorem gain_view_eq : gain l X (viewLab n l) (lconj R.u (R.view X))
    = (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, gain l (lconj (R.r i) X) (cleanLab n l) (R.clean X i) := by
  have h1 : ∀ i, gain l X (cleanLab n l) (lconj (R.r i) (R.clean X i))
      = gain l (lconj (R.r i) X) (cleanLab n l) (R.clean X i) := fun i =>
    gain_move l X (cleanLab n l) (R.clean X i) (R.r_sq i)
  have h2 : gain l X (viewLab n l) (TwoTapes.lavg fun i => lconj (R.r i) (R.clean X i))
      = (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, gain l X (cleanLab n l) (lconj (R.r i) (R.clean X i)) :=
    gain_mix_right l X (cleanLab n l) fun i => lconj (R.r i) (R.clean X i)
  have h3 : ∑ i, gain l X (cleanLab n l) (lconj (R.r i) (R.clean X i))
      = ∑ i, gain l (lconj (R.r i) X) (cleanLab n l) (R.clean X i) := Finset.sum_congr rfl fun i _ => h1 i
  rw [R.lconj_view, h2, h3]

variable (hn : 2 ≤ n)

include hn

theorem bdd_clean (hf : Full X) (i : Fin n) : Bdd (R.clean X i) := bdd_sifted _ _ (R.bdd_hung hn hf i)

theorem bdd_view (hf : Full X) : Bdd (R.view X) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact Bdd.lavg fun i => (R.bdd_clean hn hf i).lconj _

theorem honest_view (hf : Full X) (h : Honest X fun k => weight (l k)) :
    Honest (R.view X) fun c => weight (viewLab n l c) :=
  honest_lavg fun i => honest_lconj (honest_sifted R.ck_herm R.sw (R.bdd_hung hn hf i) (R.honest_hung h i)) (R.u * R.r i)

theorem full_mixed (hf : Full X) : Full (R.mixed X) := Full.lavg fun b => full_around1 (R.sw b) (R.full_copies hn hf)

/-! ### `H_i` is close to `H` -/

/-- A check hardly moves what hangs in the rooms. -/
theorem lnorm_check_hung_le (hf : Full X) {ρ : ℝ} (hρ : C * energy R.g X + ε ≤ ρ) (i : Fin n) (α : Fin 4) :
    lnorm (lconj (R.ck α) (R.hung X i) - R.hung X i) ≤ 3 * ρ := by
  have h1 : lnorm (R.ready X i - X) ≤ ρ := (R.near i J X hf.bdd).trans hρ
  have hρ0 : 0 ≤ ρ := (lnorm_nonneg _).trans h1
  refine lnorm_move_drop_le (R.ck α) (fun j => lconj (R.r j) (R.ready X i)) i (by linarith) fun j _ => ?_
  have h2 : lnorm (lconj (R.r j) (R.ready X i) - lconj (R.r j) X) ≤ ρ := by
    rw [← lconj_sub, lnorm_lconj]
    exact h1
  have h3 : lnorm (lconj (R.ck α) (lconj (R.r j) X) - lconj (R.r j) X) ≤ ρ :=
    (R.check α.castSucc j J X hf.bdd).trans hρ
  have h4 : lnorm (lconj (R.ck α) (lconj (R.r j) (R.ready X i)) - lconj (R.ck α) (lconj (R.r j) X)) ≤ ρ := by
    rw [← lconj_sub, lnorm_lconj]
    exact h2
  have h5 := lnorm_sub_le (lconj (R.ck α) (lconj (R.r j) (R.ready X i))) (lconj (R.ck α) (lconj (R.r j) X))
    (lconj (R.r j) (R.ready X i))
  have h6 := lnorm_sub_le (lconj (R.ck α) (lconj (R.r j) X)) (lconj (R.r j) X) (lconj (R.r j) (R.ready X i))
  rw [lnorm_sub_rev (lconj (R.r j) X)] at h6
  linarith

/-- The seven factors answer each check as they should, up to a small error. -/
theorem lnorm_answer_le (hf : Full X) {ρ : ℝ} (hρ : C * energy R.g X + ε ≤ ρ) (i : Fin n) (b : Fin 4 → Bool)
    (α : Fin 4) : lnorm (sign (b α) • lconj (R.ck α) (around1 (R.sw b : Mat d) (R.hung X i))
      - around1 (R.sw b : Mat d) (R.hung X i)) ≤ ε + 18 * ρ := by
  have hB := R.bdd_hung hn hf i
  have h1 := around1_close (sign (b α) • ((R.ck α * R.sw b * (R.ck α)⁻¹ : UMat d) : Mat d)) (R.sw b)
    (hB.lconj (R.ck α)) hB
  rw [around1_rsmul, ← lconj_around1] at h1
  linarith [R.answer_le b α, R.lnorm_check_hung_le hn hf hρ i α]

/-- **`H_i` is close to `H`.** -/
theorem lnorm_clean_sub_le (hf : Full X) {ρ : ℝ} (hρ : C * energy R.g X + ε ≤ ρ) (hε : 0 ≤ ε) (i : Fin n) :
    lnorm (R.clean X i - R.mixed X) ≤ 2 * ε + 36 * ρ + 6 * (√(2 / n) + ρ) := by
  have hρ0 : 0 ≤ ρ := (lnorm_nonneg _).trans ((R.near i J X hf.bdd).trans hρ)
  have h1 : lnorm (R.clean X i - hidden R.sw (R.hung X i)) ≤ 2 * ε + 36 * ρ := by
    refine lnorm_lavg_sub_le (by linarith) fun b => ?_
    have h2 := lnorm_sift_sub_le (R.lnorm_answer_le hn hf hρ i b)
    have h3 : ((4 : ℕ) : ℝ) * ((ε + 18 * ρ) / 2) = 2 * ε + 36 * ρ := by
      push_cast
      ring
    rw [h3] at h2
    exact h2
  have h4 : lnorm (hidden R.sw (R.hung X i) - R.mixed X) ≤ 6 * lnorm (R.hung X i - R.copies X) :=
    lnorm_hidden_sub_le_of_bdd R.sw (R.bdd_hung hn hf i) (R.full_copies hn hf).bdd
  have h5 := R.lnorm_hung_sub_le hn hf hρ i
  have h6 := lnorm_sub_le (R.clean X i) (hidden R.sw (R.hung X i)) (R.mixed X)
  linarith

/-! ### The average view is quiet -/

/-- **Only the six factors `Λ_i X` feel what runs in the room `i`.** -/
theorem lnorm_move_clean_le (hf : Full X) (hε : 0 ≤ ε) (i : Fin n) (t : S) :
    lnorm (lconj (R.g t) (lconj (R.u * R.r i) (R.clean X i)) - lconj (R.u * R.r i) (R.clean X i))
      ≤ 6 * lnorm (lconj (R.c i t) (R.ready X i) - R.ready X i) + 11 * ε := by
  obtain ⟨a, ha⟩ : ∃ a, a = lnorm (lconj (R.c i t) (R.ready X i) - R.ready X i) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact lnorm_nonneg _
  have hB := R.bdd_hung hn hf i
  have h1 : lnorm (lconj (R.look i t) (R.hung X i) - R.hung X i) ≤ a + ε := by
    rw [ha]
    exact lnorm_move_drop_le _ _ i (add_nonneg (lnorm_nonneg _) hε) fun j hj => R.hang i j hj t J _ (R.bdd_ready hf i)
  rw [lnorm_carry, ← ha]
  show lnorm (lconj (R.look i t) (R.clean X i) - R.clean X i) ≤ 6 * a + 11 * ε
  rw [clean, sifted, lconj_lavg]
  refine lnorm_lavg_sub_le (by linarith) fun b => ?_
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = around1 (R.sw b : Mat d) (R.hung X i) := ⟨_, rfl⟩
  have hZB : Bdd Z := by
    rw [hZ]
    exact (bdd_mulu (bdd_cube hB) (R.sw b)).lmul (bdd_cube hB)
  have h2 : lnorm (lconj (R.look i t) Z - Z) ≤ ε + 6 * (a + ε) := by
    have h3 := around1_close ((R.look i t * R.sw b * (R.look i t)⁻¹ : UMat d) : Mat d) (R.sw b) (hB.lconj (R.look i t)) hB
    rw [← lconj_around1, ← hZ] at h3
    have h4 : mnorm (((R.look i t * R.sw b * (R.look i t)⁻¹ : UMat d) : Mat d) - (R.sw b : Mat d)) ≤ ε :=
      R.blind i t (four b)
    linarith
  have h5 : lnorm (lconj (R.look i t) (fun p => sift R.ck b (Z p)) - fun p => sift R.ck b (lconj (R.look i t) Z p))
      ≤ ((4 : ℕ) : ℝ) * ε := lnorm_sift_comm_le b hZB fun α => R.still i t α.castSucc
  have h6 : lnorm ((fun p => sift R.ck b (lconj (R.look i t) Z p)) - fun p => sift R.ck b (Z p)) ≤ ε + 6 * (a + ε) := by
    rw [sift_list_sub]
    exact (lnorm_sift_le _ _ _).trans h2
  have h7 := lnorm_sub_le (lconj (R.look i t) fun p => sift R.ck b (Z p))
    (fun p => sift R.ck b (lconj (R.look i t) Z p)) fun p => sift R.ck b (Z p)
  push_cast at h5
  have h8 := h7.trans (add_le_add h5 h6)
  subst hZ
  exact h8.trans (by linarith)

theorem esq_clean_le (hf : Full X) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (i : Fin n) :
    esq R.g (lconj (R.u * R.r i) (R.clean X i)) ≤ 36 * esq (R.c i) (R.ready X i) + 385 * Fintype.card S * ε := by
  have h1 : ∀ t, lsq (lconj (R.g t) (lconj (R.u * R.r i) (R.clean X i)) - lconj (R.u * R.r i) (R.clean X i))
      ≤ 36 * lsq (lconj (R.c i t) (R.ready X i) - R.ready X i) + 385 * ε := fun t => by
    obtain ⟨a, ha⟩ : ∃ a, a = lnorm (lconj (R.c i t) (R.ready X i) - R.ready X i) := ⟨_, rfl⟩
    have h2 := R.lnorm_move_clean_le hn hf hε i t
    have h3 : a ≤ 2 := by
      rw [ha]
      linarith [lnorm_disp_le (R.c i t) (R.ready X i), (R.bdd_ready hf i).lnorm_le]
    have h4 := pow_le_pow_left₀ (lnorm_nonneg _) h2 2
    rw [← lnorm_sq (lconj (R.c i t) (R.ready X i) - R.ready X i), ← lnorm_sq, ← ha]
    rw [← ha] at h4
    refine h4.trans ?_
    have h5 : a * ε ≤ 2 * ε := mul_le_mul_of_nonneg_right h3 hε
    have h6 : ε * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hε1 hε
    have h7 : (6 * a + 11 * ε) ^ 2 = 36 * a ^ 2 + 132 * (a * ε) + 121 * (ε * ε) := by ring
    rw [h7]
    linarith
  calc esq R.g (lconj (R.u * R.r i) (R.clean X i))
      ≤ ∑ t, (36 * lsq (lconj (R.c i t) (R.ready X i) - R.ready X i) + 385 * ε) := Finset.sum_le_sum fun t _ => h1 t
    _ = 36 * esq (R.c i) (R.ready X i) + 385 * Fintype.card S * ε := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, esq]
        ring

/-- **Copies are free,** so the average over the `n` rooms is small. -/
theorem esq_view_le (hf : Full X) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    esq R.g (R.view X) ≤ 36 * (K * esq R.g X + ε) / n + 385 * Fintype.card S * ε := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h1 := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) => R.esq_clean_le hn hf hε hε1 i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  have h2 : ∑ i, esq (R.c i) (R.ready X i) ≤ K * esq R.g X + ε := R.free J X hf.bdd
  rw [view, TwoTapes.lavg, esq_rsmul, inv_sqrt_card_sq, esq_lcat, Fintype.card_fin]
  calc (n : ℝ)⁻¹ * ∑ i, esq R.g (lconj (R.u * R.r i) (R.clean X i))
      ≤ (n : ℝ)⁻¹ * (36 * (K * esq R.g X + ε) + n * (385 * Fintype.card S * ε)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hn0.le)
    _ = 36 * (K * esq R.g X + ε) / n + 385 * Fintype.card S * ε := by
        rw [mul_add, inv_mul_cancel_left₀ hn0.ne', div_eq_inv_mul]

/-- **`V⁺` is quiet.** -/
theorem quiet_filled (hα : 0 ≤ α) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hX : Quiet R.g α l X)
    (hnum : 36 * (K * α ^ 2 + ε) / n + 385 * Fintype.card S * ε ≤ 1 / 128 * α ^ 2) :
    Quiet R.g α (fillLab (viewLab n l)) (fill (1 / 128) (R.view X)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h0 : (0 : ℝ) < 1 / 128 := by norm_num
  have h1 : (1 / 128 : ℝ) ≤ 1 := by norm_num
  have hB := R.bdd_view hn hX.full
  have hS := R.labSym_view hX.symm
  refine ⟨full_fill h0 h1 hB hS.lsym, labSym_fill hB hS h0 h1,
    honest_fill hB hS.lsym (R.honest_view hn hX.full hX.honest), ?_⟩
  have h2 : esq R.g X ≤ α ^ 2 := by
    rw [← energy_sq]
    exact pow_le_pow_left₀ (energy_nonneg _ _) hX.still 2
  have h3 : 36 * (K * esq R.g X + ε) / n ≤ 36 * (K * α ^ 2 + ε) / n := by
    refine div_le_div_of_nonneg_right ?_ hn0.le
    linarith [mul_le_mul_of_nonneg_left h2 hK]
  have h4 := R.esq_view_le hn hX.full hε hε1
  have h5 : (1 / 128 : ℝ)⁻¹ * esq R.g (R.view X) ≤ (1 / 128 : ℝ)⁻¹ * (1 / 128 * α ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 h0.le)
  rw [inv_mul_cancel_left₀ h0.ne'] at h5
  exact Real.sqrt_le_iff.2 ⟨hα, (esq_fill_le h0 h1 hB hS.lsym R.g).trans h5⟩

/-! ### `V⁺` beats `X` -/

/-- In each room we may replace `H_i` by `H`. -/
theorem gain_mixed_le (hf : Full X) (hclose : ∀ i, lnorm (R.clean X i - R.mixed X) ≤ 1 / 100) (i : Fin n) :
    gain l (lconj (R.r i) X) (cleanLab n l) (R.mixed X)
      ≤ gain l (lconj (R.r i) X) (cleanLab n l) (R.clean X i) + 2 / 100 := by
  have h1 := gain_sub_le l (hf.lconj (R.r i)) (cleanLab n l) (R.clean X i) (R.mixed X)
  have h2 : lnorm (R.clean X i) + lnorm (R.mixed X) ≤ 2 := by
    linarith [(R.bdd_clean hn hf i).lnorm_le, (R.full_mixed hn hf).bdd.lnorm_le]
  have h3 : lnorm (R.clean X i - R.mixed X) * (lnorm (R.clean X i) + lnorm (R.mixed X)) ≤ 1 / 100 * 2 :=
    mul_le_mul (hclose i) h2 (add_nonneg (lnorm_nonneg _) (lnorm_nonneg _)) (by norm_num)
  have h4 := h1.trans h3
  linarith

/-- What `V` gains against `X`: the average over the rooms is nearly what `H` gains against `Y`. -/
theorem le_gain_view (hd : 0 < d) (hM : 128000 * (d : ℝ) ^ 2 ≤ 2 ^ M) (hX : Quiet R.g α l X)
    (hclose : ∀ i, lnorm (R.clean X i - R.mixed X) ≤ 1 / 100) :
    1 / 4 - 1 / 500 - 2 / 100 ≤ gain l X (viewLab n l) (lconj R.u (R.view X)) := by
  have hn0 : (0 : ℝ) < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact Nat.cast_pos.2 (by omega)
  -- one higher than the best of six wins
  have h1 : 1 / 4 - 1 / 500 ≤ gain (copyLab n l) (R.copies X) (cleanLab n l) (R.mixed X) :=
    best_of_six_wins hd hM (R.full_copies hn hX.full) (R.labSym_copies hX.symm) (R.honest_copies hX.honest) R.sw
  -- in each room the lists are close
  have h2 : ∑ i, gain l (lconj (R.r i) X) (cleanLab n l) (R.mixed X)
      ≤ ∑ i, gain l (lconj (R.r i) X) (cleanLab n l) (R.clean X i) + Fintype.card (Fin n) * (2 / 100) := by
    refine (Finset.sum_le_sum fun i _ => R.gain_mixed_le hn hX.full hclose i).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hn0.le)
  rw [mul_add, inv_mul_cancel_left₀ hn0.ne', ← R.gain_copies_eq (l := l) (X := X),
    ← R.gain_view_eq (l := l) (X := X)] at h3
  linarith

/-- The view is nearly full. -/
theorem le_lsq_view (hd : 0 < d) (hf : Full X) (hclose : ∀ i, lnorm (R.clean X i - R.mixed X) ≤ 1 / 100) :
    (99 / 100 : ℝ) ^ 2 ≤ lsq (R.view X) := by
  have hn0 : (0 : ℝ) < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact Nat.cast_pos.2 (by omega)
  have h1 : ∀ i, (99 / 100 : ℝ) ^ 2 ≤ lsq (lconj (R.u * R.r i) (R.clean X i)) := fun i => by
    have h2 := lnorm_le_add (R.mixed X) (R.clean X i)
    rw [lnorm_full hd.ne' (R.full_mixed hn hf), lnorm_sub_rev] at h2
    rw [lsq_lconj, ← lnorm_sq]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [hclose i]) 2
  have h3 := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin n))
    (fun i => lsq (lconj (R.u * R.r i) (R.clean X i))) ((99 / 100 : ℝ) ^ 2) fun i _ => h1 i
  rw [Finset.card_univ, nsmul_eq_mul] at h3
  rw [view, lsq_lavg]
  calc (99 / 100 : ℝ) ^ 2 = (Fintype.card (Fin n) : ℝ)⁻¹ * (Fintype.card (Fin n) * (99 / 100 : ℝ) ^ 2) := by
        rw [inv_mul_cancel_left₀ hn0.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hn0.le)

include R in
/-- **The end of the proof.**  Take an unbeaten quiet list `X`.  Then `V⁺` is a quiet list that beats it. -/
theorem no_rooms (hd : 0 < d) (hα : 0 ≤ α) (hK : 0 ≤ K) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hclose : 2 * ε + 36 * (C * α + ε) + 6 * (√(2 / n) + (C * α + ε)) ≤ 1 / 100)
    (hnum : 36 * (K * α ^ 2 + ε) / n + 385 * Fintype.card S * ε ≤ 1 / 128 * α ^ 2) : False := by
  -- enough labels
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (128000 * (d : ℝ) ^ 2) (one_lt_two : (1 : ℝ) < 2)
  have hM : 128000 * (d : ℝ) ^ 2 ≤ 2 ^ max 7 m := hm.le.trans (pow_le_pow_right₀ one_le_two (le_max_right _ _))
  -- an unbeaten list
  obtain ⟨l, X, hX, hbest⟩ := exists_unbeaten_list (M := max 7 m) R.g hα (le_max_left _ _) R.u_sq
  have hρ : C * energy R.g X + ε ≤ C * α + ε := add_le_add (mul_le_mul_of_nonneg_left hX.still hC) le_rfl
  have hcl : ∀ i, lnorm (R.clean X i - R.mixed X) ≤ 1 / 100 := fun i =>
    (R.lnorm_clean_sub_le hn hX.full hρ hε i).trans hclose
  -- `V⁺` does not beat `X`, but it does
  have h1 := hbest _ _ (R.quiet_filled hn hα hK hε hε1 hX hnum)
  rw [duel_eq_gain] at h1
  have h2 := le_gain_fill l hX.full (viewLab n l) (R.view X) (by norm_num : (1 / 128 : ℝ) ≤ 1) R.u
  rw [msq_root hd (R.bdd_view hn hX.full) (by norm_num) (by norm_num)] at h2
  have h3 := R.le_gain_view hn hd hM hX hcl
  have h4 := R.le_lsq_view hn hd hX.full hcl
  linarith

end LabelRooms

end

end GroupApproximation.TwoTapes.Labels
