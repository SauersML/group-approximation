import GroupApproximation.TwoTapes.Crew.Tree

/-!
# Which one is later?

Let `Z` and `X` be lists whose members have generations.  `late z Z l X k` is the weight `∑ |u v|²` of the pairs `u` in `Z`,
`v` in `X` such that `u` is later than `v`, and the generation of `v` is known, that is, smaller than `k`.

* `late_self_le`: in a pair of a full symmetric list with itself, moved by `σ`, `u` is later with probability at most `1/2`;
* `late_congr`: the weight depends only on the forms of the generations of `Z`;
* `late_fill`, `late_lavg_left`, `late_lavg_right`: fillings and mixtures;
* `le_late_mixed`, **the room `0`:** if `Z` consists of the products `v₁ v₂ a` and `a v₂ v₁`, each one generation after the
  latest of its parents, then `u` is later with probability at least `1/2 + |w x - x w|² / 128`, up to small errors.
-/

open Matrix
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Crew

open Labels Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

/-! ### Sums over pairs -/

theorem sel_none {P : κ → Prop} (h : ∀ k, ¬ P k) (A : κ → Mat d) : sel P A = 0 :=
  Finset.sum_eq_zero fun k _ => if_neg (h k)

theorem sel_prod (P : κ × ι → Prop) (A : κ × ι → Mat d) :
    sel P A = ∑ q, sel (fun v => P (q, v)) fun v => A (q, v) := Fintype.sum_prod_type _

theorem sel_prod_right (P : κ × ι → Prop) (A : κ × ι → Mat d) :
    sel P A = ∑ v, sel (fun q => P (q, v)) fun q => A (q, v) := Fintype.sum_prod_type_right _

theorem sel_rsmul (P : κ → Prop) (c : ℝ) (A : κ → Mat d) : sel P (fun k => c • A k) = c ^ 2 * sel P A := by
  unfold sel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hP : P k
  · rw [if_pos hP, if_pos hP, msq_real_smul]
  · rw [if_neg hP, if_neg hP, mul_zero]

theorem sel_le_of_msq_le (P : κ → Prop) {A B : κ → Mat d} (h : ∀ k, msq (A k) ≤ msq (B k)) : sel P A ≤ sel P B := by
  unfold sel
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hP : P k
  · rw [if_pos hP, if_pos hP]
    exact h k
  · rw [if_neg hP, if_neg hP]

/-- `u` is later than `v`, and the generation of `v` is known. -/
def later (z : κ → ℕ) (l : ι → ℕ) (k : ℕ) (p : κ × ι) : Prop := l p.2 < z p.1 ∧ l p.2 < k

/-- The weight of the pairs in which `u` is later than `v`, and the generation of `v` is known. -/
def late (z : κ → ℕ) (Z : κ → Mat d) (l : ι → ℕ) (X : ι → Mat d) (k : ℕ) : ℝ := sel (later z l k) (lmul Z X)

theorem late_nonneg (z : κ → ℕ) (Z : κ → Mat d) (l : ι → ℕ) (X : ι → Mat d) (k : ℕ) : 0 ≤ late z Z l X k := sel_nonneg _ _

/-! ### Moves of square one -/

theorem star_of_sq {u : UMat d} (hu : u * u = 1) : (u : Mat d)ᴴ = (u : Mat d) := by
  rw [← coe_inv_eq, inv_eq_of_mul_eq_one_left hu]

theorem msq_carry {u : UMat d} (hu : u * u = 1) (z v : Mat d) :
    msq ((u : Mat d) * z * (u : Mat d)ᴴ * v) = msq (z * ((u : Mat d) * v * (u : Mat d)ᴴ)) := by
  have h1 : (u : Mat d) * (u : Mat d) = 1 := congrArg Subtype.val hu
  have h2 := star_of_sq hu
  have e : (u : Mat d) * z * (u : Mat d)ᴴ * v = (u : Mat d) * (z * ((u : Mat d) * v * (u : Mat d)ᴴ)) * (u : Mat d)ᴴ := by
    rw [h2]
    calc (u : Mat d) * z * (u : Mat d) * v = (u : Mat d) * z * (u : Mat d) * v * ((u : Mat d) * (u : Mat d)) := by
          rw [h1, Matrix.mul_one]
      _ = (u : Mat d) * (z * ((u : Mat d) * v * (u : Mat d))) * (u : Mat d) := by simp only [Matrix.mul_assoc]
  rw [e, msq_conj]

theorem late_carry {u : UMat d} (hu : u * u = 1) (z : κ → ℕ) (Z : κ → Mat d) (l : ι → ℕ) (X : ι → Mat d) (k : ℕ) :
    late z (lconj u Z) l X k = late z Z l (lconj u X) k :=
  sel_congr (fun _ => Iff.rfl) fun p => msq_carry hu (Z p.1) (X p.2)

/-- **In half of the pairs at most `u` is later than `v`:** `u, v` and `v*, u*` are equally likely. -/
theorem late_self_le {Λ : ι → ℕ} {X : ι → Mat d} {e : ι ≃ ι} (hX : Gens X Λ e) {u : UMat d} (hu : u * u = 1) (k : ℕ) :
    late Λ (lconj u X) Λ X k ≤ 1 / 2 := by
  have h1 : late Λ (lconj u X) Λ X k ≤ sel (fun p : ι × ι => Λ p.2 < Λ p.1) (lmul (lconj u X) X) :=
    sel_mono (fun _ hp => hp.1) _
  have h2 : sel (fun p : ι × ι => Λ p.2 < Λ p.1) (lmul (lconj u X) X)
      = sel (fun p : ι × ι => Λ p.1 < Λ p.2) (lmul (lconj u X) X) := by
    rw [← sel_comp (back2 e) (fun p : ι × ι => Λ p.1 < Λ p.2) (lmul (lconj u X) X)]
    refine sel_congr (fun p => ?_) fun p => ?_
    · show Λ p.2 < Λ p.1 ↔ Λ (e p.2) < Λ (e p.1)
      rw [hX.lab, hX.lab]
    · show msq ((u : Mat d) * X p.1 * (u : Mat d)ᴴ * X p.2) = msq ((u : Mat d) * X (e p.2) * (u : Mat d)ᴴ * X (e p.1))
      rw [hX.star, hX.star, msq_carry hu, ← msq_conjTranspose ((u : Mat d) * (X p.2)ᴴ * (u : Mat d)ᴴ * (X p.1)ᴴ),
        conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
        conjTranspose_conjTranspose, Matrix.mul_assoc (u : Mat d)]
  have h3 := sel_add_le (P := fun p : ι × ι => Λ p.2 < Λ p.1) (Q := fun p => Λ p.1 < Λ p.2) (R := fun _ => True)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ hp hq => lt_asymm hp hq) (lmul (lconj u X) X)
  have h4 := sel_le_lsq (fun _ : ι × ι => True) (lmul (lconj u X) X)
  have h5 := ((hX.full.bdd.lconj u).lmul hX.full.bdd).lsq_le
  linarith

/-! ### Only the forms of the generations count -/

theorem cut_map (P : κ → Prop) (T : Mat d →ₗ[ℂ] Mat d) (Z : κ → Mat d) :
    cut P (fun q => T (Z q)) = fun q => T (cut P Z q) := by
  funext q
  by_cases hP : P q
  · rw [cut_pos hP, cut_pos hP]
  · rw [cut_neg hP, cut_neg hP, map_zero]

theorem sel_not_congr {z : κ → ℕ} {Z : κ → Mat d} {l : ι → ℕ} {X : ι → Mat d} {t : ℕ} (T : Mat d →ₗ[ℂ] Mat d)
    (h : cov Z = cov X) (ht : cov (cut (fun q => z q ≤ t) Z) = cov (cut (fun j => l j ≤ t) X)) :
    sel (fun q => ¬ z q ≤ t) (fun q => T (Z q)) = sel (fun j => ¬ l j ≤ t) fun j => T (X j) := by
  have h1 := sel_add_not (fun q => z q ≤ t) fun q => T (Z q)
  have h2 := sel_add_not (fun j => l j ≤ t) fun j => T (X j)
  have h3 : lsq (fun q => T (Z q)) = lsq fun j => T (X j) := lsq_congr (cov_map_congr T h)
  have h4 : sel (fun q => z q ≤ t) (fun q => T (Z q)) = sel (fun j => l j ≤ t) fun j => T (X j) := by
    rw [← lsq_cut, ← lsq_cut, cut_map, cut_map]
    exact lsq_congr (cov_map_congr T ht)
  linarith

/-- If two lists have the same form in each generation before `k`, then each of them is later than `v` equally often. -/
theorem late_congr {z : κ → ℕ} {Z : κ → Mat d} {l' : κ' → ℕ} {Z' : κ' → Mat d} (l : ι → ℕ) (X : ι → Mat d) {k : ℕ}
    (u : UMat d) (h : cov Z = cov Z')
    (ht : ∀ t < k, cov (cut (fun q => z q ≤ t) Z) = cov (cut (fun j => l' j ≤ t) Z')) :
    late z (lconj u Z) l X k = late l' (lconj u Z') l X k := by
  rw [late, late, sel_prod_right, sel_prod_right]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hk : l v < k
  · have e1 : sel (fun q => later z l k (q, v)) (fun q => lmul (lconj u Z) X (q, v))
        = sel (fun q => ¬ z q ≤ l v) fun q => ((LinearMap.mulRight ℂ (X v)).comp (conjLin u)) (Z q) :=
      sel_congr (fun q => ⟨fun hq => not_le.2 hq.1, fun hq => ⟨not_le.1 hq, hk⟩⟩) fun q => rfl
    have e2 : sel (fun q => later l' l k (q, v)) (fun q => lmul (lconj u Z') X (q, v))
        = sel (fun q => ¬ l' q ≤ l v) fun q => ((LinearMap.mulRight ℂ (X v)).comp (conjLin u)) (Z' q) :=
      sel_congr (fun q => ⟨fun hq => not_le.2 hq.1, fun hq => ⟨not_le.1 hq, hk⟩⟩) fun q => rfl
    rw [e1, e2]
    exact sel_not_congr _ h (ht (l v) hk)
  · rw [sel_none (P := fun q => later z l k (q, v)) fun q hq => hk hq.2,
      sel_none (P := fun q => later l' l k (q, v)) fun q hq => hk hq.2]

/-! ### Fillings and mixtures -/

/-- We may forget the new member of a filling. -/
theorem late_fill {η : ℝ} (h1 : η ≤ 1) (z : κ → ℕ) (V : κ → Mat d) (l : ι → ℕ) (X : ι → Mat d) (k : ℕ) (u : UMat d) :
    (1 - η) * late z (lconj u V) l X k ≤ late (Sum.elim z fun _ : Unit => 0) (lconj u (fill η V)) l X k := by
  rw [late, late, sel_prod, sel_prod, Fintype.sum_sum_type, Finset.mul_sum]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun q _ => ?_) (Finset.sum_nonneg fun q _ => sel_nonneg _ _)
  have e : sel (fun v => later (Sum.elim z fun _ : Unit => 0) l k (Sum.inl q, v))
        (fun v => lmul (lconj u (fill η V)) X (Sum.inl q, v))
      = sel (fun v => later z l k (q, v)) fun v => √(1 - η) • lmul (lconj u V) X (q, v) := by
    refine sel_congr (fun v => Iff.rfl) fun v => congrArg msq ?_
    show (u : Mat d) * (√(1 - η) • V q) * (u : Mat d)ᴴ * X v = √(1 - η) • ((u : Mat d) * V q * (u : Mat d)ᴴ * X v)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  rw [e, sel_rsmul, Real.sq_sqrt (by linarith)]

/-- A mixture on the left. -/
theorem late_lavg_left (z : κ → ℕ) (Z : κ' → κ → Mat d) (l : ι → ℕ) (X : ι → Mat d) (k : ℕ) :
    late (fun q : κ' × κ => z q.2) (lavg Z) l X k = (Fintype.card κ' : ℝ)⁻¹ * ∑ i, late z (Z i) l X k := by
  rw [late, sel_prod, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [late, sel_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : sel (fun v => later (fun q : κ' × κ => z q.2) l k ((i, q), v)) (fun v => lmul (lavg Z) X ((i, q), v))
      = sel (fun v => later z l k (q, v)) fun v => (√(Fintype.card κ' : ℝ))⁻¹ • lmul (Z i) X (q, v) := by
    refine sel_congr (fun v => Iff.rfl) fun v => congrArg msq ?_
    show (√(Fintype.card κ' : ℝ))⁻¹ • Z i q * X v = (√(Fintype.card κ' : ℝ))⁻¹ • (Z i q * X v)
    exact Matrix.smul_mul _ _ _
  rw [e, sel_rsmul, inv_sqrt_card_sq]

/-- A mixture on the right. -/
theorem late_lavg_right (z : κ → ℕ) (Z : κ → Mat d) (l : ι → ℕ) (X : κ' → ι → Mat d) (k : ℕ) :
    late z Z (fun p : κ' × ι => l p.2) (lavg X) k = (Fintype.card κ' : ℝ)⁻¹ * ∑ i, late z Z l (X i) k := by
  rw [late, sel_prod_right, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [late, sel_prod_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e : sel (fun q => later z (fun p : κ' × ι => l p.2) k (q, (i, v))) (fun q => lmul Z (lavg X) (q, (i, v)))
      = sel (fun q => later z l k (q, v)) fun q => (√(Fintype.card κ' : ℝ))⁻¹ • lmul Z (X i) (q, v) := by
    refine sel_congr (fun q => Iff.rfl) fun q => congrArg msq ?_
    show Z q * ((√(Fintype.card κ' : ℝ))⁻¹ • X i v) = (√(Fintype.card κ' : ℝ))⁻¹ • (Z q * X i v)
    exact Matrix.mul_smul _ _ _
  rw [e, sel_rsmul, inv_sqrt_card_sq]

/-- Close lists are later nearly equally often. -/
theorem late_sub_le (z : κ → ℕ) {Z Z' : κ → Mat d} (l : ι → ℕ) {X : ι → Mat d} (k : ℕ) {τ : ℝ} (hZ : Bdd Z) (hZ' : Bdd Z')
    (hX : Bdd X) (h : lnorm (Z - Z') ≤ τ) : late z Z' l X k ≤ late z Z l X k + 2 * τ := by
  refine sel_sub_le _ (hZ'.lmul hX).lnorm_le (hZ.lmul hX).lnorm_le ?_
  have h1 := lnorm_lmul_sub_le (X := Z') (X' := Z) (Y' := X) hZ hX
  rw [sub_self, lnorm_zero, lnorm_sub_rev Z'] at h1
  linarith

/-! ### The room `0` -/

/-- The share of the pairs in which a child with the pattern `c` is later. -/
def share : Fin 4 → ℝ := ![9 / 16, 9 / 16, 1 / 2, 1 / 2]

section room

variable {w x : UMat d} {a : Fin 4 → Mat d} {Y : ι → Mat d} {l : ι → ℕ} {e : ι ≃ ι} {k : ℕ} {γ ζ : ℝ}

/-- Rows of three in which the last member has the label `k` weigh little. -/
theorem lost_rows_le (hY : Gens Y l e) {m : Mat d} (hm : Con m) (hζ : sel (fun v => l v = k) Y ≤ ζ) :
    sel (fun q : (ι × ι) × ι => l q.2 = k) (row3 Y m) ≤ ζ := by
  have e1 : sel (fun q : (ι × ι) × ι => l q.2 = k) (row3 Y m) = sel (fun v => l v = k) fun v => Y v * m := by
    rw [← sel_drop_first (full_two hY).1 (fun v => l v = k) fun v => Y v * m]
    refine sel_congr (fun _ => Iff.rfl) fun q => congrArg msq ?_
    show Y q.1.1 * Y q.1.2 * Y q.2 * m = Y q.1.1 * Y q.1.2 * (Y q.2 * m)
    exact Matrix.mul_assoc _ _ _
  rw [e1]
  exact (sel_le_of_msq_le _ fun v => hm.msq_right (Y v)).trans hζ

/-- In rows of three that end with `v`, the latest parent is at least as late as `v` often enough. -/
theorem share_le (hY : Gens Y l e) {m : Mat d} (hm : mᴴ = m) (hm1 : mnorm m ≤ 1) (hγ : lnorm (comm m Y) ≤ γ) (b : Bool) :
    ∀ c : Fin 4, share c * msq m - 5 * γ - 2 * γ ^ 2
      ≤ sel (fun q : (ι × ι) × ι => l q.2 ≤ older l (b, (c, q.1))) (row3 Y m) := by
  have hγ0 : 0 ≤ γ := (lnorm_nonneg _).trans hγ
  have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have two_case : ∀ c : Fin 4, share c = 9 / 16 → (∀ q : ι × ι, older l (b, (c, q)) = max (l q.1) (l q.2)) →
      share c * msq m - 5 * γ - 2 * γ ^ 2 ≤ sel (fun q : (ι × ι) × ι => l q.2 ≤ older l (b, (c, q.1))) (row3 Y m) :=
    fun c hc ho => by
      rw [hc]
      refine (le_not_last_latest hY hm hm1 hγ).trans (sel_mono (fun q hq => ?_) _)
      rw [ho q.1, le_max_iff]
      rcases not_and_or.1 hq with h | h
      · exact Or.inl (not_lt.1 h)
      · exact Or.inr (not_lt.1 h)
  have one_case : ∀ c : Fin 4, share c = 1 / 2 → (∀ q : ι × ι, older l (b, (c, q)) = cond b (l q.2) (l q.1)) →
      share c * msq m - 5 * γ - 2 * γ ^ 2 ≤ sel (fun q : (ι × ι) × ι => l q.2 ≤ older l (b, (c, q.1))) (row3 Y m) :=
    fun c hc ho => by
      rw [hc]
      cases b
      · have h := (half_le_first hY hm hm1 hγ).trans (sel_mono (P := fun q : (ι × ι) × ι => l q.2 ≤ l q.1.1)
          (Q := fun q => l q.2 ≤ older l (false, (c, q.1))) (fun q hq => hq.trans_eq (ho q.1).symm) (row3 Y m))
        linarith
      · have h := (half_le_middle hY hm hm1 hγ).trans (sel_mono (P := fun q : (ι × ι) × ι => l q.2 ≤ l q.1.2)
          (Q := fun q => l q.2 ≤ older l (true, (c, q.1))) (fun q hq => hq.trans_eq (ho q.1).symm) (row3 Y m))
        linarith
  refine Fin.forall_fin_succ.2 ⟨two_case 0 rfl fun q => rfl, Fin.forall_fin_succ.2 ⟨two_case 1 rfl fun q => rfl,
    Fin.forall_fin_two.2 ⟨one_case 2 rfl fun q => ?_, one_case 3 rfl fun q => ?_⟩⟩⟩
  · cases b
    · exact Nat.max_zero (l q.1)
    · exact Nat.zero_max (l q.2)
  · cases b
    · exact Nat.max_zero (l q.1)
    · exact Nat.zero_max (l q.2)

/-- One pattern, in one half of the products: we may carry the pattern to the end of the row. -/
theorem le_sel_plain (h : Patterns w x a) (hY : Gens Y l e) (hl : ∀ i, l i ≤ k) (hγ : ∀ c, lnorm (comm (a c) Y) ≤ γ)
    (hζ : sel (fun v => l v = k) Y ≤ ζ) (b : Bool) (c : Fin 4) :
    share c * msq (a c) - 11 * γ - 2 * γ ^ 2 - ζ
      ≤ sel (fun q : (ι × ι) × ι => l q.2 < blab l (b, (c, q.1)) ∧ l q.2 < k)
          (fun q => plain a b Y (c, q.1) * Y q.2) := by
  have hB := hY.full.bdd
  have hm1 := (h.con c).mnorm_le_one
  have h1 := share_le hY (h.herm c) hm1 (hγ c) b c
  have h2 := sel_le_add (P := fun q : (ι × ι) × ι => l q.2 < blab l (b, (c, q.1)) ∧ l q.2 < k)
    (Q := fun q => l q.2 = k) (R := fun q => l q.2 ≤ older l (b, (c, q.1)))
    (fun q hq => (lt_or_eq_of_le (hl q.2)).imp (fun h3 => ⟨Nat.lt_succ_of_le hq, h3⟩) id) (row3 Y (a c))
  have h3 := lost_rows_le hY (h.con c) hζ
  -- the pattern moves to the end
  obtain ⟨A, hA⟩ : ∃ A : (ι × ι) × ι → Mat d, A = fun q => plain a b Y (c, q.1) * Y q.2 := ⟨_, rfl⟩
  have h4 : lnorm A ≤ 1 ∧ lnorm (row3 Y (a c) - A) ≤ 3 * γ := by
    have hγ0 : 0 ≤ γ := (lnorm_nonneg _).trans (hγ c)
    cases b
    · constructor
      · have e1 : A = lmul (row2 Y (a c)) Y := by
          rw [hA]
          rfl
        rw [e1]
        exact (lnorm_lmul_le_left _ hB).trans (lnorm_row2_le hY hm1)
      · have e1 : row3 Y (a c) - A = lmul (lmul Y Y) (comm (a c) Y) := by
          funext q
          rw [hA]
          show Y q.1.1 * Y q.1.2 * Y q.2 * a c - Y q.1.1 * Y q.1.2 * a c * Y q.2
            = Y q.1.1 * Y q.1.2 * (Y q.2 * a c - a c * Y q.2)
          noncomm_ring
        rw [e1]
        linarith [(lnorm_lmul_le_right (comm (a c) Y) (hB.lmul hB)).trans (hγ c)]
    · constructor
      · have e1 : A = fun q => a c * lmul (lmul Y Y) Y q := by
          funext q
          rw [hA]
          show a c * (Y q.1.1 * Y q.1.2) * Y q.2 = a c * (Y q.1.1 * Y q.1.2 * Y q.2)
          rw [Matrix.mul_assoc]
        rw [e1]
        exact (lnorm_mul_left_le (full_three hY).bdd (a c)).trans hm1
      · have e1 : row3 Y (a c) - A = comm (a c) (lmul (lmul Y Y) Y) := by
          funext q
          rw [hA]
          show Y q.1.1 * Y q.1.2 * Y q.2 * a c - a c * (Y q.1.1 * Y q.1.2) * Y q.2
            = Y q.1.1 * Y q.1.2 * Y q.2 * a c - a c * (Y q.1.1 * Y q.1.2 * Y q.2)
          rw [Matrix.mul_assoc (a c)]
        rw [e1]
        refine (lnorm_comm_lmul_le (hB.lmul hB) hB (lnorm_comm_lmul_le hB hB (hγ c) (hγ c)) (hγ c)).trans ?_
        linarith
  have h5 := sel_sub_le (fun q : (ι × ι) × ι => l q.2 < blab l (b, (c, q.1)) ∧ l q.2 < k) (lnorm_row3_le hY hm1) h4.1 h4.2
  rw [← hA]
  linarith

/-- **The room `0`.**  A child in which two moves get in each other's way is later than a member of the list more often than
not. -/
theorem le_late_mixed (hd : 0 < d) (h : Patterns w x a) (hY : Gens Y l e) (hl : ∀ i, l i ≤ k)
    (hγ : ∀ c, lnorm (comm (a c) Y) ≤ γ) (hζ : sel (fun v => l v = k) Y ≤ ζ) :
    1 / 2 + 1 / 128 * msq ((w : Mat d) * (x : Mat d) - (x : Mat d) * (w : Mat d)) - 4 * (11 * γ + 2 * γ ^ 2 + ζ)
      ≤ late (blab l) (mixed a Y) l Y k := by
  -- one half of the products at a time
  have h1 : ∀ b : Bool, 1 / 2 + 1 / 128 * msq ((w : Mat d) * (x : Mat d) - (x : Mat d) * (w : Mat d))
      - 4 * (11 * γ + 2 * γ ^ 2 + ζ) ≤ late (fun q : Fin 4 × (ι × ι) => blab l (b, q)) (plain a b Y) l Y k := fun b => by
    have e1 : late (fun q : Fin 4 × (ι × ι) => blab l (b, q)) (plain a b Y) l Y k
        = ∑ c : Fin 4, sel (fun q : (ι × ι) × ι => l q.2 < blab l (b, (c, q.1)) ∧ l q.2 < k)
          (fun q => plain a b Y (c, q.1) * Y q.2) := by
      rw [late, sel_prod, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [sel_prod]
      rfl
    have h2 := Finset.sum_le_sum fun (c : Fin 4) (_ : c ∈ Finset.univ) => le_sel_plain h hY hl hγ hζ b c
    rw [← e1, Fin.sum_univ_four] at h2
    have h3 : msq (a 0) + msq (a 1) + msq (a 2) + msq (a 3) = 1 := by
      rw [← Fin.sum_univ_four fun c => msq (a c)]
      exact lsq_full hd h.full
    have h4 := h.gain
    have s0 : share 0 = 9 / 16 := rfl
    have s1 : share 1 = 9 / 16 := rfl
    have s2 : share 2 = 1 / 2 := rfl
    have s3 : share 3 = 1 / 2 := rfl
    rw [s0, s1, s2, s3] at h2
    linarith
  have e2 : late (blab l) (mixed a Y) l Y k = (Fintype.card Bool : ℝ)⁻¹
      * ∑ b : Bool, late (fun q : Fin 4 × (ι × ι) => blab l (b, q)) (plain a b Y) l Y k := by
    rw [late, sel_prod, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [late, sel_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e3 : sel (fun v => later (blab l) l k ((b, q), v)) (fun v => lmul (mixed a Y) Y ((b, q), v))
        = sel (fun v => later (fun q : Fin 4 × (ι × ι) => blab l (b, q)) l k (q, v))
          fun v => (√(Fintype.card Bool : ℝ))⁻¹ • lmul (plain a b Y) Y (q, v) := by
      refine sel_congr (fun v => Iff.rfl) fun v => congrArg msq ?_
      show (√(Fintype.card Bool : ℝ))⁻¹ • plain a b Y q * Y v = (√(Fintype.card Bool : ℝ))⁻¹ • (plain a b Y q * Y v)
      exact Matrix.smul_mul _ _ _
    rw [e3, sel_rsmul, inv_sqrt_card_sq]
  have h5 := h1 true
  have h6 := h1 false
  rw [e2, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
  linarith

end room

end

end GroupApproximation.TwoTapes.Crew
