import GroupApproximation.PerfectOrGuessing.Blocks
import GroupApproximation.PerfectOrGuessing.Defs
import GroupApproximation.PerfectOrGuessing.Separate

/-!
# If all powers are imitated better than by guessing, the group is hyperlinear

`isHyperlinear_of_imitated_powers`: let `t + D^2 / 2 < 1`.  If every power `Fin n → G` is imitated with errors
`(D, t)`, then `G` is hyperlinear.

Guessing reaches every pair `D, t ≥ 0` with `t + D^2 / 2 ≥ 1` (file `Guess`), for every group.
-/

namespace GroupApproximation.PerfectOrGuessing

open Matrix TwoTapes Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ### From the normalised norm and trace to sums of squares -/

section Norms

variable {d : ℕ}

theorem nrm_eq (A : Matrix (Fin d) (Fin d) ℂ) : nrm A = √(fsq A / d) := by
  rw [nrm, ntr, Complex.div_natCast_re, fsq_eq_ip, ip]

/-- If two unitary matrices are close, their inner product is large. -/
theorem ip_ge_of_nrm_le (hd : 0 < d) {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ unitaryGroup (Fin d) ℂ)
    (hB : B ∈ unitaryGroup (Fin d) ℂ) {r : ℝ} (h : nrm (A - B) ≤ r) : (1 - r ^ 2 / 2) * d ≤ ip A B := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rw [nrm_eq] at h
  have h1 := (Real.sqrt_le_iff.1 h).2
  rw [div_le_iff₀ hd', fsq_sub, fsq_of_unitary (mem_unitaryGroup_iff'.1 hA),
    fsq_of_unitary (mem_unitaryGroup_iff'.1 hB)] at h1
  linarith

theorem ip_le_of_ntr_le (hd : 0 < d) {A B : Matrix (Fin d) (Fin d) ℂ} {r : ℝ} (h : ‖ntr (Aᴴ * B)‖ ≤ r) :
    ip A B ≤ r * d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h1 := (Complex.re_le_norm (ntr (Aᴴ * B))).trans h
  rw [ntr, Complex.div_natCast_re, div_le_iff₀ hd'] at h1
  exact h1

end Norms

/-- The matrices of an imitation, on a given finite set. -/
theorem Imitated.exists_good {H : Type*} [Group H] {D t η : ℝ} (h : Imitated H D t) (hη : 0 < η) (T : Finset H) :
    ∃ (d : ℕ) (v : H → Matrix (Fin d) (Fin d) ℂ), 0 < d ∧ (∀ x, v x ∈ unitaryGroup (Fin d) ℂ) ∧
      (∀ y ∈ T, ∀ z ∈ T, y * z ∈ T → (1 - (D + η) ^ 2 / 2) * d ≤ ip (v y * v z) (v (y * z))) ∧
      ∀ y ∈ T, ∀ z ∈ T, y ≠ z → ip (v y) (v z) ≤ (t + η) * d := by
  classical
  obtain ⟨d, u, hd, -, hmul, hsep⟩ := h (insert 1 T) η (Finset.mem_insert_self 1 T) hη
  have hT : ∀ x ∈ T, x ∈ insert 1 T := fun x hx => Finset.mem_insert_of_mem hx
  exact ⟨d, fun x => (u x).1, hd, fun x => (u x).2,
    fun y hy z hz hyz => ip_ge_of_nrm_le hd (mul_mem (u y).2 (u z).2) (u (y * z)).2
      (hmul y (hT y hy) z (hT z hz) (hT _ hyz)),
    fun y hy z hz hyz => ip_le_of_ntr_le hd (hsep y (hT y hy) z (hT z hz) hyz)⟩

/-! ### Direct sums over the coordinates -/

section Sum

variable {ι P : Type} [Fintype ι] [DecidableEq ι] [Fintype P]

theorem fsq_row_sum (U : Matrix P P ℂ) (R : ι → Matrix P P ℂ) :
    fsq ((blockDiagonal fun _ : ι => U)ᴴ * ((blockDiagonal R)ᴴ * blockDiagonal R) * (blockDiagonal fun _ : ι => U)
        - (blockDiagonal fun _ : ι => U)ᴴ * blockDiagonal fun _ : ι => U)
      = ∑ k, fsq (Uᴴ * ((R k)ᴴ * R k) * U - Uᴴ * U) := by
  rw [blockDiagonal_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul,
    ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_sub, fsq_blockDiagonal]
  rfl

theorem fsq_col_sum (U : Matrix P P ℂ) (R : ι → Matrix P P ℂ) :
    fsq ((blockDiagonal fun _ : ι => U) * ((blockDiagonal R)ᴴ * blockDiagonal R) * (blockDiagonal fun _ : ι => U)ᴴ
        - (blockDiagonal fun _ : ι => U) * (blockDiagonal fun _ : ι => U)ᴴ)
      = ∑ k, fsq (U * ((R k)ᴴ * R k) * Uᴴ - U * Uᴴ) := by
  rw [blockDiagonal_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul,
    ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_sub, fsq_blockDiagonal]
  rfl

theorem fsq_moved_sum (U V : Matrix P P ℂ) (R S : ι → Matrix P P ℂ) :
    fsq ((blockDiagonal R - blockDiagonal S) * ((blockDiagonal fun _ : ι => U)ᴴ * blockDiagonal fun _ : ι => V))
      = ∑ k, fsq ((R k - S k) * (Uᴴ * V)) := by
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_sub, ← blockDiagonal_mul, fsq_blockDiagonal]
  rfl

theorem fsq_const_sum (U : Matrix P P ℂ) :
    fsq (blockDiagonal fun _ : ι => U) = Fintype.card ι * fsq U := by
  rw [fsq_blockDiagonal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem shift_sum (U : Matrix P P ℂ) (A B A' B' : ι → Matrix P P ℂ) (h : ∀ k, A k * U * (B k)ᴴ = A' k * U * (B' k)ᴴ) :
    blockDiagonal A * (blockDiagonal fun _ : ι => U) * (blockDiagonal B)ᴴ
      = blockDiagonal A' * (blockDiagonal fun _ : ι => U) * (blockDiagonal B')ᴴ := by
  rw [blockDiagonal_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul,
    ← blockDiagonal_mul, ← blockDiagonal_mul]
  exact congrArg _ (funext h)

end Sum

/-- `c / (i + 1)` tends to `0`. -/
theorem tendsto_const_mul_one_div (c : ℝ) : Tendsto (fun i : ℕ => c * (1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
  rwa [mul_zero] at h

/-! ### The theorem -/

variable {G : Type*} [Group G]

theorem isHyperlinear_of_subsingleton [Subsingleton G] : IsHyperlinear G := by
  refine isHyperlinear_of_isHyperlinearWeak one_pos fun F ε hε => ⟨{
    carrier := ⟨PUnit, inferInstance, inferInstance⟩
    nonempty := Fintype.card_pos
    map := fun _ => 1
    isUnitary := fun _ => one_mem _
    multiplicative := fun g _ h _ => ?_
    separated := fun g _ h _ hgh => absurd (Subsingleton.elim g h) hgh }⟩
  simp [hsDistSq, hε.le]

/-- **If all powers of `G` are imitated better than by guessing, then `G` is hyperlinear.** -/
theorem isHyperlinear_of_imitated_powers {D t : ℝ} (hDt : t + D ^ 2 / 2 < 1)
    (H : ∀ n : ℕ, 0 < n → Imitated (Fin n → G) D t) : IsHyperlinear G := by
  classical
  rcases subsingleton_or_nontrivial G with hG | hG
  · exact isHyperlinear_of_subsingleton
  -- the errors are not negative
  have hD : 0 ≤ D := by
    by_contra hneg
    obtain ⟨d, u, -, -, hmul, -⟩ := H 1 one_pos {1} (-D / 2) (Finset.mem_singleton_self 1) (by linarith)
    have h1 := hmul 1 (Finset.mem_singleton_self 1) 1 (Finset.mem_singleton_self 1)
      (by rw [mul_one]; exact Finset.mem_singleton_self 1)
    linarith [nrm_nonneg ((u 1).1 * (u 1).1 - (u (1 * 1)).1)]
  have ht : 0 ≤ t := by
    by_contra hneg
    obtain ⟨a, ha⟩ := exists_ne (1 : Fin 1 → G)
    obtain ⟨d, u, -, -, -, hsep⟩ := H 1 one_pos {1, a} (-t / 2) (Finset.mem_insert_self 1 _) (by linarith)
    have h1 := hsep 1 (Finset.mem_insert_self 1 _) a (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)) ha.symm
    linarith [norm_nonneg (ntr ((u 1).1ᴴ * (u a).1))]
  -- the constants
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - D ^ 2 / 2 - t := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg]
    linarith
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η * (D + 1) ≤ g / 8 := by
    have h1 : 0 < D + 1 := by linarith
    refine ⟨min 1 (g / 8 / (D + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h1.le).trans_eq (div_mul_cancel₀ _ h1.ne')
  have hη3 : η ≤ g / 8 := by
    have h1 := mul_nonneg hη0.le hD
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - (D + η) ^ 2 / 2 := ⟨_, rfl⟩
  have hδ1 : t + 7 / 8 * g ≤ δ := by
    have h1 : η * η ≤ η := mul_le_of_le_one_left hη0.le hη1
    have h2 : (D + η) ^ 2 = D ^ 2 + 2 * (η * D) + η * η := by ring
    rw [hδ, h2]
    linarith
  have hl : 0 < g / 8 := by positivity
  have hω : 0 < g / 4 := by positivity
  refine isHyperlinear_of_families (τ := (g / 8) ^ 2) (by positivity) fun E h1 => ?_
  -- the list of the elements of `E`
  obtain ⟨num, elt, hnum⟩ : ∃ (num : E → Fin E.card) (elt : Fin E.card → G), ∀ a : E, elt (num a) = a.1 :=
    ⟨E.equivFin, fun α => (E.equivFin.symm α).1, fun a => congrArg Subtype.val (E.equivFin.symm_apply_apply a)⟩
  haveI : Nonempty (Fin E.card) := ⟨num ⟨1, h1⟩⟩
  -- the imitations of the powers
  have hdata : ∀ i : ℕ, ∃ (d : ℕ) (v : (Fin (i + 1) → G) → Matrix (Fin d) (Fin d) ℂ), 0 < d ∧
      (∀ x, v x ∈ unitaryGroup (Fin d) ℂ) ∧
      (∀ x z : Fin (i + 1) → Fin E.card, δ * d ≤ ip (v (tup elt x)⁻¹ * v (tup elt z)) (v ((tup elt x)⁻¹ * tup elt z))) ∧
      (∀ y z : Fin (i + 1) → Fin E.card, tup elt y ≠ tup elt z → ip (v (tup elt y)) (v (tup elt z)) ≤ (t + η) * d) ∧
      ∀ x y z : Fin (i + 1) → Fin E.card, tup elt y ≠ tup elt z →
        ip (v ((tup elt x)⁻¹ * tup elt y)) (v ((tup elt x)⁻¹ * tup elt z)) ≤ (t + η) * d := by
    intro i
    obtain ⟨T, hT⟩ : ∃ T : Finset (Fin (i + 1) → G), T = Finset.univ.image (fun x : Fin (i + 1) → Fin E.card =>
        (tup elt x)⁻¹) ∪ (Finset.univ.image (fun z : Fin (i + 1) → Fin E.card => tup elt z)
          ∪ Finset.univ.image fun p : (Fin (i + 1) → Fin E.card) × (Fin (i + 1) → Fin E.card) =>
            (tup elt p.1)⁻¹ * tup elt p.2) := ⟨_, rfl⟩
    have t1 : ∀ x : Fin (i + 1) → Fin E.card, (tup elt x)⁻¹ ∈ T := fun x => by
      rw [hT]
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩)
    have t2 : ∀ z : Fin (i + 1) → Fin E.card, tup elt z ∈ T := fun z => by
      rw [hT]
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨z, Finset.mem_univ z, rfl⟩))
    have t3 : ∀ x z : Fin (i + 1) → Fin E.card, (tup elt x)⁻¹ * tup elt z ∈ T := fun x z => by
      rw [hT]
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨(x, z), Finset.mem_univ (x, z), rfl⟩))
    obtain ⟨d, v, hd, hv, hm, hs⟩ := (H (i + 1) (Nat.succ_pos i)).exists_good hη0 T
    refine ⟨d, v, hd, hv, fun x z => ?_, fun y z hyz => hs _ (t2 y) _ (t2 z) hyz,
      fun x y z hyz => hs _ (t3 x y) _ (t3 x z) fun h => hyz (mul_left_cancel h)⟩
    rw [hδ]
    exact hm _ (t1 x) _ (t2 z) (t3 x z)
  choose d v hd hv v1 v2 v3 using hdata
  -- the matrices
  obtain ⟨u, hu⟩ : ∃ u : ∀ i, Matrix (((Fin (i + 1) → Fin E.card) × Fin (d i)) × Fin (i + 1))
      (((Fin (i + 1) → Fin E.card) × Fin (d i)) × Fin (i + 1)) ℂ,
      ∀ i, u i = blockDiagonal fun _ : Fin (i + 1) => uMat (v i) elt := ⟨_, fun _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ∀ i, Matrix (((Fin (i + 1) → Fin E.card) × Fin (d i)) × Fin (i + 1))
      (((Fin (i + 1) → Fin E.card) × Fin (d i)) × Fin (i + 1)) ℂ,
      ∀ i, V i = blockDiagonal fun _ : Fin (i + 1) => vMat (v i) elt fun _ => num ⟨1, h1⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs, hs0⟩ : ∃ s : G → ∀ i, Matrix (((Fin (i + 1) → Fin E.card) × Fin (d i)) × Fin (i + 1))
      (((Fin (i + 1) → Fin E.card) × Fin (d i)) × Fin (i + 1)) ℂ,
      (∀ a (ha : a ∈ E) i, s a i = blockDiagonal fun k : Fin (i + 1) => repl (d i) k (num ⟨a, ha⟩)) ∧
        ∀ a, a ∉ E → ∀ i, s a i = 0 :=
    ⟨fun a i => if ha : a ∈ E then blockDiagonal fun k : Fin (i + 1) => repl (d i) k (num ⟨a, ha⟩) else 0,
      fun a ha i => dif_pos ha, fun a ha i => dif_neg ha⟩
  have hN : ∀ i : ℕ, ((Fintype.card (Fin (i + 1)) : ℕ) : ℝ) = (i : ℝ) + 1 := fun i => by
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have hN0 : ∀ i : ℕ, (0 : ℝ) < (i : ℝ) + 1 := fun i => Nat.cast_add_one_pos i
  have hd0 : ∀ i, (0 : ℝ) < d i := fun i => Nat.cast_pos.2 (hd i)
  have hDc : ∀ i : ℕ, (((i + 1) * d i : ℕ) : ℝ) = ((i : ℝ) + 1) * d i := fun i => by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hsmall : ∀ (i : ℕ) {x : ℝ}, x ≤ (Fintype.card (Fin E.card) : ℝ) * d i →
      x / (((i + 1) * d i : ℕ) : ℝ) ≤ (Fintype.card (Fin E.card) : ℝ) * (1 / ((i : ℝ) + 1)) := by
    intro i x hx
    rw [hDc, div_le_iff₀ (mul_pos (hN0 i) (hd0 i))]
    refine hx.trans_eq ?_
    rw [mul_assoc, ← mul_assoc (1 / ((i : ℝ) + 1)), one_div_mul_cancel (hN0 i).ne', one_mul]
  refine ⟨fun i => ((Fin (i + 1) → Fin E.card) × Fin (d i)) × Fin (i + 1), inferInstance, inferInstance,
    fun i => (i + 1) * d i, Fintype.card (Fin E.card), u, s, V, ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun a i => ?_,
      fun g₁ h k hh hgh hk hgk i => ?_, fun a ha => ?_, fun a ha => ?_⟩, fun i => ?_, fun i => ?_, fun c hc hc1 => ?_⟩
  · exact Nat.mul_pos (Nat.succ_pos i) (hd i)
  · rw [hu]
    exact norm_blockDiagonal_le zero_le_one fun _ Y => fsq_uMat_mul_colb_le elt (hv i) Y
  · rw [hu, fsq_const_sum, fsq_uMat elt (hv i), hN, hDc]
  · by_cases ha : a ∈ E
    · rw [hs a ha]
      exact norm_blockDiagonal_le (Nat.cast_nonneg _) fun k Y => fsq_repl_mul_colb_le k _ Y
    · rw [hs0 a ha, norm_zero]
      exact Nat.cast_nonneg _
  · rw [hs _ hgh, hs _ hgk, hs _ hh, hs _ hk, hu]
    refine shift_sum _ _ _ _ _ fun k' => shift_blk (v i) elt k' ?_
    rw [hnum, hnum, hnum, hnum]
    show (g₁ * h)⁻¹ * (g₁ * k) = h⁻¹ * k
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · refine squeeze_zero (fun i => div_nonneg (fsq_nonneg _) (Nat.cast_nonneg _)) (fun i => hsmall i ?_)
      (tendsto_const_mul_one_div _)
    rw [hs a ha, hu, fsq_row_sum]
    exact sum_row_le elt (hv i) _
  · refine squeeze_zero (fun i => div_nonneg (fsq_nonneg _) (Nat.cast_nonneg _)) (fun i => hsmall i ?_)
      (tendsto_const_mul_one_div _)
    rw [hs a ha, hu, fsq_col_sum]
    exact sum_col_le elt (hv i) _
  · rw [hV]
    exact norm_blockDiagonal_le zero_le_one fun _ Y => fsq_vMat_mul_colb_le elt (hv i) _ Y
  · rw [hV, fsq_const_sum, fsq_vMat elt (hv i), hN, hDc]
  · -- the difference that `c` makes
    have hγ : elt (num ⟨c, hc⟩) ≠ elt (num ⟨1, h1⟩) := by
      rw [hnum, hnum]
      exact hc1
    have h2 := tendsto_const_mul_one_div ((Fintype.card (Fin E.card) : ℝ)
      * (t + η + Fintype.card (Fin E.card) + (2 * (g / 4))⁻¹))
    filter_upwards [h2.eventually (gt_mem_nhds (by positivity : 0 < g / 4))] with i hi
    rw [hs c hc, hs 1 h1, hu, hV, fsq_moved_sum, hDc, ← hN]
    refine moved_ge elt (hv i) (hd i) (add_nonneg ht hη0.le) hl hω hγ _ (v1 i) (v2 i) (v3 i) ?_
    rw [hN]
    have h3 : (Fintype.card (Fin E.card) : ℝ) / ((i : ℝ) + 1)
        * (t + η + Fintype.card (Fin E.card) + (2 * (g / 4))⁻¹)
        = (Fintype.card (Fin E.card) : ℝ) * (t + η + Fintype.card (Fin E.card) + (2 * (g / 4))⁻¹)
          * (1 / ((i : ℝ) + 1)) := by ring
    rw [h3]
    linarith

end

end GroupApproximation.PerfectOrGuessing
