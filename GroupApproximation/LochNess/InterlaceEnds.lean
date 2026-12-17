import GroupApproximation.LochNess.InterlaceFrame
import GroupApproximation.LochNess.Moebius

/-!
# The ends of a hyperbolic map, seen from an axis

A point `z = u + i v` of the upper half-plane is written as the matrix `pt z` of determinant one and
trace zero that fixes it. Then a Moebius map acts by conjugation (`Acts`), and the function
`hgt M z = trace (M * pt z)` is zero exactly on the axis of `M`.

`ends_iff_cross`: along the orbit `γ ^ n z` of a hyperbolic map the function `hgt M` has different
signs for `n → ∞` and `n → -∞` if and only if `0 < det (N * M - M * N)`, where `N` is the matrix of
`γ`, if the orbits go away from the axis of `M` (`far`, `far'`). This connects the topological
notion of crossing with the algebraic one.
-/

noncomputable section

namespace GroupApproximation.LochNess.Interlace

open Matrix Filter PingPong

/-! ### Points as matrices -/

/-- The matrix of determinant one and trace zero that fixes the point `z`. -/
def pt (z : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(z.1.1 / z.1.2), (z.1.1 ^ 2 + z.1.2 ^ 2) / z.1.2; -(1 / z.1.2), z.1.1 / z.1.2]

theorem pt_00 (z : Plane) : pt z 0 0 = -(z.1.1 / z.1.2) := rfl
theorem pt_01 (z : Plane) : pt z 0 1 = (z.1.1 ^ 2 + z.1.2 ^ 2) / z.1.2 := rfl
theorem pt_10 (z : Plane) : pt z 1 0 = -(1 / z.1.2) := rfl
theorem pt_11 (z : Plane) : pt z 1 1 = z.1.1 / z.1.2 := rfl

/-- The map `γ` acts by conjugation with `A`. -/
def Acts (γ : Plane ≃ₜ Plane) (A : SpecialLinearGroup (Fin 2) ℝ) : Prop :=
  ∀ z, pt (γ z) = A.1 * pt z * (A⁻¹).1

theorem inv_val (A : SpecialLinearGroup (Fin 2) ℝ) :
    (A⁻¹).1 = !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0] := by
  rw [← Matrix.adjugate_fin_two]
  exact Matrix.SpecialLinearGroup.coe_inv A

/-- The Moebius map with the entries of `A` acts by conjugation with `A`. -/
theorem acts_of {γ : Plane ≃ₜ Plane} {A : SpecialLinearGroup (Fin 2) ℝ}
    (him : ∀ z, (γ z).1.2 * ((A.1 1 0 * z.1.1 + A.1 1 1) ^ 2 + (A.1 1 0 * z.1.2) ^ 2) = z.1.2)
    (hre : ∀ z, (γ z).1.1 * ((A.1 1 0 * z.1.1 + A.1 1 1) ^ 2 + (A.1 1 0 * z.1.2) ^ 2) =
      (A.1 0 0 * z.1.1 + A.1 0 1) * (A.1 1 0 * z.1.1 + A.1 1 1) +
        A.1 0 0 * A.1 1 0 * z.1.2 ^ 2) : Acts γ A := by
  intro z
  have h1 := him z
  have h2 := hre z
  have hd := det_eq A
  have hM := den_pos hd z.1.1 z.2
  have hA := Matrix.eta_fin_two A.1
  have hi := inv_val A
  have hp : pt (γ z) = !![-((γ z).1.1 / (γ z).1.2), ((γ z).1.1 ^ 2 + (γ z).1.2 ^ 2) / (γ z).1.2;
      -(1 / (γ z).1.2), (γ z).1.1 / (γ z).1.2] := rfl
  have hq : pt z = !![-(z.1.1 / z.1.2), (z.1.1 ^ 2 + z.1.2 ^ 2) / z.1.2;
      -(1 / z.1.2), z.1.1 / z.1.2] := rfl
  rw [hp, hq, hi]
  generalize A.1 0 0 = a at hA h1 h2 hd hM ⊢
  generalize A.1 0 1 = b at hA h1 h2 hd hM ⊢
  generalize A.1 1 0 = c at hA h1 h2 hd hM ⊢
  generalize A.1 1 1 = d at hA h1 h2 hd hM ⊢
  rw [hA, Matrix.mul_fin_two, Matrix.mul_fin_two]
  generalize (γ z).1.1 = U at h1 h2 ⊢
  generalize (γ z).1.2 = V at h1 h2 ⊢
  generalize z.1.1 = u at h1 h2 hM ⊢
  generalize z.1.2 = v at h1 h2 hM ⊢
  have hM0 := hM.ne'
  have hn : (U ^ 2 + V ^ 2) * ((c * u + d) ^ 2 + (c * v) ^ 2) = (a * u + b) ^ 2 + (a * v) ^ 2 := by
    apply mul_right_cancel₀ hM0
    linear_combination (U * ((c * u + d) ^ 2 + (c * v) ^ 2) +
      ((a * u + b) * (c * u + d) + a * c * v ^ 2)) * h2 +
      (V * ((c * u + d) ^ 2 + (c * v) ^ 2) + v) * h1 + (-v ^ 2 * (a * d - b * c + 1)) * hd
  have e1 : U / V = ((a * u + b) * (c * u + d) + a * c * v ^ 2) / v := by
    rw [← mul_div_mul_right U V hM0, h1, h2]
  have e2 : 1 / V = ((c * u + d) ^ 2 + (c * v) ^ 2) / v := by
    rw [← mul_div_mul_right 1 V hM0, h1, one_mul]
  have e3 : (U ^ 2 + V ^ 2) / V = ((a * u + b) ^ 2 + (a * v) ^ 2) / v := by
    rw [← mul_div_mul_right (U ^ 2 + V ^ 2) V hM0, h1, hn]
  rw [e1, e2, e3]
  refine of_congr ?_ ?_ ?_ ?_ <;> ring

theorem Acts.one : Acts 1 1 := by
  intro z
  rw [inv_one]
  change pt z = (1 : Matrix (Fin 2) (Fin 2) ℝ) * pt z * (1 : Matrix (Fin 2) (Fin 2) ℝ)
  rw [Matrix.one_mul, Matrix.mul_one]

theorem Acts.mul {γ δ : Plane ≃ₜ Plane} {A B : SpecialLinearGroup (Fin 2) ℝ} (h : Acts γ A)
    (h' : Acts δ B) : Acts (γ * δ) (A * B) := by
  intro z
  have h1 : pt ((γ * δ) z) = A.1 * (B.1 * pt z * (B⁻¹).1) * (A⁻¹).1 := by
    rw [← h' z]
    exact h (δ z)
  rw [h1, _root_.mul_inv_rev]
  change _ = A.1 * B.1 * pt z * ((B⁻¹).1 * (A⁻¹).1)
  simp only [Matrix.mul_assoc]

theorem Acts.pow {γ : Plane ≃ₜ Plane} {A : SpecialLinearGroup (Fin 2) ℝ} (h : Acts γ A) (n : ℕ) :
    Acts (γ ^ n) (A ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Acts.one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem Acts.inv {γ : Plane ≃ₜ Plane} {A : SpecialLinearGroup (Fin 2) ℝ} (h : Acts γ A) :
    Acts γ⁻¹ A⁻¹ := by
  intro z
  have h1 : pt z = A.1 * pt (γ⁻¹ z) * (A⁻¹).1 := by
    rw [← h (γ⁻¹ z)]
    exact congrArg pt (γ.apply_symm_apply z).symm
  have h2 : (A⁻¹).1 * A.1 = 1 := by
    have e := congrArg Subtype.val (inv_mul_cancel A)
    exact e
  rw [h1, inv_inv]
  calc pt (γ⁻¹ z) = ((A⁻¹).1 * A.1) * pt (γ⁻¹ z) * ((A⁻¹).1 * A.1) := by
        rw [h2, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-! ### The height over an axis -/

/-- A function that vanishes on the axis of `M` and is invariant under `M`. -/
def hgt (M : SpecialLinearGroup (Fin 2) ℝ) (z : Plane) : ℝ := (M.1 * pt z).trace

theorem hgt_eq (M : SpecialLinearGroup (Fin 2) ℝ) (z : Plane) :
    hgt M z = (M.1 1 0 * (z.1.1 ^ 2 + z.1.2 ^ 2) + (M.1 1 1 - M.1 0 0) * z.1.1 - M.1 0 1) /
      z.1.2 := by
  unfold hgt
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    pt_00, pt_01, pt_10, pt_11]
  ring

theorem trace_dg (M R : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝˣ) :
    (M * ((dg u).1 * R * (dg u⁻¹).1)).trace = M 0 0 * R 0 0 + M 1 1 * R 1 1 +
      M 1 0 * R 0 1 * (u : ℝ) ^ 2 + M 0 1 * R 1 0 * ((u : ℝ) ^ 2)⁻¹ := by
  have hu : (u : ℝ) ≠ 0 := u.ne_zero
  have h1 : (u : ℝ) * (u : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hu
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, dg_00, dg_01, dg_10, dg_11, inv_inv,
    Units.val_inv_eq_inv_val, zero_mul, mul_zero, add_zero, zero_add]
  rw [← _root_.inv_pow]
  linear_combination (M 0 0 * R 0 0 + M 1 1 * R 1 1) * h1

/-- The height along an orbit, in the frame `h` of the map. -/
theorem hgt_pow {γ : Plane ≃ₜ Plane} {N h : SpecialLinearGroup (Fin 2) ℝ} {l : ℝˣ} (hN : Acts γ N)
    (e : MulAut.conj h N = dg l) (M : SpecialLinearGroup (Fin 2) ℝ) (z : Plane) (n : ℕ) :
    hgt M ((γ ^ n) z) =
      (MulAut.conj h M).1 0 0 * (h.1 * pt z * (h⁻¹).1) 0 0 +
        (MulAut.conj h M).1 1 1 * (h.1 * pt z * (h⁻¹).1) 1 1 +
      (MulAut.conj h M).1 1 0 * (h.1 * pt z * (h⁻¹).1) 0 1 * ((l : ℝ) ^ 2) ^ n +
      (MulAut.conj h M).1 0 1 * (h.1 * pt z * (h⁻¹).1) 1 0 * (((l : ℝ) ^ 2) ^ n)⁻¹ := by
  have h0 : N ^ n = h⁻¹ * dg (l ^ n) * h := by
    rw [map_pow, ← e, ← map_pow (MulAut.conj h), MulAut.conj_apply]
    group
  have h1 : (N ^ n)⁻¹ = h⁻¹ * dg (l ^ n)⁻¹ * h := by
    rw [h0, map_inv]
    group
  have hk : ((l ^ n : ℝˣ) : ℝ) ^ 2 = ((l : ℝ) ^ 2) ^ n := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, mul_comm]
  have h2 := trace_dg (MulAut.conj h M).1 (h.1 * pt z * (h⁻¹).1) (l ^ n)
  rw [hk] at h2
  rw [← h2]
  unfold hgt
  rw [hN.pow n z, h1, h0, MulAut.conj_apply]
  change (M.1 * ((h⁻¹).1 * (dg (l ^ n)).1 * h.1 * pt z *
    ((h⁻¹).1 * (dg (l ^ n)⁻¹).1 * h.1))).trace =
    (h.1 * M.1 * (h⁻¹).1 * ((dg (l ^ n)).1 * (h.1 * pt z * (h⁻¹).1) * (dg (l ^ n)⁻¹).1)).trace
  have h3 : M.1 * ((h⁻¹).1 * (dg (l ^ n)).1 * h.1 * pt z * ((h⁻¹).1 * (dg (l ^ n)⁻¹).1 * h.1)) =
      M.1 * (h⁻¹).1 * ((dg (l ^ n)).1 * (h.1 * pt z * (h⁻¹).1) * (dg (l ^ n)⁻¹).1) * h.1 := by
    simp only [Matrix.mul_assoc]
  rw [h3, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem conj_pt_pos (h : SpecialLinearGroup (Fin 2) ℝ) (z : Plane) :
    0 < (h.1 * pt z * (h⁻¹).1) 0 1 ∧ (h.1 * pt z * (h⁻¹).1) 1 0 < 0 := by
  have hd := det_eq h
  have i00 : (h⁻¹).1 0 0 = h.1 1 1 := by rw [inv_val]; rfl
  have i01 : (h⁻¹).1 0 1 = -h.1 0 1 := by rw [inv_val]; rfl
  have i10 : (h⁻¹).1 1 0 = -h.1 1 0 := by rw [inv_val]; rfl
  have i11 : (h⁻¹).1 1 1 = h.1 0 0 := by rw [inv_val]; rfl
  have k1 := den_pos (a := -h.1 1 0) (b := -h.1 1 1) (c := h.1 0 0) (d := h.1 0 1)
    (by linear_combination hd) z.1.1 z.2
  have k2 := den_pos hd z.1.1 z.2
  have e1 : (h.1 * pt z * (h⁻¹).1) 0 1 =
      ((h.1 0 0 * z.1.1 + h.1 0 1) ^ 2 + (h.1 0 0 * z.1.2) ^ 2) / z.1.2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, pt_00, pt_01, pt_10, pt_11, i01, i11]
    ring
  have e2 : (h.1 * pt z * (h⁻¹).1) 1 0 =
      -(((h.1 1 0 * z.1.1 + h.1 1 1) ^ 2 + (h.1 1 0 * z.1.2) ^ 2) / z.1.2) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, pt_00, pt_01, pt_10, pt_11, i00, i10]
    ring
  rw [e1, e2]
  exact ⟨div_pos k1 z.2, neg_neg_of_pos (div_pos k2 z.2)⟩

/-! ### Growth -/

theorem growth {K A : ℝ} (hK : 1 < K) (hA : 0 < A) (E B C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C < E + A * K ^ n + B * (K ^ n)⁻¹ := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hK).eventually_gt_atTop ((C - E + |B|) / A)]
    with n hn
  have h1 : 1 ≤ K ^ n := one_le_pow₀ hK.le
  have h2 : 0 ≤ (K ^ n)⁻¹ := inv_nonneg.2 (zero_le_one.trans h1)
  have h3 : (K ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h4 : -|B| ≤ B * (K ^ n)⁻¹ := by
    have h5 := mul_le_mul_of_nonneg_left h3 (abs_nonneg B)
    have h6 := mul_le_mul_of_nonneg_right (neg_abs_le B) h2
    linarith
  rw [div_lt_iff₀ hA] at hn
  linarith

theorem pos_of_growth {K A : ℝ} (hK : 1 < K) (E B : ℝ)
    (h1 : ∀ᶠ n : ℕ in atTop, 0 < E + A * K ^ n + B * (K ^ n)⁻¹)
    (h2 : ∀ C, ∀ᶠ n : ℕ in atTop, C < |E + A * K ^ n + B * (K ^ n)⁻¹|) : 0 < A := by
  by_contra hA
  obtain ⟨n, h3, h4⟩ := (h1.and (h2 (E + |B|))).exists
  rw [abs_of_pos h3] at h4
  have h5 : 1 ≤ K ^ n := one_le_pow₀ hK.le
  have h6 : (K ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h5
  have h7 : 0 ≤ (K ^ n)⁻¹ := inv_nonneg.2 (zero_le_one.trans h5)
  have h8 := mul_le_mul_of_nonneg_right (le_abs_self B) h7
  have h9 := mul_le_mul_of_nonneg_left h6 (abs_nonneg B)
  have h10 := mul_nonneg (neg_nonneg.2 (not_lt.1 hA)) (zero_le_one.trans h5)
  linarith

/-- **Crossing in terms of the ends.** The function `f` is the height over an axis, up to a factor.
The two assumptions `far` say that the orbits go away from the axis. -/
theorem ends_iff_cross {γ : Plane ≃ₜ Plane} {N M : SpecialLinearGroup (Fin 2) ℝ} (hN : Acts γ N)
    (hc : N.1 1 0 ≠ 0) (ht : 4 < tr N ^ 2) {f : Plane → ℝ} {k : ℝ} (hk : k ≠ 0)
    (hf : ∀ z, f z = k * hgt M z)
    (far : ∀ C z, ∀ᶠ n : ℕ in atTop, C < |f ((γ ^ n) z)|)
    (far' : ∀ C z, ∀ᶠ n : ℕ in atTop, C < |f ((γ⁻¹ ^ n) z)|) :
    (((∀ z, ∀ᶠ n : ℕ in atTop, 0 < f ((γ ^ n) z)) ∧ ∀ z, ∀ᶠ n : ℕ in atTop, f ((γ⁻¹ ^ n) z) < 0) ∨
      ((∀ z, ∀ᶠ n : ℕ in atTop, f ((γ ^ n) z) < 0) ∧
        ∀ z, ∀ᶠ n : ℕ in atTop, 0 < f ((γ⁻¹ ^ n) z))) ↔ Cross N M := by
  obtain ⟨h, l, hl, e⟩ := exists_frame hc ht
  have e' : MulAut.conj h N⁻¹ = dg l⁻¹ := by rw [map_inv, e, map_inv]
  have hinv : ∀ n : ℕ, (((l⁻¹ : ℝˣ) : ℝ) ^ 2) ^ n = (((l : ℝ) ^ 2) ^ n)⁻¹ := by
    intro n
    rw [Units.val_inv_eq_inv_val, _root_.inv_pow, _root_.inv_pow]
  have up := fun z n => hgt_pow hN e M z n
  have dn := fun z n => hgt_pow hN.inv e' M z n
  rw [← cross_conj h, e, cross_dg hl]
  have hR := fun z => conj_pt_pos h z
  simp only [hinv, inv_inv] at dn
  generalize (l : ℝ) ^ 2 = K at hl up dn
  generalize (MulAut.conj h M).1 = M' at up dn ⊢
  obtain ⟨R, hR'⟩ : ∃ R : Plane → Matrix (Fin 2) (Fin 2) ℝ, ∀ z, h.1 * pt z * (h⁻¹).1 = R z :=
    ⟨_, fun _ => rfl⟩
  simp only [hR'] at up dn hR
  -- the values of `s * f`, for a sign `s`
  have up' : ∀ (s : ℝ) (z : Plane) (n : ℕ), s * f ((γ ^ n) z) =
      s * k * (M' 0 0 * R z 0 0 + M' 1 1 * R z 1 1) + s * k * (M' 1 0 * R z 0 1) * K ^ n +
        s * k * (M' 0 1 * R z 1 0) * (K ^ n)⁻¹ := by
    intro s z n
    rw [hf, up]
    ring
  have dn' : ∀ (s : ℝ) (z : Plane) (n : ℕ), s * f ((γ⁻¹ ^ n) z) =
      s * k * (M' 0 0 * R z 0 0 + M' 1 1 * R z 1 1) + s * k * (M' 0 1 * R z 1 0) * K ^ n +
        s * k * (M' 1 0 * R z 0 1) * (K ^ n)⁻¹ := by
    intro s z n
    rw [hf, dn]
    ring
  have fwd : ∀ s : ℝ, |s| = 1 → (∀ z, ∀ᶠ n : ℕ in atTop, 0 < s * f ((γ ^ n) z)) →
      (∀ z, ∀ᶠ n : ℕ in atTop, 0 < -s * f ((γ⁻¹ ^ n) z)) → 0 < M' 0 1 * M' 1 0 := by
    intro s hs h1 h2
    obtain ⟨r1, r2⟩ := hR ⟨(0, 1), one_pos⟩
    have h3 := h1 ⟨(0, 1), one_pos⟩
    have h4 := h2 ⟨(0, 1), one_pos⟩
    have h5 : ∀ C, ∀ᶠ n : ℕ in atTop, C < |s * f ((γ ^ n) ⟨(0, 1), one_pos⟩)| := by
      intro C
      filter_upwards [far C ⟨(0, 1), one_pos⟩] with n hn
      rwa [abs_mul, hs, one_mul]
    have h6 : ∀ C, ∀ᶠ n : ℕ in atTop, C < |-s * f ((γ⁻¹ ^ n) ⟨(0, 1), one_pos⟩)| := by
      intro C
      filter_upwards [far' C ⟨(0, 1), one_pos⟩] with n hn
      rwa [abs_mul, abs_neg, hs, one_mul]
    simp only [up'] at h3 h5
    simp only [dn'] at h4 h6
    have h7 := mul_pos (pos_of_growth hl _ _ h3 h5) (pos_of_growth hl _ _ h4 h6)
    generalize R ⟨(0, 1), one_pos⟩ 0 1 = x at r1 h7
    generalize R ⟨(0, 1), one_pos⟩ 1 0 = y at r2 h7
    have h8 : s * k * (M' 1 0 * x) * (-s * k * (M' 0 1 * y)) =
        (s * k) ^ 2 * (x * -y) * (M' 0 1 * M' 1 0) := by ring
    rw [h8] at h7
    have hs0 : s ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at hs
      exact zero_ne_one hs
    exact (mul_sign (mul_pos (sq_pos' (mul_ne_zero hs0 hk)) (mul_pos r1 (neg_pos.2 r2)))).2.1 h7
  have bwd : ∀ s : ℝ, 0 < s * k * M' 1 0 → 0 < M' 0 1 * M' 1 0 →
      (∀ z, ∀ᶠ n : ℕ in atTop, 0 < s * f ((γ ^ n) z)) ∧
        ∀ z, ∀ᶠ n : ℕ in atTop, 0 < -s * f ((γ⁻¹ ^ n) z) := by
    intro s h1 h2
    have h3 : 0 < s * k * M' 0 1 := by
      have h4 := mul_pos h1 h2
      have h5 : s * k * M' 1 0 * (M' 0 1 * M' 1 0) = M' 1 0 ^ 2 * (s * k * M' 0 1) := by ring
      rw [h5] at h4
      have h6 : M' 1 0 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at h1
        exact lt_irrefl _ h1
      exact (mul_sign (sq_pos' h6)).2.1 h4
    constructor
    · intro z
      simp only [up']
      refine growth hl ?_ _ _ 0
      rw [← mul_assoc]
      exact mul_pos h1 (hR z).1
    · intro z
      simp only [dn']
      refine growth hl ?_ _ _ 0
      have h4 : -s * k * (M' 0 1 * R z 1 0) = s * k * M' 0 1 * -R z 1 0 := by ring
      rw [h4]
      exact mul_pos h3 (neg_pos.2 (hR z).2)
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine fwd 1 abs_one (fun z => ?_) fun z => ?_
      · filter_upwards [h1 z] with n hn
        rwa [one_mul]
      · filter_upwards [h2 z] with n hn
        rw [neg_mul, one_mul]
        exact neg_pos.2 hn
    · refine fwd (-1) (by rw [abs_neg, abs_one]) (fun z => ?_) fun z => ?_
      · filter_upwards [h1 z] with n hn
        rw [neg_mul, one_mul]
        exact neg_pos.2 hn
      · filter_upwards [h2 z] with n hn
        rwa [neg_neg, one_mul]
  · intro h1
    have h2 : k * M' 1 0 ≠ 0 := mul_ne_zero hk fun h0 => by
      rw [h0, mul_zero] at h1
      exact lt_irrefl _ h1
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · obtain ⟨h4, h5⟩ := bwd (-1) (by linarith) h1
      refine Or.inr ⟨fun z => ?_, fun z => ?_⟩
      · filter_upwards [h4 z] with n hn
        linarith
      · filter_upwards [h5 z] with n hn
        linarith
    · obtain ⟨h4, h5⟩ := bwd 1 (by linarith) h1
      refine Or.inl ⟨fun z => ?_, fun z => ?_⟩
      · filter_upwards [h4 z] with n hn
        linarith
      · filter_upwards [h5 z] with n hn
        linarith

end GroupApproximation.LochNess.Interlace

end
