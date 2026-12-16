import GroupApproximation.LochNess.Moebius
import GroupApproximation.LochNess.EvenWords

/-!
# Temporary copy

Parts of `AxisLine.lean`, `Discrete.lean` and `FreeAction.lean`, copied so that the files in `HalfPlane/` can be checked before the
originals are ready. This copy goes away when they land.
-/

noncomputable section

namespace GroupApproximation.LochNess.PingPong

open Set

/-- All products of an even number of letters. -/
def surfaceGroup : Subgroup (Plane ≃ₜ Plane) := evenGroup letters

/-- The point `i` of the half-plane lies outside all regions. -/
def outerPoint : Plane := ⟨(0, 1), one_pos⟩

theorem outerPoint_not_mem (i : Letter) : outerPoint ∉ letters.H i := by
  have h : (0 : ℝ) < (0 - i.lo) * (0 - i.hi) + 1 ^ 2 := by
    cases i with
    | turn j _ =>
      simp only [Letter.lo, Letter.hi]
      nlinarith [sq_nonneg (j : ℝ)]
    | par =>
      simp only [Letter.lo, Letter.hi]
      norm_num
    | parInv =>
      simp only [Letter.lo, Letter.hi]
      norm_num
  intro h1
  have h2 : (0 - i.lo) * (0 - i.hi) + (1 : ℝ) ^ 2 ≤ 0 := h1
  exact absurd h (not_lt.2 h2)

/-! ### Entries -/

/-- `γ` is the map `z ↦ (a z + b) / (c z + d)`. -/
structure IsMob (γ : Plane ≃ₜ Plane) (a b c d : ℝ) : Prop where
  det : a * d - b * c = 1
  im : ∀ z, (γ z).1.2 * ((c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2) = z.1.2
  re : ∀ z, (γ z).1.1 * ((c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2) =
    (a * z.1.1 + b) * (c * z.1.1 + d) + a * c * z.1.2 ^ 2

theorem isMob_mob {a b c d : ℝ} (h : a * d - b * c = 1) : IsMob (mob a b c d h) a b c d :=
  ⟨h, fun z => div_mul_cancel₀ _ (den_pos h z.1.1 z.2).ne',
    fun z => div_mul_cancel₀ _ (den_pos h z.1.1 z.2).ne'⟩

theorem isMob_inv {a b c d : ℝ} (h : a * d - b * c = 1) :
    IsMob (mob a b c d h)⁻¹ d (-b) (-c) a := by
  have h' : d * a - -b * -c = 1 := by linear_combination h
  exact ⟨h', fun z => div_mul_cancel₀ _ (den_pos h' z.1.1 z.2).ne',
    fun z => div_mul_cancel₀ _ (den_pos h' z.1.1 z.2).ne'⟩

theorem isMob_one : IsMob 1 1 0 0 1 := by
  refine ⟨by norm_num, fun z => ?_, fun z => ?_⟩
  · change z.1.2 * _ = z.1.2
    ring
  · change z.1.1 * _ = _
    ring

theorem IsMob.congr {γ : Plane ≃ₜ Plane} {a b c d a' b' c' d' : ℝ} (h : IsMob γ a b c d)
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') : IsMob γ a' b' c' d' := by
  subst ha hb hc hd
  exact h

/-- The entries determine the map. -/
theorem IsMob.unique {γ γ' : Plane ≃ₜ Plane} {a b c d : ℝ} (h : IsMob γ a b c d)
    (h' : IsMob γ' a b c d) : γ = γ' := by
  refine Homeomorph.ext fun z => Subtype.ext (Prod.ext ?_ ?_)
  · exact mul_right_cancel₀ (den_pos h.det z.1.1 z.2).ne' ((h.re z).trans (h'.re z).symm)
  · exact mul_right_cancel₀ (den_pos h.det z.1.1 z.2).ne' ((h.im z).trans (h'.im z).symm)

theorem comp_aux {a b c d a' b' c' d' u v U V M U' V' M' : ℝ} (h : a' * d' - b' * c' = 1)
    (hM : M = (c' * u + d') ^ 2 + (c' * v) ^ 2) (hM0 : M ≠ 0)
    (hU : U * M = (a' * u + b') * (c' * u + d') + a' * c' * v ^ 2) (hV : V * M = v)
    (hM' : M' = (c * U + d) ^ 2 + (c * V) ^ 2)
    (hU' : U' * M' = (a * U + b) * (c * U + d) + a * c * V ^ 2) (hV' : V' * M' = V) :
    V' * (((c * a' + d * c') * u + (c * b' + d * d')) ^ 2 + ((c * a' + d * c') * v) ^ 2) = v ∧
      U' * (((c * a' + d * c') * u + (c * b' + d * d')) ^ 2 + ((c * a' + d * c') * v) ^ 2) =
        ((a * a' + b * c') * u + (a * b' + b * d')) *
          ((c * a' + d * c') * u + (c * b' + d * d')) +
        (a * a' + b * c') * (c * a' + d * c') * v ^ 2 := by
  -- a row `r, s` of the outer matrix
  have k : ∀ r s : ℝ, (r * U + s) * M = ((r * a' + s * c') * u + (r * b' + s * d')) *
      (c' * u + d') + (r * a' + s * c') * c' * v ^ 2 := by
    intro r s
    linear_combination r * hU + s * hM
  have e : ((c * a' + d * c') * u + (c * b' + d * d')) ^ 2 + ((c * a' + d * c') * v) ^ 2 =
      M' * M := by
    apply mul_right_cancel₀ hM0
    have l : M' * M * M = ((c * U + d) * M) ^ 2 + (c * (V * M)) ^ 2 := by
      rw [hM']
      ring
    rw [l, k, hV, hM]
    linear_combination ((c * v) ^ 2 * (a' * d' - b' * c' + 1)) * h
  rw [e]
  constructor
  · rw [← mul_assoc, hV', hV]
  · rw [← mul_assoc, hU']
    apply mul_right_cancel₀ hM0
    have l : ((a * U + b) * (c * U + d) + a * c * V ^ 2) * M * M =
        ((a * U + b) * M) * ((c * U + d) * M) + a * c * (V * M) ^ 2 := by ring
    rw [l, k, k, hV, hM]
    linear_combination (-(a * c * v ^ 2) * (a' * d' - b' * c' + 1)) * h

theorem IsMob.comp {γ γ' : Plane ≃ₜ Plane} {a b c d a' b' c' d' : ℝ} (h : IsMob γ a b c d)
    (h' : IsMob γ' a' b' c' d') : IsMob (γ * γ') (a * a' + b * c') (a * b' + b * d')
      (c * a' + d * c') (c * b' + d * d') := by
  have k := fun z : Plane => comp_aux h'.det rfl (den_pos h'.det z.1.1 z.2).ne' (h'.re z) (h'.im z)
    rfl (h.re (γ' z)) (h.im (γ' z))
  refine ⟨?_, fun z => (k z).1, fun z => (k z).2⟩
  linear_combination (a' * d' - b' * c') * h.det + h'.det

/-- The size of the image point. -/
theorem norm_aux {a b c d u v U V M : ℝ} (h : a * d - b * c = 1)
    (hM : M = (c * u + d) ^ 2 + (c * v) ^ 2) (hM0 : M ≠ 0)
    (hU : U * M = (a * u + b) * (c * u + d) + a * c * v ^ 2) (hV : V * M = v) :
    (U ^ 2 + V ^ 2) * M = (a * u + b) ^ 2 + (a * v) ^ 2 := by
  apply mul_right_cancel₀ hM0
  have l : (U ^ 2 + V ^ 2) * M * M = (U * M) ^ 2 + (V * M) ^ 2 := by ring
  rw [l, hU, hV, hM]
  linear_combination (-v ^ 2 * (a * d - b * c + 1)) * h

/-! ### Integer entries -/

/-- `γ` has integer entries after the shift by `1 / 2`. -/
def IsIntegral (γ : Plane ≃ₜ Plane) : Prop :=
  ∃ a b c d : ℤ, IsMob γ (a - c / 2) (b + (a - d) / 2 - c / 4) c (d + c / 2)

theorem isIntegral_letter (i : Letter) : IsIntegral (letterMap i) := by
  cases i with
  | turn j h =>
    refine ⟨2 * j + 1, -2 * j ^ 2 - 2 * j - 1, 2, -2 * j - 1, ?_⟩
    refine (isMob_mob _ : IsMob (halfTurn j) _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> ring
  | par =>
    refine ⟨-1, 1, -4, 3, ?_⟩
    refine (isMob_mob _ : IsMob parabolic _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num
  | parInv =>
    refine ⟨3, -1, 4, -1, ?_⟩
    refine (isMob_inv _ : IsMob parabolic⁻¹ _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num

theorem IsIntegral.mul {γ γ' : Plane ≃ₜ Plane} (h : IsIntegral γ) (h' : IsIntegral γ') :
    IsIntegral (γ * γ') := by
  obtain ⟨a, b, c, d, h⟩ := h
  obtain ⟨a', b', c', d', h'⟩ := h'
  refine ⟨a * a' + b * c', a * b' + b * d', c * a' + d * c', c * b' + d * d', ?_⟩
  refine (h.comp h').congr ?_ ?_ ?_ ?_ <;> push_cast <;> ring

theorem isIntegral_of_word {n : ℕ} {γ : Plane ≃ₜ Plane} (h : Word letters n γ) : IsIntegral γ := by
  induction h with
  | nil =>
    refine ⟨1, 0, 0, 1, ?_⟩
    refine isMob_one.congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num
  | cons i n γ _ ih => exact (isIntegral_letter i).mul ih

theorem isIntegral_of_mem {γ : Plane ≃ₜ Plane} (h : γ ∈ surfaceGroup) : IsIntegral γ := by
  obtain ⟨n, hn⟩ := h
  exact isIntegral_of_word hn

/-! ### Bounds -/

theorem exists_bound {K : Set Plane} (hK : IsCompact K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z ∈ K, |z.1.1| ≤ R ∧ z.1.2 ≤ R ∧ 1 ≤ R * z.1.2 := by
  have hu : Continuous fun z : Plane => z.1.1 := continuous_fst.comp continuous_subtype_val
  have hv : Continuous fun z : Plane => z.1.2 := continuous_snd.comp continuous_subtype_val
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hv.inv₀ fun z => z.2.ne').continuousOn
  refine ⟨max 1 (max A (max B C)), le_max_left _ _, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · have h := hA z hz
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h := (le_abs_self _).trans (hB z hz)
    exact h.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have h := (le_abs_self _).trans (hC z hz)
    have h1 : (z.1.2)⁻¹ ≤ max 1 (max A (max B C)) :=
      h.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have h2 := mul_le_mul_of_nonneg_right h1 z.2.le
    rwa [inv_mul_cancel₀ z.2.ne'] at h2

theorem abs_le_of_sq {x B : ℝ} (hB : 0 ≤ B) (h : x ^ 2 ≤ B ^ 2) : |x| ≤ B :=
  abs_le_of_sq_le_sq h hB

/-- From a bound for `|c v|` and `|c u + d|` to one for `|c|` and `|d|`. -/
theorem row_bound {c d u v R B : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B) (hu : |u| ≤ R) (hv0 : 0 < v)
    (hv : 1 ≤ R * v) (h : (c * u + d) ^ 2 + (c * v) ^ 2 ≤ B ^ 2) :
    |c| ≤ R * B ∧ |d| ≤ B + R * B * R := by
  have h1 : |c * v| ≤ B := abs_le_of_sq hB (by nlinarith [sq_nonneg (c * u + d)])
  have h2 : |c * u + d| ≤ B := abs_le_of_sq hB (by nlinarith [sq_nonneg (c * v)])
  have h3 : |c| ≤ R * B := by
    rw [abs_mul, abs_of_pos hv0] at h1
    have h4 := mul_le_mul_of_nonneg_left hv (abs_nonneg c)
    have h5 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ R)
    linarith
  refine ⟨h3, ?_⟩
  have h6 : |c * u| ≤ R * B * R := by
    rw [abs_mul]
    exact mul_le_mul h3 hu (abs_nonneg u) (mul_nonneg (by linarith) hB)
  rw [abs_le] at h2 h6 ⊢
  constructor <;> linarith [h2.1, h2.2, h6.1, h6.2]

theorem entries_bound {γ : Plane ≃ₜ Plane} {a b c d R : ℝ} (h : IsMob γ a b c d) (hR : 1 ≤ R)
    {z : Plane} (hz : |z.1.1| ≤ R ∧ z.1.2 ≤ R ∧ 1 ≤ R * z.1.2)
    (hw : |(γ z).1.1| ≤ R ∧ (γ z).1.2 ≤ R ∧ 1 ≤ R * (γ z).1.2) :
    ∃ T : ℝ, T = 4 * R ^ 4 ∧ |a| ≤ T ∧ |b| ≤ T ∧ |c| ≤ T ∧ |d| ≤ T := by
  have hM := den_pos h.det z.1.1 z.2
  have hV := (γ z).2
  have hn := norm_aux h.det rfl hM.ne' (h.re z) (h.im z)
  have him := h.im z
  generalize hMe : (c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2 = M at hM hn him
  have m1 : M ≤ R ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hw.2.2 hM.le
    have h2 : R * ((γ z).1.2 * M) ≤ R * R := by
      rw [him]
      exact mul_le_mul_of_nonneg_left hz.2.1 (by linarith)
    nlinarith
  have m2 : (γ z).1.1 ^ 2 + (γ z).1.2 ^ 2 ≤ 2 * R ^ 2 := by
    have h1 : (γ z).1.1 ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hw.1 2
    have h2 : (γ z).1.2 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hV.le hw.2.1 2
    linarith
  have m3 : (a * z.1.1 + b) ^ 2 + (a * z.1.2) ^ 2 ≤ (2 * R ^ 2) ^ 2 := by
    rw [← hn]
    have h1 := mul_le_mul m2 m1 hM.le (by positivity)
    nlinarith [sq_nonneg (R ^ 2)]
  obtain ⟨c1, c2⟩ := row_bound (c := c) (d := d) (B := R) hR (by linarith) hz.1 z.2 hz.2.2
    (by rw [hMe]; exact m1)
  obtain ⟨a1, a2⟩ := row_bound (c := a) (d := b) (B := 2 * R ^ 2) hR (by positivity) hz.1 z.2
    hz.2.2 m3
  have p1 : R ≤ R ^ 4 := le_self_pow₀ hR (by norm_num)
  have p2 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
  have p3 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
  have p4 : 0 ≤ R ^ 4 := by positivity
  refine ⟨4 * R ^ 4, rfl, a1.trans ?_, a2.trans ?_, c1.trans ?_, c2.trans ?_⟩ <;> nlinarith

/-- **The action is properly discontinuous.** -/
instance : ProperlyDiscontinuousSMul surfaceGroup Plane where
  finite_disjoint_inter_image := by
    intro K L hK hL
    obtain ⟨R, hR, hb⟩ := exists_bound (hK.union hL)
    have hi : ∀ γ : surfaceGroup, ∃ a b c d : ℤ,
        IsMob γ.1 (a - c / 2) (b + (a - d) / 2 - c / 4) c (d + c / 2) :=
      fun γ => isIntegral_of_mem γ.2
    choose a b c d h using hi
    obtain ⟨N, hN⟩ : ∃ N : ℤ, 16 * R ^ 4 ≤ (N : ℝ) := ⟨⌈16 * R ^ 4⌉, Int.le_ceil _⟩
    let p : surfaceGroup → ℤ × ℤ × ℤ × ℤ := fun γ => (a γ, b γ, c γ, d γ)
    have hp : Function.Injective p := by
      intro γ γ' e
      obtain ⟨e1, e2, e3, e4⟩ : a γ = a γ' ∧ b γ = b γ' ∧ c γ = c γ' ∧ d γ = d γ' := by
        simpa [p] using e
      have h' := h γ'
      rw [← e1, ← e2, ← e3, ← e4] at h'
      exact Subtype.ext ((h γ).unique h')
    have hbox : (Icc (-N) N ×ˢ Icc (-N) N ×ˢ Icc (-N) N ×ˢ Icc (-N) N).Finite :=
      (finite_Icc _ _).prod ((finite_Icc _ _).prod ((finite_Icc _ _).prod (finite_Icc _ _)))
    refine (hbox.preimage hp.injOn).subset ?_
    intro γ hγ
    obtain ⟨w, ⟨z, hz, rfl⟩, hw⟩ := hγ
    obtain ⟨T, hT, t1, t2, t3, t4⟩ :=
      entries_bound (h γ) hR (hb z (Or.inl hz)) (hb _ (Or.inr hw))
    have key : ∀ x : ℤ, |(x : ℝ)| ≤ 4 * T → x ∈ Icc (-N) N := by
      intro x hx
      have h1 : |(x : ℝ)| ≤ N := hx.trans (by rw [hT]; linarith)
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
    rw [abs_le] at t1 t2 t3 t4
    refine ⟨key (a γ) (abs_le.2 ⟨?_, ?_⟩), key (b γ) (abs_le.2 ⟨?_, ?_⟩),
      key (c γ) (abs_le.2 ⟨?_, ?_⟩), key (d γ) (abs_le.2 ⟨?_, ?_⟩)⟩ <;>
      linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

/-- The entries of a product of `n` letters. -/
theorem entries_of_word {n : ℕ} {γ : Plane ≃ₜ Plane} (h : Word letters n γ) :
    ∃ r t s q : ℤ, IsMob γ (2 * r + 1 - s) (2 * t + n + (r - q) - s / 2) (2 * s) (2 * q + 1 + s) := by
  have hl : ∀ i, ∃ r t s q : ℤ, IsMob (letterMap i) (2 * r + 1 - s) (2 * t + 1 + (r - q) - s / 2)
      (2 * s) (2 * q + 1 + s) := by
    intro i
    cases i with
    | turn j h =>
      refine ⟨j, -j ^ 2 - j - 1, 1, -j - 1, ?_⟩
      refine (isMob_mob _ : IsMob (halfTurn j) _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> ring
    | par =>
      refine ⟨-1, 0, -2, 1, ?_⟩
      refine (isMob_mob _ : IsMob parabolic _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num
    | parInv =>
      refine ⟨1, -1, 2, -1, ?_⟩
      refine (isMob_inv _ : IsMob parabolic⁻¹ _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num
  induction h with
  | nil =>
    refine ⟨0, 0, 0, 0, ?_⟩
    refine isMob_one.congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num
  | cons i n γ _ ih =>
    obtain ⟨r, t, s, q, h⟩ := hl i
    obtain ⟨r', t', s', q', h'⟩ := ih
    refine ⟨2 * r * r' + r + r' + (2 * t + 1) * s', t' + r * (2 * t' + n) + t + q' * (2 * t + 1),
      s * (2 * r' + 1) + (2 * q + 1) * s', s * (2 * t' + n) + 2 * q * q' + q + q', ?_⟩
    refine (h.comp h').congr ?_ ?_ ?_ ?_ <;> push_cast <;> ring

/-- The equations at a fixed point. -/
theorem fixed_aux {a b c d u v : ℝ} (h : a * d - b * c = 1) (hv : 0 < v)
    (him : v * ((c * u + d) ^ 2 + (c * v) ^ 2) = v)
    (hre : u * ((c * u + d) ^ 2 + (c * v) ^ 2) = (a * u + b) * (c * u + d) + a * c * v ^ 2) :
    a + d = 2 * (c * u + d) ∧ (c * u + d) ^ 2 + (c * v) ^ 2 = 1 := by
  have hM : (c * u + d) ^ 2 + (c * v) ^ 2 = 1 :=
    mul_left_cancel₀ hv.ne' (him.trans (mul_one v).symm)
  refine ⟨?_, hM⟩
  linear_combination (-a + c * u) * hM + (c * u + d) * h - c * hre

theorem fixed_aux' {a b c d u v : ℝ} (hv : 0 < v)
    (hre : u * ((c * u + d) ^ 2 + (c * v) ^ 2) = (a * u + b) * (c * u + d) + a * c * v ^ 2)
    (h1 : a + d = 2 * (c * u + d)) (hM : (c * u + d) ^ 2 + (c * v) ^ 2 = 1)
    (h2 : (c * u + d) ^ 2 = 1) : c = 0 ∧ a = d ∧ b = 0 ∧ d ^ 2 = 1 := by
  have h3 : (c * v) ^ 2 = 0 := by linarith
  have h4 : c = 0 := by
    rcases mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3) with h | h
    · exact h
    · exact absurd h hv.ne'
  subst h4
  have h5 : d ^ 2 = 1 := by linear_combination h2
  have h6 : a = d := by linear_combination h1
  rw [h6] at hre
  have h7 : b * d = 0 := by linear_combination -hre
  have h8 : d ≠ 0 := by
    intro h
    rw [h] at h5
    norm_num at h5
  exact ⟨rfl, h6, (mul_eq_zero.1 h7).resolve_right h8, h5⟩

/-- A multiple of the identity matrix is the identity map. -/
theorem IsMob.eq_one {γ : Plane ≃ₜ Plane} {d : ℝ} (h : IsMob γ d 0 0 d) (hd : d ^ 2 = 1) : γ = 1 := by
  refine Homeomorph.ext fun w => Subtype.ext (Prod.ext ?_ ?_)
  · change (γ w).1.1 = w.1.1
    linear_combination h.re w + (w.1.1 - (γ w).1.1) * hd
  · change (γ w).1.2 = w.1.2
    linear_combination h.im w - (γ w).1.2 * hd

/-- An odd integer whose square is at most one has square one. -/
theorem sq_eq_one_of_odd {x w : ℤ} (h : x = 2 * w + 1) (h1 : x ^ 2 ≤ 1) : x ^ 2 = 1 := by
  have h2 : x ≤ 1 := by
    by_contra hc
    have h3 : 2 ≤ x := by omega
    nlinarith
  have h3 : -1 ≤ x := by
    by_contra hc
    have h4 : x ≤ -2 := by omega
    nlinarith
  rcases (by omega : x = 1 ∨ x = -1) with rfl | rfl <;> norm_num

/-- **The action is free.** -/
theorem eq_one_of_apply_eq {γ : Plane ≃ₜ Plane} (hγ : γ ∈ surfaceGroup) {z : Plane}
    (h : γ z = z) : γ = 1 := by
  obtain ⟨k, hk⟩ := hγ
  obtain ⟨r, t, s, q, hm⟩ := entries_of_word hk
  have him := hm.im z
  have hre := hm.re z
  rw [h] at him hre
  have hdet := hm.det
  obtain ⟨h1, h2⟩ := fixed_aux hdet z.2 him hre
  -- half of the trace is an odd integer
  have e1 : (r : ℝ) + q = 2 * ((t + k) * s - r * q) := by
    push_cast at hdet
    linear_combination (1 / 2 : ℝ) * hdet
  have e2 : r + q = 2 * ((t + k) * s - r * q) := by exact_mod_cast e1
  have e3 : 2 * (s : ℝ) * z.1.1 + (2 * q + 1 + s) = ((r + q + 1 : ℤ) : ℝ) := by
    push_cast
    linear_combination (-1 / 2 : ℝ) * h1
  have e4 : (r + q + 1) ^ 2 ≤ 1 := by
    have h3 : ((r + q + 1 : ℤ) : ℝ) ^ 2 ≤ 1 := by
      rw [← e3]
      linarith [sq_nonneg (2 * (s : ℝ) * z.1.2)]
    exact_mod_cast h3
  have e5 : (r + q + 1) ^ 2 = 1 := sq_eq_one_of_odd (w := (t + k) * s - r * q) (by rw [e2]) e4
  have e6 : (2 * (s : ℝ) * z.1.1 + (2 * q + 1 + s)) ^ 2 = 1 := by
    rw [e3]
    exact_mod_cast e5
  obtain ⟨c0, a0, b0, d0⟩ := fixed_aux' z.2 hre h1 h2 e6
  exact (hm.congr a0 b0 c0 rfl).eq_one d0

/-! ### The surface group as an acting group -/

theorem surfaceGroup_smul_def (γ : surfaceGroup) (z : Plane) : γ • z = γ.1 z := rfl

instance : ContinuousConstSMul surfaceGroup Plane := ⟨fun γ => γ.1.continuous⟩

theorem eq_one_of_smul_eq {γ : surfaceGroup} {z : Plane} (h : γ • z = z) : γ = 1 :=
  Subtype.ext (eq_one_of_apply_eq γ.2 h)

theorem par_ne_turn (j : ℤ) (h : j ≠ 0) : Letter.par ≠ Letter.turn j h := fun e => nomatch e

end GroupApproximation.LochNess.PingPong

end
