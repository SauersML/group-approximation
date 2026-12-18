import GroupApproximation.Growth.Exact.Ramps

/-!
# The loss of two ramps is small against the scale

The slopes are `a / ρ` and `b / ρ` with `b < a`, the places have the order `ρ ^ 2`, the time has the
order `ρ ^ 3`, and the half width of the ramps is `K * ρ`.  `RampsSmall a b`: the loss of two ramps,
times a factor `exp E` that belongs to their centres, is at most `ε * ρ`, if `ρ` is large and the
box is large, depending on `ρ`.

The proof puts `one_box` and the bounds for the mass of the fronts (`mass_of_le`) together.  The
place `z` is compared with about `σ ^ 2 * ρ ^ 2` places next to it.  The mean of the losses over
them is at most a constant divided by `σ ^ 2` (`first_term`), and the differences are at most a
constant times `σ * ρ` (`second_term`).  So first `σ` is chosen, then `ρ`, then the size of the box.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Exact

open Corner Rings Variance

/-- **The loss of two ramps is small against `ρ`.**  In the use of it `E` is the growth constant
times the first time, `C` half of the first time and `C'` half of the second one; then the two
conditions on `E` hold, because `tanh` has the slope one at the origin and less elsewhere.  The
bound is uniform in the parameter `c`, as long as `ρ` is larger than a constant times `1 + c`. -/
def RampsSmall (a b : ℝ) : Prop :=
  ∀ ⦃K Q R B ε : ℝ⦄, 0 < K → 0 ≤ Q → 0 ≤ R → 0 < ε → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ c, 0 ≤ c → ∀ ρ,
    ρ₀ * (1 + c) ≤ ρ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (m : ℕ) (x z : ℤ) (C C' T E : ℝ),
      |(x : ℝ)| ≤ Q * ρ ^ 2 → |(z : ℝ)| ≤ Q * ρ ^ 2 → 0 ≤ T → T ≤ R * ρ ^ 3 →
      E ≤ (a / ρ - b / ρ) * C + B →
      E + cornerRate (a / ρ) (b / ρ) * T ≤ (a / ρ - b / ρ) * C' + B →
        Real.exp E * loss N m (a / ρ) (b / ρ) c T (tierAt (K * ρ) C x) (tierAt (K * ρ) C' z) ≤
          ε * ρ

/-! ### The mass of the two functions -/

theorem natAbs_cast (x : ℤ) : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem mass_capAt {N : ℕ} {a b s : ℝ} (hN : 0 < N) (ha : |a| ≤ s) (hb : |b| ≤ s) (hab : b < a)
    (h1 : a - b ≤ 1 / 2) (v : ℝ) {x : ℤ} (hx : x ∈ boxSites N) :
    (Summable fun h ↦ boxWeight N a b h * |capAt (a - b) v x h|) ∧
      ∑' h, boxWeight N a b h * capAt (a - b) v x h ≤
        12 / (a - b) * (Real.exp (-((a - b) * v)) * Real.exp (|(x : ℝ)| * (s ^ 2 / 2))) := by
  have h2 : ∀ h, capAt (a - b) v x h ≤ 1 * spike (a - b) 0 v x x h := fun h ↦ by
    refine le_of_eq ?_
    unfold spike capAt
    rw [zero_mul, Real.exp_zero, mul_one, one_mul]
  obtain ⟨h3, h4⟩ := mass_of_le (θ := 0) (f := capAt (a - b) v x) hN ha hb hab h1 le_rfl v hx hx
    (fun h ↦ (cap_pos _ _ _).le) zero_le_one h2
  refine ⟨h3.congr fun h ↦ ?_, h4.trans (le_of_eq ?_)⟩
  · unfold capAt
    rw [abs_of_pos (cap_pos _ _ _)]
  · rw [sub_self x, Int.natAbs_zero, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one, one_mul,
      natAbs_cast]

theorem mass_tierAt_sub {N : ℕ} {a b s κ μ r : ℝ} (hN : 0 < N) (ha : |a| ≤ s) (hb : |b| ≤ s)
    (hab : b < a) (h1 : a - b ≤ 1 / 2) (hκ : 0 < κ) (hμ : 0 < μ) (C : ℝ) {z z' : ℤ}
    (hz : z ∈ boxSites N) (hz' : z' ∈ boxSites N) (hr : |((z' - z : ℤ) : ℝ)| ≤ r) :
    ∑' h, boxWeight N a b h * |tierAt κ C z h - tierAt κ C z' h| ≤
      Real.exp (2 * (a - b) * κ) / (2 * κ * μ) * (12 / (a - b) * (Real.exp (-((a - b) * C)) *
        (Real.exp (|(z : ℝ)| * (s ^ 2 / 2)) *
          Real.exp (r * ((s + (2 * (a - b) + μ)) ^ 2 / 2))))) := by
  have hd : 0 < a - b := sub_pos.2 hab
  have K0 : 0 ≤ Real.exp (2 * (a - b) * κ) / (2 * κ * μ) := by positivity
  have h2 := (mass_of_le (θ := 2 * (a - b) + μ)
    (f := fun h ↦ |tierAt κ C z h - tierAt κ C z' h|) hN ha hb hab h1 (by positivity) C hz hz'
    (fun h ↦ abs_nonneg _) K0 fun h ↦ tier_sub_le hκ hd.le hμ C (h z) (h z')).2
  have h3 : Real.exp (((z' - z).natAbs : ℝ) * ((s + (2 * (a - b) + μ)) ^ 2 / 2)) ≤
      Real.exp (r * ((s + (2 * (a - b) + μ)) ^ 2 / 2)) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [natAbs_cast]
    exact hr
  refine h2.trans ?_
  rw [natAbs_cast z]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le) (Real.exp_pos _).le)
    (div_nonneg (by norm_num) hd.le)) K0

/-! ### The two terms -/

section Terms

variable {c K R A A' δ σ ρ T D q n e e₁ e₂ e₃ p μ β : ℝ}

theorem first_term (hc : 0 ≤ c) (hK : 0 < K) (hR : 0 ≤ R) (hA : 0 < A) (hδ : 0 < δ) (hσ : 0 < σ)
    (hρ : 0 < ρ) (hβ : 0 < β) (hT : T ≤ R * ρ ^ 3) (hD0 : 0 ≤ D) (hD : D ≤ δ / ρ)
    (hq0 : 0 ≤ e * q) (hq : e * q ≤ 12 / (δ / ρ) * (β * A)) (hn : σ ^ 2 * ρ ^ 2 ≤ n) :
    e * (T * (c * (D / (K * ρ) * q)) / n) ≤ 12 * c * R * β * A / (K * σ ^ 2) := by
  have u1 : T * c * D ≤ R * ρ ^ 3 * c * (δ / ρ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hT hc) hD hD0 (by positivity)
  have u2 : T * c * D * (e * q) ≤ R * ρ ^ 3 * c * (δ / ρ) * (12 / (δ / ρ) * (β * A)) :=
    mul_le_mul u1 hq hq0 (by positivity)
  calc e * (T * (c * (D / (K * ρ) * q)) / n) = T * c * D * (e * q) / (K * ρ * n) := by ring
    _ ≤ R * ρ ^ 3 * c * (δ / ρ) * (12 / (δ / ρ) * (β * A)) / (K * ρ * (σ ^ 2 * ρ ^ 2)) :=
        div_le_div₀ (by positivity) u2 (by positivity)
          (mul_le_mul_of_nonneg_left hn (by positivity))
    _ = 12 * c * R * β * A / (K * σ ^ 2) := by field_simp

theorem second_term (hK : 0 < K) (hA : 0 < A) (hδ : 0 < δ) (hσ : 0 < σ) (hρ : 0 < ρ)
    (h0 : 0 ≤ e * e₁ * e₂) (h1 : e * e₁ * e₂ ≤ β) (he₃ : 0 < e₃) (hp0 : 0 ≤ p) (hp : p ≤ A)
    (hq0 : 0 ≤ q) (hq : q ≤ A') (hμ : μ = 1 / (σ * ρ)) :
    e * (2 * (e₁ * (e₃ / (2 * (K * ρ) * μ) * (12 / (δ / ρ) * (e₂ * (p * q)))))) ≤
      12 * e₃ * β * A * A' / (K * δ) * σ * ρ := by
  have μ0 : 0 < μ := by
    rw [hμ]
    positivity
  have u1 : p * q ≤ A * A' := mul_le_mul hp hq hq0 hA.le
  have u2 : e * e₁ * e₂ * (p * q) ≤ β * (A * A') :=
    mul_le_mul h1 u1 (mul_nonneg hp0 hq0) (h0.trans h1)
  calc e * (2 * (e₁ * (e₃ / (2 * (K * ρ) * μ) * (12 / (δ / ρ) * (e₂ * (p * q)))))) =
        e * e₁ * e₂ * (p * q) * (e₃ / (K * ρ * μ) * (12 / (δ / ρ))) := by ring
    _ ≤ β * (A * A') * (e₃ / (K * ρ * μ) * (12 / (δ / ρ))) :=
        mul_le_mul_of_nonneg_right u2 (by positivity)
    _ = 12 * e₃ * β * A * A' / (K * δ) * σ * ρ := by
        rw [hμ]
        field_simp

/-- For a small exponent the increments of the exponential function do not grow too fast. -/
theorem sinks_small {y : ℝ} (hc : 0 ≤ c) (h : y * (1 + c) ≤ 1) : c * Real.exp y ≤ 1 + c := by
  have h1 := Real.add_one_le_exp (-y)
  have h2 : Real.exp (-y) * Real.exp y = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos y).le
  rw [h2] at h3
  have h4 : c ≤ (1 + c) * (-y + 1) := by linarith
  calc c * Real.exp y ≤ (1 + c) * (-y + 1) * Real.exp y :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos y).le
    _ = (1 + c) * ((-y + 1) * Real.exp y) := by ring
    _ ≤ (1 + c) * 1 := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = 1 + c := mul_one _

/-- The distance of two places next to each other is not felt. -/
theorem near_exponent {S r : ℝ} (hS : 0 ≤ S) (hδ : 0 < δ) (hσ : 0 < σ) (h1 : σ ≤ 1) (hρ : 0 < ρ)
    (hr : r ≤ σ ^ 2 * ρ ^ 2) (hμ : μ = 1 / (σ * ρ)) :
    r * ((S / ρ + (2 * (δ / ρ) + μ)) ^ 2 / 2) ≤ (S + 2 * δ + 1) ^ 2 / 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y = S / ρ + (2 * (δ / ρ) + μ) := ⟨_, rfl⟩
  have e1 : σ * ρ * (S / ρ) = σ * S := by field_simp
  have e2 : σ * ρ * (δ / ρ) = σ * δ := by field_simp
  have e3 : σ * ρ * μ = 1 := by
    rw [hμ]
    exact mul_one_div_cancel (mul_pos hσ hρ).ne'
  have h2 : σ * ρ * y = σ * S + (2 * (σ * δ) + 1) := by
    rw [hy, mul_add, mul_add, e1, e3, mul_left_comm, e2]
  have h3 : 0 ≤ σ * ρ * y := by
    rw [h2]
    positivity
  have h4 : σ * ρ * y ≤ S + 2 * δ + 1 := by
    rw [h2]
    linarith [mul_le_of_le_one_left hS h1, mul_le_of_le_one_left hδ.le h1]
  have h5 := pow_le_pow_left₀ h3 h4 2
  have h6 := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ y ^ 2 / 2)
  have h7 : σ ^ 2 * ρ ^ 2 * (y ^ 2 / 2) = (σ * ρ * y) ^ 2 / 2 := by ring
  rw [← hy]
  linarith

end Terms

/-! ### The choice of the constants -/

/-- See the head of the file. -/
theorem rampsSmall_of_lt (hC : Converges) {a b : ℝ} (hab : b < a) : RampsSmall a b := by
  intro K Q R B ε hK hQ hR hε
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = a - b := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = |a| + |b| := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Real.exp (Q * S ^ 2 / 2) := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = Real.exp ((S + 2 * δ + 1) ^ 2 / 2) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = coverFactor (δ * K) := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ q, q = 12 * Real.exp (2 * δ * K) * Real.exp B * A * A' / (K * δ) :=
    ⟨_, rfl⟩
  have δ0 : 0 < δ := by
    rw [hδ]
    exact sub_pos.2 hab
  have S0 : 0 ≤ S := by
    rw [hS]
    positivity
  have A0 : 0 < A := by
    rw [hA]
    exact Real.exp_pos _
  have A'0 : 0 < A' := by
    rw [hA']
    exact Real.exp_pos _
  have P0 : 0 < P := by
    rw [hP]
    exact coverFactor_pos (mul_pos δ0 hK)
  have A₃0 : 0 < A₃ := by
    rw [hA₃]
    positivity
  -- the number of places
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = min 1 (ε / (2 * (P * A₃))) := ⟨_, rfl⟩
  have σ0 : 0 < σ := by
    rw [hσ]
    exact lt_min one_pos (by positivity)
  have σ1 : σ ≤ 1 := by
    rw [hσ]
    exact min_le_left _ _
  have σ2 : P * (A₃ * σ) ≤ ε / 2 := by
    have h1 : σ ≤ ε / (2 * (P * A₃)) := by
      rw [hσ]
      exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- the scale
  obtain ⟨A₁, hA₁⟩ : ∃ q, q = 12 * R * Real.exp B * A / (K * σ ^ 2) := ⟨_, rfl⟩
  have A₁0 : 0 ≤ A₁ := by
    rw [hA₁]
    positivity
  have q2 : 0 ≤ 2 * P * A₁ / ε := by positivity
  obtain ⟨r, hr₀⟩ : ∃ r, r = 1 + 2 * S + 6 * δ + 2 * P * A₁ / ε := ⟨_, rfl⟩
  refine ⟨r, by linarith, fun c hc ρ hρ ↦ ?_⟩
  obtain ⟨A₂, hA₂⟩ : ∃ q, q = 12 * c * R * Real.exp B * A / (K * σ ^ 2) := ⟨_, rfl⟩
  have eA : A₂ = c * A₁ := by
    rw [hA₂, hA₁]
    ring
  have part : ∀ t, t ≤ r → t * (1 + c) ≤ ρ := fun t ht ↦
    (mul_le_mul_of_nonneg_right ht (by linarith)).trans hρ
  have more : ∀ t, 0 ≤ t → t ≤ t * (1 + c) := fun t ht ↦ le_mul_of_one_le_right ht (by linarith)
  have ρ0 : 0 < ρ := one_pos.trans_le ((more 1 zero_le_one).trans (part 1 (by linarith)))
  have rS : S ≤ ρ := (more S S0).trans (part S (by linarith))
  have rδ : 2 * δ ≤ ρ := (more (2 * δ) (by linarith)).trans (part (2 * δ) (by linarith))
  have r4 : 4 * δ * (1 + c) ≤ ρ := part (4 * δ) (by linarith)
  have rA : 2 * P * A₂ ≤ ρ * ε := by
    have h1 := part (2 * P * A₁ / ε) (by linarith)
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h1
    have h2 : 0 ≤ 2 * P * A₁ := by positivity
    have h3 : 2 * P * A₁ * (1 + c) = 2 * P * (c * A₁) + 2 * P * A₁ := by ring
    rw [eA]
    linarith
  have κ0 : 0 < K * ρ := mul_pos hK ρ0
  have hd : a / ρ - b / ρ = δ / ρ := by rw [hδ, sub_div]
  have hd0 : 0 < δ / ρ := div_pos δ0 ρ0
  have ha : |a / ρ| ≤ S / ρ := by
    rw [abs_div, abs_of_pos ρ0]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg b]) ρ0.le
  have hb : |b / ρ| ≤ S / ρ := by
    rw [abs_div, abs_of_pos ρ0]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg a]) ρ0.le
  have Sρ : S / ρ ≤ 1 := div_le_one_of_le₀ rS ρ0.le
  have hab' : b / ρ < a / ρ := div_lt_div_of_pos_right hab ρ0
  have hclose : δ / ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ ρ0]
    linarith
  have hc4 : c * Real.exp (4 * (a / ρ - b / ρ)) ≤ 1 + c := by
    refine sinks_small hc ?_
    have h1 : 4 * (a / ρ - b / ρ) * (1 + c) = 4 * δ * (1 + c) / ρ := by
      rw [hd]
      ring
    rw [h1]
    exact div_le_one_of_le₀ r4 ρ0.le
  have eK : (a / ρ - b / ρ) * (K * ρ) = δ * K := by
    rw [hd]
    field_simp
  have eK' : 2 * (a / ρ - b / ρ) * (K * ρ) = 2 * δ * K := by
    rw [mul_assoc, eK]
    ring
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 1 / (σ * ρ) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by
    rw [hμ]
    positivity
  -- the size of the box
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊σ ^ 2 * ρ ^ 2⌋₊ := ⟨_, rfl⟩
  have k1 : (k : ℝ) ≤ σ ^ 2 * ρ ^ 2 := by
    rw [hk]
    exact Nat.floor_le (by positivity)
  have k2 : σ ^ 2 * ρ ^ 2 ≤ (k : ℝ) + 1 := by
    rw [hk]
    exact (Nat.lt_floor_add_one _).le
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈Q * ρ ^ 2⌉₊ := ⟨_, rfl⟩
  have X1 : Q * ρ ^ 2 ≤ X := by
    rw [hX]
    exact Nat.le_ceil _
  obtain ⟨M, hM⟩ := one_box (c := c) (T₀ := R * ρ ^ 3) hC hab' (k + 1)
  refine ⟨X + k + M + 1, fun N hN m x z C C' T E hx hz hT0 hT hE hE' ↦ ?_⟩
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have hx' : |x| ≤ (X : ℤ) := by exact_mod_cast hx.trans X1
  have hz' : |z| ≤ (X : ℤ) := by exact_mod_cast hz.trans X1
  rw [abs_le] at hx' hz'
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Finset.Icc z (z + k) := ⟨_, rfl⟩
  have hZn : #Z = k + 1 := by
    rw [hZ, Int.card_Icc]
    omega
  have inZ : ∀ w ∈ Z, z ≤ w ∧ w ≤ z + k := fun w hw ↦ by
    rw [hZ] at hw
    exact mem_Icc.1 hw
  have hZM : ∀ w ∈ Z, -((L + 1 : ℕ) : ℤ) ≤ w - M ∧ w + M ≤ ((L + 1 : ℕ) : ℤ) := fun w hw ↦ by
    have h1 := inZ w hw
    omega
  have bZ : ∀ w ∈ Z, w ∈ boxSites (L + 1) := fun w hw ↦ by
    have h1 := hZM w hw
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have zZ : z ∈ Z := by
    rw [hZ]
    exact mem_Icc.2 ⟨le_rfl, by omega⟩
  have bx : x ∈ boxSites (L + 1) := mem_Icc.2 ⟨by omega, by omega⟩
  have hr : InRange (L + 1) (a / ρ) (b / ρ) c :=
    ⟨Nat.succ_pos L, ha.trans Sρ, hb.trans Sρ, by rwa [hd, abs_of_pos hd0], hc⟩
  have hclose' : a / ρ - b / ρ ≤ 1 / 2 := by rwa [hd]
  obtain ⟨sΦ, mΦ⟩ := mass_capAt (Nat.succ_pos L) ha hb hab' hclose' (C + K * ρ) bx
  have mZ := fun (w : ℤ) (hw : w ∈ Z) ↦ mass_tierAt_sub (N := L + 1) (r := (k : ℝ)) (z' := w)
    (Nat.succ_pos L) ha hb hab' hclose' κ0 μ0 C' (bZ z zZ) (bZ w hw) (by
      have h1 := inZ w hw
      have h2 : |w - z| ≤ (k : ℤ) := abs_le.2 ⟨by omega, by omega⟩
      exact_mod_cast h2)
  have h1 := hM L m Z x z C C' (K * ρ) T _ hr hc4 κ0 hT0 hT hZn.le ⟨z, zZ⟩ hZM bx sΦ mZ
  obtain ⟨q, hq⟩ : ∃ q, q = ∑' h, boxWeight (L + 1) (a / ρ) (b / ρ) h *
    capAt (a / ρ - b / ρ) (C + K * ρ) x h := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by
    rw [hq]
    exact tsum_nonneg fun h ↦ mul_nonneg (weight_nonneg _ _ _ h) (cap_pos _ _ _).le
  have far : ∀ w : ℤ, |(w : ℝ)| ≤ Q * ρ ^ 2 →
      Real.exp (|(w : ℝ)| * ((S / ρ) ^ 2 / 2)) ≤ A := fun w hw ↦ by
    rw [hA]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hw (by positivity)).trans (le_of_eq ?_))
    field_simp
  -- the mean over the places
  have t1 : Real.exp E * (T * (c * ((Real.tanh (a / ρ) - Real.tanh (b / ρ)) / (K * ρ) * q)) / #Z) ≤
      A₂ := by
    rw [hA₂]
    refine first_term hc hK hR A0 δ0 σ0 ρ0 (Real.exp_pos B) hT (sub_nonneg.2 (tanh_mono hab'.le))
      ((tanh_sub_le hab'.le).trans (le_of_eq hd)) (mul_nonneg (Real.exp_pos E).le q0) ?_ ?_
    · have h2 : Real.exp E * Real.exp (-((a / ρ - b / ρ) * (C + K * ρ))) ≤ Real.exp B := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [mul_add, eK]
        linarith [mul_pos δ0 hK]
      have h3 := mul_le_mul h2 (far x hx) (Real.exp_pos _).le (Real.exp_pos B).le
      have h4 : 0 ≤ 12 / (δ / ρ) := by positivity
      rw [← hq, hd] at mΦ
      rw [hd] at h3
      refine (mul_le_mul_of_nonneg_left mΦ (Real.exp_pos E).le).trans
        ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h3 h4))
      ring
    · rw [hZn]
      push_cast
      exact k2
  -- the differences
  have t2 : Real.exp E * (2 * (Real.exp (cornerRate (a / ρ) (b / ρ) * T) *
      (Real.exp (2 * (a / ρ - b / ρ) * (K * ρ)) / (2 * (K * ρ) * μ) * (12 / (a / ρ - b / ρ) *
        (Real.exp (-((a / ρ - b / ρ) * C')) * (Real.exp (|(z : ℝ)| * ((S / ρ) ^ 2 / 2)) *
          Real.exp (k * ((S / ρ + (2 * (a / ρ - b / ρ) + μ)) ^ 2 / 2)))))))) ≤ A₃ * σ * ρ := by
    have h2 : Real.exp E * Real.exp (cornerRate (a / ρ) (b / ρ) * T) *
        Real.exp (-((a / ρ - b / ρ) * C')) ≤ Real.exp B := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [eK', hA₃]
    rw [hd] at h2 ⊢
    refine second_term hK A0 δ0 σ0 ρ0 (by positivity) h2 (Real.exp_pos _) (Real.exp_pos _).le
      (far z hz) (Real.exp_pos _).le ?_ hμ
    rw [hA']
    exact Real.exp_le_exp.2 (near_exponent S0 δ0 σ0 σ1 ρ0 k1 hμ)
  rw [eK, ← hP, ← hq] at h1
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos E).le).trans ?_
  rw [mul_left_comm, mul_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add t1 t2) P0.le).trans ?_
  have h2 := mul_le_mul_of_nonneg_right σ2 ρ0.le
  linarith

end GroupApproximation.Growth.Exact
