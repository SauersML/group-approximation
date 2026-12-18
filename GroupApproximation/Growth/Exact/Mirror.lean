import GroupApproximation.Growth.Exact.RampScale
import GroupApproximation.Growth.Frame.Tidy

/-!
# Two ramps upside down

`rampsSmall_of_lt` is for slopes `b < a`.  If all heights change their sign, the slopes `a < b`
become `-a > -b`, minima become maxima, and the process with the rates `1 + c`, `c` becomes the one
with the rates `c`, `1 + c`, which is the first one seen backwards in time.

* `turned N h`: the front `h` upside down in the box, and alternating outside.
* `sum_turned`: the weight for the slopes `a`, `b` becomes the weight for `-a`, `-b`.
* `semi_turned`: the mean after a time, for a function of the heights in the box.  Both processes
  are seen through the same map `oneRing` on functions of the heights.
* `loss_turned`: so the loss of two ramps for the slopes `a`, `b` is the loss of the two turned
  ramps for `-a`, `-b`, with the times exchanged and a factor.  For `a < b` all sums converge
  absolutely.
* `rampsSmall`: the loss of two ramps is small for all slopes `a ≠ b`.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Exact

open Corner Rings Variance

variable {N m : ℕ} {a b c p q l r t : ℝ} {τ : Front → ℤ → ℤ} {u : (ℤ → ℤ) → ℝ} {h : Front}

/-! ### Fronts upside down -/

theorem hasSum_of_eq {ι : Type*} {f g : ι → ℝ} {s : ℝ} (h : ∀ x, f x = g x) (hg : HasSum g s) :
    HasSum f s := by
  rw [funext h]
  exact hg

/-- The front upside down in the box, and alternating outside. -/
def turned (N : ℕ) (h : Front) : Front :=
  ⟨fun x ↦ if x < -(N : ℤ) then -h (-N) + (Front.zigzag x - Front.zigzag (-N))
      else if (N : ℤ) < x then -h N + (Front.zigzag x - Front.zigzag N) else -h x, by
    constructor
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega), Int.even_iff]
      have h1 := Int.even_iff.1 h.2.1
      omega
    · intro x
      have h1 := h.step x
      have e1 : x + 1 = -(N : ℤ) → h (x + 1) = h (-N) := fun e ↦ by rw [e]
      have e2 : x = N → h x = h N := fun e ↦ by rw [e]
      dsimp only
      simp only [Front.zigzag_eq]
      split_ifs <;> omega⟩

theorem turned_def (N : ℕ) (h : Front) (x : ℤ) : turned N h x =
    if x < -(N : ℤ) then -h (-N) + (Front.zigzag x - Front.zigzag (-N))
      else if (N : ℤ) < x then -h N + (Front.zigzag x - Front.zigzag N) else -h x :=
  rfl

theorem turned_apply {x : ℤ} (h1 : -(N : ℤ) ≤ x) (h2 : x ≤ N) : turned N h x = -h x := by
  rw [turned_def, if_neg (by omega), if_neg (by omega)]

theorem tidy_turned (N : ℕ) (h : Front) : Tidy N (turned N h) := by
  intro x hx
  have e1 : x + 1 = -(N : ℤ) → h (x + 1) = h (-N) := fun e ↦ by rw [e]
  have e2 : x = N → h x = h N := fun e ↦ by rw [e]
  rw [turned_def, turned_def]
  simp only [Front.zigzag_eq, Int.even_iff]
  split_ifs <;> omega

theorem turned_turned (ht : Tidy N h) : turned N (turned N h) = h :=
  (tidy_turned N _).ext ht fun x h1 h2 ↦ by
    rw [turned_apply h1 h2, turned_apply h1 h2, neg_neg]

theorem boxWeight_turned (a b : ℝ) (ht : Tidy N h) :
    boxWeight N a b (turned N h) = boxWeight N (-a) (-b) h := by
  have e : b * ((-h N : ℤ) : ℝ) - a * ((-h (-N) : ℤ) : ℝ) = -b * h N - -a * h (-N) := by
    push_cast
    ring
  have h1 : turned N h N = -h N := turned_apply (by omega) le_rfl
  have h2 : turned N h (-N) = -h (-N) := turned_apply le_rfl (by omega)
  unfold boxWeight
  rw [if_pos (tidy_turned N h), if_pos ht, h1, h2, e, Real.cosh_neg, Real.cosh_neg]

open Classical in
/-- `turned` on the tidy fronts, and nothing on the others. -/
noncomputable def flipped (N : ℕ) (h : Front) : Front :=
  if Tidy N h then turned N h else h

theorem flipped_tidy (ht : Tidy N h) : flipped N h = turned N h :=
  if_pos ht

theorem flipped_not (ht : ¬ Tidy N h) : flipped N h = h :=
  if_neg ht

theorem flipped_flipped (N : ℕ) (h : Front) : flipped N (flipped N h) = h := by
  by_cases ht : Tidy N h
  · rw [flipped_tidy ht, flipped_tidy (tidy_turned N h), turned_turned ht]
  · rw [flipped_not ht, flipped_not ht]

/-- `flipped` as a permutation of the fronts. -/
noncomputable def flipPerm (N : ℕ) : Equiv.Perm Front :=
  Function.Involutive.toPerm (flipped N) (flipped_flipped N)

theorem weight_flipPerm (f : Front → ℝ) (h : Front) :
    boxWeight N a b (flipPerm N h) * f (flipPerm N h) =
      boxWeight N (-a) (-b) h * f (turned N h) := by
  have e : flipPerm N h = flipped N h := rfl
  rw [e]
  by_cases ht : Tidy N h
  · rw [flipped_tidy ht, boxWeight_turned a b ht]
  · rw [flipped_not ht, Front.boxWeight_of_not_tidy ht, Front.boxWeight_of_not_tidy ht, zero_mul,
      zero_mul]

/-- **The sum over all fronts, upside down.** -/
theorem sum_turned (f : Front → ℝ) : ∑' h, boxWeight N a b h * f h =
    ∑' h, boxWeight N (-a) (-b) h * f (turned N h) :=
  ((flipPerm N).tsum_eq fun h ↦ boxWeight N a b h * f h).symm.trans
    (tsum_congr fun h ↦ weight_flipPerm f h)

theorem summable_turned {f : Front → ℝ}
    (hf : Summable fun h ↦ boxWeight N (-a) (-b) h * f (turned N h)) :
    Summable fun h ↦ boxWeight N a b h * f h :=
  (flipPerm N).summable_iff.1 (hf.congr fun h ↦ (weight_flipPerm f h).symm)

/-! ### Both processes through one map -/

/-- One ring of the process, as a map on functions of the heights. -/
noncomputable def oneRing (N : ℕ) (c l r : ℝ) (u : (ℤ → ℤ) → ℝ) (g : ℤ → ℤ) : ℝ :=
  ∑ y : Inner N, turn c (y : ℤ) u g + (edge c l (-N) 1 u g + edge c r N (-1) u g)

theorem inside_oneRing (hN : 1 ≤ N) (hI : Inside N u) : Inside N (oneRing N c l r u) := by
  have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
  intro g g' hg
  have k4 : ∑ y : Inner N, turn c (y : ℤ) u g = ∑ y : Inner N, turn c (y : ℤ) u g' :=
    sum_congr rfl fun y _ ↦ hI.turn (mem_Ioo.1 y.2).1 (mem_Ioo.1 y.2).2 g g' hg
  have k5 : edge c l (-N) 1 u g = edge c l (-N) 1 u g' :=
    hI.edge hN' (Or.inl ⟨rfl, rfl⟩) g g' hg
  have k6 : edge c r N (-1) u g = edge c r N (-1) u g' :=
    hI.edge hN' (Or.inr ⟨rfl, rfl⟩) g g' hg
  unfold oneRing
  rw [k4, k5, k6]

theorem once_view (hτ : View N a b c p q l r τ) (hI : Inside N u) (h : Front) :
    (boxRule N m a b p q 0).once (fun g ↦ u (τ g)) h = oneRing N c l r u (τ h) := by
  have k1 : ∑ y : Inner N, turn c (y : ℤ) u (τ h) =
      ∑ y : Inner N, (p * u (τ (h.up y)) + q * u (τ (h.down y))) :=
    sum_congr rfl fun y _ ↦ (hτ.inner u y h).symm
  unfold oneRing
  rw [once_box, k1, hτ.left hI h, hτ.right hI h]

theorem pow_view (hN : 1 ≤ N) (hτ : View N a b c p q l r τ) (hI : Inside N u) (n : ℕ) :
    Inside N ((oneRing N c l r)^[n] u) ∧
      ((boxRule N m a b p q 0).once ^ n) (fun g ↦ u (τ g)) =
        fun h ↦ (oneRing N c l r)^[n] u (τ h) := by
  induction n with
  | zero =>
    have e : ((boxRule N m a b p q 0).once ^ 0) (fun g ↦ u (τ g)) = fun g ↦ u (τ g) := by
      rw [pow_zero, Module.End.one_apply]
    exact ⟨hI, e⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    rw [Function.iterate_succ_apply', pow_succ', Module.End.mul_apply, i2]
    exact ⟨inside_oneRing hN i1, funext fun h ↦ once_view hτ i1 h⟩

theorem oneRing_one (N : ℕ) (c l r : ℝ) (g g' : ℤ → ℤ) :
    oneRing N c l r (fun _ ↦ 1) g = oneRing N c l r (fun _ ↦ 1) g' := by
  unfold oneRing turn edge
  rfl

theorem total_view (hτ : View N a b c p q l r τ) (h : Front) :
    (boxRule N m a b p q 0).total = oneRing N c l r (fun _ ↦ 1) (τ h) := by
  rw [← once_view (m := m) (u := fun _ ↦ 1) hτ (fun _ _ _ ↦ rfl) h, Rings.once_apply]
  unfold Rings.total
  exact sum_congr rfl fun i _ ↦ (mul_one _).symm

/-- **The mean after a time, upside down.** -/
theorem semi_turned (hN : 1 ≤ N) (hI : Inside N u)
    (t1 : (boxRule N m a b (1 + c) c 0).Tame fun h ↦ u h.1)
    (t2 : (boxRule N m (-a) (-b) c (1 + c) 0).Tame fun h ↦ u fun s ↦ -h s) (h : Front) :
    (boxRule N m a b (1 + c) c 0).semi t (fun h ↦ u h.1) (turned N h) =
      (boxRule N m (-a) (-b) c (1 + c) 0).semi t (fun h ↦ u fun s ↦ -h s) h := by
  have v1 := view_same N a b c
  have v2 : View N (-a) (-b) c c (1 + c) (stepUp (-a)) (stepUp b) fun h s ↦ -h s := by
    have v := view_opp N (-a) (-b) c
    rwa [neg_neg] at v
  have e1 : (boxRule N m a b (1 + c) c 0).total = (boxRule N m (-a) (-b) c (1 + c) 0).total :=
    (total_view v1 (turned N h)).trans ((oneRing_one N c _ _ _ _).trans (total_view v2 h).symm)
  refine (Rings.hasSum_semi_once t1 t (turned N h)).unique (hasSum_of_eq (fun n ↦ ?_)
    (Rings.hasSum_semi_once t2 t h))
  obtain ⟨i1, p1⟩ := pow_view (m := m) hN v1 hI n
  have p2 := (pow_view (m := m) hN v2 hI n).2
  have e2 : ((boxRule N m a b (1 + c) c 0).once ^ n) (fun h ↦ u h.1) (turned N h) =
      (oneRing N c (stepUp (-a)) (stepUp b))^[n] u (turned N h).1 := congrFun p1 (turned N h)
  have e3 : ((boxRule N m (-a) (-b) c (1 + c) 0).once ^ n) (fun h ↦ u fun s ↦ -h s) h =
      (oneRing N c (stepUp (-a)) (stepUp b))^[n] u fun s ↦ -h s := congrFun p2 h
  have e4 : (oneRing N c (stepUp (-a)) (stepUp b))^[n] u (turned N h).1 =
      (oneRing N c (stepUp (-a)) (stepUp b))^[n] u fun s ↦ -h s :=
    i1 _ _ fun s h1 h2 ↦ turned_apply h1 h2
  rw [e1, e2, e3, e4]

/-! ### The loss of two ramps -/

theorem cornerRate_neg (a b : ℝ) : cornerRate (-a) (-b) = -cornerRate a b := by
  unfold cornerRate
  rw [Real.tanh_neg, Real.tanh_neg]
  ring

/-- For `b < a` a ramp has a finite sum. -/
theorem summable_tierAt {κ : ℝ} (hr : InRange N a b c) (hab : b < a) (hκ : 0 < κ) (C : ℝ) {x : ℤ}
    (hx : x ∈ boxSites N) : Summable fun h ↦ boxWeight N a b h * |tierAt κ C x h| := by
  have hd : 0 < a - b := sub_pos.2 hab
  have h1 := (mass_capAt hr.size hr.left hr.right hab ((le_abs_self _).trans hr.close) (C + κ)
    hx).1
  refine Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (weight_nonneg N a b h) (abs_nonneg _))
    (fun h ↦ ?_) (h1.mul_left (Real.exp (4 * (a - b) * κ)))
  have h2 : |tierAt κ C x h| ≤ Real.exp (4 * (a - b) * κ) * |capAt (a - b) (C + κ) x h| := by
    unfold tierAt capAt
    rw [abs_of_nonneg (tier_nonneg hκ _ _), abs_of_pos (cap_pos _ _ _)]
    exact tier_le_cap hκ hd.le C _
  refine (mul_le_mul_of_nonneg_left h2 (weight_nonneg N a b h)).trans (le_of_eq ?_)
  ring

/-- **The loss of two ramps, upside down.** -/
theorem loss_turned {κ C C' T : ℝ} {x z : ℤ} (hr : InRange N a b c) (hab : a < b) (hκ : 0 < κ)
    (hT : 0 ≤ T) (hx : x ∈ boxSites N) (hz : z ∈ boxSites N) :
    loss N m a b c T (tierAt κ C x) (tierAt κ C' z) = Real.exp (cornerRate a b * T) *
      loss N m (-a) (-b) c T (tierAt κ (-C') z) (tierAt κ (-C) x) := by
  have hN : 1 ≤ N := hr.size
  have hr' : InRange N (-a) (-b) c := ⟨hr.size, by rw [abs_neg]; exact hr.left,
    by rw [abs_neg]; exact hr.right, by
      have e : -a - -b = -(a - b) := by ring
      rw [e, abs_neg]
      exact hr.close, hr.rate⟩
  obtain ⟨R₁, h₁⟩ : ∃ R₁, R₁ = tierAt κ (-C) x := ⟨_, rfl⟩
  obtain ⟨R₂, h₂⟩ : ∃ R₂, R₂ = tierAt κ (-C') z := ⟨_, rfl⟩
  have g₁ : Goes R₁ := by
    rw [h₁]
    exact goes_tierAt hκ _ _
  have g₂ : Goes R₂ := by
    rw [h₂]
    exact goes_tierAt hκ _ _
  have s₂ : Summable fun h ↦ boxWeight N (-a) (-b) h * |R₂ h| := by
    rw [h₂]
    exact summable_tierAt hr' (neg_lt_neg hab) hκ _ hz
  -- a turned ramp
  have turnTier : ∀ (D : ℝ) (v : ℤ), tier κ D ((-v : ℤ) : ℝ) = 1 + -1 * tier κ (-D) (v : ℝ) := by
    intro D v
    rw [← one_sub_tier_neg hκ D (v : ℝ)]
    push_cast
    ring
  have zI := mem_Icc.1 hz
  have xI := mem_Icc.1 hx
  -- the means after the time
  have means : ∀ q : ℝ, 0 ≤ q → ∀ h : Front,
      (grow N m a b q 0).semi T (tierAt κ C' z) (turned N h) =
        1 + -1 * (growBack N m (-a) (-b) q 0).semi T R₂ h := by
    intro q _ h
    have hI : Inside N fun g : ℤ → ℤ ↦ tier κ C' (g z) := fun g g' hg ↦
      congrArg (fun v : ℤ ↦ tier κ C' v) (hg z zI.1 zI.2)
    have e : (fun g : Front ↦ tier κ C' ((-g z : ℤ) : ℝ)) = fun g ↦ 1 + -1 * R₂ g :=
      funext fun g ↦ by
        rw [turnTier, h₂]
        rfl
    have t2 : (boxRule N m (-a) (-b) q (1 + q) 0).Tame fun g : Front ↦
        tier κ C' ((-g z : ℤ) : ℝ) := by
      rw [e]
      exact g₂.tame.affine 1 (-1)
    have h3 := semi_turned (m := m) (a := a) (b := b) (c := q) (t := T) hN hI
      (goes_tierAt hκ C' z).tame t2 h
    have h4 : (boxRule N m (-a) (-b) q (1 + q) 0).semi T (fun g : Front ↦
        tier κ C' ((-g z : ℤ) : ℝ)) h = 1 + -1 * (growBack N m (-a) (-b) q 0).semi T R₂ h := by
      rw [e]
      exact semi_affine g₂.tame 1 (-1) T h
    exact h3.trans h4
  -- the sums
  have row : ∀ q : ℝ, 0 ≤ q → ∃ P : ℝ,
      HasSum (fun h ↦ boxWeight N (-a) (-b) h * (growBack N m (-a) (-b) q 0).semi T R₂ h)
        (Real.exp (cornerRate a b * T) * ∑' h, boxWeight N (-a) (-b) h * R₂ h) ∧
      HasSum (fun h ↦ boxWeight N (-a) (-b) h *
        (R₁ h * (growBack N m (-a) (-b) q 0).semi T R₂ h)) (Real.exp (cornerRate a b * T) * P) ∧
      HasSum (fun h ↦ boxWeight N (-a) (-b) h *
        (R₂ h * (grow N m (-a) (-b) q 0).semi T R₁ h)) P := by
    intro q hq
    have hq' : 0 ≤ 1 + q := by linarith
    have e0 : (q - (1 + q)) * cornerRate (-a) (-b) * T = cornerRate a b * T := by
      rw [cornerRate_neg]
      ring
    have a1 := adjointRule N m (-a) (-b) q (1 + q) 0 T 1 R₁ R₂ hr.size hq hq' le_rfl hT g₁.abs_le
      s₂
    have v1 := sum_boxWeight_semi (N := N) (m := m) (a := -a) (b := -b) (p := q) (q := 1 + q)
      (k := 0) hr.size hq hq' le_rfl hT s₂
    rw [e0] at a1 v1
    have b2 : Goes ((growBack N m (-a) (-b) q 0).semi T R₂) := g₂.growBack hq hT
    have s1 : Summable fun h ↦ boxWeight N (-a) (-b) h *
        (growBack N m (-a) (-b) q 0).semi T R₂ h :=
      a1.1.congr fun h ↦ by rw [abs_of_nonneg (b2.nonneg h)]
    have s3 := summable_mul (g₁.grow (N := N) (m := m) (a := -a) (b := -b) hq hT).abs_le s₂
    refine ⟨∑' h, boxWeight N (-a) (-b) h * ((grow N m (-a) (-b) q 0).semi T R₁ h * R₂ h),
      ?_, ?_, ?_⟩
    · rw [← v1]
      exact s1.hasSum
    · rw [← a1.2]
      exact (summable_mul g₁.abs_le a1.1).hasSum
    · refine hasSum_of_eq (fun h ↦ ?_) s3.hasSum
      rw [mul_comm (R₂ h)]
  obtain ⟨P₀, a₀, b₀, c₀⟩ := row 0 le_rfl
  obtain ⟨P, a₁, b₁, c₁⟩ := row c hr.rate
  rw [← h₁, ← h₂]
  have left : loss N m a b c T (tierAt κ C x) (tierAt κ C' z) =
      Real.exp (cornerRate a b * T) * P₀ - Real.exp (cornerRate a b * T) * P := by
    unfold loss
    rw [sum_turned]
    have h3 := ((a₁.sub a₀).add (b₀.sub b₁)).tsum_eq
    rw [sub_self, zero_add] at h3
    rw [← h3]
    refine tsum_congr fun h ↦ ?_
    have e1 : tierAt κ C x (turned N h) = 1 + -1 * R₁ h := by
      unfold tierAt
      rw [turned_apply xI.1 xI.2, turnTier, h₁]
      rfl
    unfold lead
    rw [e1, means 0 le_rfl, means c hr.rate]
    ring
  have right : loss N m (-a) (-b) c T R₂ R₁ = P₀ - P := by
    unfold loss
    rw [← (c₀.sub c₁).tsum_eq]
    refine tsum_congr fun h ↦ ?_
    unfold lead
    ring
  rw [left, right]
  ring

/-! ### The result -/

/-- See the head of the file. -/
theorem rampsSmall_of_gt (hC : Converges) {a b : ℝ} (hab : a < b) : RampsSmall a b := by
  intro K Q R B ε hK hQ hR hε
  obtain ⟨ρ₁, h1, h2⟩ := rampsSmall_of_lt hC (neg_lt_neg hab) hK hQ hR (B := B) hε
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  have d0 := abs_nonneg (a - b)
  refine ⟨ρ₁ + |a| + |b| + 2 * |a - b|, by linarith, fun c hc ρ hρ' ↦ ?_⟩
  have hρ : ρ₁ + |a| + |b| + 2 * |a - b| ≤ ρ :=
    (le_mul_of_one_le_right (by linarith) (by linarith)).trans hρ'
  have ρ0 : 0 < ρ := by linarith
  obtain ⟨N₀, h3⟩ := h2 c hc ρ
    ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hρ')
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈Q * ρ ^ 2⌉₊ := ⟨_, rfl⟩
  have X1 : Q * ρ ^ 2 ≤ X := by
    rw [hX]
    exact Nat.le_ceil _
  refine ⟨N₀ + X + 1, fun N hN m x z C C' T E hx hz hT0 hT hE hE' ↦ ?_⟩
  have hx' : |x| ≤ (X : ℤ) := by exact_mod_cast hx.trans X1
  have hz' : |z| ≤ (X : ℤ) := by exact_mod_cast hz.trans X1
  rw [abs_le] at hx' hz'
  have hr : InRange N (a / ρ) (b / ρ) c := by
    refine ⟨by omega, ?_, ?_, ?_, hc⟩
    · rw [abs_div, abs_of_pos ρ0]
      exact div_le_one_of_le₀ (by linarith) ρ0.le
    · rw [abs_div, abs_of_pos ρ0]
      exact div_le_one_of_le₀ (by linarith) ρ0.le
    · rw [← sub_div, abs_div, abs_of_pos ρ0, div_le_iff₀ ρ0]
      linarith
  have h4 := h3 N (by omega) m z x (-C') (-C) T (E + cornerRate (a / ρ) (b / ρ) * T) hz hx hT0 hT
  rw [neg_div, neg_div, cornerRate_neg] at h4
  have h5 := h4 (by linarith) (by linarith)
  rw [loss_turned hr (div_lt_div_of_pos_right hab ρ0) (mul_pos hK ρ0) hT0
    (mem_Icc.2 ⟨by omega, by omega⟩) (mem_Icc.2 ⟨by omega, by omega⟩), ← mul_assoc,
    ← Real.exp_add]
  exact h5

/-- **The loss of two ramps is small against the scale**, for all slopes `a ≠ b`. -/
theorem rampsSmall (hC : Converges) {a b : ℝ} (hab : a ≠ b) : RampsSmall a b := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact rampsSmall_of_gt hC h
  · exact rampsSmall_of_lt hC h

end GroupApproximation.Growth.Exact
