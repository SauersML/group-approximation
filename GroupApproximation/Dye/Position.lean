import GroupApproximation.Dye.Statement

/-!
# Tiles of the `2`-adic odometer, and windows of binary digits

A tile of size `2 ^ n` is a set `{z, z + 1, ..., z + 2 ^ n - 1}` with `z` divisible by `2 ^ n`.
`pos n x` is the position of `x` in its tile and `base n x` is the first point `z` of this tile.
`win r i x` is the number that is written in the `i` binary digits of `x` from the place `r` on; it
is constant on every tile of size `2 ^ r`.
-/

open Finset

namespace NoQuantitativeDye

/-- The position of `x` in its tile of size `2 ^ n`: the residue of `x` modulo `2 ^ n`. -/
noncomputable def pos (n : ℕ) (x : ℤ_[2]) : ℕ :=
  (PadicInt.toZModPow n x).val

theorem pos_lt (n : ℕ) (x : ℤ_[2]) : pos n x < 2 ^ n :=
  ZMod.val_lt _

theorem pos_add_natCast (n : ℕ) (x : ℤ_[2]) (q : ℕ) :
    pos n (x + q) = (pos n x + q) % 2 ^ n := by
  unfold pos
  rw [map_add, map_natCast, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

theorem pos_mod {m n : ℕ} (h : m ≤ n) (x : ℤ_[2]) : pos n x % 2 ^ m = pos m x := by
  unfold pos
  rw [← PadicInt.cast_toZModPow m n h x, ← ZMod.natCast_val, ZMod.val_natCast]

theorem pos_eq_zero_iff (n : ℕ) (x : ℤ_[2]) : pos n x = 0 ↔ PadicInt.toZModPow n x = 0 :=
  ZMod.val_eq_zero _

theorem pos_zero_of_le {m n : ℕ} (h : m ≤ n) {x : ℤ_[2]} (hx : pos n x = 0) : pos m x = 0 := by
  rw [← pos_mod h x, hx, Nat.zero_mod]

theorem pos_add_of_pos_eq_zero {n : ℕ} (x : ℤ_[2]) {w : ℤ_[2]} (hw : pos n w = 0) :
    pos n (x + w) = pos n x := by
  rw [pos_eq_zero_iff] at hw
  unfold pos
  rw [map_add, hw, add_zero]

theorem pos_neg_of_pos_eq_zero {n : ℕ} {w : ℤ_[2]} (hw : pos n w = 0) : pos n (-w) = 0 := by
  rw [pos_eq_zero_iff] at hw ⊢
  rw [map_neg, hw, neg_zero]

theorem pos_two_pow_mul (n : ℕ) (z : ℤ_[2]) : pos n (2 ^ n * z) = 0 := by
  have h : ((2 ^ n : ℕ) : ZMod (2 ^ n)) = 0 := ZMod.natCast_self _
  rw [pos_eq_zero_iff, map_mul, map_pow, map_ofNat]
  push_cast at h
  rw [h, zero_mul]

theorem exists_eq_two_pow_mul {n : ℕ} {w : ℤ_[2]} (hw : pos n w = 0) :
    ∃ z : ℤ_[2], w = 2 ^ n * z := by
  rw [pos_eq_zero_iff, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hw
  obtain ⟨z, hz⟩ := hw
  exact ⟨z, by simpa only [Nat.cast_ofNat] using hz⟩

/-- The first point of the tile of size `2 ^ n` that contains `x`. -/
noncomputable def base (n : ℕ) (x : ℤ_[2]) : ℤ_[2] :=
  x - pos n x

theorem base_add_pos (n : ℕ) (x : ℤ_[2]) : base n x + pos n x = x :=
  sub_add_cancel _ _

theorem pos_base (n : ℕ) (x : ℤ_[2]) : pos n (base n x) = 0 := by
  rw [pos_eq_zero_iff]
  unfold base pos
  rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]

theorem pos_add_of_base {n : ℕ} {z : ℤ_[2]} (hz : pos n z = 0) {q : ℕ} (hq : q < 2 ^ n) :
    pos n (z + q) = q := by
  rw [pos_add_natCast, hz, zero_add, Nat.mod_eq_of_lt hq]

theorem base_add_of_base {n : ℕ} {z : ℤ_[2]} (hz : pos n z = 0) {q : ℕ} (hq : q < 2 ^ n) :
    base n (z + q) = z := by
  unfold base
  rw [pos_add_of_base hz hq, add_sub_cancel_right]

theorem base_add_of_pos_eq_zero {n : ℕ} (x : ℤ_[2]) {w : ℤ_[2]} (hw : pos n w = 0) :
    base n (x + w) = base n x + w := by
  unfold base
  rw [pos_add_of_pos_eq_zero x hw]
  ring

/-- A small tile lies in the large tile that contains one of its points. -/
theorem exists_base_add {m n : ℕ} (h : m ≤ n) (x : ℤ_[2]) {q : ℕ} (hq : q < 2 ^ m) :
    ∃ q' < 2 ^ n, base m x + q = base n x + (q' : ℕ) := by
  refine ⟨pos n (base m x + q), pos_lt _ _, ?_⟩
  have h1 : base n (base m x + q) = base n x := by
    obtain ⟨c, hc⟩ : ∃ c, pos n x = 2 ^ m * c + pos m x :=
      ⟨pos n x / 2 ^ m, by rw [← pos_mod h x, Nat.div_add_mod]⟩
    obtain ⟨d, hd⟩ : ∃ d : ℕ, 2 ^ n = 2 ^ m * d := pow_dvd_pow 2 h
    have hlt := pos_lt n x
    have hcd : c < d := by
      have : 2 ^ m * c < 2 ^ m * d := by omega
      exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
    have hle : 2 ^ m * c + q < 2 ^ n := by
      have : 2 ^ m * (c + 1) ≤ 2 ^ m * d := Nat.mul_le_mul_left _ hcd
      rw [mul_add, mul_one] at this
      omega
    have h2 : base m x + q = base n x + (2 ^ m * c + q : ℕ) := by
      unfold base
      rw [hc]
      push_cast
      ring
    rw [h2, base_add_of_base (pos_base n x) hle]
  rw [← h1, base_add_pos]

/-! ## Carrying -/

/-- If `x` is not the last point of a small tile, it is not the last point of a large one. -/
theorem not_last_of_le {m n : ℕ} (h : m ≤ n) {x : ℤ_[2]} (hx : pos m x + 1 < 2 ^ m) :
    pos n x + 1 < 2 ^ n := by
  by_contra hcon
  have h1 : pos n x + 1 = 2 ^ n := le_antisymm (pos_lt n x) (not_lt.1 hcon)
  have h2 : pos n (x + (1 : ℕ)) = 0 := by rw [pos_add_natCast, h1, Nat.mod_self]
  have h3 : pos m (x + (1 : ℕ)) = pos m x + 1 := by
    rw [pos_add_natCast, Nat.mod_eq_of_lt hx]
  rw [pos_zero_of_le h h2] at h3
  omega

/-- The room up to the end of the tile grows with the tile. -/
theorem pos_add_lt_of_le {m n : ℕ} (h : m ≤ n) {x : ℤ_[2]} {q : ℕ} (hx : pos m x + q < 2 ^ m) :
    pos n x + q < 2 ^ n := by
  induction q with
  | zero => exact pos_lt n x
  | succ q ih =>
    have h1 : pos n x + q < 2 ^ n := ih (by omega)
    have h2 : pos m (x + q) = pos m x + q := by
      rw [pos_add_natCast, Nat.mod_eq_of_lt (by omega)]
    have h3 : pos n (x + q) = pos n x + q := by rw [pos_add_natCast, Nat.mod_eq_of_lt h1]
    have h4 := not_last_of_le h (x := x + q) (by omega)
    omega

/-! ## Windows -/

/-- The number written in the `i` binary digits of `x` from the place `r` on. -/
noncomputable def win (r i : ℕ) (x : ℤ_[2]) : ℕ :=
  pos (r + i) x / 2 ^ r

theorem win_lt (r i : ℕ) (x : ℤ_[2]) : win r i x < 2 ^ i := by
  refine Nat.div_lt_of_lt_mul ?_
  rw [← pow_add]
  exact pos_lt _ _

/-- A window does not change along a tile of size `2 ^ r`. -/
theorem win_add {r i : ℕ} {x : ℤ_[2]} {q : ℕ} (h : pos r x + q < 2 ^ r) :
    win r i (x + q) = win r i x := by
  unfold win
  have h1 := pos_add_lt_of_le (Nat.le_add_right r i) h
  rw [pos_add_natCast, Nat.mod_eq_of_lt h1]
  have h2 : 2 ^ r * (pos (r + i) x / 2 ^ r) + pos r x = pos (r + i) x := by
    rw [← pos_mod (Nat.le_add_right r i) x, Nat.div_add_mod]
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [mul_comm]
    omega
  · rw [add_mul, one_mul, mul_comm]
    omega

/-- The window as a function of the position in a tile. -/
theorem win_add_of_base {b r i : ℕ} (h : r + i ≤ b) {z : ℤ_[2]} (hz : pos b z = 0) (q : ℕ) :
    win r i (z + q) = q / 2 ^ r % 2 ^ i := by
  unfold win
  rw [pos_add_natCast, pos_zero_of_le h hz, zero_add, pow_add, Nat.mod_mul_right_div_self]

/-! ## Counting -/

theorem card_filter_div_eq {r i l : ℕ} (hl : l < 2 ^ i) :
    #{q ∈ range (2 ^ (r + i)) | q / 2 ^ r = l} = 2 ^ r := by
  have h : {q ∈ range (2 ^ (r + i)) | q / 2 ^ r = l} = Ico (2 ^ r * l) (2 ^ r * l + 2 ^ r) := by
    ext q
    have hp : 0 < 2 ^ r := Nat.two_pow_pos r
    have h1 : 2 ^ r * (l + 1) ≤ 2 ^ r * 2 ^ i := Nat.mul_le_mul_left _ hl
    rw [mul_add, mul_one, ← pow_add] at h1
    rw [mem_filter, mem_range, mem_Ico, Nat.div_eq_iff hp, mul_comm l]
    omega
  rw [h, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Along one full period every value of the window occurs equally often. -/
theorem card_filter_win_eq {r i l : ℕ} (hl : l < 2 ^ i) (x : ℤ_[2]) :
    #{q ∈ range (2 ^ (r + i)) | win r i (x + (q : ℕ)) = l} = 2 ^ r := by
  have h1 : ∀ q : ℕ, win r i (x + q) = (pos (r + i) x + q) % 2 ^ (r + i) / 2 ^ r := fun q ↦ by
    unfold win
    rw [pos_add_natCast]
  refine Eq.trans ?_ (card_filter_div_eq hl (r := r))
  refine card_bij (fun q _ ↦ (pos (r + i) x + q) % 2 ^ (r + i)) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_range] at hq ⊢
    exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _), by rw [← h1, hq.2]⟩
  · intro q hq q' hq' h
    simp only [mem_filter, mem_range] at hq hq'
    have h2 : q ≡ q' [MOD 2 ^ (r + i)] := Nat.ModEq.add_left_cancel' (pos (r + i) x) h
    exact Nat.ModEq.eq_of_lt_of_lt h2 hq.1 hq'.1
  · intro p hp
    simp only [mem_filter, mem_range] at hp
    have hx := pos_lt (r + i) x
    have hmod : (pos (r + i) x + (p + (2 ^ (r + i) - pos (r + i) x)) % 2 ^ (r + i)) %
        2 ^ (r + i) = p := by
      rw [Nat.add_mod_mod]
      have : pos (r + i) x + (p + (2 ^ (r + i) - pos (r + i) x)) = p + 2 ^ (r + i) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hp.1]
    refine ⟨(p + (2 ^ (r + i) - pos (r + i) x)) % 2 ^ (r + i), ?_, hmod⟩
    simp only [mem_filter, mem_range]
    exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _), by rw [h1, hmod, hp.2]⟩

/-! ## Topology -/

theorem dist_le_of_pos_eq {n : ℕ} {x y : ℤ_[2]} (h : pos n x = pos n y) :
    dist x y ≤ (2 : ℝ) ^ (-n : ℤ) := by
  have h1 : PadicInt.toZModPow n (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact ZMod.val_injective _ h
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow] at h1
  have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow (x - y) n).2 h1
  rw [dist_eq_norm]
  exact_mod_cast h2

theorem isOpen_pos_eq (n p : ℕ) : IsOpen {x : ℤ_[2] | pos n x = p} := by
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨(2 : ℝ) ^ (-n + 1 : ℤ), by positivity, fun y hy ↦ ?_⟩
  rw [Set.mem_setOf_eq] at hx ⊢
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h2 : ‖y - x‖ ≤ ((2 : ℕ) : ℝ) ^ (-n : ℤ) :=
    (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one (y - x) (-n)).2 (by exact_mod_cast hy)
  have h3 := (PadicInt.norm_le_pow_iff_mem_span_pow (y - x) n).1 h2
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at h3
  rw [← hx]
  unfold pos
  rw [h3]

theorem continuous_pos (n : ℕ) : Continuous (pos n) :=
  continuous_discrete_rng.2 fun p ↦ isOpen_pos_eq n p

theorem continuous_win (r i : ℕ) : Continuous (win r i) :=
  (continuous_of_discreteTopology (f := fun p : ℕ ↦ p / 2 ^ r)).comp (continuous_pos (r + i))

theorem measurable_pos (n : ℕ) : Measurable (pos n) :=
  (continuous_pos n).measurable

theorem measurable_win (r i : ℕ) : Measurable (win r i) :=
  (continuous_win r i).measurable

theorem measurable_base (n : ℕ) : Measurable (base n) := by
  have h : Continuous (base n) :=
    continuous_id.sub ((continuous_of_discreteTopology (f := fun p : ℕ ↦ (p : ℤ_[2]))).comp
      (continuous_pos n))
  exact h.measurable

end NoQuantitativeDye
