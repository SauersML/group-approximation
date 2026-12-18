import GroupApproximation.Growth.Exact.BoxWindow
import GroupApproximation.Growth.Exact.Kink
import GroupApproximation.Growth.Exact.Taper
import GroupApproximation.Growth.Exact.ValleyBox

/-!
# The influence of one site on the heights at many sites

`heightMean N m a b s z h` is the mean height at the site `z` of the box of size `N`, after the time
`s`, for the exclusion process with minima rising at rate one and no falls, and the start `h`.

A rise at the site `y` of the start changes it by at most `2`.  Summed over all sites `z` the mean
change is still at most `2`, plus `ε` for each site (`sum_meanSwing_le`), if `y` is low, the other
steps of the start are independent with the slope `tanh a` on the left of `y` and `tanh b ≤ tanh a`
on the right, and the sites `z` are not too close to the ends of the box.  The reason: from far away
the box is not seen, so the mean change depends on `z - y` only, and moving the kink instead of the
site gives a telescoping sum (`sum_influence_le`).

With Harris' inequality at each site (`push_le`) this gives `sum_push_le`: for increasing and
`Arched` functions `U`, the pushes of all sites on the heights at the sites in `Z`, taken together,
are at most the jump of the slope times the sum of `U` over all fronts with the weight of the box,
times `1 + #Z * ε / 2`.  The number `ε` can be as small as one likes if the sites are far enough
from the ends.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Exact

open Corner Rings Variance

/-! ### A window anywhere in the box -/

section View

variable {M N : ℕ} {c : ℝ} {z : ℤ}

/-- An inner site of a window around `z` is an inner site of the box. -/
def widenAt (h1 : -(N : ℤ) ≤ z - M) (h2 : z + M ≤ N) (j : Inner M) : Inner N :=
  ⟨z + j, by
    have h3 := mem_Ioo.1 j.2
    exact mem_Ioo.2 ⟨by omega, by omega⟩⟩

/-- The clocks of the box near the site `z`. -/
def clockAt (h1 : -(N : ℤ) ≤ z - M) (h2 : z + M ≤ N) (m : ℕ) : Inner M ⊕ Inner M → BoxClock N m :=
  Sum.elim (fun j ↦ Sum.inl (Sum.inl (widenAt h1 h2 j))) fun j ↦
    Sum.inl (Sum.inr (widenAt h1 h2 j))

/-- **The box shows a window around each site** that is not too close to an end. -/
theorem shows_box_at (hc : 0 ≤ c) (h1 : -(N : ℤ) ≤ z - M) (h2 : z + M ≤ N) (m : ℕ) (a b : ℝ) :
    Shows (boxRule N m a b (1 + c) c 0) (fun (g : Front) y ↦ g (z + y)) (fun _ ↦ True) c M
      (clockAt h1 h2 m) where
  nonneg := boxRule_nonneg (by linarith) hc le_rfl
  inj := by
    have key : ∀ i j : Inner M, widenAt h1 h2 i = widenAt h1 h2 j → i = j := by
      intro i j e
      have e1 : z + (i : ℤ) = z + (j : ℤ) := congrArg Subtype.val e
      exact Subtype.ext (add_left_cancel e1)
    rintro (i | i) (j | j) e
    · exact congrArg Sum.inl (key i j (Sum.inl.inj (Sum.inl.inj e)))
    · exact absurd (Sum.inl.inj e) Sum.inl_ne_inr
    · exact absurd (Sum.inl.inj e) Sum.inr_ne_inl
    · exact congrArg Sum.inr (key i j (Sum.inr.inj (Sum.inl.inj e)))
  rate := by
    rintro (j | j)
    · rfl
    · rfl
  near := by
    have e1 : ∀ j : ℤ, z + j - 1 = z + (j - 1) := fun j ↦ by ring
    have e2 : ∀ j : ℤ, z + j + 1 = z + (j + 1) := fun j ↦ by ring
    rintro (j | j) g y _ _
    · change (g.up (z + (j : ℤ))).1 (z + y) = lift (j : ℤ) (fun y ↦ g.1 (z + y)) y
      rw [← lift_front g (z + (j : ℤ))]
      by_cases h : y = j
      · rw [h]
        exact lift_congr rfl (congrArg g.1 (e1 j)) (congrArg g.1 (e2 j))
      · exact (lift_ne (fun h3 ↦ h (by omega)) g.1).trans
          (lift_ne h fun y ↦ g.1 (z + y)).symm
    · change (g.down (z + (j : ℤ))).1 (z + y) = drop (j : ℤ) (fun y ↦ g.1 (z + y)) y
      rw [← drop_front g (z + (j : ℤ))]
      by_cases h : y = j
      · rw [h]
        exact drop_congr rfl (congrArg g.1 (e1 j)) (congrArg g.1 (e2 j))
      · exact (drop_ne (fun h3 ↦ h (by omega)) g.1).trans
          (drop_ne h fun y ↦ g.1 (z + y)).symm
  far := by
    rintro ((x | x) | (s | s) | w) hi
    · refine Or.inr fun g y h3 h4 ↦ ?_
      have e : z + y ≠ (x : ℤ) := fun e ↦ hi ⟨Sum.inl ⟨y, mem_Ioo.2 ⟨h3, h4⟩⟩, by
        have e1 : widenAt h1 h2 ⟨y, mem_Ioo.2 ⟨h3, h4⟩⟩ = x := Subtype.ext e
        change (Sum.inl (Sum.inl (widenAt h1 h2 ⟨y, mem_Ioo.2 ⟨h3, h4⟩⟩)) : BoxClock N m) = _
        rw [e1]⟩
      change (g.up (x : ℤ)).1 (z + y) = g.1 (z + y)
      rw [← lift_front g (x : ℤ)]
      exact lift_ne e g.1
    · refine Or.inr fun g y h3 h4 ↦ ?_
      have e : z + y ≠ (x : ℤ) := fun e ↦ hi ⟨Sum.inr ⟨y, mem_Ioo.2 ⟨h3, h4⟩⟩, by
        have e1 : widenAt h1 h2 ⟨y, mem_Ioo.2 ⟨h3, h4⟩⟩ = x := Subtype.ext e
        change (Sum.inl (Sum.inr (widenAt h1 h2 ⟨y, mem_Ioo.2 ⟨h3, h4⟩⟩)) : BoxClock N m) = _
        rw [e1]⟩
      change (g.down (x : ℤ)).1 (z + y) = g.1 (z + y)
      rw [← drop_front g (x : ℤ)]
      exact drop_ne e g.1
    · refine Or.inr fun g y h3 _ ↦ ?_
      change Front.liftLeft (-(N : ℤ)) (if s then 1 else -1) g (z + y) = g (z + y)
      rw [Front.liftLeft_apply, if_neg (by omega : ¬ z + y ≤ -(N : ℤ))]
    · refine Or.inr fun g y _ h4 ↦ ?_
      change Front.liftRight (N : ℤ) (if s then 1 else -1) g (z + y) = g (z + y)
      rw [Front.liftRight_apply, if_neg (by omega : ¬ (N : ℤ) ≤ z + y)]
    · refine Or.inl ?_
      change (0 : ℝ) / _ = 0
      exact zero_div _
  keeps := fun _ _ _ ↦ trivial
  steps := fun g _ y _ _ ↦ by
    have h3 := g.step (z + y)
    rw [add_assoc z y 1] at h3
    exact h3
  tame := fun x _ _ _ hf ↦ tame_at hf (z + x)

end View

/-! ### The mean height at a site of the box -/

section Mean

variable {N m : ℕ} {a b s : ℝ} {z : ℤ}

/-- The mean height at the site `z` after the time `s`, without falls. -/
noncomputable def heightMean (N m : ℕ) (a b s : ℝ) (z : ℤ) : Front → ℝ :=
  (grow N m a b 0 0).semi s fun h ↦ ((h z : ℤ) : ℝ)

theorem heightMean_shift (u : ℤ) (h : Front) :
    heightMean N m a b s z (h.shift u) = heightMean N m a b s z h + 2 * u := by
  have t1 : (grow N m a b 0 0).Tame fun h : Front ↦ ((h z : ℤ) : ℝ) := tame_at mild_id z
  have t2 : (grow N m a b 0 0).Tame fun _ : Front ↦ (2 * u : ℝ) :=
    tame_of_bounded (M := |(2 * u : ℝ)|) fun _ ↦ le_rfl
  have e : (fun h : Front ↦ (((h.shift u) z : ℤ) : ℝ)) = fun h : Front ↦ ((h z : ℤ) : ℝ) + 2 * u :=
    funext fun h ↦ by
      rw [Front.shift_apply]
      push_cast
      ring
  unfold heightMean
  rw [semi_boxRule_shift, e, semi_add_fun t1 t2, semi_const]

theorem heightMean_mono (hs : 0 ≤ s) : Monotone (heightMean N m a b s z) :=
  semi_boxRule_mono (by norm_num) le_rfl le_rfl hs (tame_at mild_id z) fun g h hgh ↦
    Int.cast_le.2 (Front.le_iff.1 hgh z)

theorem abs_le_exp_abs (u : ℤ) : |(u : ℝ)| ≤ 1 * Real.exp (1 * |(u : ℝ)|) := by
  have h3 := Real.add_one_le_exp |(u : ℝ)|
  rw [one_mul, one_mul]
  linarith

theorem bowed_heightMean (hN : 1 ≤ N) (hs : 0 ≤ s) (h1 : -(N : ℤ) ≤ z) (h2 : z ≤ N) :
    Bowed N (heightMean N m a b s z) := by
  refine boxValley m a b (φ := fun u ↦ (u : ℝ)) hN le_rfl hs h1 h2
    ⟨1, 1, zero_le_one, zero_le_one, fun u ↦ ?_⟩ fun u ↦ ?_
  · exact abs_le_exp_abs u
  · have h3 : 0 * ((u : ℝ) - ((u - 2 : ℤ) : ℝ)) ≤ (1 + 0) * (((u + 2 : ℤ) : ℝ) - u) := by
      push_cast
      linarith
    exact h3

/-- The mean height at `z` is, up to `ε`, the one in a window around `z`. -/
theorem heightMean_near {M : ℕ} {ε : ℝ} (hM : 0 < M) (hs : 0 ≤ s)
    (hS : Settles M (fun u ↦ (u : ℝ)) 0 s 0 1 ε) (h1 : -(N : ℤ) ≤ z - M) (h2 : z + M ≤ N)
    {h : Front} {g : ℤ → ℤ} (hg : Steps M g)
    (hv : ∀ y : ℤ, -(M : ℤ) < y → y < M → h (z + y) = g y) :
    |heightMean N m a b s z h - midMean M s g| ≤ ε := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = -(h z / 2) := ⟨_, rfl⟩
  have k1 : |(h.shift u) (z + 0)| ≤ 1 := by
    rw [add_zero z, Front.shift_apply]
    exact abs_le.2 ⟨by omega, by omega⟩
  have k0 : ∀ y : ℤ, -(M : ℤ) < y → y < M → (h.shift u) (z + y) = g y + 2 * u := fun y h3 h4 ↦ by
    rw [Front.shift_apply, hv y h3 h4]
  have k2 : |(boxRule N m a b (1 + 0) 0 0).semi s (fun ω : Front ↦ ((ω (z + 0) : ℤ) : ℝ))
      (h.shift u) - midMean M s fun y ↦ g y + 2 * u| ≤ ε :=
    midMean_near hS (shows_box_at le_rfl h1 h2 m a b) (ω := h.shift u) trivial
      (steps_add hg (2 * u)) k0 k1
  rw [add_zero z] at k2
  change |heightMean N m a b s z (h.shift u) - midMean M s fun y ↦ g y + 2 * u| ≤ ε at k2
  rw [heightMean_shift, midMean_add hM hs hg] at k2
  have e : heightMean N m a b s z h + 2 * u - (midMean M s g + ((2 * u : ℤ) : ℝ)) =
      heightMean N m a b s z h - midMean M s g := by
    push_cast
    ring
  rwa [e] at k2

/-! ### A rise at one site -/

theorem raise_shift (N : ℕ) (y u : ℤ) (h : Front) :
    raise N y (h.shift u) = (raise N y h).shift u := by
  unfold raise
  split_ifs
  · exact Front.liftLeft_shift _ _ u h
  · exact Front.liftRight_shift _ _ u h
  · exact Front.up_shift y u h

theorem swing_heightMean_shift (y v : ℤ) (h : Front) :
    swing N y (heightMean N m a b s z) (h.shift v) = swing N y (heightMean N m a b s z) h := by
  unfold swing
  rw [raise_shift, heightMean_shift, heightMean_shift]
  ring

theorem raise_le_shift (hN : 0 < N) {y : ℤ} (hy : y ∈ boxSites N) {h : Front} (ht : Tidy N h) :
    raise N y h ≤ h.shift 1 := by
  by_cases h1 : Low N h y
  · have h2 := (raise_facts hN 0 0 ht h1).2.1.1
    have h3 := raise_raised hN h1
    refine Front.le_iff.2 fun x ↦ ?_
    rw [Front.shift_apply]
    by_cases h4 : x ≤ -N
    · rw [Sign.Tidy.left ht h4, Sign.Tidy.left h2 h4, h3 (-N) le_rfl (by omega)]
      split_ifs <;> omega
    · by_cases h5 : (N : ℤ) ≤ x
      · rw [Sign.Tidy.right ht h5, Sign.Tidy.right h2 h5, h3 N (by omega) le_rfl]
        split_ifs <;> omega
      · rw [h3 x (by omega) (by omega)]
        split_ifs <;> omega
  · rw [raise_not_low hN hy ht h1]
    refine Front.le_iff.2 fun x ↦ ?_
    rw [Front.shift_apply]
    omega

theorem abs_swing_heightMean_le (hN : 0 < N) (hs : 0 ≤ s) {y : ℤ} (hy : y ∈ boxSites N) {h : Front}
    (ht : Tidy N h) : |swing N y (heightMean N m a b s z) h| ≤ 2 := by
  have h1 := swing_nonneg hN hy ht (heightMean_mono (N := N) (m := m) (a := a) (b := b) (z := z) hs)
  have h2 := heightMean_mono (N := N) (m := m) (a := a) (b := b) (z := z) hs
    (raise_le_shift hN hy ht)
  rw [heightMean_shift] at h2
  rw [abs_of_nonneg h1]
  unfold swing
  push_cast at h2
  linarith

end Mean

/-! ### The mean change at one site -/

section Change

variable {L M m k : ℕ} {a b s ε : ℝ} {z : ℤ}

/-- A part of a path. -/
theorem path_part {n r : ℕ} (A : Finset ℕ) {i : ℕ} (hi : i ≤ n) :
    path A (r + i) = path A r + path {i ∈ range n | r + i ∈ A} i := by
  induction i with
  | zero => rw [Nat.add_zero, path_zero, add_zero]
  | succ i ih =>
    have h1 : i ∈ ({i ∈ range n | r + i ∈ A} : Finset ℕ) ↔ r + i ∈ A := by
      rw [mem_filter, mem_range]
      exact and_iff_right (by omega)
    rw [← Nat.add_assoc, path_succ, ih (by omega), path_succ, if_congr h1 rfl rfl, add_assoc]

/-- If the site `k` is not inside the window around `z`, then a rise there is hardly seen. -/
theorem swing_far (hM : 0 < M) (hs : 0 ≤ s) (hS : Settles M (fun u ↦ (u : ℝ)) 0 s 0 1 ε)
    (h1 : -((L + 1 : ℕ) : ℤ) ≤ z - M) (h2 : z + M ≤ ((L + 1 : ℕ) : ℤ)) (hk : k ≤ 2 * (L + 1))
    (hz : siteOf L k ≤ z - M ∨ z + M ≤ siteOf L k) (A : Finset ℕ) :
    swing (L + 1) (siteOf L k) (heightMean (L + 1) m a b s z)
      (rooted L k 0 (dip k (2 * (L + 1)) A)) ≤ 2 * ε := by
  obtain ⟨h, hh⟩ : ∃ h, h = rooted L k 0 (dip k (2 * (L + 1)) A) := ⟨_, rfl⟩
  have low : Low (L + 1) h (siteOf L k) := by
    rw [hh]
    exact (low_rooted hk).2 (dips_dip A)
  have hg : Steps M fun y ↦ h (z + y) :=
    (shows_box_at (c := 0) le_rfl h1 h2 m a b).steps h trivial
  have k1 := heightMean_near (m := m) (a := a) (b := b) hM hs hS h1 h2 (h := h) hg
    fun _ _ _ ↦ rfl
  have k2 := heightMean_near (m := m) (a := a) (b := b) hM hs hS h1 h2
    (h := raise (L + 1) (siteOf L k) h) hg fun y h3 h4 ↦ by
      rw [raise_raised (Nat.succ_pos L) low (z + y) (by omega) (by omega), if_neg (by omega),
        add_zero]
  have k3 := (_root_.abs_le.1 k1).1
  have k4 := (_root_.abs_le.1 k2).2
  rw [← hh]
  unfold swing
  linarith

/-- If the site `k` is inside the window around `z`, then a rise there is seen as a step up that
moves to the left. -/
theorem swing_close (hM : 0 < M) (hs : 0 ≤ s) (hS : Settles M (fun u ↦ (u : ℝ)) 0 s 0 1 ε)
    (h1 : -((L + 1 : ℕ) : ℤ) ≤ z - M) (h2 : z + M ≤ ((L + 1 : ℕ) : ℤ)) {r j : ℕ}
    (hr : (r : ℤ) = z - M + ((L + 1 : ℕ) : ℤ)) (hj : j + 1 < 2 * M) (hk : k = r + (j + 1))
    (A : Finset ℕ) :
    swing (L + 1) (siteOf L k) (heightMean (L + 1) m a b s z)
      (rooted L k 0 (dip k (2 * (L + 1)) A)) ≤
        turnover (fun B ↦ midMean M s (climb M B)) j {i ∈ range (2 * M) | r + i ∈ A} + 2 * ε := by
  obtain ⟨A', hA'⟩ : ∃ A', A' = dip k (2 * (L + 1)) A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset ℕ, B = {i ∈ range (2 * M) | r + i ∈ A} := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Finset ℕ, B' = {i ∈ range (2 * M) | r + i ∈ A'} := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = rooted L k 0 A' := ⟨_, rfl⟩
  have hk' : k ≤ 2 * (L + 1) := by omega
  have dips : Dips k (2 * (L + 1)) A' := by
    rw [hA']
    exact dips_dip A
  have low : Low (L + 1) h (siteOf L k) := by
    rw [hh]
    exact (low_rooted hk').2 dips
  have mB : ∀ i, i ∈ B ↔ i < 2 * M ∧ r + i ∈ A := fun i ↦ by
    rw [hB, mem_filter, mem_range]
  have mB' : ∀ i, i ∈ B' ↔ i < 2 * M ∧ r + i ∈ A' := fun i ↦ by
    rw [hB', mem_filter, mem_range]
  have b1 : j ∉ B' := fun h3 ↦ by
    refine dips.1 (by omega) ?_
    have h4 := ((mB' j).1 h3).2
    rwa [show k - 1 = r + j by omega]
  have b2 : j + 1 ∈ B' := (mB' (j + 1)).2 ⟨hj, by
    rw [← hk]
    exact dips.2 (by omega)⟩
  -- the start and the raised start, seen in the window
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = base L k + (path A' r - path A' k) := ⟨_, rfl⟩
  have v1 : ∀ y : ℤ, -(M : ℤ) < y → y < M → h (z + y) = climb M B' y + u := fun y h3 h4 ↦ by
    have h5 := rooted_site (L := L) (k := k) (s := z + y) (by omega) (by omega) 0 A'
    have h6 : (z + y + ((L + 1 : ℕ) : ℤ)).toNat = r + (y + M).toNat := by omega
    have h7 := path_part (n := 2 * M) (r := r) A' (i := (y + M).toNat) (by omega)
    rw [h6, h7, ← hB', ← hh] at h5
    rw [h5, hu]
    unfold climb
    ring
  have v2 : ∀ y : ℤ, -(M : ℤ) < y → y < M → raise (L + 1) (siteOf L k) h (z + y) =
      climb M (insert j (B'.erase (j + 1))) y + u := fun y h3 h4 ↦ by
    rw [raise_raised (Nat.succ_pos L) low (z + y) (by omega) (by omega), v1 y h3 h4]
    unfold climb
    rw [path_swap b1 b2]
    have h5 : z + y = siteOf L k ↔ (y + M).toNat = j + 1 := by
      unfold siteOf
      omega
    rw [if_congr h5 rfl rfl]
    ring
  have k1 := heightMean_near (m := m) (a := a) (b := b) hM hs hS h1 h2
    (steps_add (steps_climb M B') u) v1
  have k2 := heightMean_near (m := m) (a := a) (b := b) hM hs hS h1 h2
    (steps_add (steps_climb M (insert j (B'.erase (j + 1)))) u) v2
  rw [midMean_add hM hs (steps_climb M _)] at k1 k2
  have k3 := (_root_.abs_le.1 k1).1
  have k4 := (_root_.abs_le.1 k2).2
  -- the two steps next to the site do not matter
  have far : ∀ i, i ≠ j → i ≠ j + 1 → (i ∈ B' ↔ i ∈ B) := fun i h3 h4 ↦ by
    rw [mB, mB', hA', mem_dip_far (by omega)]
  have s1 : insert j (B'.erase (j + 1)) = insert j (B.erase (j + 1)) := by
    ext i
    rw [mem_insert, mem_insert, mem_erase, mem_erase]
    by_cases h3 : i = j
    · exact iff_of_true (Or.inl h3) (Or.inl h3)
    · exact or_congr Iff.rfl (and_congr_right fun h4 ↦ far i h3 h4)
  have s2 : B' = insert (j + 1) (B.erase j) := by
    ext i
    rw [mem_insert, mem_erase]
    by_cases h3 : i = j + 1
    · exact iff_of_true (by rw [h3]; exact b2) (Or.inl h3)
    · by_cases h4 : i = j
      · refine iff_of_false (by rw [h4]; exact b1) fun h5 ↦ ?_
        rcases h5 with h5 | h5
        · exact h3 h5
        · exact h5.1 h4
      · rw [far i h4 h3]
        exact ⟨fun h5 ↦ Or.inr ⟨h4, h5⟩, fun h5 ↦ h5.elim (fun h6 ↦ absurd h6 h3) fun h6 ↦ h6.2⟩
  rw [s1] at k4
  rw [s2] at k3
  rw [← hA', ← hh, ← hB]
  have key : heightMean (L + 1) m a b s z (raise (L + 1) (siteOf L k) h) -
      heightMean (L + 1) m a b s z h ≤ midMean M s (climb M (insert j (B.erase (j + 1)))) -
        midMean M s (climb M (insert (j + 1) (B.erase j))) + 2 * ε := by
    linarith
  exact key

/-- The mean change of the height in the middle of the window, if the kink is at `j`. -/
noncomputable def midTurn (M : ℕ) (a b s : ℝ) (j : ℕ) : ℝ :=
  coin (Variance.split j (stepUp a) (stepUp b)) (2 * M)
    (turnover (fun B ↦ midMean M s (climb M B)) j)

theorem midTurn_nonneg (hM : 0 < M) (hs : 0 ≤ s) (a b : ℝ) (j : ℕ) : 0 ≤ midTurn M a b s j :=
  coin_nonneg (fun i _ ↦ split_mem (stepUp_mem a) (stepUp_mem b) i) fun A _ ↦
    turnover_mid_nonneg hM hs j A

theorem meanSwing_far (hM : 0 < M) (hs : 0 ≤ s) (hS : Settles M (fun u ↦ (u : ℝ)) 0 s 0 1 ε)
    (h1 : -((L + 1 : ℕ) : ℤ) ≤ z - M) (h2 : z + M ≤ ((L + 1 : ℕ) : ℤ)) (hk : k ≤ 2 * (L + 1))
    (hz : siteOf L k ≤ z - M ∨ z + M ≤ siteOf L k) :
    meanSwing L k a b (heightMean (L + 1) m a b s z) ≤ 2 * ε := by
  have h3 := coin_mono (p := Variance.split k (stepUp a) (stepUp b)) (n := 2 * (L + 1))
    (g := fun _ ↦ 2 * ε) (fun i _ ↦ split_mem (stepUp_mem a) (stepUp_mem b) i) fun A _ ↦
      swing_far (m := m) (a := a) (b := b) hM hs hS h1 h2 hk hz A
  rw [coin_const] at h3
  exact h3

theorem meanSwing_close (hM : 0 < M) (hs : 0 ≤ s) (hS : Settles M (fun u ↦ (u : ℝ)) 0 s 0 1 ε)
    (h1 : -((L + 1 : ℕ) : ℤ) ≤ z - M) (h2 : z + M ≤ ((L + 1 : ℕ) : ℤ)) {r j : ℕ}
    (hr : (r : ℤ) = z - M + ((L + 1 : ℕ) : ℤ)) (hj : j + 1 < 2 * M) (hk : k = r + (j + 1)) :
    meanSwing L k a b (heightMean (L + 1) m a b s z) ≤ midTurn M a b s j + 2 * ε := by
  have h3 := coin_mono (p := Variance.split k (stepUp a) (stepUp b)) (n := 2 * (L + 1))
    (g := fun A ↦ turnover (fun B ↦ midMean M s (climb M B)) j {i ∈ range (2 * M) | r + i ∈ A} +
      2 * ε) (fun i _ ↦ split_mem (stepUp_mem a) (stepUp_mem b) i) fun A _ ↦
      swing_close (m := m) (a := a) (b := b) hM hs hS h1 h2 hr hj hk A
  rw [coin_add, coin_const, coin_window' (a := r) (n := 2 * M) (m := 2 * (L + 1)) (by omega)
    (Variance.split k (stepUp a) (stepUp b))
    (turnover (fun B ↦ midMean M s (climb M B)) j)] at h3
  have h4 : coin (fun i ↦ Variance.split k (stepUp a) (stepUp b) (r + i)) (2 * M)
      (turnover (fun B ↦ midMean M s (climb M B)) j) = midTurn M a b s j := by
    unfold midTurn
    refine coin_change fun i _ ↦ ?_
    by_cases h5 : i = j
    · refine Or.inr fun A ↦ ?_
      have e1 : insert j ((insert i A).erase (j + 1)) = insert j (A.erase (j + 1)) := by
        ext x
        simp only [mem_insert, mem_erase]
        rw [h5]
        tauto
      have e2 : (insert i A).erase j = A.erase j := by
        ext x
        simp only [mem_insert, mem_erase]
        rw [h5]
        tauto
      unfold turnover
      rw [e1, e2]
    · refine Or.inl ?_
      unfold Variance.split
      exact if_congr (by omega) rfl rfl
  rw [h4] at h3
  exact h3

theorem stepUp_mono {a b : ℝ} (h : b ≤ a) : stepUp b ≤ stepUp a := by
  have k : ∀ x, stepUp x + Real.exp (-(2 * x)) * stepUp x = 1 := fun x ↦ by
    rw [← stepUp_neg_eq, stepUp_neg]
    ring
  have h1 : Real.exp (-(2 * a)) ≤ Real.exp (-(2 * b)) := Real.exp_le_exp.2 (by linarith)
  by_contra h2
  have h3 := not_le.1 h2
  have h4 := mul_le_mul_of_nonneg_right h1 (stepUp_nonneg b)
  have h5 := mul_lt_mul_of_pos_left h3 (Real.exp_pos (-(2 * a)))
  have h6 := k a
  have h7 := k b
  linarith

/-- **One site moves the heights at many sites by at most two altogether**, up to `ε` for each.  One
distance from the ends serves for all times up to `t`. -/
theorem sum_meanSwing_le (t : ℝ) (hab : b ≤ a) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ s, 0 ≤ s → s ≤ t → ∀ (L m k : ℕ) (Z : Finset ℤ), k ≤ 2 * (L + 1) →
      (∀ z ∈ Z, -((L + 1 : ℕ) : ℤ) ≤ z - M ∧ z + M ≤ ((L + 1 : ℕ) : ℤ)) →
        ∑ z ∈ Z, meanSwing L k a b (heightMean (L + 1) m a b s z) ≤ 2 + #Z * ε := by
  obtain ⟨M, hM, hS⟩ := exists_window_upto (a := 1) (b := 1) zero_le_one zero_le_one t
    (le_refl (0 : ℝ)) 0 1 1 (half_pos hε)
  have hM : 0 < M := hM
  refine ⟨M, fun s hs hst L m k Z hk hZ ↦ ?_⟩
  have hS := hS s hs hst (fun u ↦ (u : ℝ)) abs_le_exp_abs
  obtain ⟨J, hJ⟩ : ∃ J : ℤ → ℕ, J = fun z ↦ (siteOf L k - z + M - 1).toNat := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Finset ℤ,
      W = {z ∈ Z | ¬ (siteOf L k ≤ z - M ∨ z + M ≤ siteOf L k)} := ⟨_, rfl⟩
  have mW : ∀ z, z ∈ W ↔ z ∈ Z ∧ ¬ (siteOf L k ≤ z - M ∨ z + M ≤ siteOf L k) := fun z ↦ by
    rw [hW, mem_filter]
  have eJ : ∀ z ∈ W, (J z : ℤ) = siteOf L k - z + M - 1 ∧ J z + 1 < 2 * M := fun z hz ↦ by
    have h1 := ((mW z).1 hz).2
    have h2 : J z = (siteOf L k - z + M - 1).toNat := by rw [hJ]
    omega
  -- each site
  have one : ∀ z ∈ Z, meanSwing L k a b (heightMean (L + 1) m a b s z) ≤
      (if ¬ (siteOf L k ≤ z - M ∨ z + M ≤ siteOf L k) then midTurn M a b s (J z) else 0) + ε := by
    intro z hz
    obtain ⟨h1, h2⟩ := hZ z hz
    by_cases h3 : siteOf L k ≤ z - M ∨ z + M ≤ siteOf L k
    · rw [if_neg (not_not.2 h3), zero_add]
      refine (meanSwing_far hM hs hS h1 h2 hk h3).trans (le_of_eq ?_)
      ring
    · rw [if_pos h3]
      obtain ⟨h4, h5⟩ := eJ z ((mW z).2 ⟨hz, h3⟩)
      obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = z - M + ((L + 1 : ℕ) : ℤ) :=
        ⟨(z - M + ((L + 1 : ℕ) : ℤ)).toNat, by omega⟩
      refine (meanSwing_close hM hs hS h1 h2 hr h5 ?_).trans (le_of_eq ?_)
      · unfold siteOf at h4
        omega
      · ring
  -- the sites near `k` are different places of the kink
  have h1 : ∑ z ∈ W, midTurn M a b s (J z) ≤ 2 := by
    have inj : ∀ x ∈ W, ∀ y ∈ W, J x = J y → x = y := fun x hx y hy hxy ↦ by
      have h2 := (eJ x hx).1
      have h3 := (eJ y hy).1
      rw [hxy] at h2
      omega
    have h2 : ∑ j ∈ W.image J, midTurn M a b s j = ∑ z ∈ W, midTurn M a b s (J z) :=
      sum_image inj
    rw [← h2]
    have h3 : ∑ j ∈ range (2 * M - 1), midTurn M a b s j ≤ 2 :=
      sum_influence_le (tapered_mid hM hs) (stepUp_mem b).1 (stepUp_mono hab) (stepUp_mem a).2
        (2 * M)
    have h4 : W.image J ⊆ range (2 * M - 1) := fun j hj ↦ by
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hj
      have h5 := (eJ z hz).2
      exact mem_range.2 (by omega)
    exact (sum_le_sum_of_subset_of_nonneg h4 fun j _ _ ↦
      midTurn_nonneg hM hs a b j).trans h3
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← hW, sum_const, nsmul_eq_mul]
  linarith

end Change

/-! ### All pushes -/

/-- **The pushes on the heights at many sites**, taken together, are at most the jump of the slope
times the weighted sum of `U` over all fronts, up to the factor `1 + #Z * ε / 2`. -/
theorem sum_push_le {a b ε : ℝ} (t : ℝ) (hab : b ≤ a) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ s, 0 ≤ s → s ≤ t → ∀ (L m : ℕ) (Z : Finset ℤ) (U : Front → ℝ),
      (∀ z ∈ Z, -((L + 1 : ℕ) : ℤ) ≤ z - M ∧ z + M ≤ ((L + 1 : ℕ) : ℤ)) → Monotone U →
        Arched (L + 1) U → (Summable fun h ↦ boxWeight (L + 1) a b h * |U h|) →
          ∑ z ∈ Z, ∑ y ∈ boxSites (L + 1), push (L + 1) a b y U (heightMean (L + 1) m a b s z) ≤
            (Real.tanh a - Real.tanh b) * (∑' h, boxWeight (L + 1) a b h * U h) *
              (1 + #Z * ε / 2) := by
  obtain ⟨M, hM⟩ := sum_meanSwing_le t hab hε
  refine ⟨M, fun s hs hst L m Z U hZ mU hU sU ↦ ?_⟩
  have hN : 0 < L + 1 := Nat.succ_pos L
  have mH : ∀ y : ℤ, Monotone fun g : Front ↦ ((g y : ℤ) : ℝ) := fun y g h hgh ↦
    Int.cast_le.2 (Front.le_iff.1 hgh y)
  rw [sum_comm, ← sum_push_height hN sU, sum_mul]
  refine sum_le_sum fun y hy ↦ ?_
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k ≤ 2 * (L + 1) ∧ siteOf L k = y := by
    have h1 := mem_Icc.1 hy
    refine ⟨(y + ((L + 1 : ℕ) : ℤ)).toNat, by omega, ?_⟩
    unfold siteOf
    omega
  obtain ⟨P, hP⟩ : ∃ P, P = push (L + 1) a b (siteOf L k) U fun g ↦ ((g (siteOf L k) : ℤ) : ℝ) :=
    ⟨_, rfl⟩
  have P0 : 0 ≤ P := by
    rw [hP]
    exact push_nonneg hN hy mU (mH _)
  have h1 : ∀ z ∈ Z, push (L + 1) a b (siteOf L k) U (heightMean (L + 1) m a b s z) ≤
      P / 2 * meanSwing L k a b (heightMean (L + 1) m a b s z) := fun z hz ↦ by
    obtain ⟨h2, h3⟩ := hZ z hz
    refine (push_le hU (bowed_heightMean hN hs (by omega) (by omega)) hk
      (fun v h ↦ swing_heightMean_shift _ v h)
      (fun h ht ↦ abs_swing_heightMean_le hN hs hy ht) sU).trans (le_of_eq ?_)
    rw [← hP]
    ring
  have h2 := mul_le_mul_of_nonneg_left (hM s hs hst L m k Z hk hZ) (div_nonneg P0 zero_le_two)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, ← hP]
  refine h2.trans (le_of_eq ?_)
  ring

end GroupApproximation.Growth.Exact
