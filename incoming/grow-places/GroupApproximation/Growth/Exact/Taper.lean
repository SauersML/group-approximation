import GroupApproximation.Growth.Exact.Coins
import GroupApproximation.Growth.Exact.WindowStart

/-!
# The mean height in a window, as a function of the steps of the start

`midMean M s g` is the mean height at the site `0` after the time `s`, for the exclusion process in
the window with minima rising at rate one and no falls, and the start `g`.

Without falls every run of the window is a map that commutes with minima and with adding constants
(`MinPlus`).  So a start whose step `k` goes up instead of down gives a height that is larger, by at
most `2`, and a second step up adds less than the first one (`tapered_mid`).

`midMean_near`: every rule that shows the window has this mean height, up to `ε`.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Exact

open Rings Variance

variable {M : ℕ} {s : ℝ}

/-! ### Runs without falls -/

/-- The heights read from the site `-M` on. -/
def fromLeft (M : ℕ) (g : ℤ → ℤ) (x : ℕ) : ℤ :=
  g ((x : ℤ) - M)

/-- The start with the height `0` at the site `-M` whose step after the site `-M + k` goes up if
`k ∈ A`. -/
def climb (M : ℕ) (A : Finset ℕ) (y : ℤ) : ℤ :=
  path A (y + M).toNat

theorem fromLeft_climb (M : ℕ) (A : Finset ℕ) : fromLeft M (climb M A) = path A := by
  funext x
  have e : ((x : ℤ) - M + M).toNat = x := by omega
  unfold fromLeft climb
  rw [e]

theorem steps_climb (M : ℕ) (A : Finset ℕ) : Steps M (climb M A) := by
  intro y h1 h2
  have h3 := steps_startOf M A y h1 h2
  unfold startOf at h3
  unfold climb
  omega

theorem steps_add {g : ℤ → ℤ} (hg : Steps M g) (u : ℤ) : Steps M fun y ↦ g y + u := by
  intro y h1 h2
  have h3 := hg y h1 h2
  have h4 : g (y + 1) + u = g y + u + 1 ∨ g (y + 1) + u = g y + u - 1 := by omega
  exact h4

/-- For steps `1` and `-1` a rise is a minimum of heights. -/
theorem fromLeft_lift {g : ℤ → ℤ} (hg : Steps M g) {j : ℕ} (hj : j + 1 < 2 * M) :
    fromLeft M (lift ((j : ℤ) + 1 - M) g) = Variance.raise j (fromLeft M g) := by
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = (j : ℤ) + 1 - M := ⟨_, rfl⟩
  have h1 := hg (y - 1) (by omega) (by omega)
  have h2 := hg y (by omega) (by omega)
  rw [sub_add_cancel] at h1
  have e0 : ((j + 1 : ℕ) : ℤ) - (M : ℤ) = y := by omega
  have e1 : (j : ℤ) - (M : ℤ) = y - 1 := by omega
  have e2 : ((j + 2 : ℕ) : ℤ) - (M : ℤ) = y + 1 := by omega
  rw [← hy]
  funext x
  rw [raise_apply]
  unfold fromLeft
  rw [e0, e1, e2]
  by_cases hx : x = j + 1
  · have hx' : (x : ℤ) - (M : ℤ) = y := by omega
    rw [if_pos hx, hx']
    unfold lift
    by_cases h3 : g (y - 1) = g (y + 1)
    · rw [if_pos h3, Function.update_self]
      omega
    · rw [if_neg h3]
      omega
  · rw [if_neg hx]
    exact lift_ne (by omega) g

/-- A run without falls commutes with minima and with adding constants. -/
theorem exists_minPlus (l : List (Inner M ⊕ Inner M)) (hl : ∀ i ∈ l, ∃ j, i = Sum.inl j) :
    ∃ Φ : (ℕ → ℤ) → ℕ → ℤ, MinPlus Φ ∧
      ∀ g, Steps M g → fromLeft M ((window M 0).run g l) = Φ (fromLeft M g) := by
  induction l with
  | nil => exact ⟨fun h ↦ h, MinPlus.refl, fun _ _ ↦ rfl⟩
  | cons i l ih =>
    obtain ⟨Φ, h1, h2⟩ := ih fun k hk ↦ hl k (List.mem_cons_of_mem i hk)
    obtain ⟨j, rfl⟩ := hl i List.mem_cons_self
    have hj := mem_Ioo.1 j.2
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (j : ℤ) = (n : ℤ) + 1 - M := ⟨((j : ℤ) + M - 1).toNat, by omega⟩
    refine ⟨fun h ↦ Φ (Variance.raise n h), h1.comp (minPlus_raise n), fun g hg ↦ ?_⟩
    have h3 : fromLeft M ((window M 0).move (Sum.inl j) g) = Variance.raise n (fromLeft M g) := by
      have h4 := fromLeft_lift hg (j := n) (by omega)
      rw [← hn] at h4
      exact h4
    exact (h2 _ (hg.move (c := 0) (Sum.inl j))).trans (congrArg Φ h3)

/-- Falls do not happen. -/
theorem weight_fall {l : List (Inner M ⊕ Inner M)} (h : ¬ ∀ i ∈ l, ∃ j, i = Sum.inl j) (s : ℝ) :
    (window M 0).weight s l = 0 := by
  by_contra h0
  refine h fun i hi ↦ ?_
  rcases i with j | j
  · exact ⟨j, rfl⟩
  · have h1 : (0 : ℝ) ∈ l.map (window M 0).rate := List.mem_map.2 ⟨Sum.inr j, hi, rfl⟩
    refine absurd ?_ h0
    unfold Rings.weight
    rw [List.prod_eq_zero h1, mul_zero]

/-! ### The mean -/

/-- The mean height at the site `0` of the window, after the time `s`, without falls. -/
noncomputable def midMean (M : ℕ) (s : ℝ) (g : ℤ → ℤ) : ℝ :=
  (window M 0).semi s (fun g : ℤ → ℤ ↦ ((g 0 : ℤ) : ℝ)) g

theorem hasSum_mid (hM : 0 < M) (s : ℝ) (g : ℤ → ℤ) :
    HasSum (fun l ↦ (window M 0).weight s l * (((window M 0).run g l 0 : ℤ) : ℝ))
      (midMean M s g) :=
  (((shows_window (M := M) (le_refl (0 : ℝ))).tame 0 (by omega) (by omega)
    (fun u ↦ (u : ℝ)) mild_id).summable s g).hasSum

/-- An inequality between four starts holds for the means if it holds for every run. -/
theorem mid_le (hM : 0 < M) (hs : 0 ≤ s) {g₁ g₂ g₃ g₄ : ℤ → ℤ} (h₁ : Steps M g₁) (h₂ : Steps M g₂)
    (h₃ : Steps M g₃) (h₄ : Steps M g₄) (e : ℤ)
    (h : ∀ Φ, MinPlus Φ → Φ (fromLeft M g₁) M + Φ (fromLeft M g₂) M ≤
      Φ (fromLeft M g₃) M + Φ (fromLeft M g₄) M + e) :
    midMean M s g₁ + midMean M s g₂ ≤ midMean M s g₃ + midMean M s g₄ + e := by
  have k := hasSum_mid hM s
  have k5 := ((window M 0).hasSum_weight s).mul_right (e : ℝ)
  rw [one_mul] at k5
  refine hasSum_le (fun l ↦ ?_) ((k g₁).add (k g₂)) (((k g₃).add (k g₄)).add k5)
  obtain ⟨w, hw⟩ : ∃ w, w = (window M 0).weight s l := ⟨_, rfl⟩
  have key : w * (((window M 0).run g₁ l 0 : ℤ) : ℝ) + w * (((window M 0).run g₂ l 0 : ℤ) : ℝ) ≤
      w * (((window M 0).run g₃ l 0 : ℤ) : ℝ) + w * (((window M 0).run g₄ l 0 : ℤ) : ℝ) +
        w * (e : ℝ) := by
    by_cases hl : ∀ i ∈ l, ∃ j, i = Sum.inl j
    · obtain ⟨Φ, p1, p2⟩ := exists_minPlus l hl
      have q : ∀ g, Steps M g → Φ (fromLeft M g) M = (window M 0).run g l 0 := fun g hg ↦ by
        rw [← p2 g hg]
        unfold fromLeft
        rw [sub_self]
      have q1 := h Φ p1
      rw [q _ h₁, q _ h₂, q _ h₃, q _ h₄] at q1
      have q2 : (((window M 0).run g₁ l 0 : ℤ) : ℝ) + (((window M 0).run g₂ l 0 : ℤ) : ℝ) ≤
          (((window M 0).run g₃ l 0 : ℤ) : ℝ) + (((window M 0).run g₄ l 0 : ℤ) : ℝ) + (e : ℝ) := by
        exact_mod_cast q1
      have w0 : 0 ≤ w := by
        rw [hw]
        exact Rings.weight_nonneg (window_nonneg le_rfl) hs l
      have q3 := mul_le_mul_of_nonneg_left q2 w0
      linarith
    · rw [hw, weight_fall hl]
      linarith
  rw [hw] at key
  exact key

theorem midMean_mono (hM : 0 < M) (hs : 0 ≤ s) {g g' : ℤ → ℤ} (hg : Steps M g)
    (hg' : Steps M g') (h : ∀ x, fromLeft M g x ≤ fromLeft M g' x) :
    midMean M s g ≤ midMean M s g' := by
  have h1 := mid_le hM hs hg hg hg' hg' 0 fun Φ hΦ ↦ by
    have h2 := hΦ.mono h M
    omega
  rw [Int.cast_zero] at h1
  linarith

theorem midMean_add (hM : 0 < M) (hs : 0 ≤ s) {g : ℤ → ℤ} (hg : Steps M g) (u : ℤ) :
    midMean M s (fun y ↦ g y + u) = midMean M s g + u := by
  have e : fromLeft M (fun y ↦ g y + u) = fun x ↦ fromLeft M g x + u := rfl
  have h1 := mid_le hM hs (steps_add hg u) (steps_add hg u) hg hg (2 * u) fun Φ hΦ ↦ by
    have h2 := hΦ.add (fromLeft M g) u M
    rw [e]
    omega
  have h2 := mid_le hM hs hg hg (steps_add hg u) (steps_add hg u) (-(2 * u)) fun Φ hΦ ↦ by
    have h2 := hΦ.add (fromLeft M g) u M
    rw [e]
    omega
  push_cast at h1 h2
  linarith

/-! ### The steps of the start -/

theorem path_le_insert (k : ℕ) (A : Finset ℕ) (x : ℕ) : path A x ≤ path (insert k A) x := by
  by_cases h : k ∈ A
  · rw [insert_eq_of_mem h]
  · rw [path_insert h]
    split_ifs <;> omega

theorem path_insert_le (k : ℕ) (A : Finset ℕ) (x : ℕ) : path (insert k A) x ≤ path A x + 2 := by
  by_cases h : k ∈ A
  · rw [insert_eq_of_mem h]
    omega
  · rw [path_insert h]
    split_ifs <;> omega

/-- **One more step up raises the mean height, by at most two, and a second one adds less.** -/
theorem tapered_mid (hM : 0 < M) (hs : 0 ≤ s) : Tapered fun A ↦ midMean M s (climb M A) where
  up k A := midMean_mono hM hs (steps_climb M A) (steps_climb M (insert k A)) fun x ↦ by
    rw [fromLeft_climb, fromLeft_climb]
    exact path_le_insert k A x
  slow k A := by
    have h1 := midMean_mono (s := s) hM hs (steps_climb M (insert k A))
      (steps_add (steps_climb M A) 2) fun x ↦ by
        change fromLeft M (climb M (insert k A)) x ≤ fromLeft M (climb M A) x + 2
        rw [fromLeft_climb, fromLeft_climb]
        exact path_insert_le k A x
    rw [midMean_add hM hs (steps_climb M A)] at h1
    push_cast at h1
    exact h1
  sub i j A hij := by
    by_cases hi : i ∈ A
    · rw [insert_eq_of_mem hi, insert_eq_of_mem (mem_insert_of_mem hi)]
      exact le_of_eq (add_comm _ _)
    by_cases hj : j ∈ A
    · exact le_of_eq (by rw [insert_eq_of_mem hj])
    have hi' : i ∉ insert j A := fun h1 ↦ by
      rcases mem_insert.1 h1 with h2 | h2
      · omega
      · exact hi h2
    have h1 := mid_le hM hs (steps_climb M (insert i (insert j A))) (steps_climb M A)
      (steps_climb M (insert i A)) (steps_climb M (insert j A)) 0 fun Φ hΦ ↦ by
        obtain ⟨h, hh⟩ : ∃ h : ℕ → ℤ, h = fun y ↦ path A y + 4 := ⟨_, rfl⟩
        have e1 : (fun y ↦ h y - (if y ≤ i then 2 else 0) - if y ≤ j then 2 else 0) =
            path (insert i (insert j A)) := by
          funext y
          simp only [hh]
          rw [path_insert hi', path_insert hj]
          split_ifs <;> omega
        have e2 : (fun y ↦ h y - if y ≤ i then 2 else 0) = fun y ↦ path (insert i A) y + 2 := by
          funext y
          simp only [hh]
          rw [path_insert hi]
          split_ifs <;> omega
        have e3 : (fun y ↦ h y - if y ≤ j then 2 else 0) = fun y ↦ path (insert j A) y + 2 := by
          funext y
          simp only [hh]
          rw [path_insert hj]
          split_ifs <;> omega
        have k1 := hΦ.four h hij M
        have k2 := hΦ.add (path A) 4 M
        have k3 := hΦ.add (path (insert i A)) 2 M
        have k4 := hΦ.add (path (insert j A)) 2 M
        rw [e1, e2, e3, hh] at k1
        rw [fromLeft_climb, fromLeft_climb, fromLeft_climb, fromLeft_climb]
        omega
    rw [Int.cast_zero, add_zero] at h1
    exact h1

/-- A step up that moves to the left raises the mean height. -/
theorem turnover_mid_nonneg (hM : 0 < M) (hs : 0 ≤ s) (j : ℕ) (A : Finset ℕ) :
    0 ≤ turnover (fun A ↦ midMean M s (climb M A)) j A := by
  refine sub_nonneg.2 (midMean_mono hM hs (steps_climb M _) (steps_climb M _) fun x ↦ ?_)
  rw [fromLeft_climb, fromLeft_climb]
  obtain ⟨C, hC⟩ : ∃ C, C = (A.erase j).erase (j + 1) := ⟨_, rfl⟩
  have e1 : insert j (A.erase (j + 1)) = insert j C := by
    ext i
    rw [hC]
    simp only [mem_insert, mem_erase]
    by_cases h2 : i = j <;> tauto
  have e2 : insert (j + 1) (A.erase j) = insert (j + 1) C := by
    ext i
    rw [hC]
    simp only [mem_insert, mem_erase]
    by_cases h2 : i = j + 1 <;> tauto
  have h1 : j ∉ C := by
    rw [hC]
    exact fun h2 ↦ notMem_erase j A (mem_of_mem_erase h2)
  have h2 : j + 1 ∉ C := by
    rw [hC]
    exact notMem_erase _ _
  rw [e1, e2, path_insert h1, path_insert h2]
  split_ifs <;> omega

/-! ### Rules that show the window -/

/-- Every rule that shows the window has the mean height of the window, up to `ε`. -/
theorem midMean_near {ε : ℝ} (h : Settles M (fun u ↦ (u : ℝ)) 0 s 0 1 ε) {Ω I : Type} [Fintype I]
    {R : Rings Ω I} {v : Ω → ℤ → ℤ} {S : Ω → Prop} {e : Inner M ⊕ Inner M → I}
    (hR : Shows R v S 0 M e) {ω : Ω} (hω : S ω) {g : ℤ → ℤ} (hg : Steps M g)
    (hv : ∀ y : ℤ, -(M : ℤ) < y → y < M → v ω y = g y) (h1 : |v ω 0| ≤ 1) :
    |R.semi s (fun ω ↦ ((v ω 0 : ℤ) : ℝ)) ω - midMean M s g| ≤ ε :=
  h.2 hR hω hg hv (by exact_mod_cast h1)

end GroupApproximation.Growth.Exact
