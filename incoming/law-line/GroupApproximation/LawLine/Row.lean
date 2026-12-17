import Mathlib

/-!
# A long row of alternating fixed points

Let `y` and `h` be increasing bijections of the line, and let `s 0 ≤ s 1 ≤ ... ≤ s K` be a row of
points, fixed by `y` and by `h` in turn, such that `y` and `h` have no common fixed point between
`s 0` and `s K`.  Then a word `y^(e₁) h^(f₁) ... y^(eₖ) h^(fₖ)` with `4 k ≤ K` is not trivial at
`(y ^ N, h ^ N)` for all large `N` (`Row.eventually_ne_one`).  This is a finite form of the
ping-pong lemma, which is known to specialists.

**Proof.**  Start in the middle of the row and apply the syllables one after the other.  After each
syllable the point converges, for `N → ∞`, to a fixed point of the map that was used last
(`Row.walk`).  In one step it goes at most one place to the left or to the right in the row, so it
does not leave the row.  Before the last syllable, a power of `y`, the point is near a point that
is not fixed by `y`, so it is itself not fixed by `y`.  So the last syllable cannot take it back to
the start, which is fixed by `y`.

The heart is `tendsto_next`: if `g` moves the limit `l` of the points `p n` to the right, then
`g ^ n` takes `p n` to the supremum `d` of the points `g ^ n l`.  Indeed `p n` finally lies between
`g⁻¹ l` and `d`, and the powers of `g` take both to `d`.
-/

open Filter Topology

namespace LawLine

/-! ## Fixed points of powers -/

theorem pow_fix {g : ℝ ≃o ℝ} {x : ℝ} (h : g x = x) (n : ℕ) : (g ^ n) x = x := by
  induction n with
  | zero => rw [pow_zero, RelIso.one_apply]
  | succ n ih => rw [pow_succ, RelIso.mul_apply, h, ih]

theorem inv_fix {g : ℝ ≃o ℝ} {x : ℝ} (h : g x = x) : g⁻¹ x = x := by
  have e := RelIso.inv_apply_self g x
  rwa [h] at e

theorem zpow_fix {g : ℝ ≃o ℝ} {x : ℝ} (h : g x = x) (e : ℤ) : (g ^ e) x = x := by
  obtain ⟨n, rfl | rfl⟩ := e.eq_nat_or_neg
  · rw [zpow_natCast]
    exact pow_fix h n
  · rw [zpow_neg, zpow_natCast]
    exact inv_fix (pow_fix h n)

theorem fix_of_pow_fix {g : ℝ ≃o ℝ} {x : ℝ} {n : ℕ} (h : (g ^ (n + 1)) x = x) : g x = x := by
  rcases lt_trichotomy (g x) x with hlt | heq | hgt
  · have key : ∀ m : ℕ, (g ^ (m + 1)) x < x := by
      intro m
      induction m with
      | zero => rwa [zero_add, pow_one]
      | succ m ih =>
        rw [pow_succ', RelIso.mul_apply]
        exact (g.strictMono ih).trans hlt
    exact absurd h (key n).ne
  · exact heq
  · have key : ∀ m : ℕ, x < (g ^ (m + 1)) x := by
      intro m
      induction m with
      | zero => rwa [zero_add, pow_one]
      | succ m ih =>
        rw [pow_succ', RelIso.mul_apply]
        exact hgt.trans (g.strictMono ih)
    exact absurd h (key n).ne'

theorem fix_of_zpow_fix {g : ℝ ≃o ℝ} {x : ℝ} {e : ℤ} (he : e ≠ 0) (h : (g ^ e) x = x) :
    g x = x := by
  obtain ⟨n, hn⟩ := e.eq_nat_or_neg
  have hn0 : n ≠ 0 := by
    rintro rfl
    rcases hn with hn | hn <;> exact he (by simpa using hn)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hpow : (g ^ (m + 1)) x = x := by
    rcases hn with rfl | rfl
    · rwa [zpow_natCast] at h
    · have h' := inv_fix h
      rwa [zpow_neg, inv_inv, zpow_natCast] at h'
  exact fix_of_pow_fix hpow

/-! ## One step -/

/-- If the points `p n` converge to a point `l` that is not fixed by `g`, then the points
`(g ^ n) (p n)` converge to a fixed point of `g`.  It lies between any two fixed points of `g` that
have `l` between them. -/
theorem tendsto_next {g : ℝ ≃o ℝ} {l A B : ℝ} (hA : g A = A) (hB : g B = B) (hAl : A ≤ l)
    (hlB : l ≤ B) (hne : g l ≠ l) {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 l)) :
    ∃ d, A ≤ d ∧ d ≤ B ∧ g d = d ∧ Tendsto (fun n ↦ (g ^ n) (p n)) atTop (𝓝 d) := by
  have hleB : ∀ n : ℕ, (g ^ n) l ≤ B := fun n ↦ by
    have h := (g ^ n).monotone hlB
    rwa [pow_fix hB n] at h
  have hleA : ∀ n : ℕ, A ≤ (g ^ n) l := fun n ↦ by
    have h := (g ^ n).monotone hAl
    rwa [pow_fix hA n] at h
  -- a limit of the points `(g ^ n) l` is fixed, and `g⁻¹ l` goes to the same limit
  have hfix : ∀ d, Tendsto (fun n : ℕ ↦ (g ^ n) l) atTop (𝓝 d) → g d = d := by
    intro d hd
    have h1 : Tendsto (fun n : ℕ ↦ g ((g ^ n) l)) atTop (𝓝 (g d)) :=
      (g.continuous.tendsto d).comp hd
    have h2 : Tendsto (fun n : ℕ ↦ (g ^ (n + 1)) l) atTop (𝓝 d) :=
      (tendsto_add_atTop_iff_nat 1).2 hd
    have e : (fun n : ℕ ↦ g ((g ^ n) l)) = fun n : ℕ ↦ (g ^ (n + 1)) l :=
      funext fun n ↦ by rw [pow_succ', RelIso.mul_apply]
    rw [e] at h1
    exact tendsto_nhds_unique h1 h2
  have hinv : ∀ d, Tendsto (fun n : ℕ ↦ (g ^ n) l) atTop (𝓝 d) →
      Tendsto (fun n : ℕ ↦ (g ^ n) (g⁻¹ l)) atTop (𝓝 d) := by
    intro d hd
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have e : (fun n : ℕ ↦ (g ^ (n + 1)) (g⁻¹ l)) = fun n : ℕ ↦ (g ^ n) l :=
      funext fun n ↦ by rw [pow_succ, RelIso.mul_apply, RelIso.apply_inv_self]
    rw [e]
    exact hd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : Antitone fun n : ℕ ↦ (g ^ n) l := antitone_nat_of_succ_le fun n ↦ by
      change (g ^ (n + 1)) l ≤ (g ^ n) l
      rw [pow_succ, RelIso.mul_apply]
      exact (g ^ n).monotone hlt.le
    have hbdd : BddBelow (Set.range fun n : ℕ ↦ (g ^ n) l) := by
      refine ⟨A, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hleA n
    have hd : Tendsto (fun n : ℕ ↦ (g ^ n) l) atTop (𝓝 (⨅ n : ℕ, (g ^ n) l)) :=
      tendsto_atTop_ciInf hmono hbdd
    have hdfix := hfix _ hd
    have hdl : (⨅ n : ℕ, (g ^ n) l) < l := by
      have h : (⨅ n : ℕ, (g ^ n) l) ≤ (g ^ 1) l := ciInf_le hbdd 1
      rw [pow_one] at h
      exact h.trans_lt hlt
    have hl : l < g⁻¹ l := by
      have h := (g⁻¹).strictMono hlt
      rwa [RelIso.inv_apply_self] at h
    refine ⟨⨅ n : ℕ, (g ^ n) l, le_ciInf hleA, (ciInf_le hbdd 0).trans (hleB 0), hdfix, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hinv _ hd) ?_ ?_
    · filter_upwards [hp.eventually (eventually_gt_nhds hdl)] with n hn
      have h := (g ^ n).monotone hn.le
      rwa [pow_fix hdfix n] at h
    · filter_upwards [hp.eventually (eventually_lt_nhds hl)] with n hn
      exact (g ^ n).monotone hn.le
  · have hmono : Monotone fun n : ℕ ↦ (g ^ n) l := monotone_nat_of_le_succ fun n ↦ by
      change (g ^ n) l ≤ (g ^ (n + 1)) l
      rw [pow_succ, RelIso.mul_apply]
      exact (g ^ n).monotone hgt.le
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ (g ^ n) l) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hleB n
    have hd : Tendsto (fun n : ℕ ↦ (g ^ n) l) atTop (𝓝 (⨆ n : ℕ, (g ^ n) l)) :=
      tendsto_atTop_ciSup hmono hbdd
    have hdfix := hfix _ hd
    have hdl : l < ⨆ n : ℕ, (g ^ n) l := by
      have h : (g ^ 1) l ≤ ⨆ n : ℕ, (g ^ n) l := le_ciSup hbdd 1
      rw [pow_one] at h
      exact hgt.trans_le h
    have hl : g⁻¹ l < l := by
      have h := (g⁻¹).strictMono hgt
      rwa [RelIso.inv_apply_self] at h
    refine ⟨⨆ n : ℕ, (g ^ n) l, (hleA 0).trans (le_ciSup hbdd 0), ciSup_le hleB, hdfix, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hinv _ hd) tendsto_const_nhds ?_ ?_
    · filter_upwards [hp.eventually (eventually_gt_nhds hl)] with n hn
      exact (g ^ n).monotone hn.le
    · filter_upwards [hp.eventually (eventually_lt_nhds hdl)] with n hn
      have h := (g ^ n).monotone hn.le
      rwa [pow_fix hdfix n] at h

/-- The same for the powers `(g ^ n) ^ e` with a fixed exponent `e ≠ 0`. -/
theorem tendsto_syllable {g : ℝ ≃o ℝ} {e : ℤ} (he : e ≠ 0) {l A B : ℝ} (hA : g A = A)
    (hB : g B = B) (hAl : A ≤ l) (hlB : l ≤ B) (hne : g l ≠ l) {p : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 l)) :
    ∃ d, A ≤ d ∧ d ≤ B ∧ g d = d ∧ Tendsto (fun n ↦ ((g ^ n) ^ e) (p n)) atTop (𝓝 d) := by
  obtain ⟨d, h1, h2, h3, h4⟩ := tendsto_next (zpow_fix hA e) (zpow_fix hB e) hAl hlB
    (fun h ↦ hne (fix_of_zpow_fix he h)) hp
  refine ⟨d, h1, h2, fix_of_zpow_fix he h3, ?_⟩
  have c : ∀ n : ℕ, (g ^ n) ^ e = (g ^ e) ^ n := fun n ↦ by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have e' : (fun n : ℕ ↦ ((g ^ n) ^ e) (p n)) = fun n : ℕ ↦ ((g ^ e) ^ n) (p n) :=
    funext fun n ↦ by rw [c n]
  rw [e']
  exact h4

/-! ## The walk along the row -/

/-- The value of the word `a^(e₁) b^(f₁) a^(e₂) b^(f₂) ...`, given by the list of the pairs
`(e₁, f₁), (e₂, f₂), ...`. -/
def syllables {G : Type*} [Group G] (a b : G) : List (ℤ × ℤ) → G
  | [] => 1
  | x :: w => a ^ x.1 * b ^ x.2 * syllables a b w

theorem syllables_cons_apply (a b : ℝ ≃o ℝ) (x : ℤ × ℤ) (w : List (ℤ × ℤ)) (t : ℝ) :
    syllables a b (x :: w) t = (a ^ x.1) ((b ^ x.2) (syllables a b w t)) := by
  rw [syllables, RelIso.mul_apply, RelIso.mul_apply]

/-- A row of points `s 0 ≤ ... ≤ s K`, fixed by `y` and by `h` in turn, without a common fixed point
of `y` and `h` between `s 0` and `s K`. -/
structure Row (y h : ℝ ≃o ℝ) (s : ℕ → ℝ) (K : ℕ) : Prop where
  step : ∀ m < K, s m ≤ s (m + 1)
  even : ∀ m ≤ K, m % 2 = 0 → y (s m) = s m
  odd : ∀ m ≤ K, m % 2 = 1 → h (s m) = s m
  no_common : ∀ x, s 0 ≤ x → x ≤ s K → y x = x → h x ≠ x

namespace Row

variable {y h : ℝ ≃o ℝ} {s : ℕ → ℝ} {K : ℕ}

theorem mono (R : Row y h s K) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ K) : s a ≤ s b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (R.step b (by omega))

/-- One more power of `h`: the limit goes at most one place along the row. -/
theorem half (R : Row y h s K) {n c : ℕ} (hc : c % 2 = 0) (h1 : 2 * n + 1 ≤ c)
    (h2 : c + 2 * n + 1 ≤ K) {l : ℝ} (hl : s (c - 2 * n) ≤ l) (hr : l ≤ s (c + 2 * n))
    (hy : y l = l) {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 l)) {f : ℤ} (hf : f ≠ 0) :
    ∃ d, s (c - 2 * n - 1) ≤ d ∧ d ≤ s (c + 2 * n + 1) ∧ h d = d ∧
      Tendsto (fun N ↦ ((h ^ N) ^ f) (p N)) atTop (𝓝 d) :=
  tendsto_syllable hf (R.odd _ (by omega) (by omega)) (R.odd _ (by omega) (by omega))
    ((R.mono (by omega) (by omega)).trans hl) (hr.trans (R.mono (by omega) (by omega)))
    (R.no_common l ((R.mono (Nat.zero_le _) (by omega)).trans hl)
      (hr.trans (R.mono (by omega) le_rfl)) hy) hp

/-- After `n` pairs of syllables the point converges to a fixed point of `y`, at most `2 n` places
away from the start. -/
theorem walk (R : Row y h s K) {c : ℕ} (hc : c % 2 = 0) (w : List (ℤ × ℤ)) :
    (∀ x ∈ w, x.1 ≠ 0 ∧ x.2 ≠ 0) → 2 * w.length ≤ c → c + 2 * w.length ≤ K →
      ∃ l, s (c - 2 * w.length) ≤ l ∧ l ≤ s (c + 2 * w.length) ∧ y l = l ∧
        Tendsto (fun N : ℕ ↦ syllables (y ^ N) (h ^ N) w (s c)) atTop (𝓝 l) := by
  induction w with
  | nil =>
    intro _ _ hK
    have hK' : c ≤ K := by omega
    exact ⟨s c, R.mono (Nat.sub_le _ _) hK', R.mono (Nat.le_add_right _ _) hK, R.even c hK' hc,
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ s c) atTop (𝓝 (s c)))⟩
  | cons x w ih =>
    intro hw h1 h2
    rw [List.length_cons] at h1 h2
    obtain ⟨l, hl, hr, hy, hp⟩ :=
      ih (fun z hz ↦ hw z (List.mem_cons_of_mem x hz)) (by omega) (by omega)
    have hx := hw x List.mem_cons_self
    obtain ⟨d, hdl, hdr, hd, hq⟩ := R.half hc (by omega) (by omega) hl hr hy hp hx.2
    have hyd : y d ≠ d := fun hyd ↦ R.no_common d
      ((R.mono (Nat.zero_le _) (by omega)).trans hdl) (hdr.trans (R.mono (by omega) le_rfl)) hyd hd
    rw [List.length_cons]
    simp only [syllables_cons_apply]
    exact tendsto_syllable hx.1 (R.even _ (by omega) (by omega)) (R.even _ (by omega) (by omega))
      ((R.mono (by omega) (by omega)).trans hdl) (hdr.trans (R.mono (by omega) (by omega))) hyd hq

/-- **A long row is enough.**  A word with `k ≥ 1` pairs of syllables is not trivial at
`(y ^ N, h ^ N)` for all large `N`, if there is a row of length at least `4 k`. -/
theorem eventually_ne_one (R : Row y h s K) {w : List (ℤ × ℤ)} (hne : w ≠ [])
    (hw : ∀ x ∈ w, x.1 ≠ 0 ∧ x.2 ≠ 0) (hK : 4 * w.length ≤ K) :
    ∀ᶠ N : ℕ in atTop, syllables (y ^ N) (h ^ N) w ≠ 1 := by
  cases w with
  | nil => exact absurd rfl hne
  | cons x w =>
    rw [List.length_cons] at hK
    obtain ⟨c, hcw⟩ : ∃ c, c = 2 * (w.length + 1) := ⟨_, rfl⟩
    have hc : c % 2 = 0 := by omega
    have hyc : y (s c) = s c := R.even c (by omega) hc
    obtain ⟨l, hl, hr, hy, hp⟩ :=
      R.walk hc w (fun z hz ↦ hw z (List.mem_cons_of_mem x hz)) (by omega) (by omega)
    have hx := hw x List.mem_cons_self
    obtain ⟨d, hdl, hdr, hd, hq⟩ := R.half hc (by omega) (by omega) hl hr hy hp hx.2
    have hyd : y d ≠ d := fun hyd ↦ R.no_common d
      ((R.mono (Nat.zero_le _) (by omega)).trans hdl) (hdr.trans (R.mono (by omega) le_rfl)) hyd hd
    have hopen : ∀ᶠ z in 𝓝 d, y z ≠ z := (isOpen_ne_fun y.continuous continuous_id).mem_nhds hyd
    filter_upwards [hq.eventually hopen] with N hN hone
    -- the point before the last syllable would be the start, which is fixed by `y`
    have e1 : ((y ^ N) ^ x.1) (((h ^ N) ^ x.2) (syllables (y ^ N) (h ^ N) w (s c))) = s c := by
      rw [← syllables_cons_apply (y ^ N) (h ^ N) x w (s c), hone, RelIso.one_apply]
    have e2 : ((y ^ N) ^ x.1) (s c) = s c := zpow_fix (pow_fix hyc N) x.1
    have e3 := ((y ^ N) ^ x.1).injective (e1.trans e2.symm)
    exact hN ((congrArg y e3).trans (hyc.trans e3.symm))

end Row

end LawLine
