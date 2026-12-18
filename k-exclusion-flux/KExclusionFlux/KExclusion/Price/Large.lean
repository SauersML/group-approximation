/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Boxes
public import KExclusionFlux.KExclusion.Price.Flat
public import KExclusionFlux.KExclusion.Price.Places

/-!
# Ways to a flat end, with the clocks of a large box

Let all clocks outside a set `B` of places fall silent (`hush B`).  If `B` contains the places from
`-R` to `R`, and `R` is large, depending on the clocks, then the prices between given places stay
the same (`price_hush_eq`), and so does the least price to a flat end (`flat_hush_eq`).  The reason
is that a way to a place far away pays more for its steps than a way that stays where it is.

So the limit `R → ∞` may be taken:

* `tendsto_integral_min`: for the mean of the smaller one of two prices to a flat end, one of them
  with a handicap;
* `tendsto_meetsWell`: for the probability that two families of ways meet well (`MeetsWell`).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Topology

namespace KExclusionFlux.KExclusion.Price

variable {K p : ℝ} {B : Set (ℤ × ℕ)}

/-! ### Single prices -/

theorem price_hush_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {R : ℕ} (hB : near R ⊆ B) {ω : Blocks}
    {m n : ℕ} {x y : ℤ} (h : heard ω x m n + toll a b x y < min a b * ((R : ℝ) - |(x : ℝ)|)) :
    price a b Set.univ (hush B ω) m n x y = price a b Set.univ ω m n x y := by
  have hab : 0 < min a b := lt_min ha hb
  have h1 : 0 < (R : ℝ) - |(x : ℝ)| := by
    have h2 : min a b * 0 < min a b * ((R : ℝ) - |(x : ℝ)|) := by
      rw [mul_zero]
      linarith [heard_nonneg ω x m n, toll_nonneg ha.le hb.le x y]
    exact lt_of_mul_lt_mul_left h2 hab.le
  have h2 : ∀ k, (x, k) ∈ near R := fun k ↦ by
    change |x| ≤ (R : ℤ)
    have h3 : ((|x| : ℤ) : ℝ) < ((R : ℤ) : ℝ) := by
      rw [Int.cast_abs, Int.cast_natCast]
      linarith
    exact (Int.cast_lt.1 h3).le
  have h3 : price a b (near R) ω m n x y < min a b * ((R : ℝ) - |(x : ℝ)|) := by
    have h4 := price_le_stay (A := near R) (m := m) (n := n) (z := x) ha.le hb.le
      (fun k _ ↦ h2 (m + k)) ω x y
    rw [toll_self, zero_add] at h4
    exact h4.trans_lt h
  have h4 : price a b (near R) (hush B ω) m n x y = price a b (near R) ω m n x y :=
    price_congr (fun e he ↦ hush_of_mem (hB he) ω) m n x y
  have h5 := price_near_eq ha.le hb.le (Set.subset_univ (near R)) h3
  have h6 := price_near_eq ha.le hb.le (Set.subset_univ (near R)) (h4.trans_lt h3)
  rw [h5, h6, h4]

/-- The way that stays where it is ends at a flat end, too. -/
theorem flat_le_heard (hp : 0 < p) (hpK : p < K) (ω : Blocks) (m n : ℕ) (x : ℤ) :
    flat K p ω m n x ≤ heard ω x m n := by
  have h1 := price_le_stay (A := Set.univ) (m := m) (n := n) (z := x) (sub_pos.2 hpK).le hp.le
    (fun _ _ ↦ Set.mem_univ _) ω x x
  rw [toll_self, zero_add, add_zero] at h1
  exact (flat_le_price K p ω m n x x).trans h1

theorem flat_hush_eq (hp : 0 < p) (hpK : p < K) {R : ℕ} (hB : near R ⊆ B) {ω : Blocks} {m n : ℕ}
    {x : ℤ} (h : 2 * heard ω x m n < min (K - p) p * ((R : ℝ) - |(x : ℝ)|)) :
    flat K p (hush B ω) m n x = flat K p ω m n x := by
  have ha := sub_pos.2 hpK
  have key : ∀ y, toll (K - p) p x y ≤ heard ω x m n →
      price (K - p) p Set.univ (hush B ω) m n x y = price (K - p) p Set.univ ω m n x y :=
    fun y hy ↦ price_hush_eq ha hp hB (by linarith)
  obtain ⟨y, hy⟩ := exists_flat hp hpK ω m n x
  obtain ⟨y', hy'⟩ := exists_flat hp hpK (hush B ω) m n x
  have t1 := toll_le_price ha.le hp.le mem_all ω m n x y
  have t2 := toll_le_price ha.le hp.le mem_all (hush B ω) m n x y'
  have b1 := flat_le_heard hp hpK ω m n x
  have b2 := (flat_le_heard hp hpK (hush B ω) m n x).trans (heard_hush_le B ω x m n)
  refine le_antisymm ?_ ?_
  · rw [← hy, ← key y (by linarith)]
    exact flat_le_price K p (hush B ω) m n x y
  · rw [← hy', key y' (by linarith)]
    exact flat_le_price K p ω m n x y'

/-! ### All prices in a window -/

/-- The clocks of the places from `-X` to `X` are the same for `ω` and `ω'`, and so are the prices
between these places, and those from there to a flat end, until the time `T`. -/
structure Same (K p : ℝ) (ω ω' : Blocks) (T X : ℕ) : Prop where
  price_eq : ∀ m n, m ≤ T → n ≤ T → ∀ x y : ℤ, |x| ≤ X → |y| ≤ X →
    price (K - p) p Set.univ ω' m n x y = price (K - p) p Set.univ ω m n x y
  flat_eq : ∀ m n, m ≤ T → n ≤ T → ∀ x : ℤ, |x| ≤ X → flat K p ω' m n x = flat K p ω m n x
  clock_eq : ∀ (x : ℤ) (k : ℕ), |x| ≤ X → ω' (x, k) = ω (x, k)

theorem eventually_lt_mul {d : ℝ} (hd : 0 < d) (c x : ℝ) :
    ∀ᶠ R : ℕ in atTop, c < d * ((R : ℝ) - x) := by
  obtain ⟨R₀, h⟩ := exists_nat_gt (c / d + x)
  filter_upwards [eventually_ge_atTop R₀] with R hR
  have h1 : (R₀ : ℝ) ≤ R := Nat.cast_le.2 hR
  have h2 : c / d < (R : ℝ) - x := by linarith
  rwa [div_lt_iff₀ hd, mul_comm] at h2

/-- **With the clocks of a large box all prices in a window are the same.** -/
theorem eventually_same (hp : 0 < p) (hpK : p < K) (ω : Blocks) (T X : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ B, near R ⊆ B → Same K p ω (hush B ω) T X := by
  have ha := sub_pos.2 hpK
  obtain ⟨F, hF⟩ : ∃ F : Finset ((ℕ × ℕ) × (ℤ × ℤ)), F =
      (Finset.range (T + 1) ×ˢ Finset.range (T + 1)) ×ˢ
        (Finset.Icc (-(X : ℤ)) X ×ˢ Finset.Icc (-(X : ℤ)) X) := ⟨_, rfl⟩
  have h1 : ∀ i ∈ F, ∀ᶠ R : ℕ in atTop,
      2 * heard ω i.2.1 i.1.1 i.1.2 + toll (K - p) p i.2.1 i.2.2 <
        min (K - p) p * ((R : ℝ) - |(i.2.1 : ℝ)|) := fun i _ ↦
    eventually_lt_mul (lt_min ha hp) _ _
  filter_upwards [(eventually_all_finset F).2 h1, eventually_ge_atTop X] with R hR hXR B hB
  have h2 : ∀ m n, m ≤ T → n ≤ T → ∀ x y : ℤ, |x| ≤ X → |y| ≤ X →
      2 * heard ω x m n + toll (K - p) p x y < min (K - p) p * ((R : ℝ) - |(x : ℝ)|) := by
    intro m n hm hn x y hx hy
    have h3 : ((m, n), (x, y)) ∈ F := by
      rw [hF]
      exact Finset.mk_mem_product
        (Finset.mk_mem_product (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)))
        (Finset.mk_mem_product (Finset.mem_Icc.2 (abs_le.1 hx)) (Finset.mem_Icc.2 (abs_le.1 hy)))
    exact hR _ h3
  refine ⟨fun m n hm hn x y hx hy ↦ ?_, fun m n hm hn x hx ↦ ?_, fun x k hx ↦ ?_⟩
  · have h3 := h2 m n hm hn x y hx hy
    exact price_hush_eq ha hp hB (by linarith [heard_nonneg ω x m n])
  · have h3 := h2 m n hm hn x x hx hx
    rw [toll_self, add_zero] at h3
    exact flat_hush_eq hp hpK hB h3
  · have h3 : (x, k) ∈ near R := hx.trans (Nat.cast_le.2 hXR)
    exact hush_of_mem (hB h3) ω

/-! ### Two families that meet well -/

/-- With fewer clocks, too, best ways stay near their start. -/
theorem abs_le_of_price_le (hp : 0 < p) (hpK : p < K) {ω : Blocks} {N t X₀ : ℕ} {x y : ℤ}
    (hX : heard ω x 0 N < X₀ * min (K - p) p)
    (h : price (K - p) p Set.univ (hush B ω) 0 t x y ≤ flat K p (hush B ω) 0 N x) :
    |y| ≤ |x| + X₀ := by
  have hd : 0 < min (K - p) p := lt_min (sub_pos.2 hpK) hp
  have h1 := toll_le_price (sub_pos.2 hpK).le hp.le mem_all (hush B ω) 0 t x y
  have h2 := (flat_le_heard hp hpK (hush B ω) 0 N x).trans (heard_hush_le B ω x 0 N)
  have h3 := min_mul_le_toll (K - p) p x y
  have h4 : |(y : ℝ) - x| < X₀ := by
    have h5 : min (K - p) p * |(y : ℝ) - x| < min (K - p) p * X₀ := by linarith
    exact lt_of_mul_lt_mul_left h5 hd.le
  have h5 : |y - x| < (X₀ : ℤ) := by
    have h6 : ((|y - x| : ℤ) : ℝ) < ((X₀ : ℤ) : ℝ) := by
      rw [Int.cast_abs, Int.cast_sub, Int.cast_natCast]
      exact h4
    exact Int.cast_lt.1 h6
  have h6 := abs_add_le (y - x) x
  rw [sub_add_cancel] at h6
  omega

/-- **If two families meet well, they do so with the clocks of a large box as well.** -/
theorem eventually_meetsWell (hp : 0 < p) (hpK : p < K) {δ : ℝ} {ω : Blocks} {l : ℤ} {N t Q : ℕ}
    (h : MeetsWell K p δ ω l N t Q) :
    ∀ᶠ R : ℕ in atTop, ∀ B, near R ⊆ B → MeetsWell K p δ (hush B ω) l N t Q := by
  obtain ⟨k, hkt, ⟨⟨y₀, h1, h2⟩, hno⟩, hQ, h3⟩ := h
  have hd : 0 < min (K - p) p := lt_min (sub_pos.2 hpK) hp
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt ((heard ω 0 0 N + heard ω l 0 N) / min (K - p) p)
  rw [div_lt_iff₀ hd] at hX₀
  have w0 : heard ω 0 0 N < X₀ * min (K - p) p := by linarith [heard_nonneg ω l 0 N]
  have wl : heard ω l 0 N < X₀ * min (K - p) p := by linarith [heard_nonneg ω 0 0 N]
  obtain ⟨X, hX⟩ : ∃ X, X = X₀ + Q + y₀.natAbs + l.natAbs := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * N + 2 * t + 2 * Q + 2 := ⟨_, rfl⟩
  have al : |l| = (l.natAbs : ℤ) := Int.abs_eq_natAbs l
  have x0 : |(0 : ℤ)| ≤ (X : ℤ) := by
    rw [abs_zero]
    omega
  have xy : |y₀| ≤ (X : ℤ) := by
    rw [Int.abs_eq_natAbs]
    omega
  have xl : |l| ≤ (X : ℤ) := by omega
  filter_upwards [eventually_same hp hpK ω T X] with R hR B hB
  have hS := hR B hB
  -- places on best ways are in the window
  have n0 : ∀ (j : ℕ) (y : ℤ) (r : ℝ), 0 ≤ r →
      price (K - p) p Set.univ (hush B ω) 0 j 0 y + r ≤ flat K p (hush B ω) 0 N 0 →
        |y| ≤ (X : ℤ) ∧ |y| ≤ (X₀ : ℤ) + |l| := by
    intro j y r hr hy
    have c1 := abs_le_of_price_le (y := y) hp hpK w0 (by linarith)
    rw [abs_zero, zero_add] at c1
    exact ⟨by omega, by omega⟩
  have nl : ∀ (j : ℕ) (y : ℤ) (r : ℝ), 0 ≤ r →
      price (K - p) p Set.univ (hush B ω) 0 j l y + r ≤ flat K p (hush B ω) 0 N l →
        |y| ≤ (X : ℤ) := by
    intro j y r hr hy
    have c1 := abs_le_of_price_le (y := y) hp hpK wl (by linarith)
    omega
  -- a place that a best way passes by, with the clocks of the box and with all clocks
  have pass : ∀ (x z : ℤ), |x| ≤ (X : ℤ) → |z| ≤ (X : ℤ) →
      (∀ (j : ℕ) (y : ℤ) (r : ℝ), 0 ≤ r →
        price (K - p) p Set.univ (hush B ω) 0 j x y + r ≤ flat K p (hush B ω) 0 N x →
          |y| ≤ (X : ℤ)) →
        PassesBy K p (hush B ω) x N (k + 1) z → PassesBy K p ω x N (k + 1) z := by
    intro x z hx hz near hby j hj
    obtain ⟨q, q1, q2⟩ := hby j hj
    have hq := near j q _ (flat_nonneg K p (hush B ω) j (N - j) q) q1.le
    rw [hS.price_eq 0 j (by omega) (by omega) x q hx hq,
      hS.flat_eq j (N - j) (by omega) (by omega) q hq,
      hS.flat_eq 0 N (by omega) (by omega) x hx] at q1
    rw [hS.price_eq j (k + 1 - j) (by omega) (by omega) q z hq hz,
      hS.flat_eq (k + 1) (N - (k + 1)) (by omega) (by omega) z hz,
      hS.flat_eq j (N - j) (by omega) (by omega) q hq, hS.clock_eq z (k + 1 - 1) hz] at q2
    exact ⟨q, q1, q2⟩
  refine ⟨k, hkt, ⟨⟨y₀, ?_, ?_⟩, fun j hj hmeet ↦ hno j hj ?_⟩, hQ, fun z hz hz0 hzl ↦ ?_⟩
  · rw [hS.price_eq 0 (k + 1) (by omega) (by omega) 0 y₀ x0 xy,
      hS.flat_eq (k + 1) (N - (k + 1)) (by omega) (by omega) y₀ xy,
      hS.flat_eq 0 N (by omega) (by omega) 0 x0]
    exact h1
  · rw [hS.price_eq 0 (k + 1) (by omega) (by omega) l y₀ xl xy,
      hS.flat_eq (k + 1) (N - (k + 1)) (by omega) (by omega) y₀ xy,
      hS.flat_eq 0 N (by omega) (by omega) l xl]
    exact h2
  · obtain ⟨y, y1, y2⟩ := hmeet
    have hy := (n0 j y _ (flat_nonneg K p (hush B ω) j (N - j) y) y1.le).1
    rw [hS.price_eq 0 j (by omega) (by omega) 0 y x0 hy,
      hS.flat_eq j (N - j) (by omega) (by omega) y hy,
      hS.flat_eq 0 N (by omega) (by omega) 0 x0] at y1
    rw [hS.price_eq 0 j (by omega) (by omega) l y xl hy,
      hS.flat_eq j (N - j) (by omega) (by omega) y hy,
      hS.flat_eq 0 N (by omega) (by omega) l xl] at y2
    exact ⟨y, y1, y2⟩
  · obtain ⟨p1, p2⟩ := hz
    obtain ⟨xz, xz'⟩ := n0 k z _ (flat_nonneg K p (hush B ω) (k + 1) (N - (k + 1)) z) p1
    rw [hS.price_eq 0 k (by omega) (by omega) 0 z x0 xz,
      hS.flat_eq (k + 1) (N - (k + 1)) (by omega) (by omega) z xz,
      hS.flat_eq 0 N (by omega) (by omega) 0 x0] at p1
    rw [hS.price_eq 0 k (by omega) (by omega) l z xl xz,
      hS.flat_eq (k + 1) (N - (k + 1)) (by omega) (by omega) z xz,
      hS.flat_eq 0 N (by omega) (by omega) l xl] at p2
    have hg := h3 z ⟨p1, p2⟩ (pass 0 z x0 xz (fun j y r hr hy ↦ (n0 j y r hr hy).1) hz0)
      (pass l z xl xz nl hzl)
    intro x y hx hy
    have c0 := abs_le.1 xz'
    have c1 := abs_le.1 hx
    have c2 := abs_le.1 hy
    have ax : |x| ≤ (X : ℤ) := abs_le.2 ⟨by omega, by omega⟩
    have ay : |y| ≤ (X : ℤ) := abs_le.2 ⟨by omega, by omega⟩
    rw [hS.price_eq (k - Q) Q (by omega) (by omega) x y ax ay,
      hS.price_eq (k - Q) (2 * Q + 1) (by omega) (by omega) x y ax ay,
      hS.price_eq (k + 1) Q (by omega) (by omega) x y ax ay]
    exact hg x y hx hy

theorem measurable_meetsAt (K p : ℝ) (l : ℤ) (N t : ℕ) :
    Measurable fun ω ↦ MeetsAt K p ω l N t := by
  have h : ∀ x y : ℤ, Measurable fun ω ↦ price (K - p) p Set.univ ω 0 t x y +
      flat K p ω t (N - t) y = flat K p ω 0 N x := fun x y ↦
    ((measurable_price (K - p) p Set.univ 0 t x y).add (measurable_flat K p t (N - t) y)).eq
      (measurable_flat K p 0 N x)
  exact Measurable.exists fun y ↦ (h 0 y).and (h l y)

theorem measurable_passesBy (K p : ℝ) (x : ℤ) (N s : ℕ) (z : ℤ) :
    Measurable fun ω ↦ PassesBy K p ω x N s z := by
  have h1 : ∀ (t : ℕ) (q : ℤ), Measurable fun ω ↦ price (K - p) p Set.univ ω 0 t x q +
      flat K p ω t (N - t) q = flat K p ω 0 N x := fun t q ↦
    ((measurable_price (K - p) p Set.univ 0 t x q).add (measurable_flat K p t (N - t) q)).eq
      (measurable_flat K p 0 N x)
  have h2 : ∀ (t : ℕ) (q : ℤ), Measurable fun ω ↦ price (K - p) p Set.univ ω t (s - t) q z +
      flat K p ω s (N - s) z ≤ flat K p ω t (N - t) q + ((ω (z, s - 1)).1 : ℝ) := fun t q ↦
    measurableSet_setOf.1 (measurableSet_le
      ((measurable_price (K - p) p Set.univ t (s - t) q z).add (measurable_flat K p s (N - s) z))
      ((measurable_flat K p t (N - t) q).add (measurable_number_at (z, s - 1))))
  exact Measurable.forall fun t ↦ measurable_const.imp
    (Measurable.exists fun q ↦ (h1 t q).and (h2 t q))

theorem measurable_meetsWellIn (K p δ : ℝ) (l : ℤ) (N Q k : ℕ) :
    Measurable fun ω ↦ MeetsWellIn K p δ ω l N Q k := by
  have h1 : ∀ x z : ℤ, Measurable fun ω ↦ price (K - p) p Set.univ ω 0 k x z +
      flat K p ω (k + 1) (N - (k + 1)) z ≤ flat K p ω 0 N x := fun x z ↦
    measurableSet_setOf.1 (measurableSet_le
      ((measurable_price (K - p) p Set.univ 0 k x z).add (measurable_flat K p (k + 1) _ z))
      (measurable_flat K p 0 N x))
  have h2 : ∀ (m n : ℕ) (x y : ℤ) (c d : ℝ), Measurable fun ω ↦
      |price (K - p) p Set.univ ω m n x y - c| ≤ d := fun m n x y c d ↦
    measurableSet_setOf.1 (measurableSet_le
      (measurable_norm.comp ((measurable_price (K - p) p Set.univ m n x y).sub_const c))
      measurable_const)
  have h3 : ∀ z : ℤ, Measurable fun ω ↦ Passes K p ω l N k z := fun z ↦ (h1 0 z).and (h1 l z)
  have h4 : ∀ z : ℤ, Measurable fun ω ↦ GoodPlace K p δ ω Q k z := fun z ↦
    Measurable.forall fun x ↦ Measurable.forall fun y ↦ measurable_const.imp
      (measurable_const.imp ((h2 _ _ x y _ _).and ((h2 _ _ x y _ _).and (h2 _ _ x y _ _))))
  have h5 : Measurable fun ω ↦ FirstMeetsAt K p ω l N (k + 1) :=
    (measurable_meetsAt K p l N (k + 1)).and (Measurable.forall fun j ↦
      measurable_const.imp (measurable_meetsAt K p l N j).not)
  exact h5.and (measurable_const.and (Measurable.forall fun z ↦ (h3 z).imp
    ((measurable_passesBy K p 0 N (k + 1) z).imp
      ((measurable_passesBy K p l N (k + 1) z).imp (h4 z)))))

theorem measurable_meetsWell (K p δ : ℝ) (l : ℤ) (N t Q : ℕ) :
    Measurable fun ω ↦ MeetsWell K p δ ω l N t Q :=
  Measurable.exists fun k ↦ measurable_const.and (measurable_meetsWellIn K p δ l N Q k)

/-! ### Limits -/

theorem integrable_flat (hp : 0 < p) (hpK : p < K) (m n : ℕ) (x : ℤ) :
    Integrable (fun ω ↦ flat K p ω m n x) blockLaw := by
  refine (integrable_heard x m n).mono' (measurable_flat K p m n x).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (flat_nonneg K p ω m n x)]
  exact flat_le_heard hp hpK ω m n x

/-- All places are alike. -/
theorem integral_flat_eq (K p : ℝ) (N : ℕ) (x : ℤ) :
    ∫ ω, flat K p ω 0 N x ∂blockLaw = ∫ ω, flat K p ω 0 N 0 ∂blockLaw := by
  have h1 : Measurable (shift x 0) := measurable_pi_iff.2 fun e ↦ measurable_pi_apply _
  have h2 := integral_map (μ := blockLaw) h1.aemeasurable
    (measurable_flat K p 0 N 0).aestronglyMeasurable
  rw [map_shift] at h2
  rw [h2]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have h3 := flat_shift K p ω x 0 0 N 0
  simp only [zero_add] at h3
  exact h3.symm

theorem measurable_min_flat (K p : ℝ) (N : ℕ) (l : ℤ) (c : ℝ) :
    Measurable fun ω ↦ min (flat K p ω 0 N 0) (flat K p ω 0 N l + c) :=
  (measurable_flat K p 0 N 0).min ((measurable_flat K p 0 N l).add_const c)

/-- A bound that doesn't depend on the box. -/
theorem abs_min_flat_hush_le (hp : 0 < p) (hpK : p < K) (B : Set (ℤ × ℕ)) (ω : Blocks) (N : ℕ)
    (l : ℤ) (c : ℝ) : |min (flat K p (hush B ω) 0 N 0) (flat K p (hush B ω) 0 N l + c)| ≤
      heard ω 0 0 N + heard ω l 0 N + |c| := by
  have h1 : ∀ x, |flat K p (hush B ω) 0 N x| ≤ heard ω x 0 N := fun x ↦ by
    rw [abs_of_nonneg (flat_nonneg K p (hush B ω) 0 N x)]
    exact (flat_le_heard hp hpK (hush B ω) 0 N x).trans (heard_hush_le B ω x 0 N)
  have h2 := h1 0
  have h3 := h1 l
  have h4 := abs_add_le (flat K p (hush B ω) 0 N l) c
  have h5 := heard_nonneg ω 0 0 N
  have h6 := heard_nonneg ω l 0 N
  have h7 := abs_nonneg c
  rcases min_choice (flat K p (hush B ω) 0 N 0) (flat K p (hush B ω) 0 N l + c) with e | e <;>
    rw [e] <;> linarith

theorem integrable_min_flat_hush (hp : 0 < p) (hpK : p < K) (B : Set (ℤ × ℕ)) (N : ℕ) (l : ℤ)
    (c : ℝ) : Integrable (fun ω ↦ min (flat K p (hush B ω) 0 N 0) (flat K p (hush B ω) 0 N l + c))
      blockLaw := by
  refine (((integrable_heard 0 0 N).add (integrable_heard l 0 N)).add
    (integrable_const |c|)).mono'
      ((measurable_min_flat K p N l c).comp (measurable_hush B)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
  exact abs_min_flat_hush_le hp hpK B ω N l c

/-- **The boxes grow:** the mean of the smaller one of two prices, with a handicap. -/
theorem tendsto_integral_min (hp : 0 < p) (hpK : p < K) (N : ℕ) (l : ℤ) (c : ℝ)
    {B : ℕ → Set (ℤ × ℕ)} (hB : ∀ R, near R ⊆ B R) :
    Tendsto (fun R ↦ ∫ ω, min (flat K p (hush (B R) ω) 0 N 0) (flat K p (hush (B R) ω) 0 N l + c)
      ∂blockLaw) atTop
        (𝓝 (∫ ω, min (flat K p ω 0 N 0) (flat K p ω 0 N l + c) ∂blockLaw)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun ω ↦ heard ω 0 0 N + heard ω l 0 N + |c|)
    (fun R ↦ (integrable_min_flat_hush hp hpK (B R) N l c).aestronglyMeasurable)
    (((integrable_heard 0 0 N).add (integrable_heard l 0 N)).add (integrable_const |c|))
    (fun R ↦ ae_of_all _ fun ω ↦ abs_min_flat_hush_le hp hpK (B R) ω N l c)
    (ae_of_all _ fun ω ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_same hp hpK ω N l.natAbs] with R hR
  have hS := hR (B R) (hB R)
  rw [hS.flat_eq 0 N (Nat.zero_le N) le_rfl 0 (by rw [abs_zero]; omega),
    hS.flat_eq 0 N (Nat.zero_le N) le_rfl l (Int.abs_eq_natAbs l).le]

/-- **The boxes grow:** the probability that two families meet well. -/
theorem tendsto_meetsWell (hp : 0 < p) (hpK : p < K) (δ : ℝ) (l : ℤ) (N t Q : ℕ)
    {B : ℕ → Set (ℤ × ℕ)} (hB : ∀ R, near R ⊆ B R) :
    Tendsto (fun R ↦ blockLaw.real {ω | MeetsWell K p δ ω l N t Q ∧
      MeetsWell K p δ (hush (B R) ω) l N t Q}) atTop
        (𝓝 (blockLaw.real {ω | MeetsWell K p δ ω l N t Q})) := by
  classical
  have m1 : MeasurableSet {ω | MeetsWell K p δ ω l N t Q} :=
    measurableSet_setOf.2 (measurable_meetsWell K p δ l N t Q)
  have m2 : ∀ R, MeasurableSet {ω | MeetsWell K p δ ω l N t Q ∧
      MeetsWell K p δ (hush (B R) ω) l N t Q} := fun R ↦
    m1.inter (measurable_hush (B R) m1)
  have h1 : Tendsto (fun R ↦ ∫ ω, {ω | MeetsWell K p δ ω l N t Q ∧
      MeetsWell K p δ (hush (B R) ω) l N t Q}.indicator (1 : Blocks → ℝ) ω ∂blockLaw) atTop
        (𝓝 (∫ ω, {ω | MeetsWell K p δ ω l N t Q}.indicator (1 : Blocks → ℝ) ω ∂blockLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun R ↦ (measurable_one.indicator (m2 R)).aestronglyMeasurable) (integrable_const 1)
      (fun R ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · refine (norm_indicator_le_norm_self _ ω).trans (le_of_eq ?_)
      rw [Pi.one_apply, norm_one]
    · refine tendsto_const_nhds.congr' ?_
      by_cases h : MeetsWell K p δ ω l N t Q
      · filter_upwards [eventually_meetsWell hp hpK h] with R hR
        have h2 : ω ∈ {ω | MeetsWell K p δ ω l N t Q} := h
        have h3 : ω ∈ {ω | MeetsWell K p δ ω l N t Q ∧
            MeetsWell K p δ (hush (B R) ω) l N t Q} := ⟨h, hR (B R) (hB R)⟩
        rw [Set.indicator_of_mem h2, Set.indicator_of_mem h3]
      · refine Eventually.of_forall fun R ↦ ?_
        have h2 : ω ∉ {ω | MeetsWell K p δ ω l N t Q} := h
        have h3 : ω ∉ {ω | MeetsWell K p δ ω l N t Q ∧
            MeetsWell K p δ (hush (B R) ω) l N t Q} := fun h4 ↦ h h4.1
        exact (Set.indicator_of_notMem h2 _).trans (Set.indicator_of_notMem h3 _).symm
  rw [integral_indicator_one m1] at h1
  simp only [integral_indicator_one (m2 _)] at h1
  exact h1

end KExclusionFlux.KExclusion.Price
