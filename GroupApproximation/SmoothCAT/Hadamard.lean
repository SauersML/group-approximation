import GroupApproximation.SmoothCAT.Statement

/-!
# Hadamard spaces: the two inequalities that averaging needs

`IsHadamard Y` says that any two points of `Y` are joined by a geodesic segment and that the
inequality of Stewart (Bruhat and Tits) holds for its points. Every CAT(0) space in the sense of
`Statement.lean` satisfies it (`IsHadamard.of_isCAT`). From it we prove

* `IsHadamard.dist_seg_le`: two segments from one point contract linearly;
* `IsHadamard.dist_mid_mid_sq_le`: the inequality for midpoints that makes averaging contract;
* `IsHadamard.exists_barycentre`: finitely many weighted points of a complete space have a
  barycentre.
-/

open scoped BigOperators
open Filter Topology

namespace SmoothCAT

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Geodesic segments exist and satisfy the inequality of Stewart, with equality in the Euclidean
plane: if `m` divides the segment from `x` to `y` in the ratio `t : 1 - t`, then
`d(z, m)² ≤ (1 - t) d(z, x)² + t d(z, y)² - t (1 - t) d(x, y)²`. -/
structure IsHadamard (Y : Type*) [MetricSpace Y] : Prop where
  seg : ∀ x y : Y, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ m, dist x m = t * dist x y ∧ dist m y = (1 - t) * dist x y
  stewart : ∀ x y m z : Y, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist x m = t * dist x y → dist m y = (1 - t) * dist x y →
    dist z m ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem dist_plane (a b c d : ℝ) :
    dist (!₂[a, b] : Plane) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- A CAT(0) space is a Hadamard space in the sense of `IsHadamard`. -/
theorem IsHadamard.of_isCAT {Y : Type*} [MetricSpace Y] (h : IsCAT Plane Y) : IsHadamard Y where
  seg x y t ht := by
    obtain ⟨γ, h0, h1, hγ⟩ := h.geodesic x y
    have hd : 0 ≤ dist x y := dist_nonneg
    have ht0 : (0 : ℝ) ∈ Set.Icc 0 (dist x y) := ⟨le_rfl, hd⟩
    have ht1 : dist x y ∈ Set.Icc 0 (dist x y) := ⟨hd, le_rfl⟩
    have htd : t * dist x y ∈ Set.Icc 0 (dist x y) :=
      ⟨mul_nonneg ht.1 hd, mul_le_of_le_one_left hd ht.2⟩
    refine ⟨γ (t * dist x y), ?_, ?_⟩
    · have e := hγ 0 ht0 _ htd
      rw [h0, zero_sub, abs_neg, abs_of_nonneg htd.1] at e
      exact e
    · have e := hγ _ htd _ ht1
      rw [h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 htd.2)] at e
      rw [e]
      ring
  stewart x y m z t ht hxm hmy := by
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with hd | hd
    · have hxy : x = y := dist_eq_zero.1 hd.symm
      have hx : x = m := dist_eq_zero.1 (by rw [hxm, ← hd, mul_zero])
      subst hxy
      subst hx
      rw [dist_self]
      exact le_of_eq (by ring)
    · have t1 : dist x z ≤ dist x y + dist y z := dist_triangle x y z
      have t2 : dist x y ≤ dist x z + dist y z := by
        have := dist_triangle x z y
        rwa [dist_comm z y] at this
      have t3 : dist y z ≤ dist x y + dist x z := by
        have := dist_triangle y x z
        rwa [dist_comm y x] at this
      have hp0 : 0 ≤ dist x z := dist_nonneg
      have hq0 : 0 ≤ dist y z := dist_nonneg
      obtain ⟨d, hddef⟩ : ∃ d, d = dist x y := ⟨_, rfl⟩
      obtain ⟨p, hpdef⟩ : ∃ p, p = dist x z := ⟨_, rfl⟩
      obtain ⟨q, hqdef⟩ : ∃ q, q = dist y z := ⟨_, rfl⟩
      rw [← hddef] at hd hxm hmy t1 t2 t3
      rw [← hpdef] at t1 t2 t3 hp0
      rw [← hqdef] at t1 t2 t3 hq0
      have hd2 : 2 * d ≠ 0 := by positivity
      obtain ⟨a, ha⟩ : ∃ a : ℝ, 2 * d * a = p ^ 2 + d ^ 2 - q ^ 2 :=
        ⟨(p ^ 2 + d ^ 2 - q ^ 2) / (2 * d), by
          rw [mul_div_assoc', mul_div_cancel_left₀ _ hd2]⟩
      have a1 : a ≤ p := by
        have : 2 * d * a ≤ 2 * d * p := by nlinarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 t2)]
        exact le_of_mul_le_mul_left this (by positivity)
      have a2 : -p ≤ a := by
        have : 2 * d * -p ≤ 2 * d * a := by nlinarith [mul_self_le_mul_self hq0 t3]
        exact le_of_mul_le_mul_left this (by positivity)
      have hb0 : 0 ≤ p ^ 2 - a ^ 2 := by
        have : 0 ≤ (p - a) * (p + a) := mul_nonneg (by linarith) (by linarith)
        linarith [this, show (p - a) * (p + a) = p ^ 2 - a ^ 2 by ring]
      obtain ⟨b, hb⟩ : ∃ b : ℝ, b ^ 2 = p ^ 2 - a ^ 2 := ⟨√(p ^ 2 - a ^ 2), Real.sq_sqrt hb0⟩
      have htd : 0 ≤ t * d := mul_nonneg ht.1 hd.le
      have htd' : 0 ≤ (1 - t) * d := mul_nonneg (sub_nonneg.2 ht.2) hd.le
      have key := h.thin x y z m z !₂[0, 0] !₂[d, 0] !₂[a, b] !₂[t * d, 0] !₂[a, b]
        (by unfold Between; rw [hxm, hmy, ← hddef]; ring)
        (by unfold Between; rw [dist_self, add_zero])
        (by
          rw [dist_plane, show ((0 : ℝ) - d) ^ 2 + (0 - 0) ^ 2 = d ^ 2 by ring,
            Real.sqrt_sq hd.le, hddef])
        (by
          rw [dist_plane, show (d - a) ^ 2 + (0 - b) ^ 2 = q ^ 2 by linear_combination hb - ha,
            Real.sqrt_sq hq0, hqdef])
        (by
          rw [dist_plane, show (0 - a) ^ 2 + (0 - b) ^ 2 = p ^ 2 by linear_combination hb,
            Real.sqrt_sq hp0, hpdef])
        (by
          rw [dist_plane, show (0 - t * d) ^ 2 + ((0 : ℝ) - 0) ^ 2 = (t * d) ^ 2 by ring,
            Real.sqrt_sq htd, hxm])
        (by
          rw [dist_plane,
            show (t * d - d) ^ 2 + ((0 : ℝ) - 0) ^ 2 = ((1 - t) * d) ^ 2 by ring,
            Real.sqrt_sq htd', hmy])
        (by
          rw [dist_plane, show (0 - a) ^ 2 + (0 - b) ^ 2 = p ^ 2 by linear_combination hb,
            Real.sqrt_sq hp0, hpdef])
        (by rw [dist_self, dist_self])
      rw [dist_plane] at key
      have key2 := pow_le_pow_left₀ dist_nonneg key 2
      rw [Real.sq_sqrt (by positivity)] at key2
      rw [dist_comm z m, dist_comm z x, dist_comm z y, ← hpdef, ← hqdef, ← hddef]
      refine key2.trans (le_of_eq ?_)
      linear_combination hb - t * ha

namespace IsHadamard

variable {Y : Type*} [MetricSpace Y]

/-- Two segments that start at `b` contract linearly towards `b`. -/
theorem dist_seg_le (h : IsHadamard Y) {b y z m m' : Y} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h1 : dist b m = t * dist b y) (h2 : dist m y = (1 - t) * dist b y)
    (h1' : dist b m' = t * dist b z) (h2' : dist m' z = (1 - t) * dist b z) :
    dist m m' ≤ t * dist y z := by
  have k1 := h.stewart b y m z t ht h1 h2
  have k2 := h.stewart b z m' m t ht h1' h2'
  rw [dist_comm z m, dist_comm z b, dist_comm z y] at k1
  rw [dist_comm m b, h1] at k2
  have k3 : dist m m' ^ 2 ≤ (t * dist y z) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left k1 ht.1]
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg ht.1 dist_nonneg)).1 k3

/-- `c` is a midpoint of `x` and `y`. -/
def IsMid (x y c : Y) : Prop := dist x c = 1 / 2 * dist x y ∧ dist c y = 1 / 2 * dist x y

theorem exists_isMid (h : IsHadamard Y) (x y : Y) : ∃ c, IsMid x y c := by
  obtain ⟨c, h1, h2⟩ := h.seg x y (1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨c, h1, by rw [h2]; norm_num⟩

theorem mid_sq_le (h : IsHadamard Y) {x y c : Y} (hc : IsMid x y c) (z : Y) :
    dist z c ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4 := by
  have k := h.stewart x y c z (1 / 2) ⟨by norm_num, by norm_num⟩ hc.1
    (by rw [hc.2]; norm_num)
  linarith

/-- In a quadrilateral the squares of the two diagonals `a c`, `b d` have a sum at most that of the
squares of the four sides. -/
theorem quadrilateral (h : IsHadamard Y) (a b c d : Y) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  obtain ⟨m, hm⟩ := h.exists_isMid a c
  have k1 := h.mid_sq_le hm b
  have k2 := h.mid_sq_le hm d
  have k3 : dist b d ≤ dist b m + dist d m := by
    have := dist_triangle b m d
    rwa [dist_comm m d] at this
  have k4 : dist b d ^ 2 ≤ (dist b m + dist d m) ^ 2 := pow_le_pow_left₀ dist_nonneg k3 2
  rw [dist_comm b a] at k1
  rw [dist_comm d c] at k2
  nlinarith [sq_nonneg (dist b m - dist d m)]

/-- The midpoint `p` of `a, a'` and the midpoint `q` of `b, b'`: their distance is controlled by
the two mixed distances. -/
theorem dist_mid_mid_sq_le (h : IsHadamard Y) {a a' b b' p q : Y} (hp : IsMid a a' p)
    (hq : IsMid b b' q) : dist p q ^ 2 ≤ (dist a' b ^ 2 + dist a b' ^ 2) / 2 := by
  have k1 := h.mid_sq_le hq p
  have k2 := h.mid_sq_le hp b
  have k3 := h.mid_sq_le hp b'
  have k4 := h.quadrilateral a' a b' b
  rw [dist_comm p b, dist_comm p b'] at k1
  rw [dist_comm b a, dist_comm b a'] at k2
  rw [dist_comm b' a, dist_comm b' a'] at k3
  rw [dist_comm a' a, dist_comm b' b, dist_comm b a'] at k4
  linarith

/-- The weighted sum of the squares of the distances from `x` to the points `y i`. -/
def spread {ι : Type*} [Fintype ι] (m : ι → ℝ) (y : ι → Y) (x : Y) : ℝ :=
  ∑ i, m i * dist (y i) x ^ 2

theorem continuous_spread {ι : Type*} [Fintype ι] (m : ι → ℝ) (y : ι → Y) :
    Continuous (spread m y) := by
  unfold spread
  fun_prop

/-- Finitely many points with weights `m i ≥ 0`, not all zero, have a barycentre: a point where the
weighted sum of the squares of the distances is smallest. -/
theorem exists_barycentre [CompleteSpace Y] [Nonempty Y] (h : IsHadamard Y) {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (hW : 0 < ∑ i, m i) (y : ι → Y) :
    ∃ b, ∀ x, spread m y b ≤ spread m y x := by
  set W := ∑ i, m i with hWdef
  have F0 : ∀ x, 0 ≤ spread m y x := fun x =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)
  have bdd : BddBelow (Set.range (spread m y)) := ⟨0, by rintro _ ⟨x, rfl⟩; exact F0 x⟩
  set I := ⨅ x, spread m y x with hIdef
  have hI : ∀ x, I ≤ spread m y x := fun x => ciInf_le bdd x
  have mid : ∀ x x', W / 4 * dist x x' ^ 2 ≤ (spread m y x + spread m y x') / 2 - I := by
    intro x x'
    obtain ⟨c, hc⟩ := h.exists_isMid x x'
    have k : spread m y c ≤ (spread m y x + spread m y x') / 2 - W / 4 * dist x x' ^ 2 := by
      have e : (spread m y x + spread m y x') / 2 - W / 4 * dist x x' ^ 2 =
          ∑ i, m i * (dist (y i) x ^ 2 / 2 + dist (y i) x' ^ 2 / 2 - dist x x' ^ 2 / 4) := by
        unfold spread
        rw [hWdef, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, Finset.sum_mul,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.mid_sq_le hc (y i)) (hm i)
    linarith [hI c]
  have ex : ∀ n : ℕ, ∃ x, spread m y x < I + 1 / ((n : ℝ) + 1) := fun n =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
  choose u hu using ex
  have cau : CauchySeq u := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => √(4 / W * (1 / ((N : ℝ) + 1))))
      (fun n k N hn hk => ?_) ?_
    · refine Real.le_sqrt_of_sq_le ?_
      have e1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      have e2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
      have e3 : W / 4 * dist (u n) (u k) ^ 2 ≤ 1 / ((N : ℝ) + 1) := by
        linarith [mid (u n) (u k), hu n, hu k]
      rw [div_mul_eq_mul_div, le_div_iff₀ hW]
      linarith
    · have e : Tendsto (fun N : ℕ => 4 / W * (1 / ((N : ℝ) + 1))) atTop (𝓝 (4 / W * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
      have e' := (Real.continuous_sqrt.tendsto _).comp e
      rw [mul_zero, Real.sqrt_zero] at e'
      exact e'
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete cau
  have lim : Tendsto (fun n => spread m y (u n)) atTop (𝓝 (spread m y b)) :=
    ((continuous_spread m y).tendsto b).comp hb
  have le : spread m y b ≤ I := by
    have l2 : Tendsto (fun n : ℕ => I + 1 / ((n : ℝ) + 1)) atTop (𝓝 (I + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at l2
    exact le_of_tendsto_of_tendsto' lim l2 fun n => (hu n).le
  exact ⟨b, fun x => le.trans (hI x)⟩

end IsHadamard

end SmoothCAT
