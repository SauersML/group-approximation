import GroupApproximation.SmoothCAT.Statement

/-!
# Compact spaces with intermediate points are geodesic

* `exists_between_of_approx`: in a compact metric space, a point that divides the distance of `x` and
  `y` exactly exists, if such points exist up to every `ε > 0`.
* `isGeodesicSpace_of_seg`: a compact metric space in which every distance can be divided is a geodesic
  space in the sense of `IsGeodesicSpace`. The geodesic is a limit of finer and finer divisions, along
  an ultrafilter.
-/

open Filter
open scoped Topology

namespace SmoothCAT

variable {P : Type*} [MetricSpace P]

theorem exists_between_of_approx [CompactSpace P] {x y : P} {s : ℝ}
    (h : ∀ ε > 0, ∃ p, dist x p ≤ s + ε ∧ dist p y ≤ dist x y - s + ε) :
    ∃ p, dist x p = s ∧ dist p y = dist x y - s := by
  choose p h1 h2 using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq p
  have e : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have k1 : dist x a ≤ s := by
    have l1 : Tendsto (fun n => dist x (p (φ n))) atTop (𝓝 (dist x a)) := tendsto_const_nhds.dist ha
    have l2 : Tendsto (fun n => s + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (s + 0)) :=
      tendsto_const_nhds.add e
    rw [add_zero] at l2
    exact le_of_tendsto_of_tendsto' l1 l2 fun n => h1 (φ n)
  have k2 : dist a y ≤ dist x y - s := by
    have l1 : Tendsto (fun n => dist (p (φ n)) y) atTop (𝓝 (dist a y)) := ha.dist tendsto_const_nhds
    have l2 : Tendsto (fun n => dist x y - s + 1 / ((φ n : ℝ) + 1)) atTop
        (𝓝 (dist x y - s + 0)) := tendsto_const_nhds.add e
    rw [add_zero] at l2
    exact le_of_tendsto_of_tendsto' l1 l2 fun n => h2 (φ n)
  have k3 := dist_triangle x a y
  exact ⟨a, by linarith, by linarith⟩

/-- Steps of length `δ` on the way from `x` to `y`. -/
theorem exists_steps {x y : P} (seg : ∀ z : P, ∀ s ∈ Set.Icc 0 (dist z y),
    ∃ p, dist z p = s ∧ dist p y = dist z y - s) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ q : ℕ → P, q 0 = x ∧ (∀ k : ℕ, k * δ ≤ dist x y → dist (q k) y = dist x y - k * δ) ∧
      ∀ i j : ℕ, i ≤ j → j * δ ≤ dist x y → dist (q i) (q j) = ((j : ℝ) - i) * δ := by
  choose f f1 f2 using fun z =>
    seg z (min δ (dist z y)) ⟨le_min hδ dist_nonneg, min_le_right _ _⟩
  obtain ⟨q, q0, q1⟩ : ∃ q : ℕ → P, q 0 = x ∧ ∀ k, q (k + 1) = f (q k) :=
    ⟨fun k => Nat.rec x (fun _ z => f z) k, rfl, fun _ => rfl⟩
  have a : ∀ k : ℕ, k * δ ≤ dist x y → dist (q k) y = dist x y - k * δ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [q0, Nat.cast_zero, zero_mul, sub_zero]
    | succ k ih =>
      intro h
      have e : ((k + 1 : ℕ) : ℝ) * δ = k * δ + δ := by
        push_cast
        ring
      rw [e] at h ⊢
      have i := ih (by linarith)
      rw [q1, f2, i, min_eq_left (by linarith)]
      ring
  have b : ∀ k : ℕ, dist (q k) (q (k + 1)) ≤ δ := fun k => by
    rw [q1, f1]
    exact min_le_left _ _
  have c : ∀ i m : ℕ, dist (q i) (q (i + m)) ≤ m * δ := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : ((m + 1 : ℕ) : ℝ) * δ = m * δ + δ := by
        push_cast
        ring
      rw [e]
      exact (dist_triangle _ (q (i + m)) _).trans (add_le_add ih (b (i + m)))
  refine ⟨q, q0, a, fun i j hij hj => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  have e : ((i + m : ℕ) : ℝ) * δ = i * δ + m * δ := by
    push_cast
    ring
  have e' : (((i + m : ℕ) : ℝ) - i) * δ = m * δ := by
    push_cast
    ring
  have m0 : 0 ≤ (m : ℝ) * δ := mul_nonneg m.cast_nonneg hδ
  have k2 := a (i + m) hj
  rw [e] at hj k2
  have k1 := a i (by linarith)
  have k4 := dist_triangle (q i) (q (i + m)) y
  rw [e']
  exact le_antisymm (c i m) (by linarith)

/-- A compact metric space in which every distance can be divided is geodesic. -/
theorem isGeodesicSpace_of_seg [CompactSpace P]
    (seg : ∀ x y : P, ∀ s ∈ Set.Icc 0 (dist x y), ∃ p, dist x p = s ∧ dist p y = dist x y - s) :
    IsGeodesicSpace P := by
  intro x y
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h | h
  · refine ⟨fun _ => x, rfl, dist_eq_zero.1 h.symm, fun s hs t ht => ?_⟩
    rw [← h] at hs ht
    have h1 : s = 0 := le_antisymm hs.2 hs.1
    have h2 : t = 0 := le_antisymm ht.2 ht.1
    rw [h1, h2, dist_self, sub_zero, abs_zero]
  obtain ⟨D, hD⟩ : ∃ D, D = dist x y := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  have δ0 : ∀ n : ℕ, 0 < D / ((n : ℝ) + 1) := fun n => div_pos h (Nat.cast_add_one_pos n)
  choose q q0 q1 q2 using fun n : ℕ =>
    exists_steps (x := x) (fun z s hs => seg z y s hs) (δ0 n).le
  rw [← hD] at q1 q2
  -- the division with `n + 1` steps, as a function of the time
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ → P, ∀ n t, g n t = q n ⌊t / (D / ((n : ℝ) + 1))⌋₊ :=
    ⟨_, fun _ _ => rfl⟩
  have fl1 : ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      (⌊t / (D / ((n : ℝ) + 1))⌋₊ : ℝ) * (D / ((n : ℝ) + 1)) ≤ t := fun n t ht =>
    (le_div_iff₀ (δ0 n)).1 (Nat.floor_le (div_nonneg ht (δ0 n).le))
  have fl2 : ∀ (n : ℕ) (t : ℝ),
      t < (⌊t / (D / ((n : ℝ) + 1))⌋₊ : ℝ) * (D / ((n : ℝ) + 1)) + D / ((n : ℝ) + 1) := by
    intro n t
    have k := (div_lt_iff₀ (δ0 n)).1 (Nat.lt_floor_add_one (t / (D / ((n : ℝ) + 1))))
    linarith
  have lim0 : Tendsto (fun n : ℕ => D / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) := by
    have k := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul D
    rw [mul_zero] at k
    have k' : Tendsto (fun n : ℕ => D / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      k.congr fun n => mul_one_div D _
    exact k'.mono_left (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
  have ex : ∀ t, ∃ a, Tendsto (fun n => g n t) (hyperfilter ℕ) (𝓝 a) := by
    intro t
    have k := ((hyperfilter ℕ).map fun n => g n t).le_nhds_lim
    rw [Ultrafilter.coe_map] at k
    exact ⟨_, k⟩
  choose γ hγ using ex
  have key : ∀ s t, 0 ≤ s → s ≤ t → t ≤ D → dist (γ s) (γ t) = t - s := by
    intro s t hs hst htD
    have e : ∀ n, dist (g n s) (g n t) =
        (⌊t / (D / ((n : ℝ) + 1))⌋₊ : ℝ) * (D / ((n : ℝ) + 1)) -
          (⌊s / (D / ((n : ℝ) + 1))⌋₊ : ℝ) * (D / ((n : ℝ) + 1)) := by
      intro n
      rw [hg, hg, q2 n _ _ (Nat.floor_mono (div_le_div_of_nonneg_right hst (δ0 n).le))
        ((fl1 n t (hs.trans hst)).trans htD), sub_mul]
    have l1 := (hγ s).dist (hγ t)
    have l2 : Tendsto (fun n => dist (g n s) (g n t)) (hyperfilter ℕ) (𝓝 (t - s)) := by
      have m1 : Tendsto (fun n : ℕ => t - s - D / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 (t - s)) := by
        have k := (tendsto_const_nhds (x := t - s)).sub lim0
        rwa [sub_zero] at k
      have m2 : Tendsto (fun n : ℕ => t - s + D / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 (t - s)) := by
        have k := (tendsto_const_nhds (x := t - s)).add lim0
        rwa [add_zero] at k
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le m1 m2 (fun n => ?_) (fun n => ?_)
      · show t - s - D / ((n : ℝ) + 1) ≤ dist (g n s) (g n t)
        rw [e]
        linarith [fl2 n t, fl1 n s hs]
      · show dist (g n s) (g n t) ≤ t - s + D / ((n : ℝ) + 1)
        rw [e]
        linarith [fl2 n s, fl1 n t (hs.trans hst)]
    exact tendsto_nhds_unique l1 l2
  have start : γ 0 = x := by
    have k : ∀ n, g n 0 = x := fun n => by
      rw [hg, zero_div, Nat.floor_zero, q0]
    have l := hγ 0
    simp only [k] at l
    exact tendsto_nhds_unique l tendsto_const_nhds
  refine ⟨γ, start, ?_, fun s hs t ht => ?_⟩
  · have l1 : Tendsto (fun n => dist (g n D) y) (hyperfilter ℕ) (𝓝 (dist (γ D) y)) :=
      (hγ D).dist tendsto_const_nhds
    have l2 : Tendsto (fun n => dist (g n D) y) (hyperfilter ℕ) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim0
        (fun n => dist_nonneg) (fun n => ?_)
      show dist (g n D) y ≤ D / ((n : ℝ) + 1)
      rw [hg, q1 n _ (fl1 n D h.le)]
      linarith [fl2 n D]
    exact dist_eq_zero.1 (tendsto_nhds_unique l1 l2)
  · rcases le_total s t with hst | hst
    · rw [key s t hs.1 hst ht.2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    · rw [dist_comm, key t s ht.1 hst hs.2, abs_of_nonneg (sub_nonneg.2 hst)]

end SmoothCAT
