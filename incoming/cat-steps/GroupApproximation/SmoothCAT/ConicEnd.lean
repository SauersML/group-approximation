import GroupApproximation.Brown.InverseLimit
import GroupApproximation.SmoothCAT.ConicParts

/-!
# The boundary at infinity as an inverse limit of spheres

Let `Y` be a CAT(-1) space, `o` a point, and `r 0 < r 1 < …` radii that tend to infinity. The
segments to `o` map the sphere of radius `r (n + 1)` around `o` to the sphere of radius `r n`.

* `IsHyperbolic.contract`: moving two points at the same distance from `o` towards `o`, by the same
  amount, does not increase their distance.
* `IsHyperbolic.nonempty_rays`: the inverse limit of the spheres is the space of rays from `o`.
* `IsConeAt.nonempty_sphere`: in a cone the small spheres are homeomorphic to the link.
* `boundaryOfSteps`: if the maps between the spheres are uniform limits of homeomorphisms, then by
  the theorem of Brown the inverse limit is the first sphere, so it is the link of `o`.
-/

open Set Metric Filter
open scoped Topology NNReal

namespace SmoothCAT

/-! ### Segments to a point -/

/-- Moving two points at the same distance from `o` towards `o`, by the same amount, does not
increase their distance. -/
theorem IsHyperbolic.contract {Y : Type*} [MetricSpace Y] (H : IsHyperbolic Y) {o x y p q : Y}
    {s t : ℝ} (t0 : 0 < t) (s0 : 0 ≤ s) (st : s ≤ t) (hx : dist o x = t) (hy : dist o y = t)
    (hp : dist o p = s) (hp' : dist p x = t - s) (hq : dist o q = s) (hq' : dist q y = t - s) :
    dist p q ≤ dist x y := by
  have k1 := H.stewart o x p q (by unfold Between; rw [hp, hp', hx]; ring)
  have k2 := H.stewart o y q x (by unfold Between; rw [hq, hq', hy]; ring)
  rw [hx, hp', hq, hp] at k1
  rw [hy, hq', hx, hq, dist_comm q x, dist_comm y x] at k2
  have e : Real.sinh (t - s) * (Real.sinh t * Real.cosh s + Real.sinh s * Real.cosh t) =
      Real.sinh t ^ 2 - Real.sinh s ^ 2 := by
    rw [Real.sinh_sub]
    linear_combination Real.sinh t ^ 2 * Real.cosh_sq s - Real.sinh s ^ 2 * Real.cosh_sq t
  have S0 : 0 < Real.sinh t := Real.sinh_pos_iff.2 t0
  have s1 : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.2 s0
  have s2 : Real.sinh s ≤ Real.sinh t := Real.sinh_le_sinh.2 st
  have m1 := mul_le_mul_of_nonneg_right k1 S0.le
  have m2 := mul_le_mul_of_nonneg_left k2 s1
  have m3 : 0 ≤ (Real.sinh t ^ 2 - Real.sinh s ^ 2) * (Real.cosh (dist x y) - 1) :=
    mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ s1 s2 2)) (sub_nonneg.2 (Real.one_le_cosh _))
  have k : Real.cosh (dist p q) * Real.sinh t ^ 2 ≤ Real.cosh (dist x y) * Real.sinh t ^ 2 := by
    linarith
  exact le_of_cosh_le dist_nonneg dist_nonneg (le_of_mul_le_mul_right k (pow_pos S0 2))

/-- There is only one point at the distance `s` from `o` on the segments from `o` to `x`. -/
theorem IsHyperbolic.point_unique {Y : Type*} [MetricSpace Y] (H : IsHyperbolic Y) {o x p q : Y}
    {s t : ℝ} (t0 : 0 < t) (s0 : 0 ≤ s) (st : s ≤ t) (hx : dist o x = t)
    (hp : dist o p = s) (hp' : dist p x = t - s) (hq : dist o q = s) (hq' : dist q x = t - s) :
    p = q :=
  dist_le_zero.1 ((H.contract t0 s0 st hx hx hp hp' hq hq').trans_eq (dist_self x))

/-- The point at the distance `s` from `o` on a segment from `o` to `x`. -/
theorem IsHyperbolic.exists_point {Y : Type*} [MetricSpace Y] (H : IsHyperbolic Y) (o x : Y)
    {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ dist o x) : ∃ p, dist o p = s ∧ dist p x = dist o x - s := by
  obtain ⟨γ, g0, g1, g2⟩ := H.geodesic o x
  have d0 : 0 ≤ dist o x := dist_nonneg
  have e1 := g2 0 ⟨le_rfl, d0⟩ s ⟨s0, s1⟩
  have e2 := g2 s ⟨s0, s1⟩ _ ⟨d0, le_rfl⟩
  rw [g0, zero_sub, abs_neg, abs_of_nonneg s0] at e1
  rw [g1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 s1)] at e2
  exact ⟨γ s, e1, e2⟩

/-! ### Rays and the inverse limit of the spheres -/

/-- The inverse limit of the spheres of radius `r n` around `o` along the maps `f n`. -/
abbrev Threads {Y : Type*} [MetricSpace Y] {o : Y} {r : ℕ → ℝ}
    (f : ∀ n, sphere o (r (n + 1)) → sphere o (r n)) : Set (∀ n, sphere o (r n)) :=
  {x | ∀ n, f n (x (n + 1)) = x n}

theorem dist_thread {Y : Type*} [MetricSpace Y] {o : Y} {r : ℕ → ℝ}
    {f : ∀ n, sphere o (r (n + 1)) → sphere o (r n)}
    (hf : ∀ n (x : sphere o (r (n + 1))), dist (x : Y) (f n x) = r (n + 1) - r n)
    {x : ∀ n, sphere o (r n)} (hx : ∀ n, f n (x (n + 1)) = x n) {m n : ℕ} (h : m ≤ n) :
    dist (x m : Y) (x n) = r n - r m := by
  induction n, h using Nat.le_induction with
  | base => rw [dist_self, sub_self]
  | succ n _ ih =>
    refine le_antisymm ?_ ?_
    · have a := dist_triangle (x m : Y) (x n) (x (n + 1))
      have b := hf n (x (n + 1))
      rw [hx n, dist_comm] at b
      linarith
    · have a := dist_triangle_left (x (n + 1) : Y) o (x m)
      have b := mem_sphere.1 (x (n + 1)).2
      have c := mem_sphere.1 (x m).2
      linarith

/-- The points at the distance `t` from `o` on the segments from `o` to the points of a thread are
all the same point. -/
theorem IsHyperbolic.exists_ray_point {Y : Type*} [MetricSpace Y] (H : IsHyperbolic Y) {o : Y}
    {r : ℕ → ℝ} (lim : ∀ t, ∃ n, t ≤ r n) {f : ∀ n, sphere o (r (n + 1)) → sphere o (r n)}
    (hf : ∀ n (x : sphere o (r (n + 1))), dist (x : Y) (f n x) = r (n + 1) - r n)
    {x : ∀ n, sphere o (r n)} (hx : ∀ n, f n (x (n + 1)) = x n) {t : ℝ} (t0 : 0 ≤ t) :
    ∃ p, dist o p = t ∧ ∀ n, t ≤ r n → dist p (x n : Y) = r n - t := by
  obtain ⟨N, hN, hmin⟩ : ∃ N, t ≤ r N ∧ ∀ n, t ≤ r n → N ≤ n :=
    ⟨Nat.find (lim t), Nat.find_spec (lim t), fun _ hn => Nat.find_min' (lim t) hn⟩
  have e : ∀ n, dist o (x n : Y) = r n := fun n => (dist_comm _ _).trans (mem_sphere.1 (x n).2)
  obtain ⟨p, p1, p2⟩ := H.exists_point o (x N : Y) t0 (hN.trans_eq (e N).symm)
  rw [e] at p2
  refine ⟨p, p1, fun n hn => le_antisymm ?_ ?_⟩
  · have a := dist_triangle p (x N : Y) (x n)
    have b := dist_thread hf hx (hmin n hn)
    linarith
  · have a := dist_triangle o p (x n : Y)
    rw [e, p1] at a
    linarith

/-- The inverse limit of the spheres around `o` is the space of rays from `o`. -/
theorem IsHyperbolic.nonempty_rays {Y : Type*} [MetricSpace Y] (H : IsHyperbolic Y) {o : Y}
    {r : ℕ → ℝ} (pos : ∀ n, 0 < r n) (lim : ∀ t, ∃ n, t ≤ r n) (hle : ∀ n, r n ≤ r (n + 1))
    (f : ∀ n, sphere o (r (n + 1)) → sphere o (r n))
    (hf : ∀ n (x : sphere o (r (n + 1))), dist (x : Y) (f n x) = r (n + 1) - r n)
    [CompactSpace (Threads f)] :
    Nonempty (Threads f ≃ₜ {γ : C(ℝ≥0, Y) // Isometry γ ∧ γ 0 = o}) := by
  have e : ∀ (x : Threads f) (n : ℕ), dist o (x.1 n : Y) = r n :=
    fun x n => (dist_comm _ _).trans (mem_sphere.1 (x.1 n).2)
  have h1 : ∀ (x : Threads f) (t : ℝ≥0), ∃ p : Y, dist o p = (t : ℝ) ∧
      ∀ n, (t : ℝ) ≤ r n → dist p (x.1 n : Y) = r n - (t : ℝ) :=
    fun x t => H.exists_ray_point lim hf (x := x.1) x.2 t.coe_nonneg
  choose G G1 G2 using h1
  have key : ∀ (x y : Threads f) (t : ℝ≥0) (n : ℕ), (t : ℝ) ≤ r n →
      dist (G x t) (G y t) ≤ dist (x.1 n : Y) (y.1 n : Y) := fun x y t n h =>
    H.contract (pos n) t.coe_nonneg h (e x n) (e y n) (G1 x t) (G2 x t n h) (G1 y t) (G2 y t n h)
  -- the points `G x t` form a ray
  have iso' : ∀ (x : Threads f) (s t : ℝ≥0), (s : ℝ) ≤ t →
      dist (G x s) (G x t) = (t : ℝ) - s := by
    intro x s t st
    obtain ⟨n, hn⟩ := lim t
    obtain ⟨q, q1, q2⟩ := H.exists_point o (G x t) s.coe_nonneg (st.trans_eq (G1 x t).symm)
    rw [G1] at q2
    have q3 : dist q (x.1 n : Y) = r n - s := by
      refine le_antisymm ?_ ?_
      · have a := dist_triangle q (G x t) (x.1 n : Y)
        rw [q2, G2 x t n hn] at a
        linarith
      · have a := dist_triangle o q (x.1 n : Y)
        rw [e, q1] at a
        linarith
    have q4 : q = G x s := H.point_unique (pos n) s.coe_nonneg (st.trans hn) (e x n) q1 q3
      (G1 x s) (G2 x s n (st.trans hn))
    rw [← q4, q2]
  have iso : ∀ x : Threads f, Isometry (G x) := fun x => Isometry.of_dist_eq fun s t => by
    rcases le_total (s : ℝ) t with h | h
    · rw [iso' x s t h, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    · rw [dist_comm, iso' x t s h, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
  have zero : ∀ x : Threads f, G x 0 = o := fun x =>
    (dist_eq_zero.1 ((G1 x 0).trans NNReal.coe_zero)).symm
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Threads f → C(ℝ≥0, Y), ∀ x t, Φ x t = G x t :=
    ⟨fun x => ⟨G x, (iso x).continuous⟩, fun _ _ => rfl⟩
  have iΦ : ∀ x, Isometry (Φ x) ∧ Φ x 0 = o := fun x =>
    ⟨Isometry.of_dist_eq fun s t => by rw [hΦ, hΦ, (iso x).dist_eq], by rw [hΦ, zero]⟩
  -- it depends continuously on the thread
  have cΦ : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_iff_continuousAt.2 fun a => ?_)
    obtain ⟨n, hn⟩ := lim a.2
    have c1 : Continuous fun b : Threads f × ℝ≥0 => b.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have c2 : Continuous fun b : Threads f × ℝ≥0 => (b.1.1 n : Y) :=
      continuous_subtype_val.comp ((continuous_apply n).comp c1)
    have c3 : Continuous fun b : Threads f × ℝ≥0 =>
        dist b.2 a.2 + dist (b.1.1 n : Y) (a.1.1 n : Y) :=
      (continuous_snd.dist continuous_const).add (c2.dist continuous_const)
    have l : Tendsto (fun b : Threads f × ℝ≥0 =>
        dist b.2 a.2 + dist (b.1.1 n : Y) (a.1.1 n : Y)) (𝓝 a) (𝓝 0) :=
      c3.tendsto' a 0 (by simp)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun b => ?_) l)
    show dist (Φ b.1 b.2) (Φ a.1 a.2) ≤ _
    have a1 := dist_triangle (G b.1 b.2) (G b.1 a.2) (G a.1 a.2)
    rw [(iso b.1).dist_eq] at a1
    rw [hΦ, hΦ]
    exact a1.trans (add_le_add le_rfl (key b.1 a.1 a.2 n hn))
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ≥0, ∀ n, (τ n : ℝ) = r n :=
    ⟨fun n => ⟨r n, (pos n).le⟩, fun _ => rfl⟩
  have inj : Function.Injective fun x : Threads f =>
      (⟨Φ x, iΦ x⟩ : {γ : C(ℝ≥0, Y) // Isometry γ ∧ γ 0 = o}) := by
    intro x y h
    have h' : Φ x = Φ y := congrArg Subtype.val h
    refine Subtype.ext (funext fun n => Subtype.ext ?_)
    have a : ∀ z : Threads f, G z (τ n) = (z.1 n : Y) := fun z =>
      dist_eq_zero.1 (by rw [G2 z (τ n) n (hτ n).le, hτ, sub_self])
    have b : G x (τ n) = G y (τ n) := by rw [← hΦ, ← hΦ, h']
    exact (a x).symm.trans (b.trans (a y))
  have surj : Function.Surjective fun x : Threads f =>
      (⟨Φ x, iΦ x⟩ : {γ : C(ℝ≥0, Y) // Isometry γ ∧ γ 0 = o}) := by
    rintro ⟨γ, g1, g2⟩
    have g3 : ∀ t : ℝ≥0, dist o (γ t) = (t : ℝ) := fun t => by
      rw [← g2, g1.dist_eq, NNReal.dist_eq, NNReal.coe_zero, zero_sub, abs_neg,
        abs_of_nonneg t.coe_nonneg]
    have g4 : ∀ s t : ℝ≥0, (s : ℝ) ≤ t → dist (γ s) (γ t) = (t : ℝ) - s := fun s t h => by
      rw [g1.dist_eq, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    have mem : ∀ n, γ (τ n) ∈ sphere o (r n) := fun n => by
      rw [mem_sphere, dist_comm, g3, hτ]
    have thr : ∀ n, f n ⟨γ (τ (n + 1)), mem (n + 1)⟩ = ⟨γ (τ n), mem n⟩ := by
      intro n
      obtain ⟨u, hu⟩ : ∃ u : sphere o (r (n + 1)), u = ⟨γ (τ (n + 1)), mem (n + 1)⟩ := ⟨_, rfl⟩
      have hu' : (u : Y) = γ (τ (n + 1)) := congrArg Subtype.val hu
      rw [← hu]
      have b1 : dist o (u : Y) = r (n + 1) := by rw [hu', g3, hτ]
      have b2 : dist (γ (τ n)) (u : Y) = r (n + 1) - r n := by
        rw [hu', g4 _ _ (by rw [hτ, hτ]; exact hle n), hτ, hτ]
      exact Subtype.ext (H.point_unique (q := γ (τ n)) (pos (n + 1)) (pos n).le (hle n) b1
        ((dist_comm _ _).trans (mem_sphere.1 (f n u).2)) ((dist_comm _ _).trans (hf n u))
        (by rw [g3, hτ]) b2)
    refine ⟨⟨fun n => ⟨γ (τ n), mem n⟩, thr⟩, Subtype.ext (ContinuousMap.ext fun t => ?_)⟩
    show Φ _ t = γ t
    rw [hΦ]
    obtain ⟨n, hn⟩ := lim t
    exact H.point_unique (x := γ (τ n)) (pos n) t.coe_nonneg hn (by rw [g3, hτ]) (G1 _ t)
      (G2 _ t n hn) (g3 t) (by rw [g4 t (τ n) (hn.trans_eq (hτ n).symm), hτ])
  have cont : Continuous fun x : Threads f =>
      (⟨Φ x, iΦ x⟩ : {γ : C(ℝ≥0, Y) // Isometry γ ∧ γ 0 = o}) := cΦ.subtype_mk iΦ
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨inj, surj⟩) cont⟩

set_option backward.isDefEq.respectTransparency false in
/-- The topology of `Rays o` is that of a subspace. -/
theorem nonempty_homeomorph_rays {Y : Type*} [MetricSpace Y] (o : Y) :
    Nonempty ({γ : C(ℝ≥0, Y) // Isometry γ ∧ γ 0 = o} ≃ₜ Rays o) :=
  ⟨Homeomorph.refl _⟩

/-! ### Small spheres in a cone -/

/-- In a cone over a space of diameter at most `π` the small spheres are homeomorphic to the
link. -/
theorem IsConeAt.nonempty_sphere {Y L : Type*} [MetricSpace Y] [MetricSpace L] [ProperSpace Y]
    {z : Y} {R r : ℝ} {dir : Y → L} (h : IsConeAt hypLaw z R dir)
    (hL : ∀ ξ η : L, dist ξ η ≤ Real.pi) (r0 : 0 < r) (r1 : r < R) :
    Nonempty (sphere z r ≃ₜ L) := by
  have m : ∀ u : sphere z r, dist z (u : Y) = r :=
    fun u => (dist_comm _ _).trans (mem_sphere.1 u.2)
  have k : ∀ u v : sphere z r, Real.cosh (dist (u : Y) v) = Real.cosh r * Real.cosh r -
      Real.sinh r * Real.sinh r * Real.cos (dist (dir u) (dir v)) := by
    intro u v
    rw [h.dist_eq u v ((m u).trans_lt r1) ((m v).trans_lt r1), m, m, cosh_hypLaw r0.le r0.le]
    rfl
  have S0 : 0 < Real.sinh r * Real.sinh r :=
    mul_pos (Real.sinh_pos_iff.2 r0) (Real.sinh_pos_iff.2 r0)
  have d : ∀ u v : sphere z r, dist (dir u) (dir v) = Real.arccos
      (1 - (Real.cosh (dist (u : Y) v) - 1) / (Real.sinh r * Real.sinh r)) := by
    intro u v
    have a : Real.cosh (dist (u : Y) v) - 1 =
        (1 - Real.cos (dist (dir u) (dir v))) * (Real.sinh r * Real.sinh r) := by
      rw [k u v]
      linear_combination Real.cosh_sq r
    rw [a, mul_div_cancel_right₀ _ S0.ne', sub_sub_cancel, Real.arccos_cos dist_nonneg (hL _ _)]
  have cont : Continuous fun u : sphere z r => dir u := by
    refine continuous_iff_continuousAt.2 fun v => tendsto_iff_dist_tendsto_zero.2 ?_
    have c : Continuous fun u : sphere z r => Real.arccos
        (1 - (Real.cosh (dist (u : Y) v) - 1) / (Real.sinh r * Real.sinh r)) :=
      Real.continuous_arccos.comp (continuous_const.sub (((Real.continuous_cosh.comp
        (continuous_subtype_val.dist continuous_const)).sub continuous_const).div_const _))
    refine (c.tendsto' v 0 ?_).congr fun u => (d u v).symm
    show Real.arccos (1 - (Real.cosh (dist (v : Y) v) - 1) / (Real.sinh r * Real.sinh r)) = 0
    rw [dist_self, Real.cosh_zero, sub_self, zero_div, sub_zero, Real.arccos_one]
  have inj : Function.Injective fun u : sphere z r => dir u := by
    intro u v e
    have a := k u v
    rw [show dir u = dir v from e, dist_self, Real.cos_zero, mul_one] at a
    have b : Real.cosh (dist (u : Y) v) ≤ Real.cosh 0 := by
      rw [a, Real.cosh_zero]
      linarith [Real.cosh_sq r]
    exact Subtype.ext (dist_le_zero.1 (le_of_cosh_le dist_nonneg le_rfl b))
  have surj : Function.Surjective fun u : sphere z r => dir u := fun ξ => by
    obtain ⟨u, u1, u2⟩ := h.point ξ r r0 r1
    exact ⟨⟨u, mem_sphere.2 ((dist_comm _ _).trans u1)⟩, u2⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨inj, surj⟩) cont⟩

/-! ### The boundary of a conic space -/

theorem IsConic.cone {m : ℕ} {D : ℝ → ℝ → ℝ → ℝ} {Y : Type} [MetricSpace Y]
    (h : IsConic (m + 1) D Y) (z : Y) :
    ∃ (L : Type) (_ : MetricSpace L) (R : ℝ) (dir : Y → L),
      CompactSpace L ∧ IsSpherical L ∧ IsConic m sphLaw L ∧
      Nonempty (L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ∧ IsConeAt D z R dir :=
  h z

theorem hypLaw_ne_sphLaw : hypLaw ≠ sphLaw := fun h => by
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have e : Real.cosh (hypLaw 5 0 0) = Real.cosh 5 := by
    rw [cosh_hypLaw h5 le_rfl]
    unfold hypCos
    rw [Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, zero_mul, sub_zero]
  have k1 : 5 ≤ hypLaw 5 0 0 := le_of_cosh_le h5 (hypLaw_nonneg h5 le_rfl 0) e.ge
  have k2 : hypLaw 5 0 0 ≤ Real.pi := by
    rw [h]
    exact Real.arccos_le_pi _
  linarith [Real.pi_le_four]

set_option backward.isDefEq.respectTransparency false in
/-- PART B12. The boundary at infinity of a conic CAT(-1) space of dimension 4 is the inverse limit
of the spheres around a point. -/
theorem boundaryOfSteps : BoundaryOfSteps := by
  intro step Y _ _ H hY o
  obtain ⟨L, _, R, dir, -, hL, -, ⟨eL⟩, hc⟩ := hY.cone o
  obtain ⟨C, hC, hS⟩ := step hypLaw Y (Or.inl ⟨rfl, H⟩) hY o
  have R0 := hc.pos
  have ne : ∀ {p : Prop}, hypLaw = sphLaw → p := fun h => absurd h hypLaw_ne_sphLaw
  -- the radii avoid the critical points
  have regular : ∀ n : ℕ, ∃ s : ℝ, (n : ℝ) * R < s ∧ s < ((n : ℝ) + 1) * R ∧
      ∀ z ∈ C, dist z o ≠ s := by
    intro n
    have lt : (n : ℝ) * R < ((n : ℝ) + 1) * R := mul_lt_mul_of_pos_right (lt_add_one _) R0
    have fin := (hC (((n : ℝ) + 1) * R) ne).image fun z => dist z o
    obtain ⟨s, hs, hs'⟩ := ((Ioo_infinite lt).sdiff fin).nonempty
    exact ⟨s, hs.1, hs.2, fun z hz e =>
      hs' ⟨z, ⟨hz, mem_closedBall.2 (e.trans_le hs.2.le)⟩, e⟩⟩
  choose r r1 r2 r3 using regular
  have pos : ∀ n, 0 < r n := fun n => (mul_nonneg (Nat.cast_nonneg n) R0.le).trans_lt (r1 n)
  have lt : ∀ n, r n < r (n + 1) := fun n => by
    have a := r1 (n + 1)
    rw [Nat.cast_add, Nat.cast_one] at a
    exact (r2 n).trans a
  have lim : ∀ t, ∃ n, t ≤ r n := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_ge (t / R)
    exact ⟨n, ((div_le_iff₀ R0).1 hn).trans (r1 n).le⟩
  have small : r 0 < R := by
    have a := r2 0
    rwa [Nat.cast_zero, zero_add, one_mul] at a
  -- the maps along the segments to `o`
  have ex : ∀ (n : ℕ) (x : sphere o (r (n + 1))), ∃ p : sphere o (r n),
      dist (x : Y) p = r (n + 1) - r n := by
    intro n x
    have e : dist o (x : Y) = r (n + 1) := (dist_comm _ _).trans (mem_sphere.1 x.2)
    obtain ⟨p, p1, p2⟩ := H.exists_point o (x : Y) (pos n).le ((lt n).le.trans_eq e.symm)
    rw [e] at p2
    exact ⟨⟨p, mem_sphere.2 ((dist_comm _ _).trans p1)⟩, (dist_comm _ _).trans p2⟩
  choose f hf using ex
  have near : ∀ n, ∀ ε > 0, ∃ h : sphere o (r (n + 1)) ≃ₜ sphere o (r n),
      ∀ x, dist (f n x) (h x) < ε := by
    intro n ε hε
    obtain ⟨h, hh⟩ := (hS (r n) (pos n) ne (r3 n)).2 (r (n + 1)) (lt n) ne (r3 (n + 1)) (ε / 2)
      (half_pos hε)
    refine ⟨h, fun x => ?_⟩
    rw [dist_comm, Subtype.dist_eq]
    exact (hh x (f n x) (hf n x) (mem_sphere.1 (f n x).2)).trans_lt (half_lt_self hε)
  obtain ⟨E⟩ : Nonempty (Threads f ≃ₜ sphere o (r 0)) :=
    Brown.nonempty_homeomorph_inverseLimit (X := fun n => sphere o (r n)) f near
  haveI : CompactSpace (Threads f) := E.symm.compactSpace
  obtain ⟨E1⟩ := H.nonempty_rays pos lim (fun n => (lt n).le) f hf
  obtain ⟨E2⟩ := hc.nonempty_sphere hL.le_pi (pos 0) small
  obtain ⟨E3⟩ := nonempty_homeomorph_rays o
  exact ⟨E3.symm.trans (E1.symm.trans (E.trans (E2.trans eL)))⟩

end SmoothCAT
