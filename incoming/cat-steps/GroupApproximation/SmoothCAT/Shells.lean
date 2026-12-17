import GroupApproximation.SmoothCAT.Across
import GroupApproximation.SmoothCAT.Flat
import GroupApproximation.SmoothCAT.Radial

/-!
# The steps between two spheres

`stepOfSpheres_of_parts` proves `StepOfSpheres (n + 1)` from the parts about lenses and translations.

A point is critical if no translation decreases the distance from `o` at a positive rate. There are finitely many
critical points in each ball (`finite_critical`). Let `p < q` be two radii that are not critical.

* If there is no critical radius between `p` and `q`, then the step from `q` to `p` is good, by the division of a
  step (`fair_regular`).
* Let `t` with `p < t < q` be the only critical radius, and let `q - p` be small. Let `z` run through the critical
  points on the sphere of radius `t`. First add `(q - p) * bump z` to the function `dist · o - q`, one point after the
  other (`isGood_across`). After that all points between the two boundaries are served by a translation, so the rest of
  the step is good as before (`fair_across`).

So the radii that can be reached from the lower one with a small error are all radii that are not critical
(`chain_on_Icc`).
-/

open Set Metric Filter Topology

namespace SmoothCAT

set_option linter.unusedSectionVars false

/-! ### Real numbers -/

theorem exists_regular {B : Set ℝ} {a b u w : ℝ} (hB : (B ∩ Icc a b).Finite) (au : a ≤ u) (uw : u < w)
    (wb : w ≤ b) : ∃ p, u < p ∧ p < w ∧ p ∉ B := by
  by_contra k
  refine Set.Ioo_infinite uw (hB.subset fun p hp => ⟨?_, au.trans hp.1.le, hp.2.le.trans wb⟩)
  by_contra h
  exact k ⟨p, hp.1, hp.2, h⟩

/-- A property of real numbers passes from `a` to all numbers of `[a, b]` outside a finite set `B` if near each number
it passes to larger numbers outside `B`. -/
theorem chain_on_Icc {a b : ℝ} {B : Set ℝ} {Q : ℝ → Prop} (hB : (B ∩ Icc a b).Finite) (ha : a ∉ B) (h0 : Q a)
    (loc : ∀ t ∈ Icc a b, ∃ β > 0, ∀ p q, a ≤ p → p ≤ q → q ≤ b → p ∉ B → q ∉ B → |p - t| < β →
      |q - t| < β → Q p → Q q) : ∀ q ∈ Icc a b, q ∉ B → Q q := by
  intro q₀ hq₀ hq₀B
  have ab : a ≤ b := hq₀.1.trans hq₀.2
  obtain ⟨A, hA⟩ : ∃ A : Set ℝ, A = {x | a ≤ x ∧ x ≤ b ∧ ∀ q, a ≤ q → q ≤ x → q ∉ B → Q q} := ⟨_, rfl⟩
  have aA : a ∈ A := by
    rw [hA]
    refine ⟨le_rfl, ab, fun q q1 q2 _ => ?_⟩
    rw [le_antisymm q2 q1]
    exact h0
  have bdd : ∀ x ∈ A, x ≤ b := fun x hx => by
    rw [hA] at hx
    exact hx.2.1
  obtain ⟨T, hT⟩ : ∃ T, T = sSup A := ⟨_, rfl⟩
  have aT : a ≤ T := by
    rw [hT]
    exact le_csSup ⟨b, bdd⟩ aA
  have Tb : T ≤ b := by
    rw [hT]
    exact csSup_le ⟨a, aA⟩ bdd
  -- the numbers below `T`
  have below : ∀ q, a ≤ q → q < T → q ∉ B → Q q := fun q q1 q2 q3 => by
    rw [hT] at q2
    obtain ⟨x, hx, qx⟩ := exists_lt_of_lt_csSup ⟨a, aA⟩ q2
    rw [hA] at hx
    exact hx.2.2 q q1 qx.le q3
  obtain ⟨β, β0, hβ⟩ := loc T ⟨aT, Tb⟩
  have after : ∀ q, a ≤ q → q ≤ b → q < T + β → q ∉ B → Q q := fun q q1 q2 q3 q4 => by
    rcases lt_or_ge q T with h | h
    · exact below q q1 h q4
    have q5 : |q - T| < β := abs_lt.2 ⟨by linarith, by linarith⟩
    rcases aT.eq_or_lt with e | lt
    · refine hβ a q le_rfl q1 q2 ha q4 ?_ q5 h0
      rw [e, sub_self, abs_zero]
      exact β0
    · obtain ⟨p, p1, p2, p3⟩ := exists_regular hB (le_max_left a (T - β)) (max_lt lt (by linarith)) Tb
      have p4 := (le_max_left a (T - β)).trans_lt p1
      have p5 := (le_max_right a (T - β)).trans_lt p1
      exact hβ p q p4.le (p2.le.trans h) q2 p3 q4 (abs_lt.2 ⟨by linarith, by linarith⟩) q5
        (below p p4.le p2 p3)
  -- so `T = b`
  have e : b < T + β := by
    by_contra k
    have k' := not_lt.1 k
    have m : T + β / 2 ∈ A := by
      rw [hA]
      exact ⟨by linarith, by linarith, fun q q1 q2 q3 => after q q1 (by linarith) (by linarith) q3⟩
    have k2 := le_csSup ⟨b, bdd⟩ m
    rw [← hT] at k2
    linarith
  exact after q₀ hq₀.1 hq₀.2 (hq₀.2.trans_lt e) hq₀B

theorem exists_pos_le {ι : Type*} (F : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ F, 0 < f i) :
    ∃ m > 0, ∀ i ∈ F, m ≤ f i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨m, m0, hm⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨min m (f a), lt_min m0 (hf a (Finset.mem_insert_self a s)), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with e | hi'
    · rw [e]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (hm i hi')

/-! ### Good steps -/

section Good

variable {Y : Type*} [MetricSpace Y] {o x : Y} {R : ℝ} {c : ℝ → Y → Y} {δ ε κ Λ : ℝ} {φ φ' χ : Y → ℝ}

theorem IsGood.congr (g : IsGood o c δ ε φ' φ) (e : ∀ x, φ x = 0 ↔ χ x = 0) : IsGood o c δ ε φ' χ := by
  obtain ⟨ψ, h⟩ := g
  have e' : Zeros φ = Zeros χ := Set.ext e
  exact ⟨ψ.trans (Homeomorph.setCongr e'), fun x s hs => h x s ⟨hs.1, hs.2.1, (e _).2 hs.2.2⟩⟩

theorem isFair_refl (h : IsRadial o R c) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ) (b : IsBody o R c κ Λ φ) (ε0 : 0 ≤ ε) :
    IsFair o c (1 + Λ / κ) δ ε φ φ := by
  have A0 : 0 ≤ 1 + Λ / κ := add_nonneg zero_le_one (div_nonneg Λ0 κ0.le)
  refine ⟨Homeomorph.refl _, fun x s hs => ⟨0, le_rfl, ?_, ?_⟩⟩
  · have hx : φ (x : Y) = 0 := x.2
    have hxR : dist (x : Y) o ≤ R := b.inside x hx.le
    have e : s = 0 := by
      refine b.hit_unique h κ0 Λ0 hxR hs ⟨le_rfl, dist_nonneg, ?_⟩
      rw [h.zero hxR]
      exact hx
    rw [e, h.zero hxR]
    show dist (x : Y) (x : Y) ≤ _
    rw [dist_self, mul_zero, zero_add]
    exact mul_nonneg A0 ε0
  · rw [mul_zero, zero_add]
    exact add_nonneg hs.1 (mul_nonneg A0 ε0)

/-- The ball of radius `t` as a body. -/
theorem isBody_level (h : IsRadial o R c) {t : ℝ} (t0 : 0 < t) (tR : t ≤ R) :
    IsBody o R c (1 / 4) 2 fun x => dist x o - t where
  neg := by
    show dist o o - t < 0
    rw [dist_self]
    linarith
  inside x hx := by
    have hx' : dist x o - t ≤ 0 := hx
    linarith
  lip x y := by
    show |dist x o - t - (dist y o - t)| ≤ 2 * dist x y
    have e : dist x o - t - (dist y o - t) = dist x o - dist y o := by ring
    rw [e]
    have k := abs_dist_sub_le x y o
    linarith [(dist_nonneg : 0 ≤ dist x y)]
  rate x s hx s0 s1 := by
    show dist (c s x) o - t ≤ dist x o - t - 1 / 4 * s
    rw [h.dist_right x s hx s0 s1]
    linarith

/-! ### A function that is 1 on the ball of radius `R` -/

noncomputable def roof (o : Y) (R : ℝ) (x : Y) : ℝ := max 0 (min 1 (R + 1 - dist x o))

theorem roof_nonneg : 0 ≤ roof o R x := le_max_left _ _

theorem roof_le_one : roof o R x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem roof_eq_one (h : dist x o ≤ R) : roof o R x = 1 := by
  show max 0 (min 1 (R + 1 - dist x o)) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem roof_eq_zero (h : R + 1 ≤ dist x o) : roof o R x = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem roof_lip (x y : Y) : |roof o R x - roof o R y| ≤ dist x y := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le ?_ ?_)))
  · rw [sub_self, abs_zero]
    exact dist_nonneg
  · rw [sub_self, abs_zero]
    exact dist_nonneg
  · have e : R + 1 - dist x o - (R + 1 - dist y o) = dist y o - dist x o := by ring
    rw [e, abs_sub_comm]
    exact abs_dist_sub_le x y o

theorem isBody_roof (h : IsRadial o R c) {p q : ℝ} (p0 : 0 < p) (pq : p ≤ q) (qp : q - p ≤ 1) (qR : q ≤ R) :
    IsBody o R c (1 / 4) 2 fun x => dist x o - q + (q - p) * roof o R x where
  neg := by
    show dist o o - q + (q - p) * roof o R o < 0
    rw [roof_eq_one (by rw [dist_self]; linarith), dist_self]
    linarith
  inside x hx := by
    have hx' : dist x o - q + (q - p) * roof o R x ≤ 0 := hx
    have k := mul_nonneg (sub_nonneg.2 pq) (roof_nonneg (o := o) (R := R) (x := x))
    linarith
  lip x y := by
    show |dist x o - q + (q - p) * roof o R x - (dist y o - q + (q - p) * roof o R y)| ≤ 2 * dist x y
    have e : dist x o - q + (q - p) * roof o R x - (dist y o - q + (q - p) * roof o R y) =
        (dist x o - dist y o) + (q - p) * (roof o R x - roof o R y) := by ring
    rw [e]
    have k1 := abs_dist_sub_le x y o
    have k2 : |(q - p) * (roof o R x - roof o R y)| ≤ 1 * dist x y := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 pq)]
      exact mul_le_mul qp (roof_lip x y) (abs_nonneg _) zero_le_one
    have k3 := abs_add_le (dist x o - dist y o) ((q - p) * (roof o R x - roof o R y))
    linarith
  rate x s hx s0 s1 := by
    show dist (c s x) o - q + (q - p) * roof o R (c s x) ≤ dist x o - q + (q - p) * roof o R x - 1 / 4 * s
    rw [roof_eq_one hx, roof_eq_one (h.mem hx s0 s1), h.dist_right x s hx s0 s1]
    linarith

/-! ### Finitely many bumps -/

/-- The sum of the bumps of radius `ρ z` around the points `z` of `U`. -/
noncomputable def bumps (ρ : Y → ℝ) (U : Finset Y) (x : Y) : ℝ := ∑ z ∈ U, bump z (ρ z) x

variable {ρ : Y → ℝ} {U : Finset Y}

theorem bumps_nonneg : 0 ≤ bumps ρ U x := Finset.sum_nonneg fun _ _ => bump_nonneg

theorem bumps_eq_zero (ρ0 : ∀ z ∈ U, 0 < ρ z) (h : ∀ z ∈ U, ρ z ≤ dist z x) : bumps ρ U x = 0 :=
  Finset.sum_eq_zero fun z hz => bump_eq_zero (ρ0 z hz) (h z hz)

theorem bumps_eq (ρ0 : ∀ z ∈ U, 0 < ρ z) (far : ∀ z ∈ U, ∀ w ∈ U, z ≠ w → ρ z + ρ w ≤ dist z w) {z : Y}
    (hz : z ∈ U) (hx : dist z x < ρ z) : bumps ρ U x = bump z (ρ z) x := by
  refine Finset.sum_eq_single_of_mem z hz fun w hw ne => bump_eq_zero (ρ0 w hw) ?_
  have k1 := far z hz w hw ne.symm
  have k2 := dist_triangle z x w
  rw [dist_comm x w] at k2
  linarith

theorem bumps_le_one (ρ0 : ∀ z ∈ U, 0 < ρ z) (far : ∀ z ∈ U, ∀ w ∈ U, z ≠ w → ρ z + ρ w ≤ dist z w) :
    bumps ρ U x ≤ 1 := by
  by_cases h : ∃ z ∈ U, dist z x < ρ z
  · obtain ⟨z, hz, hx⟩ := h
    rw [bumps_eq ρ0 far hz hx]
    exact bump_le_one
  · rw [bumps_eq_zero ρ0 fun z hz => not_lt.1 fun k => h ⟨z, hz, k⟩]
    exact zero_le_one

theorem bumps_lip (ρ0 : ∀ z ∈ U, 0 < ρ z) (x y : Y) :
    |bumps ρ U x - bumps ρ U y| ≤ (∑ z ∈ U, 2 / ρ z) * dist x y := by
  unfold bumps
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => bump_lip (ρ0 z hz) x y)

theorem isBody_bumps (h : IsRadial o R c) {q η : ℝ} (q0 : 0 < q) (qR : q ≤ R) (η0 : 0 ≤ η)
    (ρ0 : ∀ z ∈ U, 0 < ρ z) (ηL : η * ∑ z ∈ U, 2 / ρ z ≤ 3 / 4) (away : ∀ z ∈ U, ρ z ≤ dist z o) :
    IsBody o R c (1 / 4) 2 fun x => dist x o - q + η * bumps ρ U x := by
  have lip : ∀ x y : Y, |η * (bumps ρ U x - bumps ρ U y)| ≤ 3 / 4 * dist x y := fun x y => by
    rw [abs_mul, abs_of_nonneg η0]
    have k1 := mul_le_mul_of_nonneg_left (bumps_lip ρ0 x y) η0
    have k2 := mul_le_mul_of_nonneg_right ηL (dist_nonneg : 0 ≤ dist x y)
    linarith
  exact
  { neg := by
      show dist o o - q + η * bumps ρ U o < 0
      rw [bumps_eq_zero ρ0 away, dist_self]
      linarith
    inside := fun x hx => by
      have hx' : dist x o - q + η * bumps ρ U x ≤ 0 := hx
      have k := mul_nonneg η0 (bumps_nonneg (ρ := ρ) (U := U) (x := x))
      linarith
    lip := fun x y => by
      show |dist x o - q + η * bumps ρ U x - (dist y o - q + η * bumps ρ U y)| ≤ 2 * dist x y
      have e : dist x o - q + η * bumps ρ U x - (dist y o - q + η * bumps ρ U y) =
          (dist x o - dist y o) + η * (bumps ρ U x - bumps ρ U y) := by ring
      rw [e]
      have k1 := abs_dist_sub_le x y o
      have k2 := lip x y
      have k3 := abs_add_le (dist x o - dist y o) (η * (bumps ρ U x - bumps ρ U y))
      linarith [(dist_nonneg : 0 ≤ dist x y)]
    rate := fun x s hx s0 s1 => by
      show dist (c s x) o - q + η * bumps ρ U (c s x) ≤ dist x o - q + η * bumps ρ U x - 1 / 4 * s
      have k1 := (le_abs_self _).trans (lip (c s x) x)
      rw [dist_comm (c s x) x, h.dist_left x s hx s0 s1] at k1
      rw [h.dist_right x s hx s0 s1]
      linarith }

end Good

/-! ### Steps where all points are served -/

section Steps

variable {Y : Type} [MetricSpace Y] {o : Y} {R : ℝ} {c : ℝ → Y → Y} {D : ℝ → ℝ → ℝ → ℝ} {p q δ : ℝ} {φ' : Y → ℝ}

theorem serves_sub {m : ℝ → Y → Y} {x : Y} {r : ℝ} {φ : Y → ℝ} (h : Serves m x r φ) (a : ℝ) :
    Serves m x r fun y => φ y - a := by
  obtain ⟨η, η0, k⟩ := h
  refine ⟨η, η0, k.mono fun y hy s s0 s1 => ?_⟩
  have := hy s s0 s1
  show φ (m s y) - a ≤ φ y - a - r * s
  linarith

/-- The step to the sphere of radius `p`, if all points between the two boundaries are served by a translation. -/
theorem isGood_served {m : ℕ} [ProperSpace Y] (easy : TranslationsAreEasy m m) (hD : IsCurved D Y)
    (hY : IsConic m D Y) (hR : D = sphLaw → R < Real.pi / 2) (h : IsRadial o R c) (p0 : 0 < p) (pq : p ≤ q)
    (qp : q - p ≤ 1) (qR : q < R) (δ0 : 0 < δ) (b' : IsBody o R c (1 / 4) 2 φ')
    (l' : ∀ x, dist x o - q ≤ φ' x) (l : ∀ x, φ' x ≤ dist x o - q + (q - p) * roof o R x)
    (srv : ∀ x, p ≤ dist x o → φ' x ≤ 0 → ∃ g ∈ Translations m m D Y x, ∃ r > 0,
      Serves g x r (fun y => dist y o) ∧ Serves g x r φ') :
    ∀ ε > 0, IsGood o c δ ε φ' fun x => dist x o - p := by
  intro ε ε0
  have M1 : IsMoves (Translations m m D Y) := isMoves_translations _ _ _ _
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (2 * (1 + 2 * 2 / (1 / 4 / 2))) ^ 2 := ⟨_, rfl⟩
  have C0 : 0 < C := by
    rw [hC]
    norm_num
  obtain ⟨δ₁, δ1, q1, q2⟩ : ∃ δ₁ > 0, C * δ₁ ≤ 1 ∧ C * δ₁ ≤ δ := by
    have e : C * (min 1 δ / C) = min 1 δ := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ C0.ne'
    exact ⟨min 1 δ / C, div_pos (lt_min one_pos δ0) C0, by rw [e]; exact min_le_left _ _,
      by rw [e]; exact min_le_right _ _⟩
  rw [hC] at q1 q2
  have near : ∀ x, φ' x ≤ 0 → dist x o ≤ q := fun x hx => by linarith [l' x]
  have g := isGood_of_easy h M1 (by norm_num) two_pos δ1.le q1 (isCompact_closedBall o (R + 1)) b'
    (isBody_roof h p0 pq qp qR.le) l (fun x hx => ?_) (fun x _ hx hx' => ?_) (fun z _ hz hz' g hg N hN => ?_) ε ε0
  · refine (g.mono q2 le_rfl).congr fun x => ?_
    show dist x o - q + (q - p) * roof o R x = 0 ↔ dist x o - p = 0
    rcases le_or_gt (dist x o) R with hx | hx
    · rw [roof_eq_one hx]
      constructor <;> intro k <;> linarith
    · have k1 := mul_nonneg (sub_nonneg.2 pq) (roof_nonneg (o := o) (R := R) (x := x))
      constructor <;> intro k <;> linarith
  · -- far from `o` the two functions are equal
    have hx' : R + 1 < dist x o := not_le.1 hx
    refine le_antisymm (l x) ?_
    show dist x o - q + (q - p) * roof o R x ≤ φ' x
    rw [roof_eq_zero hx'.le, mul_zero, add_zero]
    exact l' x
  · have xR : dist x o < R := (near x hx).trans_lt qR
    have hx2 : 0 ≤ dist x o - q + (q - p) * roof o R x := hx'
    rw [roof_eq_one xR.le] at hx2
    obtain ⟨g, hg, r, r0, s1, s2⟩ := srv x (by linarith) hx
    refine ⟨g, hg, r, r0, s2, (serves_sub s1 p).congr M1 hg ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 xR)] with y hy
    have hy' : dist y o < R := hy
    show dist y o - p = dist y o - q + (q - p) * roof o R y
    rw [roof_eq_one hy'.le]
    ring
  · have zR : dist z o < R := (near z hz).trans_lt qR
    have hz2 : 0 ≤ dist z o - q + (q - p) * roof o R z := hz'
    rw [roof_eq_one zR.le] at hz2
    refine easy D Y hD hY o R c hR h z (fun e => ?_) zR g hg N hN δ₁ _ _ δ1 (by norm_num) (by norm_num)
    rw [e, dist_self] at hz2
    linarith

/-- One more step, if there is no critical radius between `p` and `q`. -/
theorem fair_regular {m : ℕ} [ProperSpace Y] (easy : TranslationsAreEasy m m) (hD : IsCurved D Y)
    (hY : IsConic m D Y) (hR : D = sphLaw → R < Real.pi / 2) (h : IsRadial o R c) (pq : p ≤ q)
    (qp : q - p ≤ 1) (qR : q < R) (δ0 : 0 < δ) {a : ℝ} (a0 : 0 < a) (ap : a ≤ p)
    (srv : ∀ x, p ≤ dist x o → dist x o ≤ q → ∃ g ∈ Translations m m D Y x, ∃ r > 0,
      Serves g x r fun y => dist y o)
    (fair : ∀ ε > 0, IsFair o c (1 + 2 / (1 / 4)) δ ε (fun x => dist x o - p) fun x => dist x o - a) :
    ∀ ε > 0, IsFair o c (1 + 2 / (1 / 4)) δ ε (fun x => dist x o - q) fun x => dist x o - a := by
  intro ε ε0
  have p0 := a0.trans_le ap
  have bq := isBody_level h (p0.trans_le pq) qR.le
  have g := isGood_served easy hD hY hR h p0 pq qp qR δ0 bq (fun x => le_rfl)
    (fun x => le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 pq) roof_nonneg))
    (fun x hx hx' => by
      have hx2 : dist x o - q ≤ 0 := hx'
      obtain ⟨g, hg, r, r0, s⟩ := srv x hx (by linarith)
      exact ⟨g, hg, r, r0, s, serves_sub s q⟩) (ε / 2) (half_pos ε0)
  have k := g.trans_isFair h (by norm_num) zero_le_two bq (isBody_level h p0 (pq.trans qR.le))
    (isBody_level h a0 (ap.trans (pq.trans qR.le))) (fun x => sub_le_sub_left pq _)
    (fun x => sub_le_sub_left ap _) (fair (ε / 2) (half_pos ε0))
  rwa [add_halves] at k

/-! ### The step across a critical radius -/

/-- One more step across the radius `t`. The points of `F` are the critical points on the sphere of radius `t`, and
there are no others at a distance from `o` that is close to `t`. -/
theorem fair_across {n : ℕ} [ProperSpace Y] (shape : ShapeOfCone n) (easy : TranslationsAreEasy (n + 1) (n + 1))
    (hD : IsCurved D Y) (hY : IsConic (n + 1) D Y) (hR : D = sphLaw → R < Real.pi / 2) (h : IsRadial o R c)
    (δ0 : 0 < δ) {t β₀ : ℝ} (t0 : 0 < t) (tR : t < R) (β00 : 0 < β₀) (F : Finset Y)
    (hF : ∀ z ∈ F, dist z o = t)
    (crit : ∀ x, |dist x o - t| ≤ β₀ → x ∉ F → ∃ g ∈ Translations (n + 1) (n + 1) D Y x, ∃ r > 0,
      Serves g x r fun y => dist y o) :
    ∃ β > 0, ∀ p q a, p < t → t < q → q < R → |p - t| < β → |q - t| < β → 0 < a → a ≤ p →
      (∀ ε > 0, IsFair o c (1 + 2 / (1 / 4)) δ ε (fun x => dist x o - p) fun x => dist x o - a) →
      ∀ ε > 0, IsFair o c (1 + 2 / (1 / 4)) δ ε (fun x => dist x o - q) fun x => dist x o - a := by
  classical
  have M1 : IsMoves (Translations (n + 1) (n + 1) D Y) := isMoves_translations _ _ _ _
  -- the balls around the points of `F` are disjoint
  obtain ⟨σ, σ0, hσ⟩ := exists_pos_le (F ×ˢ F) (f := fun e => if e.1 = e.2 then 1 else dist e.1 e.2)
    (fun e _ => by
      show 0 < if e.1 = e.2 then 1 else dist e.1 e.2
      split_ifs with k
      · exact one_pos
      · exact dist_pos.2 k)
  have sep : ∀ z ∈ F, ∀ w ∈ F, z ≠ w → σ ≤ dist z w := fun z hz w hw ne => by
    have k : σ ≤ if z = w then 1 else dist z w := hσ (z, w) (Finset.mk_mem_product hz hw)
    rwa [if_neg ne] at k
  obtain ⟨ρ, ρ0, r1, r2, r3⟩ : ∃ ρ > 0, 4 * ρ ≤ σ ∧ ρ ≤ t ∧ ρ ≤ R - t := by
    have m1 := min_le_left (σ / 4) (min t (R - t))
    have m2 := min_le_right (σ / 4) (min t (R - t))
    exact ⟨min (σ / 4) (min t (R - t)), lt_min (by linarith) (lt_min t0 (sub_pos.2 tR)), by linarith,
      m2.trans (min_le_left _ _), m2.trans (min_le_right _ _)⟩
  have ac := fun z (hz : z ∈ F) => isGood_across (z := z) shape easy hD hY hR h
    (fun e => by have k := hF z hz; rw [e, dist_self] at k; linarith) (by rw [hF z hz]; exact tR) δ0 ρ0
  choose! ρf f1 f2 ηf f3 f4 using ac
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ z ∈ F, 2 / ρf z := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by
    rw [hL]
    exact Finset.sum_nonneg fun z hz => div_nonneg zero_le_two (f1 z hz).le
  have far : ∀ z ∈ F, ∀ w ∈ F, z ≠ w → ρf z + ρf w ≤ dist z w := fun z hz w hw ne => by
    linarith [sep z hz w hw ne, f2 z hz, f2 w hw]
  -- one rate at the points outside the smaller balls
  obtain ⟨K, hK⟩ : ∃ K : Set Y, K = {x | |dist x o - t| ≤ β₀} ∩ ⋂ z ∈ F, {x | ρf z / 2 ≤ dist z x} := ⟨_, rfl⟩
  have Kc : IsCompact K := by
    refine (isCompact_closedBall o (t + β₀)).of_isClosed_subset ?_ fun x hx => ?_
    · rw [hK]
      exact (isClosed_le (continuous_abs.comp ((continuous_id.dist continuous_const).sub continuous_const))
        continuous_const).inter (isClosed_iInter fun z => isClosed_iInter fun _ =>
          isClosed_le continuous_const (continuous_const.dist continuous_id))
    · rw [hK] at hx
      have k : |dist x o - t| ≤ β₀ := hx.1
      have k' := (abs_le.1 k).2
      rw [mem_closedBall]
      linarith
  obtain ⟨r, r0, rate⟩ := exists_rate (φ := fun y => dist y o) (ψ := fun y => dist y o) M1 Kc fun x hx => by
    rw [hK] at hx
    obtain ⟨g, hg, r, r0, s⟩ := crit x hx.1 fun hF' => by
      have k : ρf x / 2 ≤ dist x x := mem_iInter₂.1 hx.2 x hF'
      rw [dist_self] at k
      linarith [f1 x hF']
    exact ⟨g, hg, r, r0, s, s⟩
  obtain ⟨m, m0, hm⟩ := exists_pos_le F f3
  obtain ⟨β, β0, b1, b2, b3, b4, b5⟩ : ∃ β > 0, β ≤ β₀ ∧ 2 * β ≤ m ∧ 2 * β ≤ 1 ∧ 2 * β * L ≤ 3 / 4 ∧
      2 * β * L ≤ r / 2 := by
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = min (3 / 4) (r / 2) / (2 * (L + 1)) := ⟨_, rfl⟩
    have L1 : 0 < 2 * (L + 1) := by linarith
    have τ0 : 0 < τ := by
      rw [hτ]
      exact div_pos (lt_min (by norm_num) (half_pos r0)) L1
    have τ1 : τ * (2 * (L + 1)) = min (3 / 4) (r / 2) := by
      rw [hτ]
      exact div_mul_cancel₀ _ L1.ne'
    have τ2 := min_le_left (3 / 4) (r / 2)
    have τ3 := min_le_right (3 / 4) (r / 2)
    obtain ⟨β, hβ⟩ : ∃ β, β = min τ (min β₀ (min (m / 2) (1 / 2))) := ⟨_, rfl⟩
    have c1 : β ≤ τ := by
      rw [hβ]
      exact min_le_left _ _
    have c2 : β ≤ min β₀ (min (m / 2) (1 / 2)) := by
      rw [hβ]
      exact min_le_right _ _
    have c3 := c2.trans (min_le_right _ _)
    have c4 := c3.trans (min_le_left _ _)
    have c5 := c3.trans (min_le_right _ _)
    have c6 := mul_le_mul_of_nonneg_right c1 L0
    have c7 : τ * (2 * (L + 1)) = 2 * (τ * L) + 2 * τ := by ring
    have c8 : 2 * β * L = 2 * (β * L) := by ring
    refine ⟨β, ?_, c2.trans (min_le_left _ _), by linarith, by linarith, by linarith, by linarith⟩
    rw [hβ]
    exact lt_min τ0 (lt_min β00 (lt_min (half_pos m0) one_half_pos))
  refine ⟨β, β0, fun p q a pt tq qR hp hq a0 ap fair => ?_⟩
  obtain ⟨η, hη⟩ : ∃ η, η = q - p := ⟨_, rfl⟩
  have hp' := (abs_lt.1 hp).1
  have hq' := (abs_lt.1 hq).2
  have η0 : 0 < η := by linarith
  have η1 : η ≤ 2 * β := by linarith
  have p0 : 0 < p := a0.trans_le ap
  have q0 : 0 < q := t0.trans tq
  have ηL : η * L ≤ 2 * β * L := mul_le_mul_of_nonneg_right η1 L0
  -- the functions with bumps
  have body : ∀ U ⊆ F, IsBody o R c (1 / 4) 2 fun x => dist x o - q + η * bumps ρf U x := fun U hU => by
    refine isBody_bumps h q0 qR.le η0.le (fun z hz => f1 z (hU hz)) ?_ fun z hz => ?_
    · have k : ∑ z ∈ U, 2 / ρf z ≤ L := by
        rw [hL]
        exact Finset.sum_le_sum_of_subset_of_nonneg hU fun z hz _ => div_nonneg zero_le_two (f1 z hz).le
      linarith [mul_le_mul_of_nonneg_left k η0.le]
    · rw [hF z (hU hz)]
      exact (f2 z (hU hz)).trans r2
  have le_one : ∀ U ⊆ F, ∀ x, bumps ρf U x ≤ 1 := fun U hU x =>
    bumps_le_one (fun z hz => f1 z (hU hz)) fun z hz w hw => far z (hU hz) w (hU hw)
  -- the last step
  have last : ∀ ε > 0, IsGood o c δ ε (fun x => dist x o - q + η * bumps ρf F x) fun x => dist x o - p := by
    refine isGood_served easy hD hY hR h p0 (pt.trans tq).le (by linarith) qR δ0 (body F subset_rfl)
      (fun x => le_add_of_nonneg_right (mul_nonneg η0.le bumps_nonneg)) (fun x => ?_) fun x hx hx' => ?_
    · show dist x o - q + η * bumps ρf F x ≤ dist x o - q + (q - p) * roof o R x
      rw [← hη]
      have k : bumps ρf F x ≤ roof o R x := by
        by_cases H : ∃ z ∈ F, dist z x < ρf z
        · obtain ⟨z, hz, k1⟩ := H
          have k2 := dist_triangle x z o
          rw [hF z hz, dist_comm x z] at k2
          rw [roof_eq_one (by linarith [f2 z hz])]
          exact le_one F subset_rfl x
        · rw [bumps_eq_zero f1 fun z hz => not_lt.1 fun k => H ⟨z, hz, k⟩]
          exact roof_nonneg
      linarith [mul_le_mul_of_nonneg_left k η0.le]
    · have hx2 : dist x o - q + η * bumps ρf F x ≤ 0 := hx'
      have k1 := mul_nonneg η0.le (bumps_nonneg (ρ := ρf) (U := F) (x := x))
      have k2 : |dist x o - t| ≤ β₀ := abs_le.2 ⟨by linarith, by linarith⟩
      by_cases H : ∀ z ∈ F, ρf z / 2 ≤ dist z x
      · -- outside the smaller balls
        obtain ⟨g, hg, s1, -⟩ := rate x (by rw [hK]; exact ⟨k2, mem_iInter₂.2 fun z hz => H z hz⟩)
        refine ⟨g, hg, r / 2, half_pos r0, s1.mono (half_le_self r0.le), ?_⟩
        have k3 := serves_add_lip (ℓ := η * L) (ψ := fun y => η * bumps ρf F y - q) M1 hg s1
          (mul_nonneg η0.le L0) fun y y' => by
            show |η * bumps ρf F y - q - (η * bumps ρf F y' - q)| ≤ η * L * dist y y'
            have e : η * bumps ρf F y - q - (η * bumps ρf F y' - q) = η * (bumps ρf F y - bumps ρf F y') := by
              ring
            rw [e, abs_mul, abs_of_nonneg η0.le, mul_assoc, hL]
            exact mul_le_mul_of_nonneg_left (bumps_lip f1 y y') η0.le
        refine (k3.mono (by linarith)).congr M1 hg (Eventually.of_forall fun y => ?_)
        show dist y o + (η * bumps ρf F y - q) = dist y o - q + η * bumps ρf F y
        ring
      · -- in a smaller ball
        have H' : ∃ z ∈ F, dist z x < ρf z / 2 := by
          by_contra k
          exact H fun z hz => not_lt.1 fun k' => k ⟨z, hz, k'⟩
        obtain ⟨z, hz, k3⟩ := H'
        have one : ∀ y, dist z y < ρf z / 2 → bumps ρf F y = 1 := fun y hy => by
          rw [bumps_eq f1 far hz (hy.trans (half_lt_self (f1 z hz)))]
          exact bump_eq_one (f1 z hz) hy.le
        rw [one x k3] at hx2
        have k4 : dist x o = p := by linarith
        obtain ⟨g, hg, r', r0', s⟩ := crit x k2 fun k => by linarith [hF x k]
        refine ⟨g, hg, r', r0', s, (serves_sub s p).congr M1 hg ?_⟩
        filter_upwards [isOpen_ball.mem_nhds (mem_ball'.2 k3)] with y hy
        show dist y o - p = dist y o - q + η * bumps ρf F y
        rw [one y (mem_ball'.1 hy), hη]
        ring
  -- one bump after the other
  have bumped : ∀ U : Finset Y, U ⊆ F →
      (∀ ε > 0, IsFair o c (1 + 2 / (1 / 4)) δ ε (fun x => dist x o - q + η * bumps ρf U x)
        fun x => dist x o - a) →
      ∀ ε > 0, IsFair o c (1 + 2 / (1 / 4)) δ ε (fun x => dist x o - q + η * bumps ρf ∅ x)
        fun x => dist x o - a := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact fun _ k => k
    | insert z U hzU ih =>
      intro hU k
      have hz : z ∈ F := hU (Finset.mem_insert_self z U)
      have hU' : U ⊆ F := (Finset.subset_insert z U).trans hU
      refine ih hU' fun ε ε0 => ?_
      have e : ∀ x, dist x o - q + η * bumps ρf (insert z U) x =
          dist x o - q + η * bumps ρf U x + η * bump z (ρf z) x := fun x => by
        unfold bumps
        rw [Finset.sum_insert hzU]
        ring
      have g := f4 z hz η η0 (η1.trans (b2.trans (hm z hz))) q _ _ (body U hU') (body _ hU) e
        (fun x hx => by
          show dist x o - q + η * bumps ρf U x = dist x o - q
          have k0 : bumps ρf U x = 0 := bumps_eq_zero (fun w hw => f1 w (hU' hw)) fun w hw => by
            have k1 := sep z hz w (hU' hw) fun k => hzU (by rw [k]; exact hw)
            have k2 := dist_triangle z x w
            rw [dist_comm x w] at k2
            linarith [f2 z hz, f2 w (hU' hw)]
          rw [k0, mul_zero, add_zero])
        (by rw [hF z hz]; exact tq) (by rw [hF z hz]; linarith) (ε / 2) (half_pos ε0)
      have k' := g.trans_isFair h (by norm_num) zero_le_two (body U hU') (body _ hU)
        (isBody_level h a0 (ap.trans (pt.le.trans tR.le)))
        (fun x => by
          show dist x o - q + η * bumps ρf U x ≤ dist x o - q + η * bumps ρf (insert z U) x
          rw [e]
          exact le_add_of_nonneg_right (mul_nonneg η0.le bump_nonneg))
        (fun x => by
          show dist x o - q + η * bumps ρf (insert z U) x ≤ dist x o - a
          linarith [mul_le_mul_of_nonneg_left (le_one _ hU x) η0.le])
        (k (ε / 2) (half_pos ε0))
      rwa [add_halves] at k'
  have e : (fun x => dist x o - q + η * bumps ρf ∅ x) = fun x => dist x o - q := by
    funext x
    unfold bumps
    rw [Finset.sum_empty, mul_zero, add_zero]
  rw [← e]
  refine bumped F subset_rfl fun ε ε0 => ?_
  have k := (last (ε / 2) (half_pos ε0)).trans_isFair h (by norm_num) zero_le_two (body F subset_rfl)
    (isBody_level h p0 (pt.le.trans tR.le)) (isBody_level h a0 (ap.trans (pt.le.trans tR.le)))
    (fun x => by
      show dist x o - q + η * bumps ρf F x ≤ dist x o - p
      linarith [mul_le_mul_of_nonneg_left (le_one F subset_rfl x) η0.le])
    (fun x => sub_le_sub_left ap _) (fair (ε / 2) (half_pos ε0))
  rwa [add_halves] at k

end Steps

/-! ### Critical points -/

private theorem hypLaw_ne : hypLaw ≠ sphLaw := fun h => by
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

/-- The critical points of the distance from `o`, in the spherical case only those at distance less than `π / 2`. -/
def Critical (m : ℕ) (D : ℝ → ℝ → ℝ → ℝ) {Y : Type} [MetricSpace Y] (o : Y) : Set Y :=
  {z | (D = sphLaw → dist z o < Real.pi / 2) ∧
    ¬ ∃ g ∈ Translations m m D Y z, ∃ r > 0, Serves g z r fun y => dist y o}

theorem finite_critical {m : ℕ} (crit : CriticalIsolated m) (rim : RimIsServed m) {D : ℝ → ℝ → ℝ → ℝ} {Y : Type}
    [MetricSpace Y] [ProperSpace Y] (hD : IsCurved D Y) (hY : IsConic m D Y) (o : Y) {R : ℝ}
    (hR : D = sphLaw → R ≤ Real.pi / 2) : (Critical m D o ∩ closedBall o R).Finite := by
  have loc : ∀ z ∈ closedBall o R, ∃ W ∈ 𝓝 z, ∀ x ∈ W, x ∈ Critical m D o → x = z := by
    intro z hz
    by_cases h : D = sphLaw → dist z o < Real.pi / 2
    · obtain ⟨W, hW, k⟩ := crit D Y hD hY o z h
      refine ⟨W, hW, fun x hx hC => ?_⟩
      by_contra ne
      exact hC.2 (k x hx ne)
    · -- the rim of the hemisphere
      have hs : D = sphLaw := by
        by_contra k
        exact h fun k' => absurd k' k
      have h1 : Real.pi / 2 ≤ dist z o := not_lt.1 fun k => h fun _ => k
      have h2 : dist z o ≤ Real.pi / 2 := (mem_closedBall.1 hz).trans (hR hs)
      have H : IsSpherical Y := by
        rcases hD with ⟨k, -⟩ | ⟨-, k⟩
        · exact absurd (k.symm.trans hs) hypLaw_ne
        · exact k
      subst hs
      haveI : CompactSpace Y := ⟨(isCompact_closedBall o Real.pi).of_isClosed_subset isClosed_univ
        fun x _ => mem_closedBall.2 (H.le_pi x o)⟩
      obtain ⟨W, hW, r, r0, k⟩ := rim Y H hY o z (le_antisymm h2 h1)
      refine ⟨W, hW, fun x hx hC => ?_⟩
      obtain ⟨g, hg, s⟩ := k x hx (hC.1 rfl)
      exact False.elim (hC.2 ⟨g, hg, r, r0, s⟩)
  choose! W hW k using loc
  obtain ⟨t, ht, cov⟩ := (isCompact_closedBall o R).elim_nhds_subcover W hW
  refine t.finite_toSet.subset fun x hx => ?_
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (cov hx.2)
  rw [k z (ht z hz) x hxz hx.1]
  exact hz

/-! ### The chain of steps -/

/-- The point at the distance `r` from `o` on a segment from `x` to `o` is unique. -/
theorem IsCurved.point_unique {D : ℝ → ℝ → ℝ → ℝ} {Y : Type} [MetricSpace Y] (hD : IsCurved D Y) {o x p p' : Y}
    (hx : D = sphLaw → dist x o ≤ Real.pi / 2) (h : dist x p + dist p o = dist x o)
    (h' : dist x p' + dist p' o = dist x o) (e : dist p o = dist p' o) : p = p' := by
  have k : dist p p' ≤ dist x x := by
    rcases hD with ⟨-, H⟩ | ⟨hs, H⟩
    · exact H.dist_le h h' e
    · exact H.dist_le (hx hs) (hx hs) h h' e
  rw [dist_self] at k
  exact dist_le_zero.1 k

/-- **The steps between two spheres.** -/
theorem stepOfSpheres_of_parts {n : ℕ} (shape : ShapeOfCone n) (easy : TranslationsAreEasy (n + 1) (n + 1))
    (crit : CriticalIsolated (n + 1)) (rim : RimIsServed (n + 1)) : StepOfSpheres (n + 1) := by
  intro D Y _ _ hD hY o
  have fin := fun (R : ℝ) (hR : D = sphLaw → R ≤ Real.pi / 2) => finite_critical crit rim hD hY o hR
  have served : ∀ x, (D = sphLaw → dist x o < Real.pi / 2) → x ∉ Critical (n + 1) D o →
      ∃ g ∈ Translations (n + 1) (n + 1) D Y x, ∃ r > 0, Serves g x r fun y => dist y o := fun x h1 h2 => by
    by_contra k
    exact h2 ⟨h1, k⟩
  refine ⟨Critical (n + 1) D o, fin, fun r r0 r1 hr => ⟨fun x => ?_, fun r' rr' r1' hr' ε ε0 => ?_⟩⟩
  · have hx : dist (x : Y) o = r := x.2
    obtain ⟨g, hg, s, s0, k⟩ := served x (fun hs => by rw [hx]; exact r1 hs) fun k => hr x k hx
    exact isFlatAt_of_serves hg s0 k
  classical
  have r0' : 0 < r' := r0.trans rr'
  obtain ⟨R, R0, R1⟩ : ∃ R, r' < R ∧ (D = sphLaw → R < Real.pi / 2) := by
    by_cases hs : D = sphLaw
    · have k := r1' hs
      exact ⟨(r' + Real.pi / 2) / 2, by linarith, fun _ => by linarith⟩
    · exact ⟨r' + 1, by linarith, fun k => absurd k hs⟩
  obtain ⟨c, hc⟩ := hD.exists_radial o (R := R) fun hs => (R1 hs).le
  have nine : (1 : ℝ) + 2 / (1 / 4) = 9 := by norm_num
  have d0 : 0 < 36 * (r' - r) := by linarith
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ > 0, 18 * δ ≤ 1 ∧ 36 * (r' - r) * δ ≤ ε := by
    have e : 36 * (r' - r) * (ε / (36 * (r' - r))) = ε := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ d0.ne'
    have m1 := min_le_left (1 / 18) (ε / (36 * (r' - r)))
    have m2 := (mul_le_mul_of_nonneg_left (min_le_right (1 / 18) (ε / (36 * (r' - r)))) d0.le).trans_eq e
    exact ⟨min (1 / 18) (ε / (36 * (r' - r))), lt_min (by norm_num) (div_pos ε0 d0), by linarith, m2⟩
  -- the critical radii
  obtain ⟨B, hB⟩ : ∃ B : Set ℝ, B = (fun z => dist z o) '' Critical (n + 1) D o := ⟨_, rfl⟩
  have B1 : ∀ x ∈ Critical (n + 1) D o, dist x o ∈ B := fun x hx => by
    rw [hB]
    exact ⟨x, hx, rfl⟩
  have B2 : (B ∩ Icc r r').Finite := by
    refine ((fin R fun hs => (R1 hs).le).image fun z => dist z o).subset fun s hs => ?_
    obtain ⟨h1, -, h2⟩ := hs
    rw [hB] at h1
    obtain ⟨z, hz, e⟩ := h1
    have e' : dist z o = s := e
    refine ⟨z, ⟨hz, mem_closedBall.2 ?_⟩, e⟩
    rw [e']
    exact h2.trans R0.le
  have B3 : ∀ s, (∀ z ∈ Critical (n + 1) D o, dist z o ≠ s) → s ∉ B := fun s hs k => by
    rw [hB] at k
    obtain ⟨z, hz, e⟩ := k
    exact hs z hz e
  -- all radii can be reached
  have key := chain_on_Icc (Q := fun s => ∀ ε > 0, IsFair o c (1 + 2 / (1 / 4)) δ ε (fun x => dist x o - s)
    fun x => dist x o - r) B2 (B3 r hr)
    (fun ε ε0 => isFair_refl hc (by norm_num) zero_le_two (isBody_level hc r0 (rr'.le.trans R0.le)) ε0.le)
    (fun t ht => ?_) r' ⟨rr'.le, le_rfl⟩ (B3 r' hr')
  · -- the homeomorphism
    have good := (key (ε / 36) (by linarith)).isGood (by norm_num) δ0.le (by linarith) (by rw [nine]; linarith)
    obtain ⟨ψ, hψ⟩ := good
    have e1 : ∀ s, sphere o s = Zeros fun x => dist x o - s := fun s => Set.ext fun x => by
      show dist x o = s ↔ dist x o - s = 0
      exact sub_eq_zero.symm
    refine ⟨(Homeomorph.setCongr (e1 r')).trans (ψ.trans (Homeomorph.setCongr (e1 r).symm)), fun x p h1 h2 => ?_⟩
    have hx : dist (x : Y) o = r' := x.2
    have s0 : 0 ≤ r' - r := by linarith
    have s1 : r' - r ≤ dist (x : Y) o := by linarith
    have xR : dist (x : Y) o ≤ R := by linarith
    have k1 := hc.dist_right x (r' - r) xR s0 s1
    have k2 := hc.dist_left x (r' - r) xR s0 s1
    have k3 : c (r' - r) (x : Y) = p := by
      refine hD.point_unique (o := o) (x := x) (fun hs => ?_) (by linarith) (by linarith) (by linarith)
      linarith [R1 hs]
    have k4 := hψ ⟨x, (e1 r').subset x.2⟩ (r' - r) ⟨s0, s1, by
      show dist (c (r' - r) (x : Y)) o - r = 0
      linarith⟩
    have k5 : dist (ψ ⟨x, (e1 r').subset x.2⟩ : Y) p ≤ ε := by
      rw [← k3]
      refine k4.trans ?_
      rw [nine]
      linarith
    exact k5
  -- the critical radii near `t`
  have t0 : 0 < t := r0.trans_le ht.1
  have fR := fin R fun hs => (R1 hs).le
  obtain ⟨m, m0, hm⟩ := exists_pos_le fR.toFinset (f := fun z => if dist z o = t then 1 else |dist z o - t|)
    (fun z _ => by
      show 0 < if dist z o = t then 1 else |dist z o - t|
      split_ifs with k
      · exact one_pos
      · exact abs_pos.2 (sub_ne_zero.2 k))
  obtain ⟨β₁, β1, c1, c2, c3⟩ : ∃ β > 0, 2 * β ≤ m ∧ β ≤ R - r' ∧ 2 * β ≤ 1 := by
    have m1 := min_le_left (m / 2) (min (R - r') (1 / 2))
    have m2 := min_le_right (m / 2) (min (R - r') (1 / 2))
    have m3 := m2.trans (min_le_left _ _)
    have m4 := m2.trans (min_le_right _ _)
    exact ⟨min (m / 2) (min (R - r') (1 / 2)), lt_min (half_pos m0) (lt_min (sub_pos.2 R0) one_half_pos),
      by linarith, m3, by linarith⟩
  have near : ∀ x, |dist x o - t| ≤ β₁ → dist x o ≤ R := fun x hx => by
    linarith [(abs_le.1 hx).2, ht.2]
  have only : ∀ x, |dist x o - t| ≤ β₁ → x ∈ Critical (n + 1) D o → dist x o = t := fun x hx hC => by
    by_contra ne
    have k : m ≤ if dist x o = t then 1 else |dist x o - t| :=
      hm x (fR.mem_toFinset.2 ⟨hC, mem_closedBall.2 (near x hx)⟩)
    rw [if_neg ne] at k
    linarith
  have srv : ∀ x, |dist x o - t| ≤ β₁ → x ∉ Critical (n + 1) D o →
      ∃ g ∈ Translations (n + 1) (n + 1) D Y x, ∃ r > 0, Serves g x r fun y => dist y o := fun x hx hC =>
    served x (fun hs => (near x hx).trans_lt (R1 hs)) hC
  obtain ⟨β₂, β2, across⟩ := fair_across shape easy hD hY R1 hc δ0 t0 (ht.2.trans_lt R0) β1
    (fR.toFinset.filter fun z => dist z o = t) (fun z hz => (Finset.mem_filter.1 hz).2) fun x hx hF =>
      srv x hx fun hC => hF (Finset.mem_filter.2
        ⟨fR.mem_toFinset.2 ⟨hC, mem_closedBall.2 (near x hx)⟩, only x hx hC⟩)
  refine ⟨min β₁ β₂, lt_min β1 β2, fun p q rp pq qr hp hq pt qt fair => ?_⟩
  have pt1 := pt.trans_le (min_le_left _ _)
  have qt1 := qt.trans_le (min_le_left _ _)
  have qR : q < R := qr.trans_lt R0
  by_cases H : p < t ∧ t < q
  · exact across p q r H.1 H.2 qR (pt.trans_le (min_le_right _ _)) (qt.trans_le (min_le_right _ _)) r0 rp fair
  · -- there is no critical radius between `p` and `q`
    have a1 := (abs_lt.1 pt1).1
    have a2 := (abs_lt.1 qt1).2
    refine fair_regular easy hD hY R1 hc pq (by linarith) qR δ0 r0 rp (fun x h1 h2 => ?_) fair
    have hx : |dist x o - t| ≤ β₁ := abs_le.2 ⟨by linarith, by linarith⟩
    refine srv x hx fun hC => H ?_
    have e := only x hx hC
    have tB : t ∈ B := by
      rw [← e]
      exact B1 x hC
    rw [e] at h1 h2
    exact ⟨lt_of_le_of_ne h1 fun k => hp (by rw [k]; exact tB),
      lt_of_le_of_ne h2 fun k => hq (by rw [← k]; exact tB)⟩

/-- **Parts B4 to B10 fit together.** -/
theorem stepsOfDiscs_of_parts (h1 : ∀ n, BallsAreDiscs n → LensesAreDiscs n) (h2 : ∀ n, LensesAreServed n)
    (h3 : ∀ m, (∀ i < m, ShapeOfCone i) → TranslationsAreEasy m m) (h4 : ∀ m, CriticalIsolated m)
    (h5 : ∀ m, RimIsServed m) : StepsOfDiscs := by
  intro m hm balls
  have shape : ∀ i < m, ShapeOfCone i := fun i hi => shapeOfCone_of_halves (h1 i (balls i hi)) (h2 i)
  cases m with
  | zero => exact absurd hm (by norm_num)
  | succ n => exact stepOfSpheres_of_parts (shape n (Nat.lt_succ_self n)) (h3 _ shape) (h4 _) (h5 _)

end SmoothCAT
