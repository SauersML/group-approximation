import GroupApproximation.SmoothCAT.Middle
import GroupApproximation.SmoothCAT.Rate
import GroupApproximation.SmoothCAT.Shape

/-!
# The step across a critical point

Let `z` be a point of a conic space `Y`, `z ≠ o`. Near `z` let `φ' = dist · o - t` with `φ' z < 0`, and let
`φ = φ' + η χ`, where `χ` is a cut-off function around `z`, and `φ z > 0`. So the step from `φ'` to `φ` goes across
`z`. If `z` is critical for the distance from `o`, no motion serves at `z`.

`isGood_across`: for small `η` this step is good for each `δ > 0` and `ε > 0`. It is divided into three steps. The
middle one goes across a small lens around `z` (`ShapeOfCone`). For the two others there are motions.
-/

open Set Metric Filter Topology

namespace SmoothCAT

set_option linter.unusedSectionVars false

/-! ### A cut-off function -/

section Bump

variable {Y : Type*} [MetricSpace Y] {z x : Y} {ρ : ℝ}

/-- This function is 1 at distance at most `ρ / 2` from `z`, and 0 at distance at least `ρ`. -/
noncomputable def bump (z : Y) (ρ : ℝ) (x : Y) : ℝ := max 0 (min 1 (2 - 2 * dist z x / ρ))

theorem bump_nonneg : 0 ≤ bump z ρ x := le_max_left _ _

theorem bump_le_one : bump z ρ x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem bump_eq_one (ρ0 : 0 < ρ) (h : dist z x ≤ ρ / 2) : bump z ρ x = 1 := by
  have k : 2 * dist z x / ρ ≤ 1 := (div_le_one ρ0).2 (by linarith)
  show max 0 (min 1 (2 - 2 * dist z x / ρ)) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem bump_eq_zero (ρ0 : 0 < ρ) (h : ρ ≤ dist z x) : bump z ρ x = 0 := by
  have k : 2 ≤ 2 * dist z x / ρ := (le_div_iff₀ ρ0).2 (by linarith)
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem bump_lip (ρ0 : 0 < ρ) (x y : Y) : |bump z ρ x - bump z ρ y| ≤ 2 / ρ * dist x y := by
  have q : 0 ≤ 2 / ρ := div_nonneg zero_le_two ρ0.le
  have p : 0 ≤ 2 / ρ * dist x y := mul_nonneg q dist_nonneg
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le ?_ ?_)))
  · rw [sub_self, abs_zero]
    exact p
  · rw [sub_self, abs_zero]
    exact p
  · have e : 2 - 2 * dist z x / ρ - (2 - 2 * dist z y / ρ) = 2 / ρ * (dist z y - dist z x) := by ring
    rw [e, abs_mul, abs_of_nonneg q]
    refine mul_le_mul_of_nonneg_left ?_ q
    have k := abs_dist_sub_le y x z
    rwa [dist_comm y z, dist_comm x z, dist_comm y x] at k

end Bump

/-! ### Motions -/

section Motions

variable {Y : Type*} [MetricSpace Y] {M : Y → Set (ℝ → Y → Y)} {m : ℝ → Y → Y} {x : Y} {r ℓ : ℝ} {φ ψ : Y → ℝ}

theorem serves_add_lip (hM : IsMoves M) (hm : m ∈ M x) (h : Serves m x r φ) (ℓ0 : 0 ≤ ℓ)
    (lip : ∀ x y, |ψ x - ψ y| ≤ ℓ * dist x y) : Serves m x (r - ℓ) fun y => φ y + ψ y := by
  obtain ⟨η1, p1, k1⟩ := hM.speed x m hm
  obtain ⟨η2, p2, k2⟩ := h
  refine ⟨min η1 η2, lt_min p1 p2, ?_⟩
  filter_upwards [k1, k2] with y q1 q2 s s0 s1
  have a1 := q1 s s0 (s1.trans (min_le_left _ _))
  have a2 := q2 s s0 (s1.trans (min_le_right _ _))
  have a3 := (le_abs_self _).trans ((lip (m s y) y).trans (mul_le_mul_of_nonneg_left a1 ℓ0))
  show φ (m s y) + ψ (m s y) ≤ φ y + ψ y - (r - ℓ) * s
  linarith

/-- On a compact set there is one rate for all points. -/
theorem exists_rate (hM : IsMoves M) {A : Set Y} (hA : IsCompact A)
    (k : ∀ x ∈ A, ∃ g ∈ M x, ∃ r > 0, Serves g x r φ ∧ Serves g x r ψ) :
    ∃ r > 0, ∀ x ∈ A, ∃ g ∈ M x, Serves g x r φ ∧ Serves g x r ψ := by
  refine hA.induction_on (p := fun S => ∃ r > 0, ∀ x ∈ S, ∃ g ∈ M x, Serves g x r φ ∧ Serves g x r ψ)
    ⟨1, one_pos, fun x hx => False.elim hx⟩ ?_ ?_ ?_
  · rintro S S' hS ⟨r, r0, q⟩
    exact ⟨r, r0, fun x hx => q x (hS hx)⟩
  · rintro S S' ⟨r, r0, q⟩ ⟨r', r0', q'⟩
    refine ⟨min r r', lt_min r0 r0', fun x hx => ?_⟩
    rcases hx with hx | hx
    · obtain ⟨g, hg, a1, a2⟩ := q x hx
      exact ⟨g, hg, a1.mono (min_le_left _ _), a2.mono (min_le_left _ _)⟩
    · obtain ⟨g, hg, a1, a2⟩ := q' x hx
      exact ⟨g, hg, a1.mono (min_le_right _ _), a2.mono (min_le_right _ _)⟩
  · intro x hx
    obtain ⟨g, hg, r, r0, a1, a2⟩ := k x hx
    have a3 : ∀ᶠ y in 𝓝 x, g ∈ M y ∧ Serves g y r φ ∧ Serves g y r ψ :=
      (hM.near x g hg).and (a1.near.and a2.near)
    exact ⟨{y | g ∈ M y ∧ Serves g y r φ ∧ Serves g y r ψ}, mem_nhdsWithin_of_mem_nhds a3, r, r0,
      fun y hy => ⟨g, hy.1, hy.2⟩⟩

end Motions

/-! ### The faces of the lens -/

/-- The two faces of a lens are homeomorphic, and the homeomorphism fixes the common points. -/
theorem LensIsDisc.exists_homeo {n : ℕ} {E : Type} [MetricSpace E] {z o' : E} {k k' b : ℝ}
    (H : LensIsDisc n z o' k k' b) {h1 h2 : E → ℝ}
    (e1 : ∀ x, h1 x = dist o' x - dist o' z - k * dist z x + b)
    (e2 : ∀ x, h2 x = dist o' x - dist o' z + k' * dist z x - b) :
    ∃ T : {x | 0 ≤ h1 x ∧ h2 x = 0} ≃ₜ {x | h1 x = 0 ∧ h2 x ≤ 0},
      (∀ p : {x | 0 ≤ h1 x ∧ h2 x = 0}, h1 (p : E) = 0 → (T p : E) = p) ∧
      ∀ q : {x | h1 x = 0 ∧ h2 x ≤ 0}, h2 (q : E) = 0 → (T.symm q : E) = q := by
  obtain ⟨F, cF, ran, inj, low, up⟩ := H
  have I1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have I0 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have in1 : ∀ x, x ∈ range F ↔ 0 ≤ h1 x ∧ h2 x ≤ 0 := fun x => by
    rw [ran, e1, e2]
    constructor
    · rintro ⟨a1, a2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨a1, a2⟩
      exact ⟨by linarith, by linarith⟩
  have low' : ∀ p, h1 (F p) = 0 ↔ (p.2 : ℝ) = -1 ∨ ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ = 1 := fun p => by
    rw [← low p, e1]
    constructor
    · intro q
      linarith
    · intro q
      linarith
  have up' : ∀ p, h2 (F p) = 0 ↔ (p.2 : ℝ) = 1 ∨ ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ = 1 := fun p => by
    rw [← up p, e2]
    constructor
    · intro q
      linarith
    · intro q
      linarith
  haveI : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have memP : ∀ u, F (u, ⟨1, I1⟩) ∈ {x | 0 ≤ h1 x ∧ h2 x = 0} := fun u =>
    ⟨((in1 _).1 (mem_range_self _)).1, (up' _).2 (Or.inl rfl)⟩
  have memQ : ∀ u, F (u, ⟨-1, I0⟩) ∈ {x | h1 x = 0 ∧ h2 x ≤ 0} := fun u =>
    ⟨(low' _).2 (Or.inl rfl), ((in1 _).1 (mem_range_self _)).2⟩
  obtain ⟨a, ha⟩ : ∃ a : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → {x | 0 ≤ h1 x ∧ h2 x = 0},
      ∀ u, (a u : E) = F (u, ⟨1, I1⟩) := ⟨fun u => ⟨_, memP u⟩, fun _ => rfl⟩
  obtain ⟨b', hb⟩ : ∃ b' : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → {x | h1 x = 0 ∧ h2 x ≤ 0},
      ∀ u, (b' u : E) = F (u, ⟨-1, I0⟩) := ⟨fun u => ⟨_, memQ u⟩, fun _ => rfl⟩
  have ca : Continuous a := by
    refine continuous_induced_rng.2 ?_
    have e : (Subtype.val ∘ a) = fun u => F (u, ⟨1, I1⟩) := funext ha
    rw [e]
    exact cF.comp (continuous_id.prodMk continuous_const)
  have cb : Continuous b' := by
    refine continuous_induced_rng.2 ?_
    have e : (Subtype.val ∘ b') = fun u => F (u, ⟨-1, I0⟩) := funext hb
    rw [e]
    exact cF.comp (continuous_id.prodMk continuous_const)
  have ba : Function.Bijective a := by
    constructor
    · intro u v huv
      have k := congrArg Subtype.val huv
      rw [ha, ha] at k
      exact ((inj _ _).1 k).1
    · rintro ⟨x, x1, x2⟩
      obtain ⟨p, rfl⟩ := (in1 x).2 ⟨x1, x2.le⟩
      refine ⟨p.1, Subtype.ext ?_⟩
      rw [ha]
      exact (inj _ _).2 ⟨rfl, ((up' p).1 x2).imp (fun q => Subtype.ext q.symm) id⟩
  have bb : Function.Bijective b' := by
    constructor
    · intro u v huv
      have k := congrArg Subtype.val huv
      rw [hb, hb] at k
      exact ((inj _ _).1 k).1
    · rintro ⟨x, x1, x2⟩
      obtain ⟨p, rfl⟩ := (in1 x).2 ⟨x1.symm.le, x2⟩
      refine ⟨p.1, Subtype.ext ?_⟩
      rw [hb]
      exact (inj _ _).2 ⟨rfl, ((low' p).1 x1).imp (fun q => Subtype.ext q.symm) id⟩
  obtain ⟨α, hα⟩ : ∃ α : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ {x | 0 ≤ h1 x ∧ h2 x = 0},
      ∀ u, α u = a u :=
    ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective a ba) ca, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ {x | h1 x = 0 ∧ h2 x ≤ 0},
      ∀ u, β u = b' u :=
    ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective b' bb) cb, fun _ => rfl⟩
  have same : ∀ u : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 →
      (β u : E) = α u := fun u hu => by
    rw [hα, hβ, ha, hb]
    exact (inj _ _).2 ⟨rfl, Or.inr hu⟩
  refine ⟨α.symm.trans β, fun p hp => ?_, fun q hq => ?_⟩
  · obtain ⟨u, rfl⟩ := α.surjective p
    rw [hα, ha] at hp
    have nu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      rcases (low' _).1 hp with q | q
      · have q' : (1 : ℝ) = -1 := q
        norm_num at q'
      · exact q
    show (β (α.symm (α u)) : E) = α u
    rw [α.symm_apply_apply]
    exact same u nu
  · obtain ⟨u, rfl⟩ := β.surjective q
    rw [hβ, hb] at hq
    have nu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      rcases (up' _).1 hq with q | q
      · have q' : (-1 : ℝ) = 1 := q
        norm_num at q'
      · exact q
    show (α (β.symm (β u)) : E) = β u
    rw [β.symm_apply_apply]
    exact (same u nu).symm

section Faces

variable {D : ℝ → ℝ → ℝ → ℝ} {Y : Type} [MetricSpace Y] {o z : Y} {R d ρ l e : ℝ} {c : ℝ → Y → Y} {f : Y → ℝ}

theorem face_lip {w : Y} (hf : ∀ x, f x = dist w x + l * dist z x + e) (hl : |l| ≤ 1 / 4) (x y : Y) :
    |f x - f y| ≤ 2 * dist x y := by
  have k1 := abs_dist_sub_le x y w
  have k2 := abs_dist_sub_le x y z
  rw [dist_comm x w, dist_comm y w] at k1
  rw [dist_comm x z, dist_comm y z] at k2
  have k3 : |l * (dist z x - dist z y)| ≤ 1 / 4 * dist x y := by
    rw [abs_mul]
    exact mul_le_mul hl k2 (abs_nonneg _) (by norm_num)
  have e1 : f x - f y = (dist w x - dist w y) + l * (dist z x - dist z y) := by
    rw [hf, hf]
    ring
  have k4 := abs_add_le (dist w x - dist w y) (l * (dist z x - dist z y))
  have k5 : 0 ≤ dist x y := dist_nonneg
  rw [e1]
  linarith

/-- Near `z` such a function decreases on the way to `o`. -/
theorem face_rate (hD : IsCurved D Y) (h : IsRadial o R c) (d0 : 0 < d) (d1 : d ≤ 1 / 2) (dz : d ≤ dist z o)
    (hzR : dist z o ≤ R) (hρ : 8 * ρ ≤ d) (hf : ∀ x, f x = dist (c d z) x + l * dist z x + e)
    (hl : |l| ≤ 1 / 4) {x : Y} (hx : dist z x ≤ ρ) (hxR : dist x o ≤ R) :
    ∃ η > 0, ∀ s, 0 ≤ s → s ≤ η → s ≤ dist x o → f (c s x) ≤ f x - 1 / 4 * s := by
  obtain ⟨w, hw⟩ : ∃ w, w = c d z := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = dist x o - (dist z o - d) := ⟨_, rfl⟩
  have t0 := dist_triangle z x o
  have L0 : 0 < L := by linarith
  have L1 : L ≤ dist x o := by linarith
  have zw : dist z w = d := by
    rw [hw]
    exact h.dist_left z d hzR d0.le dz
  have near : dist (c L x) w ≤ ρ := by
    rw [hw]
    have k := h.contract x z L d hxR hzR L0.le d0.le L1 dz (by linarith)
    rw [dist_comm x z] at k
    exact k.trans hx
  have t1 := dist_triangle z x w
  have t2 := dist_triangle x z w
  rw [dist_comm x z] at t2
  obtain ⟨η, η0, k⟩ := hD.rate (x := x) (y := c L x) (w := w) (by linarith) (by linarith) (by linarith)
  refine ⟨min η L, lt_min η0 L0, fun s s0 s1 s2 => ?_⟩
  have sL : s ≤ L := s1.trans (min_le_right _ _)
  have e1 := h.dist_left x s hxR s0 s2
  have bt : Between x (c s x) (c L x) := by
    show dist x (c s x) + dist (c s x) (c L x) = dist x (c L x)
    rw [e1, h.dist_same hxR s0 sL L1, h.dist_left x L hxR L0.le L1]
    ring
  have k1 := k s (c s x) s0 (s1.trans (min_le_left _ _)) e1 bt
  have k2 := abs_dist_sub_le (c s x) x z
  rw [dist_comm (c s x) x, e1, dist_comm (c s x) z, dist_comm x z] at k2
  have k3 : l * (dist z (c s x) - dist z x) ≤ 1 / 4 * s := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hl k2 (abs_nonneg _) (by norm_num)
  rw [hf, hf, ← hw, dist_comm w (c s x), dist_comm w x]
  linarith

end Faces

/-! ### The step -/

section Across

variable {Y : Type} [MetricSpace Y]

theorem continuous_of_abs {f : Y → ℝ} {Λ : ℝ} (lip : ∀ x y, |f x - f y| ≤ Λ * dist x y) : Continuous f := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Λ) fun x y => ?_).continuous
  rw [Real.dist_eq]
  exact (lip x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Λ) dist_nonneg)

theorem abs_mul_dist_le (z : Y) (l e : ℝ) (x y : Y) :
    |(l * dist z x + e) - (l * dist z y + e)| ≤ |l| * dist x y := by
  have e1 : (l * dist z x + e) - (l * dist z y + e) = l * (dist z x - dist z y) := by ring
  have k := abs_dist_sub_le x y z
  rw [dist_comm x z, dist_comm y z] at k
  rw [e1, abs_mul]
  exact mul_le_mul_of_nonneg_left k (abs_nonneg l)

/-- THE STEP ACROSS A POINT `z`. -/
theorem isGood_across {n : ℕ} (shape : ShapeOfCone n) (easy : TranslationsAreEasy (n + 1) (n + 1))
    [ProperSpace Y] {D : ℝ → ℝ → ℝ → ℝ} (hD : IsCurved D Y) (hY : IsConic (n + 1) D Y) {o z : Y} {R : ℝ}
    {c : ℝ → Y → Y} (hR : D = sphLaw → R < Real.pi / 2) (h : IsRadial o R c) (hz : z ≠ o)
    (hzR : dist z o < R) {δ ρ : ℝ} (δ0 : 0 < δ) (ρ0 : 0 < ρ) :
    ∃ ρ₁ > 0, ρ₁ ≤ ρ ∧ ∃ η₀ > 0, ∀ η > 0, η ≤ η₀ → ∀ (t : ℝ) (φ' φ : Y → ℝ), IsBody o R c (1 / 4) 2 φ' →
      IsBody o R c (1 / 4) 2 φ → (∀ x, φ x = φ' x + η * bump z ρ₁ x) →
      (∀ x, dist z x < 2 * ρ₁ → φ' x = dist x o - t) → dist z o < t → t < dist z o + η →
      ∀ ε > 0, IsGood o c δ ε φ' φ := by
  have M1 : IsMoves (Translations (n + 1) (n + 1) D Y) := isMoves_translations _ _ _ _
  have nine : (1 : ℝ) + 2 / (1 / 4) = 9 := by norm_num
  -- the constants
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (2 * (1 + 2 * 2 / (1 / 4 / 2))) ^ 3 := ⟨_, rfl⟩
  have C0 : 0 < C := by
    rw [hC]
    norm_num
  obtain ⟨δ₁, δ1, q1, q2⟩ : ∃ δ₁ > 0, C * δ₁ ≤ 1 / 18 ∧ 18 * (C * δ₁) ≤ δ := by
    have p : 0 < 18 * C := by linarith
    have e : min 1 δ / (18 * C) * (18 * C) = min 1 δ := div_mul_cancel₀ _ p.ne'
    have m1 := min_le_left 1 δ
    have m2 := min_le_right 1 δ
    exact ⟨min 1 δ / (18 * C), div_pos (lt_min one_pos δ0) p, by linarith, by linarith⟩
  have Cδ : 0 < C * δ₁ := mul_pos C0 δ1
  -- the point `w` on the way from `z` to `o`
  obtain ⟨R₀, R0, sh⟩ := shape D Y hD hY z o hz fun k => hzR.trans (hR k)
  have zo : 0 < dist z o := dist_pos.2 hz
  obtain ⟨d, d0, d1, d2, d3⟩ : ∃ d > 0, d ≤ R₀ ∧ d ≤ 1 / 2 ∧ d ≤ dist z o :=
    ⟨min R₀ (min (1 / 2) (dist z o)), lt_min R0 (lt_min (by norm_num) zo), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨w, hw⟩ : ∃ w, w = c d z := ⟨_, rfl⟩
  have zw : dist z w = d := by
    rw [hw]
    exact h.dist_left z d hzR.le d0.le d3
  have wo : dist w o = dist z o - d := by
    rw [hw]
    exact h.dist_right z d hzR.le d0.le d3
  have wz : w ≠ z := fun k => by
    rw [k, dist_self] at zw
    exact d0.ne zw
  obtain ⟨ρ₀, r0, two, sh2⟩ := sh w (by
    show dist z w + dist w o = dist z o
    rw [zw, wo]
    ring) wz (zw.le.trans d1)
  -- the ball `K` around `z`
  obtain ⟨ρ₁, p0, p1, p2, p3, p4⟩ : ∃ ρ₁ > 0, ρ₁ ≤ ρ ∧ ρ₁ ≤ ρ₀ ∧ 8 * ρ₁ ≤ d ∧ dist z o + ρ₁ < R := by
    obtain ⟨m, hm⟩ : ∃ m, m = min (d / 8) ((R - dist z o) / 2) := ⟨_, rfl⟩
    have m0 : 0 < m := by
      rw [hm]
      exact lt_min (by linarith) (by linarith)
    have m1 : m ≤ d / 8 := by
      rw [hm]
      exact min_le_left _ _
    have m2 : m ≤ (R - dist z o) / 2 := by
      rw [hm]
      exact min_le_right _ _
    have m3 : min ρ (min ρ₀ m) ≤ m := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨min ρ (min ρ₀ m), lt_min ρ0 (lt_min r0 m0), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), by linarith, by linarith⟩
  have hK : IsCompact (closedBall z ρ₁) := isCompact_closedBall _ _
  have inK : ∀ x, x ∈ closedBall z ρ₁ ↔ dist z x ≤ ρ₁ := fun x => by rw [mem_closedBall, dist_comm]
  have KR : ∀ x, dist z x ≤ ρ₁ → dist x o < R := fun x hx => by
    have k := dist_triangle x z o
    rw [dist_comm x z] at k
    linarith
  have Ko : ∀ x, dist z x ≤ ρ₁ → x ≠ o := fun x hx k => by
    rw [k] at hx
    linarith
  have cz : Continuous fun x => dist z x := continuous_const.dist continuous_id
  -- one rate on the ring where the cut-off function is not constant
  obtain ⟨r, r1, hr⟩ := exists_rate (φ := fun y => dist y o) (ψ := fun y => dist w y) M1
    (hK.inter_right (isClosed_le (continuous_const : Continuous fun _ : Y => ρ₁ / 2) cz)) fun x hx => by
      have a1 := (inK x).1 hx.1
      have a2 : ρ₁ / 2 ≤ dist z x := hx.2
      exact two x (fun k => by
        rw [k, dist_self] at a2
        linarith) (a1.trans p2)
  refine ⟨ρ₁, p0, p1, r * ρ₁ / 4, div_pos (mul_pos r1 p0) (by norm_num),
    fun η η0 η1 t φ' φ b' b hφ hφ' t1 t2 ε ε0 => ?_⟩
  -- the lens
  obtain ⟨ν, ν0, ν1, ν2, ν3, ν4, ν5, ν6⟩ : ∃ ν > 0, ν ≤ r / 2 ∧ ν ≤ 1 / 4 ∧ ν ≤ ρ₁ / 4 ∧
      ν ≤ (t - dist z o) / 2 ∧ ν ≤ (dist z o + η - t) / 2 ∧ ν ≤ ε / 972 := by
    obtain ⟨m, m0, m4, m5, m6⟩ : ∃ m > 0, m ≤ (t - dist z o) / 2 ∧ m ≤ (dist z o + η - t) / 2 ∧ m ≤ ε / 972 :=
      ⟨min ((t - dist z o) / 2) (min ((dist z o + η - t) / 2) (ε / 972)), lt_min (by linarith)
        (lt_min (by linarith) (by linarith)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    obtain ⟨m', m0', m1, m2, m3⟩ : ∃ m' > 0, m' ≤ r / 2 ∧ m' ≤ 1 / 4 ∧ m' ≤ ρ₁ / 4 :=
      ⟨min (r / 2) (min (1 / 4) (ρ₁ / 4)), lt_min (by linarith) (lt_min (by norm_num) (by linarith)),
        min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have u1 := min_le_left m m'
    have u2 := min_le_right m m'
    exact ⟨min m m', lt_min m0 m0', u2.trans m1, u2.trans m2, u2.trans m3, u1.trans m4, u1.trans m5,
      u1.trans m6⟩
  obtain ⟨k, k', β, τ, k0, kν, k0', kν', β0, βν, τ0, size, disc, srv⟩ := sh2 ν ν0
  obtain ⟨h1, e1⟩ : ∃ h1 : Y → ℝ, ∀ x, h1 x = dist w x - dist w z - k * dist z x + β :=
    ⟨fun x => dist w x - dist w z - k * dist z x + β, fun _ => rfl⟩
  obtain ⟨h2, e2⟩ : ∃ h2 : Y → ℝ, ∀ x, h2 x = dist w x - dist w z + k' * dist z x - β :=
    ⟨fun x => dist w x - dist w z + k' * dist z x - β, fun _ => rfl⟩
  have lens : ∀ x, 0 ≤ h1 x → h2 x ≤ 0 → dist z x ≤ ν := fun x a1 a2 => by
    rw [e1] at a1
    rw [e2] at a2
    have a3 : (k + k') * dist z x ≤ (k + k') * ν := by linarith
    exact le_of_mul_le_mul_left a3 (add_pos k0 k0')
  have f1 : ∀ x, h1 x = dist (c d z) x + -k * dist z x + (β - dist w z) := fun x => by
    rw [e1, hw]
    ring
  have f2 : ∀ x, h2 x = dist (c d z) x + k' * dist z x + (-dist w z - β) := fun x => by
    rw [e2, hw]
    ring
  have a1 : |-k| ≤ 1 / 4 := by
    rw [abs_neg, abs_of_pos k0]
    exact kν.trans ν2
  have a2 : |k'| ≤ 1 / 4 := by
    rw [abs_of_pos k0']
    exact kν'.trans ν2
  have cont1 : Continuous h1 := continuous_of_abs (face_lip f1 a1)
  have cont2 : Continuous h2 := continuous_of_abs (face_lip f2 a2)
  -- the four bodies
  have l : ∀ x, φ' x ≤ φ x := fun x => by
    have := mul_nonneg η0.le (bump_nonneg (z := z) (ρ := ρ₁) (x := x))
    rw [hφ]
    linarith
  have off : ∀ x, x ∉ closedBall z ρ₁ → φ' x = φ x := fun x hx => by
    have k1 : ρ₁ ≤ dist z x := (not_le.1 fun q => hx ((inK x).2 q)).le
    rw [hφ, bump_eq_zero p0 k1, mul_zero, add_zero]
  obtain ⟨φ1, g1⟩ : ∃ φ1, φ1 = cut φ' φ h1 := ⟨_, rfl⟩
  obtain ⟨φ2, g2⟩ : ∃ φ2, φ2 = cut φ' φ1 h2 := ⟨_, rfl⟩
  have l1 : ∀ x, φ' x ≤ φ1 x := fun x => by
    rw [g1]
    exact le_cut l x
  have l1' : ∀ x, φ1 x ≤ φ x := fun x => by
    rw [g1]
    exact cut_le x
  have l2 : ∀ x, φ' x ≤ φ2 x := fun x => by
    rw [g2]
    exact le_cut l1 x
  have l2' : ∀ x, φ2 x ≤ φ1 x := fun x => by
    rw [g2]
    exact cut_le x
  have b1 : IsBody o R c (1 / 4) 2 φ1 := by
    rw [g1]
    exact isBody_cut h hK.isClosed b' b l off (face_lip f1 a1) fun x hx hxR =>
      face_rate hD h d0 d2 d3 hzR.le p3 f1 a1 ((inK x).1 hx) hxR
  have b2 : IsBody o R c (1 / 4) 2 φ2 := by
    rw [g2]
    exact isBody_cut h hK.isClosed b' b1 l1 (fun x hx => le_antisymm (l1 x) ((l1' x).trans (off x hx).ge))
      (face_lip f2 a2) fun x hx hxR => face_rate hD h d0 d2 d3 hzR.le p3 f2 a2 ((inK x).1 hx) hxR
  -- the outer steps
  have srv' : ∀ x ∈ closedBall z ρ₁, φ' x ≤ 0 → 0 ≤ φ x → (0 ≤ h2 x ∨ h1 x ≤ 0) →
      ∃ g ∈ Translations (n + 1) (n + 1) D Y x, ∃ r > 0,
        Serves g x r φ' ∧ Serves g x r φ ∧ Serves g x r h2 ∧ (h1 x ≤ τ → Serves g x r h1) := by
    intro x hx _ _ hh
    have hx' := (inK x).1 hx
    have ne : x ≠ z := fun q => by
      rw [q, e1, e2, dist_self, mul_zero, mul_zero, sub_self] at hh
      rcases hh with q1 | q1
      · linarith
      · linarith
    have ev : ∀ᶠ y in 𝓝 x, dist z y < 2 * ρ₁ :=
      (isOpen_lt cz continuous_const).mem_nhds (by
        show dist z x < 2 * ρ₁
        linarith)
    by_cases q : dist z x < ρ₁ / 2
    · have ev' : ∀ᶠ y in 𝓝 x, dist z y < ρ₁ / 2 := (isOpen_lt cz continuous_const).mem_nhds q
      obtain ⟨g, hg, r', r0', s1, s2, s3⟩ := srv x ne (hx'.trans p2)
      refine ⟨g, hg, r', r0', ?_, ?_, ?_, fun a => ?_⟩
      · refine (serves_add s1 (-t)).congr M1 hg (ev.mono fun y hy => ?_)
        show dist y o + -t = φ' y
        rw [hφ' y hy]
        ring
      · refine (serves_add s1 (-t + η)).congr M1 hg ((ev.and ev').mono fun y hy => ?_)
        show dist y o + (-t + η) = φ y
        rw [hφ, hφ' y hy.1, bump_eq_one p0 hy.2.le]
        ring
      · refine (serves_add s2 (-dist w z - β)).congr M1 hg (Eventually.of_forall fun y => ?_)
        show dist w y + k' * dist z y + (-dist w z - β) = h2 y
        rw [e2]
        ring
      · rw [e1] at a
        refine (serves_add (s3 (by linarith)) (-dist w z + β)).congr M1 hg (Eventually.of_forall fun y => ?_)
        show dist w y - k * dist z y + (-dist w z + β) = h1 y
        rw [e1]
        ring
    · obtain ⟨g, hg, s1, s2⟩ := hr x ⟨hx, not_lt.1 q⟩
      refine ⟨g, hg, r / 2, half_pos r1, ?_, ?_, ?_, fun _ => ?_⟩
      · refine ((serves_add s1 (-t)).congr M1 hg (ev.mono fun y hy => ?_)).mono (by linarith)
        show dist y o + -t = φ' y
        rw [hφ' y hy]
        ring
      · obtain ⟨u, hu⟩ : ∃ u, u = 2 / ρ₁ := ⟨_, rfl⟩
        have u0 : 0 < u := by
          rw [hu]
          exact div_pos two_pos p0
        have u1 : u * ρ₁ = 2 := by
          rw [hu]
          exact div_mul_cancel₀ _ p0.ne'
        have u2 : η * u ≤ r / 2 := by
          have k1 := mul_le_mul_of_nonneg_right η1 u0.le
          have k2 : r * ρ₁ / 4 * u = r / 4 * (u * ρ₁) := by ring
          rw [k2, u1] at k1
          linarith
        have k1 := serves_add_lip (ℓ := η * u) (ψ := fun y => η * bump z ρ₁ y) M1 hg (serves_add s1 (-t))
          (mul_nonneg η0.le u0.le) fun x' y' => by
            show |η * bump z ρ₁ x' - η * bump z ρ₁ y'| ≤ η * u * dist x' y'
            have k2 := bump_lip (z := z) p0 x' y'
            rw [← hu] at k2
            rw [← mul_sub, abs_mul, abs_of_pos η0, mul_assoc]
            exact mul_le_mul_of_nonneg_left k2 η0.le
        refine (k1.congr M1 hg (ev.mono fun y hy => ?_)).mono (by linarith)
        show dist y o + -t + η * bump z ρ₁ y = φ y
        rw [hφ, hφ' y hy]
        ring
      · have k1 := serves_add_lip M1 hg s2 (abs_nonneg k') (abs_mul_dist_le z k' (-dist w z - β))
        rw [abs_of_pos k0'] at k1
        refine (k1.congr M1 hg (Eventually.of_forall fun y => ?_)).mono (by linarith)
        show dist w y + (k' * dist z y + (-dist w z - β)) = h2 y
        rw [e2]
        ring
      · have k1 := serves_add_lip M1 hg s2 (abs_nonneg (-k)) (abs_mul_dist_le z (-k) (β - dist w z))
        rw [abs_neg, abs_of_pos k0] at k1
        refine (k1.congr M1 hg (Eventually.of_forall fun y => ?_)).mono (by linarith)
        show dist w y + (-k * dist z y + (β - dist w z)) = h1 y
        rw [e1]
        ring
  obtain ⟨go1, go2⟩ := isGood_outer (κ := 1 / 4) (Λ := 2) h M1 (by norm_num) (by norm_num) δ1.le
    (by rw [← hC]; linarith) hK cont1 cont2 g1 g2 b' b b1 b2 l off τ0 srv' fun x hx _ _ _ g hg N hN =>
      easy D Y hD hY o R c hR h x (Ko x ((inK x).1 hx)) (KR x ((inK x).1 hx)) g hg N hN δ₁ (1 / 4 / 2) (2 * 2) δ1
        (by norm_num) (by norm_num)
  rw [← hC] at go1 go2
  -- the middle step
  have hL : ∀ x, 0 ≤ h1 x → h2 x ≤ 0 → φ' x < 0 ∧ 0 < φ x := fun x a1 a2 => by
    have a3 := lens x a1 a2
    have a4 := dist_triangle x z o
    have a5 := dist_triangle z x o
    rw [dist_comm x z] at a4
    have a6 := hφ' x (by linarith)
    rw [hφ, a6, bump_eq_one p0 (by linarith)]
    constructor
    · linarith
    · linarith
  obtain ⟨T, T1, T2⟩ := disc.exists_homeo e1 e2
  have ε1 : 0 < ε / 54 := by linarith
  have go : IsGood o c (C * δ₁) (ε / 54) φ2 φ1 := by
    refine isGood_middle (κ := 1 / 4) (Λ := 2) h (by norm_num) (by norm_num) ε1.le cont1 cont2 g1 g2 b1 b2 hL
      T T1 T2 fun p s hs => ?_
    have a1 := lens p p.2.1 p.2.2.le
    have a2 := lens (T p) (T p).2.1.symm.le (T p).2.2
    have a3 : φ1 (T p : Y) = 0 := by
      rw [g1]
      exact zero_core4 (hL (T p)) (T p).2.1 (T p).2.2
    have a4 := b1.dist_hit_le h (by norm_num) (by norm_num) (KR p (by linarith)).le a3 hs
    have a5 := dist_triangle (p : Y) z (T p : Y)
    rw [dist_comm (p : Y) z] at a5
    have a6 : 0 ≤ C * δ₁ * s := mul_nonneg Cδ.le hs.1
    rw [nine] at a4
    linarith
  have last := isGood_of_three (κ := 1 / 4) (Λ := 2) h (by norm_num) (by norm_num) Cδ.le ε1.le
    (by rw [nine]; linarith) b' b2 b1 b l2 l2' l1' (go1 _ ε1) go (go2 _ ε1)
  rw [nine] at last
  exact last.mono (by linarith) (by linarith)

end Across

end SmoothCAT
