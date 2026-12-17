import GroupApproximation.SmoothCAT.Divide

/-!
# The steps around a lens

Let `φ' ≤ φ` be bodies that are equal off a compact set `K`, and let `h1`, `h2` be two functions. Between `φ'` and
`φ` there are the two bodies

`φ1 = min φ (max φ' h1)` and `φ2 = min φ1 (max φ' h2)`, with `φ' ≤ φ2 ≤ φ1 ≤ φ`.

The step from `φ2` to `φ1` is a step across a lens, `h1 = 0` and `h2 = 0` are its two faces, and it is made by hand.
`isGood_outer` treats the two other steps. At the points outside the lens there must be a motion that decreases `φ'`,
`φ` and `h2`, and that decreases `h1` at the points where `h1 ≤ τ`.

The step from `φ1` to `φ` needs `h1` only where `h1 ≤ 0`. The step from `φ'` to `φ2` is divided by the functions
`min φ2 (φ' + j τ)`. Then `h1` matters only where `h1 ≤ τ`.

`isBody_cut` says that `min φ (max φ' f)` is a body, if `f` decreases near each point of `K` on the way to `o`.
-/

open Set Metric Filter Topology

namespace SmoothCAT

set_option linter.unusedSectionVars false

variable {Y : Type*} [MetricSpace Y] {o : Y} {R : ℝ} {c : ℝ → Y → Y} {κ Λ δ : ℝ} {φ φ' ψ f : Y → ℝ}

/-! ### The body between two bodies that is given by a function -/

/-- The function `min φ (max φ' f)`. -/
def cut (φ' φ f : Y → ℝ) (x : Y) : ℝ := min (φ x) (max (φ' x) (f x))

theorem le_cut (l : ∀ x, φ' x ≤ φ x) (x : Y) : φ' x ≤ cut φ' φ f x := le_min (l x) (le_max_left _ _)

theorem cut_le (x : Y) : cut φ' φ f x ≤ φ x := min_le_left _ _

theorem min_core {a b a' b' t : ℝ} (h1 : a ≤ a' - t) (h2 : b ≤ b' - t) : min a b ≤ min a' b' - t := by
  have k1 := min_le_left a b
  have k2 := min_le_right a b
  rcases le_total a' b' with k | k
  · rw [min_eq_left k]
    linarith
  · rw [min_eq_right k]
    linarith

theorem max_core {a b a' b' t : ℝ} (h1 : a ≤ a' - t) (h2 : b ≤ b' - t) : max a b ≤ max a' b' - t := by
  have k1 := le_max_left a' b'
  have k2 := le_max_right a' b'
  exact max_le (by linarith) (by linarith)

/-- A rate that holds near each point holds on the whole segment. -/
theorem rate_of_local (h : IsRadial o R c) (cont : Continuous φ)
    (loc : ∀ x, dist x o ≤ R → ∃ η > 0, ∀ s, 0 ≤ s → s ≤ η → s ≤ dist x o → φ (c s x) ≤ φ x - κ * s)
    (x : Y) (s : ℝ) (hx : dist x o ≤ R) (s0 : 0 ≤ s) (s1 : s ≤ dist x o) : φ (c s x) ≤ φ x - κ * s := by
  have cont1 : ContinuousOn (fun s => c s x) (Icc 0 (dist x o)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => ?_).continuousOn
    show dist (c s x) (c t x) ≤ ((1 : NNReal) : ℝ) * dist s t
    rw [NNReal.coe_one, one_mul]
    rcases le_total s t with st | st
    · rw [h.dist_same hx hs.1 st ht.2, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 st)]
    · rw [dist_comm (c s x) (c t x), h.dist_same hx ht.1 st hs.2, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.2 st)]
  have cont2 : ContinuousOn (fun s => φ (c s x) + κ * s) (Icc 0 (dist x o)) :=
    (cont.comp_continuousOn cont1).add (continuous_const.mul continuous_id).continuousOn
  have cl : IsClosed (Icc 0 (dist x o) ∩ (fun s => φ (c s x) + κ * s) ⁻¹' Iic (φ x)) :=
    cont2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have key : Icc 0 (dist x o) ⊆ {s | φ (c s x) + κ * s ≤ φ x} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · rw [inter_comm]
      exact cl
    · show φ (c 0 x) + κ * 0 ≤ φ x
      rw [h.zero hx, mul_zero, add_zero]
    · rintro t ⟨t1, t0, t2⟩ y hy
      have t1' : φ (c t x) + κ * t ≤ φ x := t1
      have hy' : t < y := hy
      have d := h.dist_right x t hx t0 t2.le
      obtain ⟨η, η0, k⟩ := loc (c t x) (h.mem hx t0 t2.le)
      obtain ⟨u, u0, u1, u2, u3⟩ : ∃ u > 0, u ≤ η ∧ u ≤ y - t ∧ u ≤ dist x o - t :=
        ⟨min η (min (y - t) (dist x o - t)), lt_min η0 (lt_min (by linarith) (by linarith)), min_le_left _ _,
          (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
      have a := k u u0.le u1 (by rw [d]; exact u3)
      rw [h.add x t u hx t0 u0.le (by linarith)] at a
      refine ⟨t + u, ?_, by linarith, by linarith⟩
      show φ (c (t + u) x) + κ * (t + u) ≤ φ x
      have e : κ * (t + u) = κ * t + κ * u := by ring
      linarith
  have k : φ (c s x) + κ * s ≤ φ x := key ⟨s0, s1⟩
  linarith

theorem isBody_cut (h : IsRadial o R c) {K : Set Y} (hK : IsClosed K) (b' : IsBody o R c κ Λ φ')
    (b : IsBody o R c κ Λ φ) (l : ∀ x, φ' x ≤ φ x) (off : ∀ x, x ∉ K → φ' x = φ x)
    (lf : ∀ x y, |f x - f y| ≤ Λ * dist x y)
    (rf : ∀ x ∈ K, dist x o ≤ R → ∃ η > 0, ∀ s, 0 ≤ s → s ≤ η → s ≤ dist x o → f (c s x) ≤ f x - κ * s) :
    IsBody o R c κ Λ (cut φ' φ f) := by
  have lip : ∀ x y, |cut φ' φ f x - cut φ' φ f y| ≤ Λ * dist x y := fun x y => by
    show |min (φ x) (max (φ' x) (f x)) - min (φ y) (max (φ' y) (f y))| ≤ Λ * dist x y
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (b.lip x y)
      ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (b'.lip x y) (lf x y))))
  have cont : Continuous (cut φ' φ f) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Λ) fun x y => ?_).continuous
    rw [Real.dist_eq]
    exact (lip x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Λ) dist_nonneg)
  have eq : ∀ x, x ∉ K → cut φ' φ f x = φ x := fun x hx => by
    show min (φ x) (max (φ' x) (f x)) = φ x
    rw [off x hx]
    exact min_eq_left (le_max_left _ _)
  refine
    { neg := (cut_le o).trans_lt b.neg
      inside := fun x hx => b'.inside x ((le_cut l x).trans hx)
      lip := lip
      rate := rate_of_local h cont fun x hx => ?_ }
  by_cases xK : x ∈ K
  · obtain ⟨η, η0, k⟩ := rf x xK hx
    exact ⟨η, η0, fun s s0 s1 s2 =>
      min_core (b.rate x s hx s0 s2) (max_core (b'.rate x s hx s0 s2) (k s s0 s1 s2))⟩
  · obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 hK.isOpen_compl x xK
    refine ⟨ε / 2, half_pos ε0, fun s s0 s1 s2 => ?_⟩
    have a : c s x ∉ K := hε (by
      rw [mem_ball, dist_comm, h.dist_left x s hx s0 s2]
      linarith)
    rw [eq x xK, eq _ a]
    exact b.rate x s hx s0 s2

/-! ### Motions for such functions -/

variable {M : Y → Set (ℝ → Y → Y)} {m : ℝ → Y → Y} {x : Y} {r : ℝ}

theorem Serves.congr (hM : IsMoves M) (hm : m ∈ M x) (h : Serves m x r φ) (e : ∀ᶠ y in 𝓝 x, φ y = ψ y) :
    Serves m x r ψ := by
  obtain ⟨η1, p1, k1⟩ := hM.speed x m hm
  obtain ⟨η2, p2, k2⟩ := h
  obtain ⟨ε, ε0, k3⟩ := Metric.eventually_nhds_iff.1 e
  refine ⟨min (ε / 2) (min η1 η2), lt_min (half_pos ε0) (lt_min p1 p2), ?_⟩
  filter_upwards [k1, k2, ball_mem_nhds x (half_pos ε0)] with y q1 q2 q3 t t0 t1
  have a1 := q1 t t0 (t1.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have a2 := q2 t t0 (t1.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have a3 : dist y x < ε / 2 := q3
  have a4 : t ≤ ε / 2 := t1.trans (min_le_left _ _)
  have a5 := dist_triangle (m t y) y x
  have e1 : φ y = ψ y := k3 (by linarith)
  have e2 : φ (m t y) = ψ (m t y) := k3 (by linarith)
  rw [← e1, ← e2]
  exact a2

theorem serves_min (h1 : Serves m x r φ) (h2 : Serves m x r ψ) : Serves m x r fun y => min (φ y) (ψ y) := by
  obtain ⟨η1, p1, k1⟩ := h1
  obtain ⟨η2, p2, k2⟩ := h2
  refine ⟨min η1 η2, lt_min p1 p2, ?_⟩
  filter_upwards [k1, k2] with y q1 q2 s s0 s1
  exact min_core (q1 s s0 (s1.trans (min_le_left _ _))) (q2 s s0 (s1.trans (min_le_right _ _)))

theorem serves_max (h1 : Serves m x r φ) (h2 : Serves m x r ψ) : Serves m x r fun y => max (φ y) (ψ y) := by
  obtain ⟨η1, p1, k1⟩ := h1
  obtain ⟨η2, p2, k2⟩ := h2
  refine ⟨min η1 η2, lt_min p1 p2, ?_⟩
  filter_upwards [k1, k2] with y q1 q2 s s0 s1
  exact max_core (q1 s s0 (s1.trans (min_le_left _ _))) (q2 s s0 (s1.trans (min_le_right _ _)))

theorem serves_add (h : Serves m x r φ) (a : ℝ) : Serves m x r fun y => φ y + a := by
  obtain ⟨η, η0, k⟩ := h
  refine ⟨η, η0, k.mono fun y hy s s0 s1 => ?_⟩
  have := hy s s0 s1
  show φ (m s y) + a ≤ φ y + a - r * s
  linarith

theorem serves_cut (hM : IsMoves M) (hm : m ∈ M x) (l : ∀ x, φ' x ≤ φ x) (c' : Continuous φ')
    (c0 : Continuous φ) (cf : Continuous f) (k' : Serves m x r φ') (k : Serves m x r φ)
    (kf : f x ≤ φ x → φ' x ≤ f x → Serves m x r f) : Serves m x r (cut φ' φ f) := by
  by_cases a : f x ≤ φ x
  · by_cases a' : φ' x ≤ f x
    · exact serves_min k (serves_max k' (kf a a'))
    · refine k'.congr hM hm ?_
      filter_upwards [(isOpen_lt cf c').mem_nhds (not_le.1 a')] with y hy
      have hy' : f y < φ' y := hy
      show φ' y = min (φ y) (max (φ' y) (f y))
      rw [max_eq_left hy'.le, min_eq_right (l y)]
  · refine k.congr hM hm ?_
    filter_upwards [(isOpen_lt c0 cf).mem_nhds (not_le.1 a)] with y hy
    have hy' : φ y < f y := hy
    show φ y = min (φ y) (max (φ' y) (f y))
    rw [min_eq_left (hy'.le.trans (le_max_right _ _))]

/-! ### The outer steps -/

/-- THE OUTER STEPS. The hypotheses `srv` and `hE` are about the points between the two boundaries at which `h2` is
not negative or `h1` is not positive. The apex of a lens is not among them. -/
theorem isGood_outer (h : IsRadial o R c) (hM : IsMoves M) (κ0 : 0 < κ) (Λ0 : 0 < Λ) (δ0 : 0 ≤ δ)
    (hδ : (2 * (1 + 2 * Λ / (κ / 2))) ^ 3 * δ ≤ 1) {K : Set Y} (hK : IsCompact K) {h1 h2 φ1 φ2 : Y → ℝ}
    (cont1 : Continuous h1) (cont2 : Continuous h2) (e1 : φ1 = cut φ' φ h1) (e2 : φ2 = cut φ' φ1 h2)
    (b' : IsBody o R c κ Λ φ') (b : IsBody o R c κ Λ φ) (b1 : IsBody o R c κ Λ φ1) (b2 : IsBody o R c κ Λ φ2)
    (l : ∀ x, φ' x ≤ φ x) (off : ∀ x, x ∉ K → φ' x = φ x) {τ : ℝ} (τ0 : 0 < τ)
    (srv : ∀ x ∈ K, φ' x ≤ 0 → 0 ≤ φ x → (0 ≤ h2 x ∨ h1 x ≤ 0) → ∃ g ∈ M x, ∃ r > 0,
      Serves g x r φ' ∧ Serves g x r φ ∧ Serves g x r h2 ∧ (h1 x ≤ τ → Serves g x r h1))
    (hE : ∀ z ∈ K, φ' z ≤ 0 → 0 ≤ φ z → (0 ≤ h2 z ∨ h1 z ≤ 0) → ∀ g ∈ M z, ∀ N ∈ 𝓝 z, ∃ W, IsOpen W ∧
      z ∈ W ∧ IsEasy o R c δ (κ / 2) (2 * Λ) g N W) :
    (∀ ε > 0, IsGood o c ((2 * (1 + 2 * Λ / (κ / 2))) ^ 3 * δ) ε φ' φ2) ∧
      ∀ ε > 0, IsGood o c ((2 * (1 + 2 * Λ / (κ / 2))) ^ 3 * δ) ε φ1 φ := by
  -- the constants
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + 2 * Λ / (κ / 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + Λ / κ := ⟨_, rfl⟩
  have q0 : 0 ≤ Λ / κ := div_nonneg Λ0.le κ0.le
  have q1 : 2 * Λ / (κ / 2) = 4 * (Λ / κ) := by ring
  have A1 : 1 ≤ A := by
    rw [hA, q1]
    linarith
  have BA : B ≤ A := by
    rw [hA, hB, q1]
    linarith
  obtain ⟨D, hD⟩ : ∃ D, D = (2 * A) ^ 2 * δ := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg (sq_nonneg _) δ0
  have e3 : (2 * A) ^ 3 * δ = D * (2 * A) := by
    rw [hD]
    ring
  rw [← hA, e3] at hδ ⊢
  have D1 : D ≤ D * (2 * A) := le_mul_of_one_le_right D0 (by linarith)
  have D2 : B * D ≤ A * D := mul_le_mul_of_nonneg_right BA D0
  have hD1 : (2 * (1 + 2 * Λ / (κ / 2))) ^ 2 * δ ≤ 1 := by
    rw [← hA, ← hD]
    exact D1.trans hδ
  -- the order of the four functions
  have l1 : ∀ x, φ' x ≤ φ1 x := fun x => by
    rw [e1]
    exact le_cut l x
  have l1' : ∀ x, φ1 x ≤ φ x := fun x => by
    rw [e1]
    exact cut_le x
  have l2 : ∀ x, φ' x ≤ φ2 x := fun x => by
    rw [e2]
    exact le_cut l1 x
  have l2' : ∀ x, φ2 x ≤ φ1 x := fun x => by
    rw [e2]
    exact cut_le x
  constructor
  · -- from `φ'` to `φ2`: the height of the step
    obtain ⟨σ, hσ⟩ : ∃ σ, ∀ x, φ2 x - φ' x ≤ σ := by
      obtain ⟨σ, hσ⟩ := hK.bddAbove_image (b.continuous.sub b'.continuous).continuousOn
      refine ⟨max σ 0, fun x => ?_⟩
      have k1 := l2' x
      have k2 := l1' x
      by_cases hx : x ∈ K
      · have k3 : φ x - φ' x ≤ σ := hσ (mem_image_of_mem _ hx)
        have k4 := le_max_left σ 0
        linarith
      · have k3 := off x hx
        have k4 := le_max_right σ 0
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (σ / τ)
    rw [div_lt_iff₀ τ0] at hn
    have j0 : ∀ j : ℕ, (0 : ℝ) ≤ j * τ := fun j => mul_nonneg (Nat.cast_nonneg j) τ0.le
    have j1 : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * τ = j * τ + τ := fun j => by
      push_cast
      ring
    obtain ⟨χ, hχ⟩ : ∃ χ : ℕ → Y → ℝ, χ = fun (j : ℕ) x => min (φ2 x) (φ' x + j * τ) := ⟨_, rfl⟩
    have χe : ∀ j x, χ j x = min (φ2 x) (φ' x + j * τ) := fun j x => by rw [hχ]
    have χl : ∀ j x, φ' x ≤ χ j x := fun j x => by
      rw [χe]
      exact le_min (l2 x) (by have := j0 j; linarith)
    have χm : ∀ j x, χ j x ≤ χ (j + 1) x := fun j x => by
      rw [χe, χe, j1]
      exact min_le_min le_rfl (by linarith)
    have χ0 : χ 0 = φ' := by
      funext x
      rw [χe, Nat.cast_zero, zero_mul, add_zero]
      exact min_eq_right (l2 x)
    have χn : χ n = φ2 := by
      funext x
      rw [χe]
      exact min_eq_left (by have := hσ x; linarith)
    have body : ∀ j, IsBody o R c κ Λ (χ j) := fun j =>
      { neg := by
          rw [χe]
          exact (min_le_left _ _).trans_lt b2.neg
        inside := fun x hx => b'.inside x ((χl j x).trans hx)
        lip := fun x y => by
          rw [χe, χe]
          refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (b2.lip x y) ?_)
          rw [add_sub_add_right_eq_sub]
          exact b'.lip x y
        rate := fun x s hx s0 s1 => by
          rw [χe, χe]
          refine min_core (b2.rate x s hx s0 s1) ?_
          have := b'.rate x s hx s0 s1
          linarith }
    -- the points where the step is made
    have K1 : IsCompact (K ∩ {x | φ' x ≤ h2 x}) := hK.inter_right (isClosed_le b'.continuous cont2)
    have eq : ∀ x, x ∉ K ∩ {x | φ' x ≤ h2 x} → φ2 x = φ' x := fun x hx => by
      by_cases xK : x ∈ K
      · have k : h2 x < φ' x := not_le.1 fun k => hx ⟨xK, k⟩
        rw [e2]
        show min (φ1 x) (max (φ' x) (h2 x)) = φ' x
        rw [max_eq_left k.le]
        exact min_eq_right (l1 x)
      · exact le_antisymm ((l2' x).trans ((l1' x).trans (off x xK).ge)) (l2 x)
    have off' : ∀ j x, x ∉ K ∩ {x | φ' x ≤ h2 x} → χ j x = φ' x := fun j x hx => by
      rw [χe, eq x hx]
      exact min_eq_left (by have := j0 j; linarith)
    have facts : ∀ j, ∀ x ∈ K ∩ {x | φ' x ≤ h2 x}, χ j x ≤ 0 → 0 ≤ χ (j + 1) x →
        φ' x ≤ 0 ∧ 0 ≤ φ x ∧ 0 ≤ h2 x := by
      rintro j x ⟨-, xh⟩ a a'
      have xh' : φ' x ≤ h2 x := xh
      have p1 : 0 ≤ φ2 x := by
        rw [χe] at a'
        exact a'.trans (min_le_left _ _)
      have p2 : φ2 x ≤ h2 x := by
        have k : φ2 x ≤ max (φ' x) (h2 x) := by
          rw [e2]
          exact min_le_right _ _
        rwa [max_eq_right xh'] at k
      exact ⟨(χl j x).trans a, p1.trans ((l2' x).trans (l1' x)), p1.trans p2⟩
    have low : ∀ j x, χ j x ≤ 0 → φ2 x ≤ φ' x + j * τ + τ → φ2 x ≤ τ := fun j x a k => by
      rw [χe] at a
      rcases min_le_iff.1 a with a | a
      · exact a.trans τ0.le
      · linarith
    -- each step of the chain
    have good : ∀ j < n, ∀ ε > 0, IsGood o c D ε (χ j) (χ (j + 1)) := by
      intro j _
      have srv' : ∀ x ∈ K ∩ {x | φ' x ≤ h2 x}, χ j x ≤ 0 → 0 ≤ χ (j + 1) x →
          IsServed M (χ j) (χ (j + 1)) x := by
        intro x hx a a'
        obtain ⟨p1, p2, p3⟩ := facts j x hx a a'
        obtain ⟨g, hg, r, r0, s1, s2, s3, s4⟩ := srv x hx.1 p1 p2 (Or.inl p3)
        -- the motion decreases `φ2`, if `φ2` is small
        have two : φ2 x ≤ τ → Serves g x r φ2 := fun k => by
          by_cases k1 : h1 x ≤ φ x
          · by_cases k2 : h1 x ≤ τ
            · have s5 : Serves g x r φ1 := by
                rw [e1]
                exact serves_cut hM hg l b'.continuous b.continuous cont1 s1 s2 fun _ _ => s4 k2
              rw [e2]
              exact serves_cut hM hg l1 b'.continuous b1.continuous cont2 s1 s5 fun _ _ => s3
            · have k3 : h1 x ≤ φ1 x := by
                rw [e1]
                exact le_min k1 (le_max_right _ _)
              have k4 : max (φ' x) (h2 x) < φ1 x := by
                by_contra k5
                have k6 : φ2 x = φ1 x := by
                  rw [e2]
                  exact min_eq_left (not_lt.1 k5)
                exact k2 (k3.trans (k6.symm.le.trans k))
              refine (serves_max s1 s3).congr hM hg ?_
              filter_upwards [(isOpen_lt (b'.continuous.max cont2) b1.continuous).mem_nhds k4] with y hy
              have hy' : max (φ' y) (h2 y) < φ1 y := hy
              rw [e2]
              exact (min_eq_right hy'.le).symm
          · have s5 : Serves g x r φ1 := by
              rw [e1]
              exact serves_cut hM hg l b'.continuous b.continuous cont1 s1 s2 fun k3 _ => absurd k3 k1
            rw [e2]
            exact serves_cut hM hg l1 b'.continuous b1.continuous cont2 s1 s5 fun _ _ => s3
        have all : ∀ i : ℕ, (i : ℝ) * τ ≤ j * τ + τ → Serves g x r (χ i) := fun i hi => by
          rw [hχ]
          by_cases k : φ2 x ≤ φ' x + i * τ
          · exact serves_min (two (low j x a (by linarith))) (serves_add s1 _)
          · refine (serves_add s1 (i * τ)).congr hM hg ?_
            have k' := not_le.1 k
            filter_upwards [(isOpen_lt (b'.continuous.add
              (continuous_const : Continuous fun _ : Y => (i : ℝ) * τ)) b2.continuous).mem_nhds k']
              with y hy
            have hy' : φ' y + i * τ < φ2 y := hy
            exact (min_eq_right hy'.le).symm
        exact ⟨g, hg, r, r0, all j (by linarith), all (j + 1) (j1 j).le⟩
      have k := isGood_of_easy h hM κ0 Λ0 δ0 hD1 K1 (body j) (body (j + 1)) (χm j)
        (fun x hx => by rw [off' j x hx, off' (j + 1) x hx]) srv' fun z hz a a' => by
          obtain ⟨p1, p2, p3⟩ := facts j z hz a a'
          exact hE z hz.1 p1 p2 (Or.inl p3)
      rw [← hA, ← hD] at k
      exact k
    have k := isGood_of_chain h κ0 Λ0.le D0 (by rw [← hB]; linarith) n χ (fun j _ => body j)
      (fun j _ => χm j) good
    rw [← hB, χ0, χn] at k
    exact fun ε ε0 => (k ε ε0).mono (by linarith) le_rfl
  · -- from `φ1` to `φ`
    have low : ∀ x, h1 x ≤ φ x → φ1 x ≤ 0 → h1 x ≤ 0 := fun x k a => by
      have e : φ1 x = max (φ' x) (h1 x) := by
        rw [e1]
        exact min_eq_right (max_le (l x) k)
      rw [e] at a
      exact (le_max_right _ _).trans a
    have K2 : IsCompact (K ∩ {x | h1 x ≤ φ x}) := hK.inter_right (isClosed_le cont1 b.continuous)
    have k := isGood_of_easy h hM κ0 Λ0 δ0 hD1 K2 b1 b l1' (fun x hx => by
        by_cases xK : x ∈ K
        · have k : φ x < h1 x := not_le.1 fun k => hx ⟨xK, k⟩
          rw [e1]
          exact min_eq_left (k.le.trans (le_max_right _ _))
        · exact le_antisymm (l1' x) ((off x xK).ge.trans (l1 x)))
      (fun x hx a a' => by
        have p := low x hx.2 a
        obtain ⟨g, hg, r, r0, s1, s2, s3, s4⟩ := srv x hx.1 ((l1 x).trans a) a' (Or.inr p)
        refine ⟨g, hg, r, r0, ?_, s2⟩
        rw [e1]
        exact serves_cut hM hg l b'.continuous b.continuous cont1 s1 s2 fun _ _ => s4 (p.trans τ0.le))
      fun z hz a a' => hE z hz.1 ((l1 z).trans a) a' (Or.inr (low z hz.2 a))
    rw [← hA, ← hD] at k
    exact fun ε ε0 => (k ε ε0).mono D1 le_rfl

/-- Four functions as the beginning of a sequence. -/
def four (φ₀ φ₁ φ₂ φ₃ : Y → ℝ) : ℕ → Y → ℝ
  | 0 => φ₀
  | 1 => φ₁
  | 2 => φ₂
  | _ => φ₃

/-- Three good steps are a good step. The number `ε` is fixed, so the bodies may depend on it. -/
theorem isGood_of_three {ε : ℝ} (h : IsRadial o R c) (κ0 : 0 < κ) (Λ0 : 0 ≤ Λ) (δ0 : 0 ≤ δ) (ε0 : 0 ≤ ε)
    (hδ : (1 + Λ / κ) * δ ≤ 1 / 2) {φ1 φ2 : Y → ℝ} (b' : IsBody o R c κ Λ φ') (b2 : IsBody o R c κ Λ φ2)
    (b1 : IsBody o R c κ Λ φ1) (b : IsBody o R c κ Λ φ) (l2 : ∀ x, φ' x ≤ φ2 x) (l : ∀ x, φ2 x ≤ φ1 x)
    (l1 : ∀ x, φ1 x ≤ φ x) (g2 : IsGood o c δ ε φ' φ2) (g : IsGood o c δ ε φ2 φ1) (g1 : IsGood o c δ ε φ1 φ) :
    IsGood o c (2 * (1 + Λ / κ) * δ) (2 * (1 + Λ / κ) * (3 * ε)) φ' φ := by
  have A0 : 0 ≤ 1 + Λ / κ := add_nonneg zero_le_one (div_nonneg Λ0 κ0.le)
  have k : IsFair o c (1 + Λ / κ) δ ((3 : ℕ) * ε) (four φ' φ2 φ1 φ 0) (four φ' φ2 φ1 φ 3) := by
    refine isFair_of_chain h κ0 Λ0 3 (four φ' φ2 φ1 φ) (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
    · match i, hi with
      | 0, _ => exact b'
      | 1, _ => exact b2
      | 2, _ => exact b1
      | k + 3, _ => exact b
    · match i, hi with
      | 0, _ => exact l2
      | 1, _ => exact l
      | 2, _ => exact l1
      | k + 3, hk => exact absurd hk (by omega)
    · match i, hi with
      | 0, _ => exact g2
      | 1, _ => exact g
      | 2, _ => exact g1
      | k + 3, hk => exact absurd hk (by omega)
  rw [Nat.cast_ofNat] at k
  exact k.isGood A0 δ0 (by linarith) hδ

end SmoothCAT
