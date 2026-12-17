import GroupApproximation.SmoothCAT.Faces
import GroupApproximation.SmoothCAT.LensStep

/-!
# Translations are easy

`translationsAreEasy`: at a point `z` that is served by a translation of a chart, a step between two bodies with
support near `z` is good. The proof is by induction on the bound for the dimension of the spheres of the charts. Let
`y₀` be a point of the segment from `z` to `o`, near `z`.

* If `pr y₀ = pr z`, then the segments to `y₀` do not branch near `z` (`exists_easy_of_fibre`).
* If `pr y₀ ≠ pr z`, then the shape lemma gives small lenses in the sphere of the chart, at `pr z`. The step is
  divided into three steps by a lens. The two outer ones are served by translations of charts with values in spheres
  of smaller dimension, so they are good by induction (`isGood_outer`). The one in the middle is the step across the
  lens (`isGood_lens`). The lens depends on the error `ε`, but the constants do not (`isGood_of_tube`).
-/

open Set Metric Filter Topology

namespace SmoothCAT

variable {D : ℝ → ℝ → ℝ → ℝ} {m n k : ℕ} {Y V Ω : Type} [MetricSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MetricSpace Ω] {U : Set Y} {v : Y → V} {pr : Y → Ω} {C : ℝ}

/-- The body after the first cut is equal to both bodies off the support. -/
theorem cut_eq_off {Y : Type*} {K : Set Y} {φ' φ f : Y → ℝ} (off : ∀ x, x ∉ K → φ' x = φ x) (x : Y) (hx : x ∉ K) :
    φ' x = cut φ' φ f x := by
  have e : cut φ' φ f x = min (φ x) (max (φ' x) (f x)) := rfl
  rw [e, off x hx]
  exact (min_eq_left (le_max_left _ _)).symm

/-- KIND T, for one pair of bodies in a tube. -/
theorem isGood_of_tube [ProperSpace Y] (IH : TranslationsAreEasy m n) (hk : k + 1 ≤ n) (hY : IsCurved D Y)
    (hm : IsConic m D Y) {o : Y} {R : ℝ} {c : ℝ → Y → Y} (hR : D = sphLaw → R < Real.pi / 2)
    (h : IsRadial o R c) (hU : IsChart D m (k + 1) U v pr C) {z' o' ζ : Ω} {ρ₀ : ℝ}
    (hL : ∀ ρ > 0, ∃ k₁ k₂ b t₀ : ℝ, 0 < k₁ ∧ k₁ ≤ ρ ∧ 0 < k₂ ∧ k₂ ≤ ρ ∧ 0 < b ∧ b ≤ ρ ∧ 0 < t₀ ∧
      2 * b ≤ ρ * (k₁ + k₂) ∧ LensIsDisc k z' o' k₁ k₂ b ∧ LensIsServed (k + 1) sphLaw z' o' ζ k₁ k₂ b t₀ ρ₀)
    {w : Y → V} {τ : Y → ℝ} {E : Set V} {Ψ : V → ℝ → Ω → Y} {a L : ℝ} {B : Set Y}
    (T : IsTube U w τ pr E Ψ z' a L B) {u : V} {g : ℝ → Y → Y}
    (rel : ∀ x q s, v q = v x + s • u → w q = w x ∧ τ q = τ x + s) (sh : ∀ x ∈ B, IsShift U v pr u g x)
    (BR : ∀ x ∈ B, dist x o < R ∧ x ≠ o) {κ₃ : ℝ} (κ3 : 0 < κ₃)
    (rt : ∀ x ∈ B, dist x o ≤ R → ∃ η > 0, ∀ s, 0 ≤ s → s ≤ η → s ≤ dist x o →
      c s x ∈ U ∧ dist o' (pr (c s x)) ≤ dist o' (pr x) - κ₃ * s)
    {κ Λ δ₂ δ₃ ε : ℝ} (κ0 : 0 < κ) (hκ : κ ≤ κ₃ / 2) (hΛ : 2 * C ≤ Λ) (δ20 : 0 < δ₂) (δ30 : 0 < δ₃)
    (hδ : (2 * (1 + 2 * Λ / (κ / 2))) ^ 3 * δ₂ ≤ 1) (hδ' : (2 * (1 + 2 * Λ / (κ / 2))) ^ 3 * δ₂ ≤ δ₃)
    (hδ₃ : (1 + Λ / κ) * δ₃ ≤ 1 / 2) (ε0 : 0 < ε) {φ' φ : Y → ℝ} (b' : IsBody o R c κ Λ φ')
    (b : IsBody o R c κ Λ φ) (l : ∀ x, φ' x ≤ φ x) {K : Set Y} (hK : IsCompact K) (KB : K ⊆ B)
    (KW : ∀ x ∈ K, x ∈ U ∧ ‖w x‖ < a / 4 ∧ |τ x| < a / 4) (Kρ : ∀ x ∈ K, dist z' (pr x) ≤ ρ₀)
    (off : ∀ x, x ∉ K → φ' x = φ x) {r : ℝ} (r0 : 0 < r) (srv : ∀ x ∈ B, Serves g x r φ' ∧ Serves g x r φ) :
    IsGood o c (2 * (1 + Λ / κ) * δ₃) (2 * (1 + Λ / κ) * (3 * ε)) φ' φ := by
  have C0 : 0 < C := one_pos.trans_le hU.one_le
  have Λ0 : 0 < Λ := by linarith only [C0, hΛ]
  have A0 : 0 < 1 + Λ / κ := by
    have := div_pos Λ0 κ0
    linarith only [this]
  obtain ⟨q, q0, qa, q1, q2⟩ := exists_width T.pos (div_nonneg (mul_nonneg Λ0.le T.L0.le) r0.le) T.L0 A0 ε0
  -- the lens
  obtain ⟨ρ, ρ0, r1, r2, r3⟩ : ∃ ρ > 0, ρ ≤ q ∧ ρ ≤ 1 ∧ C * ρ ≤ κ₃ / 2 := by
    refine ⟨min q (min 1 (κ₃ / 2 / C)), lt_min q0 (lt_min one_pos (div_pos (half_pos κ3) C0)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have k := (le_div_iff₀ C0).1 ((min_le_right q (min 1 (κ₃ / 2 / C))).trans (min_le_right _ _))
    linarith only [k]
  obtain ⟨k₁, k₂, b₀, t₀, k10, k1ρ, k20, k2ρ, b0, -, t0, small, disc, served⟩ := hL ρ ρ0
  obtain ⟨W, J, I⟩ := disc.exists_isLens
  -- the two faces
  have F1 : ∀ ω, dist o' ω - dist o' z' - k₁ * dist z' ω + b₀ =
      dist o' ω + -k₁ * dist z' ω + (b₀ - dist o' z') := fun ω => by ring
  have F2 : ∀ ω, dist o' ω - dist o' z' + k₂ * dist z' ω - b₀ =
      dist o' ω + k₂ * dist z' ω + (-b₀ - dist o' z') := fun ω => by ring
  have face : ∀ j, |j| ≤ ρ → |j| ≤ 1 ∧ C * |j| ≤ κ₃ / 2 := fun j hj =>
    ⟨hj.trans r2, (mul_le_mul_of_nonneg_left hj C0.le).trans r3⟩
  have j1 := face (-k₁) (by rw [abs_neg, abs_of_pos k10]; exact k1ρ)
  have j2 := face k₂ (by rw [abs_of_pos k20]; exact k2ρ)
  obtain ⟨h1, lip1, e1, rate1⟩ := exists_face hU (z' := z') (o' := o')
    (F := fun ω => dist o' ω - dist o' z' - k₁ * dist z' ω + b₀) (j := -k₁) (d := b₀ - dist o' z')
    F1 j1.1 j1.2 hκ hΛ T.sub h rt
  obtain ⟨h2, lip2, e2, rate2⟩ := exists_face hU (z' := z') (o' := o')
    (F := fun ω => dist o' ω - dist o' z' + k₂ * dist z' ω - b₀) (j := k₂) (d := -b₀ - dist o' z')
    F2 j2.1 j2.2 hκ hΛ T.sub h rt
  have cont : ∀ f : Y → ℝ, (∀ x y, |f x - f y| ≤ Λ * dist x y) → Continuous f := fun f hf => by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Λ) fun x y => ?_).continuous
    rw [Real.dist_eq]
    exact (hf x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Λ) dist_nonneg)
  -- the bodies
  have l1 : ∀ x, φ' x ≤ cut φ' φ h1 x := le_cut l
  have b1 : IsBody o R c κ Λ (cut φ' φ h1) :=
    isBody_cut h hK.isClosed b' b l off lip1 fun x hx => rate1 x (KB hx)
  have b2 : IsBody o R c κ Λ (cut φ' (cut φ' φ h1) h2) :=
    isBody_cut h hK.isClosed b' b1 l1 (cut_eq_off off) lip2 fun x hx => rate2 x (KB hx)
  -- the zeros on the lines of the tube
  have off' : ∀ x, φ' x ≠ φ x → x ∈ U ∧ ‖w x‖ < a / 4 ∧ |τ x| < a / 4 := fun x hx =>
    KW x (by_contra fun k => hx (off x k))
  obtain ⟨σ', σ, S', S⟩ := T.exists_sheets r0 Λ0.le qa q1 b'.lip b.lip
    (fun _ _ _ _ x1 x2 x3 => T.fall rel sh (fun x hx => (srv x hx).1) b'.continuous x1 x2 x3)
    (fun _ _ _ _ x1 x2 x3 => T.fall rel sh (fun x hx => (srv x hx).2) b.continuous x1 x2 x3) off'
  have lens : ∀ ω, 0 ≤ dist o' ω - dist o' z' - k₁ * dist z' ω + b₀ →
      dist o' ω - dist o' z' + k₂ * dist z' ω - b₀ ≤ 0 → dist ω z' ≤ q := by
    intro ω x1 x2
    have x3 : (k₁ + k₂) * dist z' ω ≤ (k₁ + k₂) * ρ := by linarith only [x1, x2, small]
    rw [dist_comm]
    exact (le_of_mul_le_mul_left x3 (add_pos k10 k20)).trans r1
  have M : IsLensStep U w τ pr E Ψ z' a L B W J (fun ω => dist o' ω - dist o' z' - k₁ * dist z' ω + b₀)
      (fun ω => dist o' ω - dist o' z' + k₂ * dist z' ω - b₀) q r Λ (baseSet U w τ pr z' a q φ' φ) φ' φ σ' σ
      h1 h2 :=
    { T := T
      I := I
      S' := S'
      S := S
      lens := lens
      le := l
      e1 := e1
      e2 := e2
      off := off'
      cover := fun x x0 x1 x2 x3 x4 x5 => ⟨x, ⟨x0, x1, x2, x3, x4, x5⟩, rfl⟩
      small := q1 }
  haveI : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have mid := isGood_lens M h κ0 δ30.le q0 (T.isCompact_baseSet qa b'.continuous b.continuous) (cont h1 lip1)
    (cont h2 lip2) b1 b2 b'.continuous b.continuous q2 ε0.le
  -- the two outer steps
  obtain ⟨g2, g1⟩ := isGood_outer h (isMoves_translations m n D Y) κ0 Λ0 δ20.le hδ hK (cont h1 lip1)
    (cont h2 lip2) rfl rfl b' b b1 b2 l off t0
    (fun x hx _ _ hh => exists_served hU hk served b0 e1 e2 (T.sub (KB hx)) (Kρ x hx) (sh x (KB hx)) r0 Λ0.le
      b'.lip b.lip (srv x (KB hx)).1 (srv x (KB hx)).2 hh)
    fun x hx _ _ _ g₁ hg₁ N hN => IH D Y hY hm o R c hR h x (BR x (KB hx)).2 (BR x (KB hx)).1 g₁ hg₁ N hN δ₂
      (κ / 2) (2 * Λ) δ20 (half_pos κ0) (mul_pos two_pos Λ0)
  exact isGood_of_three h κ0 Λ0.le δ30.le ε0.le hδ₃ b' b2 b1 b (le_cut l1) (fun x => cut_le x) (fun x => cut_le x)
    ((g2 ε ε0).mono hδ' le_rfl) mid ((g1 ε ε0).mono hδ' le_rfl)

/-- KIND T. Here `pr` is not constant on the segment from `z` to `o` near `z`. -/
theorem exists_easy_of_lens [ProperSpace Y] (H : ShapeOfCone k) (IH : TranslationsAreEasy m n) (hk : k + 1 ≤ n)
    (hY : IsCurved D Y) (hm : IsConic m D Y) {o : Y} {R : ℝ} {c : ℝ → Y → Y} (hR : D = sphLaw → R < Real.pi / 2)
    (h : IsRadial o R c) {z : Y} (hzo : z ≠ o) (hz : dist z o < R) (hU : IsChart D m (k + 1) U v pr C)
    (zU : z ∈ U) {s₀ : ℝ} (s0 : 0 < s₀) (s1 : s₀ ≤ dist z o) (s2 : s₀ ≤ 1 / 2) (yU : c s₀ z ∈ U)
    (ne : pr (c s₀ z) ≠ pr z) (hd : dist (pr z) (pr (c s₀ z)) < Real.pi / 2) {u : V} {g : ℝ → Y → Y}
    (hg : IsShift U v pr u g z) {N : Set Y} (hN : N ∈ 𝓝 z) {δ κ Λ : ℝ} (δ0 : 0 < δ) (κ0 : 0 < κ) (Λ0 : 0 < Λ) :
    ∃ W, IsOpen W ∧ z ∈ W ∧ IsEasy o R c δ κ Λ g N W := by
  haveI := hU.compact
  by_cases u0 : u = 0
  · refine ⟨univ, isOpen_univ, mem_univ z, ?_⟩
    rintro _ _ - - - _ - - - ⟨_, r0, srv⟩
    exact absurd u0 (hg.ne_zero hU zU r0 (srv z (mem_of_mem_nhds hN)).1)
  -- the shape lemma in the sphere of the chart
  obtain ⟨R₀, R0, hS⟩ := H sphLaw Ω (Or.inr ⟨rfl, hU.spherical⟩) hU.conic (pr z) (pr (c s₀ z)) ne.symm fun _ => hd
  have d0 : 0 < dist (pr z) (pr (c s₀ z)) := dist_pos.2 ne.symm
  obtain ⟨t, t0, t1, t2, t3⟩ : ∃ t > 0, t ≤ R₀ ∧ t ≤ 1 / 2 ∧ t ≤ dist (pr z) (pr (c s₀ z)) :=
    ⟨min R₀ (min (1 / 2) (dist (pr z) (pr (c s₀ z)))), lt_min R0 (lt_min one_half_pos d0), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨o', a1, a2⟩ := hU.spherical.seg (pr z) (pr (c s₀ z)) (hU.lt_pi z zU _ yU) t ⟨t0.le, t3⟩
  have hb : Between (pr z) o' (pr (c s₀ z)) := by
    unfold Between
    rw [a1, a2]
    ring
  have o'ne : o' ≠ pr z := fun e => by
    rw [e, dist_self] at a1
    exact t0.ne a1
  obtain ⟨ρ₀, ρ0, -, hL⟩ := hS o' hb o'ne (a1.le.trans t1)
  -- the rate and the constants
  obtain ⟨κ₃, κ3, W₁, hW₁, rt⟩ := exists_sphereRate hU hY h hR hz zU s0 s1 s2 yU hb ne (by rw [a1]; exact t0)
    (by rw [a1]; exact t2)
  obtain ⟨κ₂, κ20, c1, c2⟩ : ∃ κ₂ > 0, κ₂ ≤ κ ∧ κ₂ ≤ κ₃ / 2 :=
    ⟨min κ (κ₃ / 2), lt_min κ0 (half_pos κ3), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨Λ₂, c3, c4⟩ : ∃ Λ₂, Λ ≤ Λ₂ ∧ 2 * C ≤ Λ₂ := ⟨max Λ (2 * C), le_max_left _ _, le_max_right _ _⟩
  have Λ20 : 0 < Λ₂ := Λ0.trans_le c3
  obtain ⟨δ₃, δ30, δ₂, δ20, e1, e2, e3, e4⟩ := exists_errors κ20 Λ20 δ0
  -- the tube
  have near : {x | (x ∈ N ∧ x ∈ W₁) ∧ IsShift U v pr u g x ∧ dist x o < R ∧ x ≠ o} ∈ 𝓝 z := by
    have k1 : ∀ᶠ x in 𝓝 z, dist x o < R :=
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds hz
    filter_upwards [hN, hW₁, hg.near, k1, isOpen_ne.mem_nhds hzo] with x x1 x2 x3 x4 x5
    exact ⟨⟨x1, x2⟩, x3, x4, x5⟩
  obtain ⟨w, τ, E, Ψ, B, a, L, T, BN, wz, τz, rel⟩ := hU.exists_tube zU u0 near
  have a0 := T.pos
  have op : IsOpen (((U ∩ (fun x => ‖w x‖) ⁻¹' Iio (a / 4)) ∩ (U ∩ (fun x => |τ x|) ⁻¹' Iio (a / 4))) ∩
      (U ∩ (fun x => dist (pr x) (pr z)) ⁻¹' Iio (min a ρ₀))) := by
    refine ((?_ : IsOpen _).inter ?_).inter ?_
    · exact T.cw.norm.isOpen_inter_preimage T.isOpen isOpen_Iio
    · exact (continuous_abs.comp_continuousOn T.ct).isOpen_inter_preimage T.isOpen isOpen_Iio
    · have k : ContinuousOn (fun x => dist (pr x) (pr z)) U :=
        (continuous_id.dist continuous_const).comp_continuousOn T.cpr
      exact k.isOpen_inter_preimage T.isOpen isOpen_Iio
  refine ⟨_, op, ⟨⟨⟨zU, ?_⟩, zU, ?_⟩, zU, ?_⟩, ?_⟩
  · show ‖w z‖ < a / 4
    rw [wz, norm_zero]
    linarith only [a0]
  · show |τ z| < a / 4
    rw [τz, abs_zero]
    linarith only [a0]
  · show dist (pr z) (pr z) < min a ρ₀
    rw [dist_self]
    exact lt_min a0 ρ0
  -- a pair of bodies
  rintro φ' φ b' b l K hK KW off ⟨r, r0, srv⟩ ε ε0
  have A0 : 0 < 1 + Λ₂ / κ₂ := by
    have := div_pos Λ20 κ20
    linarith only [this]
  have q0 : 0 < 6 * (1 + Λ₂ / κ₂) := by linarith only [A0]
  obtain ⟨ε₁, ε10, hε⟩ : ∃ ε₁ > 0, ε₁ * (6 * (1 + Λ₂ / κ₂)) = ε :=
    ⟨ε / (6 * (1 + Λ₂ / κ₂)), div_pos ε0 q0, div_mul_cancel₀ ε q0.ne'⟩
  have KU : ∀ x ∈ K, x ∈ U ∧ ‖w x‖ < a / 4 ∧ |τ x| < a / 4 ∧ dist (pr x) (pr z) < min a ρ₀ := fun x hx => by
    obtain ⟨⟨⟨x0, x1⟩, -, x2⟩, -, x3⟩ := KW hx
    exact ⟨x0, x1, x2, x3⟩
  have KB : K ⊆ B := fun x hx => by
    obtain ⟨x0, x1, x2, x3⟩ := KU x hx
    exact (T.mem x x0 (by linarith only [x1, a0]) (by linarith only [x2, a0])
      (x3.le.trans (min_le_left _ _))).1
  have good := isGood_of_tube IH hk hY hm hR h hU hL T rel (fun x hx => (BN hx).2.1) (fun x hx => (BN hx).2.2) κ3
    (fun x hx => rt x (BN hx).1.2) κ20 c2 c4 δ20 δ30 e3 e4 e2 ε10 (b'.mono c1 c3) (b.mono c1 c3) l hK KB
    (fun x hx => ⟨(KU x hx).1, (KU x hx).2.1, (KU x hx).2.2.1⟩)
    (fun x hx => by
      rw [dist_comm]
      exact (KU x hx).2.2.2.le.trans (min_le_right _ _)) off r0 fun x hx => srv x (BN hx).1.1
  exact good.mono e1 (by linarith only [hε])

/-- PART B7 and B9. A step near a point that is served by a translation is good. -/
theorem translationsAreEasy (m : ℕ) (H : ∀ i, i + 1 < m → ShapeOfCone i) : ∀ n ≤ m, TranslationsAreEasy m n := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg
    obtain ⟨k, _, _, _, _, _, _, _, _, _, _, hk, -⟩ := hg
    exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro hn D Y _ _ hY hm o R c hR h z hzo hz g hg N hN δ κ Λ δ0 κ0 Λ0
    obtain ⟨k, V, Ω, i1, i2, i3, U, v, pr, C, u, hk, hU, zU, hs⟩ := hg
    have d0 : 0 < dist z o := dist_pos.2 hzo
    have C0 : 0 < C := one_pos.trans_le hU.one_le
    have π0 := Real.pi_pos
    obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.1 hU.isOpen z zU
    -- a point `c s₀ z` near `z`
    obtain ⟨s₀, s0, s1, s2, s3, s4⟩ : ∃ s₀ > 0, s₀ ≤ dist z o ∧ s₀ ≤ 1 / 2 ∧ s₀ ≤ ρ / 2 ∧ s₀ * C ≤ Real.pi / 4 := by
      refine ⟨min (dist z o) (min (1 / 2) (min (ρ / 2) (Real.pi / 4 / C))),
        lt_min d0 (lt_min one_half_pos (lt_min (half_pos ρ0) (div_pos (by linarith only [π0]) C0))),
        min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
      exact (le_div_iff₀ C0).1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have q1 := h.dist_left z s₀ hz.le s0.le s1
    have yU : c s₀ z ∈ U := hρ (by
      rw [mem_ball, dist_comm, q1]
      linarith only [s3, ρ0])
    by_cases hp : pr (c s₀ z) = pr z
    · obtain ⟨W, W1, W2, W3⟩ := exists_easy_of_fibre hY hm h hR hz hU zU s0 s1 yU hp δ0 κ0 Λ0
      exact ⟨W, W1, W2, W3 g N⟩
    · cases k with
      | zero =>
        -- a sphere of dimension 0 has two points, at the distance `π`
        exfalso
        obtain ⟨a, b, ab, two⟩ : ∃ a b : Ω, dist a b = Real.pi ∧ ∀ y, y = a ∨ y = b := hU.conic
        have lt := hU.lt_pi z zU _ yU
        rcases two (pr z) with e1 | e1
        · rcases two (pr (c s₀ z)) with e2 | e2
          · exact hp (e2.trans e1.symm)
          · rw [e1, e2, ab] at lt
            exact lt_irrefl _ lt
        · rcases two (pr (c s₀ z)) with e2 | e2
          · rw [e1, e2, dist_comm, ab] at lt
            exact lt_irrefl _ lt
          · exact hp (e2.trans e1.symm)
      | succ k =>
        have k1 := hU.pr_le z zU _ yU
        rw [q1] at k1
        exact exists_easy_of_lens (H k (by omega)) (ih (by omega)) (by omega) hY hm hR h hzo hz hU zU s0 s1 s2 yU hp
          (by linarith only [k1, s4, π0]) hs hN δ0 κ0 Λ0

end SmoothCAT
