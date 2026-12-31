/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Charge
public import ProximityRoutesKPZ.Shift

/-!
# The cost of moving a source by one step (Proposition 8.1 of chapter 1)
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Law ProximityRoutesKPZ.Relabel
open ProximityRoutesKPZ.Cut
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Explore

open PoissonContent

/-- The source at the height `a` on the left face. -/
def edge (a : ℤ) : ℂ := ⟨0, a⟩

/-- The two sources, the second with the delay `t`. -/
def pair (a b : ℤ) (t : ℝ) : Sources := ⟨edge a, edge b, 0, t⟩

variable (E : Set ℂ → ℂ → ℂ → Prop) (N : ℕ) (μ K : ℝ)

/-- The cost from the source at the height `a` to the right face. -/
noncomputable def F (c : Contents) (a : ℤ) : ℝ := toRight (mapOf E N μ K (Law.glue c)) (edge a)

/-- A measurable version of `F`. -/
noncomputable def G (a : ℤ) (c : Contents) : ℝ :=
  level (mapOf E N μ K (Law.glue c)) (rightFace N) (edge a) 0

/-- The half width of the window of delays. -/
noncomputable def window (K : ℝ) (a b : ℤ) : ℝ := K * (|(a : ℝ) - b| + 1)

open Classical in
/-- The integral over the delay of the expected number of cells with a contact. -/
noncomputable def contactInt (a b : ℤ) (L : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (-window K a b) (window K a b), ∑' q : ℤ × ℤ,
    if 0 ≤ q.1 ∧ q.1 < N then
      P0 {c | Reg (Law.glue c) L q ∧ Contact (mapOf E N μ K (Law.glue c)) (pair a b t) (xc q)
        (sa L ^ 7) ((sa L ^ 7) ^ 6)}
    else 0

variable {E N μ K}

/-- A countable sum of measurable functions is measurable. -/
lemma measurable_series {α ι : Type*} [MeasurableSpace α] [Countable ι] {f : ι → α → ℝ≥0∞}
    (h : ∀ i, Measurable (f i)) : Measurable fun a => ∑' i, f i a := by
  simp only [ENNReal.tsum_eq_iSup_sum]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun i _ => h i

/-! ### Facts which hold for almost all contents -/

/-- What almost all contents satisfy. -/
def Typical (E : Set ℂ → ℂ → ℂ → Prop) (N : ℕ) (μ K : ℝ) (c : Contents) : Prop :=
  Connected (mapOf E N μ K (Law.glue c)) ∧ GeneralPosition (Law.glue c) ∧
    ∀ q, ∃ j, Reg (Law.glue c) j q

lemma ae_reg : ∀ᵐ c ∂P0, ∀ q, ∃ j, Reg (Law.glue c) j q := by
  obtain ⟨CR, hCR, j₂, hreg⟩ := exists_reg_bound.{0}
  rw [ae_all_iff]
  intro q
  have t : Tendsto (fun j : ℕ => ENNReal.ofReal (CR * Real.exp (-(sc j ^ 2 / 4)))) atTop
      (𝓝 0) := by
    have t1 : Tendsto (fun j : ℕ => sc j ^ 2 / 4) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_sc).atTop_div_const four_pos
    have z := (Real.tendsto_exp_neg_atTop_nhds_zero.comp t1).const_mul CR
    rw [mul_zero] at z
    have := ENNReal.tendsto_ofReal z
    rwa [ENNReal.ofReal_zero] at this
  refine ae_iff.2 (nonpos_iff_eq_zero.1 (ge_of_tendsto t ?_))
  refine eventually_atTop.2 ⟨j₂, fun j hj => ?_⟩
  have sub : {c : Contents | ¬ ∃ j, Reg (Law.glue c) j q}
      ⊆ {c : Contents | ¬ Reg (Law.glue c) j q} := fun c hc r => hc ⟨j, r⟩
  exact (measure_mono sub).trans (hreg j hj Contents P0 Law.glue isPoisson0 q)

lemma ae_typical (hE : IsNetworkRule E) (valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩) :
    ∀ᵐ c ∂P0, Typical E N μ K c := by
  filter_upwards [ae_connected isPoisson0 hE valid, isPoisson0.ae_generalPosition, ae_reg]
    with c h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma measurable_G (hE : IsNetworkRule E) (valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩) (a : ℤ) :
    Measurable (G E N μ K a) :=
  measurable_level (ω := Law.glue) PoissonContent.randomPoints hE valid (isClosed_rightFace _)
    (f := id) measurable_id (x := fun _ => edge a) (y := fun _ => 0) measurable_const
    measurable_const fun _ => ⟨le_rfl, valid.n_nonneg⟩

lemma valid_mapOf (valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩) (V : Set ℂ) :
    Valid (mapOf E N μ K V) :=
  ⟨valid.one_le_μ, valid.one_le_K, valid.n_nonneg⟩

lemma onMap_edge (valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩) (V : Set ℂ) (a : ℤ) :
    OnMap (mapOf E N μ K V) (edge a) :=
  ⟨⟨le_rfl, valid.n_nonneg⟩, Or.inr (Or.inl rfl)⟩

lemma G_eq (valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩) {c : Contents}
    (h : Connected (mapOf E N μ K (Law.glue c))) (a : ℤ) : G E N μ K a c = F E N μ K c a :=
  level_right (valid_mapOf valid _) fun y ys ye =>
    h (edge a) y (onMap_edge valid _ a) ⟨ys, Or.inr (Or.inr ye)⟩

lemma F_nonneg (valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩) (c : Contents) (a : ℤ) :
    0 ≤ F E N μ K c a := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨y, -, rfl⟩
  exact d_nonneg (valid_mapOf valid _) _ _

/-- The costs from two sources differ by at most `K` times their distance. -/
lemma F_sub_le (valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩) {c : Contents}
    (h : Connected (mapOf E N μ K (Law.glue c))) (a b : ℤ) :
    |F E N μ K c a - F E N μ K c b| ≤ K * |(a : ℝ) - b| := by
  set M := mapOf E N μ K (Law.glue c) with hM
  have hv : Valid M := valid_mapOf valid _
  have key : ∀ a b : ℤ, F E N μ K c a - F E N μ K c b ≤ K * |(a : ℝ) - b| := by
    intro a b
    have dab : d M (edge a) (edge b) ≤ K * |(a : ℝ) - b| := by
      have s : Step M (edge a) (edge b) :=
        ⟨⟨le_rfl, valid.n_nonneg⟩, ⟨le_rfl, valid.n_nonneg⟩, Or.inr ⟨rfl, Or.inl rfl⟩⟩
      have w : Walk M (edge a) (edge b) [edge a, edge b] :=
        ⟨List.isChain_pair.2 s, rfl, rfl⟩
      refine (d_le_cost hv w).trans ?_
      simp only [cost, add_zero]
      refine (stepCost_le hv _ _).trans (le_of_eq ?_)
      have e : edge a - edge b = (((a : ℝ) - b : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [edge]
      rw [dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      rfl
    have le : F E N μ K c a - d M (edge a) (edge b) ≤ F E N μ K c b := by
      have ne : (d M (edge b) '' {y | y ∈ strip M ∧ y.re = M.n}).Nonempty :=
        ⟨_, ⟨(N : ℝ), 0⟩, ⟨⟨Nat.cast_nonneg N, le_rfl⟩, rfl⟩, rfl⟩
      refine le_csInf ne ?_
      rintro _ ⟨y, ⟨ys, yr⟩, rfl⟩
      have t1 : F E N μ K c a ≤ d M (edge a) y := toRight_le hv _ ys yr
      have t2 := d_triangle hv (h (edge a) (edge b) (onMap_edge valid _ a) (onMap_edge valid _ b))
        (h (edge b) y (onMap_edge valid _ b) ⟨ys, Or.inr (Or.inr yr)⟩)
      linarith
    linarith
  refine abs_le.2 ⟨?_, key a b⟩
  have := key b a
  rw [abs_sub_comm] at this
  linarith

/-! ### The law after the exploration -/

lemma map_moved (hE : IsNetworkRule E) (hv : Valid (mapOf E N μ K ∅)) {S : Sources}
    (s1 : S.o₁.re = 0) (s2 : S.o₂.re = 0) :
    (P0.prod P0).map (fun p => moved E N μ K S p.1 p.2) = P0 := by
  have mm := measurable_moved E N μ K S hE hv s1 s2
  refine Measure.eq_infinitePi _ fun s A hA => ?_
  have Pm : MeasurableSet (Set.pi (s : Set (ℤ × ℤ)) A) :=
    MeasurableSet.pi s.countable_toSet fun i hi => hA i hi
  have := law_moved E N μ K S hE hv s1 s2 (fun _ => nu) s (fun _ _ => ⟨rfl, rfl⟩)
    (Set.pi (s : Set (ℤ × ℤ)) A) Pm
    (fun y y' h => forall₂_congr fun i hi => by rw [h i hi])
  rw [Measure.map_apply mm Pm]
  refine this.trans ?_
  rw [P0, Measure.infinitePi_pi _ hA]

/-! ### Ties -/

lemma measurable_alpha (hE : IsNetworkRule E) (valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩)
    (F : Finset (ℤ × ℤ)) (a : ℤ) (q : ℤ × ℤ) :
    Measurable fun c : Contents => alpha (mapOf E N μ K (Law.glue c)) F (edge a) q := by
  classical
  refine Measurable.iInf fun s => ?_
  have m : MeasurableSet {c : Contents |
      WithinT (mapOf E N μ K (Law.glue c)) (within F) (endIn q) (edge a) 0 s} :=
    measurableSet_withinT (ω := Law.glue) (n := (N : ℝ)) (μ := μ) (K := K)
      PoissonContent.randomPoints hE valid (isClosed_within F) (isClosed_endIn q)
      (f := id) measurable_id (x := fun _ => edge a) (y := fun _ => 0) measurable_const
      measurable_const (fun _ => ⟨le_rfl, valid.n_nonneg⟩) s
  have e : (fun c : Contents => ⨅ _ : WithinT (mapOf E N μ K (Law.glue c)) (within F) (endIn q)
        (edge a) 0 s, ENNReal.ofReal s)
      = fun c => if WithinT (mapOf E N μ K (Law.glue c)) (within F) (endIn q) (edge a) 0 s
          then ENNReal.ofReal s else ⊤ := by
    funext c
    exact iInf_eq_if _
  rw [e]
  exact Measurable.ite m measurable_const measurable_const

/-- Almost every delay gives no tie. -/
lemma ae_tie (hE : IsNetworkRule E) (valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩) (a b : ℤ) :
    ∀ᵐ t : ℝ, ∀ᵐ c ∂P0,
      (∀ (F₁ F₂ : Finset (ℤ × ℤ)) (q q' : ℤ × ℤ),
        (alpha (mapOf E N μ K (Law.glue c)) F₁ (edge a) q).toReal
          - (alpha (mapOf E N μ K (Law.glue c)) F₂ (edge b) q').toReal ≠ t) ∧
      G E N μ K a c - G E N μ K b c ≠ t := by
  set g : Finset (ℤ × ℤ) × Finset (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → Contents → ℝ := fun i c =>
    (alpha (mapOf E N μ K (Law.glue c)) i.1 (edge a) i.2.2.1).toReal
      - (alpha (mapOf E N μ K (Law.glue c)) i.2.1 (edge b) i.2.2.2).toReal with hg
  have gm : ∀ i, Measurable (g i) := fun i =>
    (measurable_alpha hE valid _ _ _).ennreal_toReal.sub
      (measurable_alpha hE valid _ _ _).ennreal_toReal
  have hm : Measurable fun c => G E N μ K a c - G E N μ K b c :=
    (measurable_G hE valid a).sub (measurable_G hE valid b)
  set T : Set ℝ := (⋃ i, {t | 0 < P0 {c | g i c = t}}) ∪
    {t | 0 < P0 {c | G E N μ K a c - G E N μ K b c = t}} with hT
  have Tc : T.Countable :=
    (countable_iUnion fun i => Measure.countable_meas_level_set_pos (gm i)).union
      (Measure.countable_meas_level_set_pos hm)
  have null : ∀ f : Contents → ℝ, ∀ t : ℝ, ¬ 0 < P0 {c | f c = t} → ∀ᵐ c ∂P0, f c ≠ t := by
    intro f t h
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact nonpos_iff_eq_zero.1 (not_lt.1 h)
  filter_upwards [Tc.ae_notMem volume] with t ht
  rw [hT, mem_union, not_or, mem_iUnion, not_exists] at ht
  have h1 : ∀ᵐ c ∂P0, ∀ i, g i c ≠ t := ae_all_iff.2 fun i => null (g i) t (ht.1 i)
  filter_upwards [h1, null _ t ht.2] with c c1 c2
  exact ⟨fun F₁ F₂ q q' => c1 (F₁, F₂, q, q'), c2⟩

/-! ### The expectation for one delay -/

/-- The expected change for the delay `t`. -/
noncomputable def change (E : Set ℂ → ℂ → ℂ → Prop) (N : ℕ) (μ K : ℝ) (a b : ℤ) (t : ℝ) : ℝ :=
  ∫ c, (min (G E N μ K (a + 1) c) (G E N μ K b c + t)
    - min (G E N μ K a c) (G E N μ K b c + t)) ∂P0

lemma abs_change_le (valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩) {c : Contents}
    (h : Connected (mapOf E N μ K (Law.glue c))) (a b : ℤ) (t : ℝ) :
    |min (G E N μ K (a + 1) c) (G E N μ K b c + t)
      - min (G E N μ K a c) (G E N μ K b c + t)| ≤ K := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  have := F_sub_le valid h (a + 1) a
  rw [G_eq valid h, G_eq valid h]
  have e : |((a + 1 : ℤ) : ℝ) - a| = 1 := by
    push_cast
    rw [add_sub_cancel_left, abs_one]
  rw [e, mul_one] at this
  exact max_le this (le_trans zero_le_one valid.one_le_K)

/-- Truncated costs converge. -/
lemma tendsto_cut (x : ℝ) : Tendsto (fun n : ℕ => min x n) atTop (𝓝 x) := by
  obtain ⟨m, hm⟩ := exists_nat_ge x
  refine tendsto_nhds_of_eventually_eq (eventually_atTop.2 ⟨m, fun n hn => ?_⟩)
  exact min_eq_left (hm.trans (by exact_mod_cast hn))

/-- The expectation of a difference is the limit of the expectations of the truncated ones. -/
lemma tendsto_integral_cut {X Y : Contents → ℝ} (Xm : Measurable X) (Ym : Measurable Y) {C : ℝ}
    (bd : ∀ᵐ c ∂P0, |X c - Y c| ≤ C) :
    Tendsto (fun n : ℕ => ∫ c, (min (X c) n - min (Y c) n) ∂P0) atTop
      (𝓝 (∫ c, (X c - Y c) ∂P0)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((Xm.min measurable_const).sub (Ym.min measurable_const)).aestronglyMeasurable)
    (integrable_const C) (fun n => ?_)
    (ae_of_all _ fun c => (tendsto_cut (X c)).sub (tendsto_cut (Y c)))
  filter_upwards [bd] with c hc
  rw [Real.norm_eq_abs]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  exact max_le hc ((abs_nonneg _).trans hc)

lemma integrable_cut {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} (Xm : AEStronglyMeasurable X P) (X0 : ∀ᵐ c ∂P, 0 ≤ X c) (n : ℕ) :
    Integrable (fun c => min (X c) n) P := by
  refine Integrable.of_bound (Xm.inf aestronglyMeasurable_const) n ?_
  filter_upwards [X0] with c hc
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min hc (Nat.cast_nonneg n))]
  exact min_le_right _ _

open Classical in
/-- **The expected change is bounded by the charged cells.** -/
lemma change_le : ∃ CR : ℝ, 0 < CR ∧ ∃ j₁ : ℕ, ∀ (E : Set ℂ → ℂ → ℂ → Prop), IsNetworkRule E →
    ∀ (N : ℕ), 0 < N → ∀ (μ K : ℝ), Valid ⟨E, ∅, (N : ℝ), μ, K⟩ → ∀ j₀ ≥ j₁,
    1000 * K ≤ sa j₀ → μ ≤ sa j₀ → ∀ (a b : ℤ) (t : ℝ),
    (∀ᵐ c ∂P0, (∀ (F₁ F₂ : Finset (ℤ × ℤ)) (q q' : ℤ × ℤ),
        (alpha (mapOf E N μ K (Law.glue c)) F₁ (edge a) q).toReal
          - (alpha (mapOf E N μ K (Law.glue c)) F₂ (edge b) q').toReal ≠ t) ∧
      G E N μ K a c - G E N μ K b c ≠ t) →
    ENNReal.ofReal (change E N μ K a b t) ≤ ∑' q : ℤ × ℤ, ∑' L : ℕ,
      if (0 ≤ q.1 ∧ q.1 < N) ∧ j₀ + 2 ≤ L then
        ENNReal.ofReal (sa L ^ 5) * (2 * weight CR j₀ L
          * P0 {c | Trace (mapOf E N μ K (Law.glue c)) (pair a b t) L q})
      else 0 := by
  obtain ⟨CR, hCR, j₁, charge⟩ := exists_charge_bound
  refine ⟨CR, hCR, j₁, ?_⟩
  intro E hE N hN μ K valid j₀ hj₀ price hμ a b t tie
  set S := pair a b t with hS
  have hv : Valid (mapOf E N μ K ∅) := valid_mapOf valid _
  have s1 : S.o₁.re = 0 := rfl
  have s2 : S.o₂.re = 0 := rfl
  have typ := ae_typical hE valid
  have mm := measurable_moved E N μ K S hE hv s1 s2
  have ml := map_moved hE hv s1 s2
  set mv : Contents × Contents → Contents := fun p => moved E N μ K S p.1 p.2 with hmv
  have typm : ∀ᵐ p ∂P0.prod P0, Typical E N μ K (mv p) :=
    ae_of_ae_map mm.aemeasurable (ml.symm ▸ typ)
  have typ1 : ∀ᵐ p ∂P0.prod P0, Typical E N μ K p.1 :=
    Measure.quasiMeasurePreserving_fst.ae typ
  have tie1 := (Measure.quasiMeasurePreserving_fst (μ := P0) (ν := P0)).ae tie
  set U : Contents → ℝ := fun c => min (G E N μ K a c) (G E N μ K b c + t) with hU
  set V : Contents → ℝ := fun c => min (G E N μ K (a + 1) c) (G E N μ K b c + t) with hV
  have Um : Measurable U :=
    (measurable_G hE valid a).min ((measurable_G hE valid b).add_const t)
  have Vm : Measurable V :=
    (measurable_G hE valid (a + 1)).min ((measurable_G hE valid b).add_const t)
  set A : ℤ × ℤ → ℕ → Set (Contents × Contents) := fun q L =>
    {p | Reg (Law.glue p.1) L q ∧
      Contact (mapOf E N μ K (Law.glue p.1)) S (xc q) (sa L) (sa L ^ 6) ∧
      big j₀ E N μ K S p.1 p.2 q = L} with hA
  set w : ℤ × ℤ → ℕ → ℝ≥0∞ := fun q L =>
    if (0 ≤ q.1 ∧ q.1 < N) ∧ j₀ + 2 ≤ L then ENNReal.ofReal (sa L ^ 5) else 0 with hw
  set T : Contents × Contents → ℝ≥0∞ := fun p => ∑' q, ∑' L,
    (toMeasurable (P0.prod P0) (A q L)).indicator (fun _ => w q L) p with hT
  -- the pointwise bound
  have point : ∀ᵐ p ∂P0.prod P0, ENNReal.ofReal (V (mv p) - U p.1) ≤ T p := by
    filter_upwards [typ1, typm, tie1] with p t1 tm tp
    have nice : Nice E N μ K S p.1 := by
      refine ⟨hv, hE, hN, fun q => ?_, t1.1, s1, s2, fun F₁ F₂ q q' _ _ => ?_⟩
      · obtain ⟨j, hj⟩ := t1.2.2 q
        obtain ⟨s, s10, -, occ⟩ := hj.1.1
        exact ⟨s, s10, occ⟩
      · change _ ≠ t - 0
        rw [sub_zero]
        exact tp.1 F₁ F₂ q q'
    have both : Both j₀ E N μ K S p.1 p.2 := ⟨nice, tm.2.1, t1.2.2, tm.2.2, price⟩
    have ne : toRight (mapOf E N μ K (Law.glue p.1)) S.o₁
        ≠ toRight (mapOf E N μ K (Law.glue p.1)) S.o₂ + S.c₂ := by
      intro e
      refine tp.2 ?_
      rw [G_eq valid t1.1, G_eq valid t1.1]
      change toRight (mapOf E N μ K (Law.glue p.1)) (edge a)
        - toRight (mapOf E N μ K (Law.glue p.1)) (edge b) = t
      change toRight (mapOf E N μ K (Law.glue p.1)) (edge a)
        = toRight (mapOf E N μ K (Law.glue p.1)) (edge b) + t at e
      linarith
    have main := min_moved both rfl ne
    have up : S.o₁ + Complex.I = edge (a + 1) := by
      apply Complex.ext <;> simp [hS, pair, edge]
    rw [up] at main
    have eU : U p.1 = min (toRight (mapOf E N μ K (Law.glue p.1)) S.o₁)
        (toRight (mapOf E N μ K (Law.glue p.1)) S.o₂ + S.c₂) := by
      simp only [hU, G_eq valid t1.1]
      rfl
    have eV : V (mv p) = min (toRight (mapOf E N μ K (Law.glue (mv p))) (edge (a + 1)))
        (toRight (mapOf E N μ K (Law.glue (mv p))) S.o₂ + S.c₂) := by
      simp only [hV, G_eq valid tm.1]
      rfl
    rw [eU, eV]
    refine main.trans (ENNReal.tsum_le_tsum fun q => ?_)
    by_cases ch : q ∈ {q | Charged j₀ E N μ K S p.1 p.2 q}
    swap
    · rw [indicator_of_notMem ch]
      exact zero_le
    rw [indicator_of_mem ch]
    obtain ⟨strip, reg, contact⟩ := ch
    set L := big j₀ E N μ K S p.1 p.2 q with hL
    have L2 : j₀ + 2 ≤ L := by
      have ls := lev_spec (j₀ := j₀) (t1.2.2 q) (PoissonContent.randomPoints.locFin p.1)
      have := le_max_left (lev j₀ (Law.glue p.1) q) (lev j₀ (Law.glue (mv p)) q)
      change j₀ + 2 ≤ max (lev j₀ (Law.glue p.1) q) (lev j₀ (Law.glue (mv p)) q) + 2
      omega
    refine le_trans ?_ (ENNReal.le_tsum L)
    have m : p ∈ toMeasurable (P0.prod P0) (A q L) :=
      subset_toMeasurable _ _ ⟨reg, contact, rfl⟩
    rw [indicator_of_mem m]
    exact le_of_eq (if_pos ⟨strip, L2⟩).symm
  -- the truncated differences
  have cut : ∀ n : ℕ, ENNReal.ofReal (∫ c, (min (V c) n - min (U c) n) ∂P0)
      ≤ ∫⁻ p, T p ∂P0.prod P0 := by
    intro n
    have nonneg : ∀ (x : ℤ), ∀ᵐ c ∂P0, 0 ≤ min (G E N μ K x c) (G E N μ K b c + t) → True :=
      fun _ => ae_of_all _ fun _ _ => trivial
    have V0 : ∀ᵐ c ∂P0, -|t| ≤ V c ∧ -|t| ≤ U c := by
      filter_upwards [typ] with c tc
      have key : ∀ x : ℤ, -|t| ≤ min (G E N μ K x c) (G E N μ K b c + t) := by
        intro x
        rw [G_eq valid tc.1, G_eq valid tc.1]
        have h1 := F_nonneg valid c x
        have h2 := F_nonneg valid c b
        have h3 := neg_abs_le t
        have h4 := abs_nonneg t
        exact le_min (by linarith) (by linarith)
      exact ⟨key _, key _⟩
    have int : ∀ X : Contents → ℝ, Measurable X → (∀ᵐ c ∂P0, -|t| ≤ X c) →
        Integrable (fun c => min (X c) n) P0 := by
      intro X Xm X0
      refine Integrable.of_bound ((Xm.min measurable_const).aestronglyMeasurable) (|t| + n) ?_
      filter_upwards [X0] with c hc
      rw [Real.norm_eq_abs, abs_le]
      have h4 := abs_nonneg t
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact ⟨le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩
    have iV := int V Vm (V0.mono fun _ h => h.1)
    have iU := int U Um (V0.mono fun _ h => h.2)
    have m1 : AEStronglyMeasurable (fun c => min (V c) n) ((P0.prod P0).map mv) :=
      (Vm.min measurable_const).aestronglyMeasurable
    have e1 : ∫ c, min (V c) n ∂P0 = ∫ p, min (V (mv p)) n ∂P0.prod P0 := by
      conv_lhs => rw [← ml]
      exact integral_map mm.aemeasurable m1
    have e2 : ∫ c, min (U c) n ∂P0 = ∫ p, min (U p.1) n ∂P0.prod P0 := by
      have := integral_fun_fst (μ := P0) (ν := P0) fun c => min (U c) (n : ℝ)
      rw [probReal_univ, one_smul] at this
      exact this.symm
    have j1 : Integrable (fun p => min (V (mv p)) n) (P0.prod P0) :=
      (integrable_map_measure m1 mm.aemeasurable).1 (ml.symm ▸ iV)
    have j2 : Integrable (fun p : Contents × Contents => min (U p.1) n) (P0.prod P0) :=
      iU.comp_fst P0
    rw [integral_sub iV iU, e1, e2, ← integral_sub j1 j2]
    set h : Contents × Contents → ℝ := fun p => min (V (mv p)) n - min (U p.1) n with hh
    have ih : Integrable h (P0.prod P0) := j1.sub j2
    have le1 : ∫ p, h p ∂P0.prod P0 ≤ ∫ p, max (h p) 0 ∂P0.prod P0 :=
      integral_mono ih ih.pos_part fun p => le_max_left _ _
    refine (ENNReal.ofReal_le_ofReal le1).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal ih.pos_part (ae_of_all _ fun p => le_max_right _ _)]
    refine lintegral_mono_ae ?_
    filter_upwards [point] with p hp
    refine le_trans ?_ hp
    have le2 : max (h p) 0 ≤ max (V (mv p) - U p.1) 0 := by
      refine max_le ?_ (le_max_right _ _)
      rcases le_total (V (mv p)) (U p.1) with c | c
      · have : h p ≤ 0 := sub_nonpos.2 (min_le_min_right _ c)
        exact this.trans (le_max_right _ _)
      · refine le_trans ?_ (le_max_left _ _)
        have a1 := abs_min_sub_min_le_max (V (mv p)) n (U p.1) n
        rw [sub_self, abs_zero, abs_of_nonneg (sub_nonneg.2 c),
          max_eq_left (sub_nonneg.2 c)] at a1
        exact (le_abs_self _).trans a1
    refine (ENNReal.ofReal_le_ofReal le2).trans (le_of_eq ?_)
    rcases le_total (V (mv p) - U p.1) 0 with c | c
    · rw [max_eq_right c, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos c]
    · rw [max_eq_left c]
  have lim : Tendsto (fun n : ℕ => ENNReal.ofReal (∫ c, (min (V c) n - min (U c) n) ∂P0)) atTop
      (𝓝 (ENNReal.ofReal (change E N μ K a b t))) := by
    refine ENNReal.tendsto_ofReal (tendsto_integral_cut Vm Um (C := K) ?_)
    filter_upwards [typ] with c tc
    exact abs_change_le valid tc.1 a b t
  refine (le_of_tendsto' lim cut).trans ?_
  have Tm : ∀ q L, MeasurableSet (toMeasurable (P0.prod P0) (A q L)) :=
    fun q L => measurableSet_toMeasurable _ _
  have eT : ∫⁻ p, T p ∂P0.prod P0 = ∑' q, ∑' L, w q L * (P0.prod P0) (A q L) := by
    rw [hT, lintegral_tsum fun q => (measurable_series fun L =>
      measurable_const.indicator (Tm q L)).aemeasurable]
    refine tsum_congr fun q => ?_
    rw [lintegral_tsum fun L => (measurable_const.indicator (Tm q L)).aemeasurable]
    refine tsum_congr fun L => ?_
    rw [lintegral_indicator_const (Tm q L), measure_toMeasurable]
  rw [eT]
  refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun L => ?_
  by_cases c : (0 ≤ q.1 ∧ q.1 < N) ∧ j₀ + 2 ≤ L
  · have e : w q L = ENNReal.ofReal (sa L ^ 5) := if_pos c
    rw [e, if_pos c]
    exact mul_le_mul_right (charge E hE N μ K hv S s1 s2 j₀ hj₀ price hμ q c.1.1 c.1.2 L c.2) _
  · have e : w q L = 0 := if_neg c
    rw [e, zero_mul]
    exact zero_le

/-! ### The integral over the delay -/

/-- The cost from the source one step higher has the same mean. -/
lemma integral_step (hE : IsNetworkRule E) (valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩) (a : ℤ) :
    ∫ c, (G E N μ K (a + 1) c - G E N μ K a c) ∂P0 = 0 := by
  have typ := ae_typical hE valid
  have bd : ∀ᵐ c ∂P0, |G E N μ K (a + 1) c - G E N μ K a c| ≤ K := by
    filter_upwards [typ] with c tc
    have := F_sub_le valid tc.1 (a + 1) a
    rw [G_eq valid tc.1, G_eq valid tc.1]
    have e : |((a + 1 : ℤ) : ℝ) - a| = 1 := by
      push_cast
      rw [add_sub_cancel_left, abs_one]
    rwa [e, mul_one] at this
  have G0 : ∀ x : ℤ, ∀ᵐ c ∂P0, 0 ≤ G E N μ K x c := by
    intro x
    filter_upwards [typ] with c tc
    rw [G_eq valid tc.1]
    exact F_nonneg valid c x
  have zero : ∀ n : ℕ, ∫ c, (min (G E N μ K (a + 1) c) n - min (G E N μ K a c) n) ∂P0 = 0 := by
    intro n
    have i : ∀ x : ℤ, Integrable (fun c => min (G E N μ K x c) n) P0 := fun x =>
      integrable_cut (measurable_G hE valid x).aestronglyMeasurable (G0 x) n
    have l : ∀ x : ℤ, ∫ c, min (G E N μ K x c) n ∂P0
        = (∫⁻ c, ENNReal.ofReal (min (F E N μ K c x) n) ∂P0).toReal := by
      intro x
      rw [integral_eq_lintegral_of_nonneg_ae ?_ (i x).aestronglyMeasurable]
      · refine congrArg ENNReal.toReal (lintegral_congr_ae ?_)
        filter_upwards [typ] with c tc
        rw [G_eq valid tc.1]
      · filter_upwards [G0 x] with c hc
        exact le_min hc (Nat.cast_nonneg n)
    have shift := lintegral_toRight_shift (ω := Law.glue) (n := (N : ℝ)) isPoisson0 hE valid
      (o := edge a) (v := Complex.I) rfl Complex.I_re
      (fun x => ENNReal.ofReal (min x n))
      (ENNReal.measurable_ofReal.comp (measurable_id.min measurable_const))
    have up : edge a + Complex.I = edge (a + 1) := by
      apply Complex.ext <;> simp [edge]
    rw [up] at shift
    rw [integral_sub (i _) (i _), l, l]
    exact sub_eq_zero.2 (congrArg ENNReal.toReal shift)
  have t := tendsto_integral_cut (measurable_G hE valid (a + 1)) (measurable_G hE valid a) bd
  simp only [zero] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

/-- **The integral of the expected change over the delay is half the change of the second
moment.** -/
lemma integral_change (hE : IsNetworkRule E) (valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩) (a b : ℤ) :
    Integrable (change E N μ K a b)
        (volume.restrict (Ioc (-window K a b) (window K a b))) ∧
      ∫ t in Ioc (-window K a b) (window K a b), change E N μ K a b t
        = ((∫ c, (F E N μ K c a - F E N μ K c b) ^ 2 ∂P0)
            - ∫ c, (F E N μ K c (a + 1) - F E N μ K c b) ^ 2 ∂P0) / 2 := by
  set B := window K a b with hB
  have K0 : 0 ≤ K := le_trans zero_le_one valid.one_le_K
  have B0 : 0 ≤ B := mul_nonneg K0 (by positivity)
  have typ := ae_typical hE valid
  set f : ℝ → Contents → ℝ := fun t c => min (G E N μ K (a + 1) c) (G E N μ K b c + t)
    - min (G E N μ K a c) (G E N μ K b c + t) with hf
  have fm : Measurable fun p : ℝ × Contents => f p.1 p.2 := by
    have g : ∀ x : ℤ, Measurable fun p : ℝ × Contents => G E N μ K x p.2 :=
      fun x => (measurable_G hE valid x).comp measurable_snd
    exact ((g _).min ((g _).add measurable_fst)).sub ((g _).min ((g _).add measurable_fst))
  have int : Integrable (fun p : ℝ × Contents => f p.1 p.2)
      ((volume.restrict (Ioc (-B) B)).prod P0) := by
    refine Integrable.of_bound fm.aestronglyMeasurable K ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae typ] with p tp
    rw [Real.norm_eq_abs]
    exact abs_change_le valid tp.1 a b p.1
  refine ⟨int.integral_prod_left, ?_⟩
  have swap := integral_integral_swap (f := f) int
  change ∫ t in Ioc (-B) B, (∫ c, f t c ∂P0) = _
  rw [swap]
  -- the integral over the delay for fixed contents
  set D : Contents → ℝ := fun c => G E N μ K a c - G E N μ K b c with hD
  set D' : Contents → ℝ := fun c => G E N μ K (a + 1) c - G E N μ K b c with hD'
  set W : Contents → ℝ := fun c => G E N μ K (a + 1) c - G E N μ K a c with hW
  have Dm : Measurable D := (measurable_G hE valid a).sub (measurable_G hE valid b)
  have D'm : Measurable D' := (measurable_G hE valid (a + 1)).sub (measurable_G hE valid b)
  have Wm : Measurable W := (measurable_G hE valid (a + 1)).sub (measurable_G hE valid a)
  have bounds : ∀ᵐ c ∂P0, |D c| ≤ B ∧ |D' c| ≤ B ∧ |W c| ≤ K := by
    filter_upwards [typ] with c tc
    have g := G_eq valid tc.1
    have h1 := F_sub_le valid tc.1 a b
    have h2 := F_sub_le valid tc.1 (a + 1) b
    have h3 := F_sub_le valid tc.1 (a + 1) a
    have e : |((a + 1 : ℤ) : ℝ) - a| = 1 := by
      push_cast
      rw [add_sub_cancel_left, abs_one]
    have e' : |((a + 1 : ℤ) : ℝ) - b| ≤ |(a : ℝ) - b| + 1 := by
      push_cast
      rw [add_sub_right_comm]
      exact (abs_add_le _ _).trans_eq (by rw [abs_one])
    rw [e, mul_one] at h3
    simp only [hD, hD', hW, g]
    refine ⟨h1.trans ?_, h2.trans ?_, h3⟩
    · exact mul_le_mul_of_nonneg_left (by linarith) K0
    · exact mul_le_mul_of_nonneg_left e' K0
  have inner : ∀ᵐ c ∂P0, ∫ t in Ioc (-B) B, f t c = B * W c + (D c ^ 2 / 2 - D' c ^ 2 / 2) := by
    filter_upwards [bounds] with c bc
    have i : ∀ x : ℝ, IntervalIntegrable (fun t => min x (G E N μ K b c + t)) volume (-B) B :=
      fun x => (continuous_const.min (continuous_const.add continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_of_le (by linarith : -B ≤ B), hf]
    simp only
    rw [intervalIntegral.integral_sub (i _) (i _), integral_min_delay _ _ _ bc.2.1,
      integral_min_delay _ _ _ bc.1]
    simp only [hD, hD', hW]
    ring
  rw [integral_congr_ae inner]
  have sqi : ∀ X : Contents → ℝ, Measurable X → (∀ᵐ c ∂P0, |X c| ≤ B) →
      Integrable (fun c => X c ^ 2 / 2) P0 := by
    intro X Xm bd
    refine (Integrable.of_bound (Xm.pow_const 2).aestronglyMeasurable (B ^ 2) ?_).div_const 2
    filter_upwards [bd] with c hc
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have i1 := sqi D Dm (bounds.mono fun _ h => h.1)
  have i2 := sqi D' D'm (bounds.mono fun _ h => h.2.1)
  have i3 : Integrable (fun c => B * W c) P0 := by
    refine (Integrable.of_bound Wm.aestronglyMeasurable K ?_).const_mul B
    exact bounds.mono fun _ h => h.2.2
  have i4 : Integrable (fun c => D c ^ 2 / 2 - D' c ^ 2 / 2) P0 := i1.sub i2
  rw [integral_add i3 i4, integral_sub i1 i2, integral_const_mul, integral_div, integral_div,
    integral_step hE valid a, mul_zero, zero_add, sub_div]
  have e1 : ∫ c, D c ^ 2 ∂P0 = ∫ c, (F E N μ K c a - F E N μ K c b) ^ 2 ∂P0 := by
    refine integral_congr_ae ?_
    filter_upwards [typ] with c tc
    simp only [hD, G_eq valid tc.1]
  have e2 : ∫ c, D' c ^ 2 ∂P0 = ∫ c, (F E N μ K c (a + 1) - F E N μ K c b) ^ 2 ∂P0 := by
    refine integral_congr_ae ?_
    filter_upwards [typ] with c tc
    simp only [hD', G_eq valid tc.1]
  rw [e1, e2]

/-! ### The exceptional case -/

lemma card_nbr_le (q : ℤ × ℤ) {r : ℝ} (r0 : 0 ≤ r) : ((nbr q r).card : ℝ) ≤ (2 * r + 7) ^ 2 := by
  have le : (nbr q r).card ≤ (Finset.Icc (q.1 - (⌈r⌉ + 2), q.2 - (⌈r⌉ + 2))
      (q.1 + (⌈r⌉ + 2), q.2 + (⌈r⌉ + 2))).card := Finset.card_filter_le _ _
  have c0 : 0 ≤ ⌈r⌉ := Int.ceil_nonneg r0
  have side : ∀ x : ℤ, ((Finset.Icc (x - (⌈r⌉ + 2)) (x + (⌈r⌉ + 2))).card : ℝ)
      = 2 * (⌈r⌉ : ℝ) + 5 := by
    intro x
    rw [Int.card_Icc]
    have e : x + (⌈r⌉ + 2) + 1 - (x - (⌈r⌉ + 2)) = 2 * ⌈r⌉ + 5 := by ring
    rw [e]
    have : ((2 * ⌈r⌉ + 5).toNat : ℤ) = 2 * ⌈r⌉ + 5 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [Finset.card_Icc_prod] at le
  have le' : ((nbr q r).card : ℝ) ≤ (2 * (⌈r⌉ : ℝ) + 5) * (2 * (⌈r⌉ : ℝ) + 5) := by
    have := (Nat.cast_le (α := ℝ)).2 le
    rwa [Nat.cast_mul, side, side] at this
  have up : (⌈r⌉ : ℝ) ≤ r + 1 := (Int.ceil_lt_add_one r).le
  have c0' : (0 : ℝ) ≤ ⌈r⌉ := by exact_mod_cast c0
  rw [pow_two]
  exact le'.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))

end Explore
end ProximityRoutesKPZ
