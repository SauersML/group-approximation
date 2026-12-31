/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Law
public import ProximityRoutesKPZ.Moments
public import ProximityRoutesKPZ.Planarity

/-!
# The rate `mu`

The mean route length between the points nearest to `0` and `r` is subadditive in `r`, up to
stationarity, so it grows like `mu r`, and it is at least `mu r`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Rate

universe u

/-! ### Symmetries of the networks -/

lemma adj_symm {E : Set ℂ → ℂ → ℂ → Prop} (hE : IsNetworkRule E) {V : Set ℂ} {x y : ℂ}
    (h : E V x y) : E V y x := by
  rcases hE with ⟨S, hS, rfl⟩ | rfl
  · refine ⟨h.1.symm, ?_⟩
    have e : region S y x = region S x y := by
      ext w
      constructor <;>
      · rintro ⟨z, hz, rfl⟩
        exact ⟨-z, hS.neg_mem z hz, by ring⟩
    rw [e]
    exact h.2
  · obtain ⟨h1, o, ρ, h2, h3, h4⟩ := h
    exact ⟨h1.symm, o, ρ, h3, h2, h4⟩

lemma adj_translate {E : Set ℂ → ℂ → ℂ → Prop} (hE : IsNetworkRule E) (v : ℂ) {V : Set ℂ}
    {x y : ℂ} (h : E V x y) : E ((fun z => z - v) '' V) (x - v) (y - v) := by
  have inj : Function.Injective fun z : ℂ => z - v := fun _ _ e => sub_left_inj.1 e
  rcases hE with ⟨S, hS, rfl⟩ | rfl
  · refine ⟨fun e => h.1 (inj e), ?_⟩
    have e : region S (x - v) (y - v) = (fun z => z - v) '' region S x y := by
      rw [region, region, image_image]
      exact image_congr fun z _ => by ring
    rw [e, disjoint_image_iff inj]
    exact h.2
  · obtain ⟨h1, o, ρ, h2, h3, h4⟩ := h
    refine ⟨fun e => h1 (inj e), o - v, ρ, ?_, ?_, ?_⟩
    · rw [dist_sub_right, h2]
    · rw [dist_sub_right, h3]
    · have e : ball (o - v) ρ = (fun z => z - v) '' ball o ρ := by
        ext w
        constructor
        · intro hw
          refine ⟨w + v, ?_, by simp⟩
          rw [mem_ball] at hw ⊢
          rwa [← dist_sub_right (w + v) o v, add_sub_cancel_right]
        · rintro ⟨z, hz, rfl⟩
          rw [mem_ball] at hz ⊢
          rwa [dist_sub_right]
      rw [e, disjoint_image_iff inj]
      exact h4

lemma pathLength_concat : ∀ (l : List ℂ) (x y : ℂ), l.getLast? = some x →
    pathLength (l ++ [y]) = pathLength l + dist x y
  | [], _, _, h => by simp at h
  | [a], x, y, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    simp [pathLength, h]
  | a :: b :: l, x, y, h => by
    have := pathLength_concat (b :: l) x y (by simpa using h)
    simp only [List.cons_append, pathLength] at this ⊢
    rw [this]
    ring

lemma pathLength_reverse : ∀ l : List ℂ, pathLength l.reverse = pathLength l
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by
    have h := pathLength_reverse (b :: l)
    rw [List.reverse_cons, pathLength_concat _ b a (by simp), h]
    simp only [pathLength, dist_comm a b]
    ring

lemma pathLength_append : ∀ (l m : List ℂ) (x : ℂ), l.getLast? = some x →
    pathLength (l ++ m) = pathLength l + pathLength (x :: m)
  | [], _, _, h => by simp at h
  | [a], m, x, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    simp [pathLength, h]
  | a :: b :: l, m, x, h => by
    have := pathLength_append (b :: l) m x (by simpa using h)
    simp only [List.cons_append, pathLength] at this ⊢
    rw [this]
    ring

lemma pathLength_map_sub (v : ℂ) : ∀ l : List ℂ, pathLength (l.map fun z => z - v) = pathLength l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have := pathLength_map_sub v (b :: l)
    simp only [List.map_cons, pathLength, dist_sub_right] at this ⊢
    rw [this]

/-- The route length between the points nearest to two places. -/
noncomputable def T (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (y z : ℂ) : ℝ :=
  routeDist E V (nearest V y) (nearest V z)

variable {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ}

lemma T_nonneg (y z : ℂ) : 0 ≤ T E V y z :=
  Real.sInf_nonneg (by rintro _ ⟨l, -, rfl⟩; exact pathLength_nonneg l)

lemma T_comm (hE : IsNetworkRule E) (y z : ℂ) : T E V y z = T E V z y := by
  have sub : ∀ y z, pathLength '' {l | Connects E V (nearest V y) (nearest V z) l}
      ⊆ pathLength '' {l | Connects E V (nearest V z) (nearest V y) l} := by
    rintro y z _ ⟨l, hl, rfl⟩
    refine ⟨l.reverse, ⟨fun v hv => hl.mem v (List.mem_reverse.1 hv), ?_, ?_, ?_⟩,
      pathLength_reverse l⟩
    · rw [List.isChain_reverse]
      exact hl.chain.imp fun _ _ h => adj_symm hE h
    · rw [List.head?_reverse]
      exact hl.last
    · rw [List.getLast?_reverse]
      exact hl.head
  unfold T routeDist
  rw [Subset.antisymm (sub y z) (sub z y)]

lemma T_translate (hE : IsNetworkRule E) (v y z : ℂ) :
    T E ((fun w => w - v) '' V) (y - v) (z - v) = T E V y z := by
  have sub : ∀ (v : ℂ) (V : Set ℂ) (y z : ℂ),
      pathLength '' {l | Connects E V (nearest V y) (nearest V z) l}
        ⊆ pathLength '' {l | Connects E ((fun w => w - v) '' V)
          (nearest ((fun w => w - v) '' V) (y - v)) (nearest ((fun w => w - v) '' V) (z - v)) l} := by
    rintro v V y z _ ⟨l, hl, rfl⟩
    have near : ∀ y x, x ∈ nearest V y → x - v ∈ nearest ((fun w => w - v) '' V) (y - v) := by
      intro y x hx
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      rw [dist_sub_right, dist_sub_right]
      exact hx.2 w hw
    obtain ⟨s, hs, hsh⟩ := hl.head
    obtain ⟨t, ht, htl⟩ := hl.last
    refine ⟨l.map fun w => w - v, ⟨fun w hw => ?_, ?_, ⟨s - v, near y s hs, ?_⟩,
      ⟨t - v, near z t ht, ?_⟩⟩, pathLength_map_sub v l⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
      exact ⟨u, hl.mem u hu, rfl⟩
    · rw [List.isChain_map]
      exact hl.chain.imp fun _ _ h => adj_translate hE v h
    · rw [List.head?_map, hsh]
      rfl
    · rw [List.getLast?_map, htl]
      rfl
  unfold T routeDist
  congr 1
  refine Subset.antisymm ?_ (sub v V y z)
  have h := sub (-v) ((fun w => w - v) '' V) (y - v) (z - v)
  have e : (fun w => w - -v) '' ((fun w => w - v) '' V) = V := by
    rw [image_image]
    simp
  simp only [e] at h
  simpa only [sub_neg_eq_add, sub_add_cancel] using h

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  [IsProbabilityMeasure P]

lemma measurable_T (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) (y z : ℂ) :
    Measurable fun a => T E (ω a) y z :=
  Meas.measurable_routeDist ⟨h.locallyFinite, h.measurable_count⟩ hE y z

/-- The route length between any two places has two moments, bounded in terms of the distance. -/
lemma moments_T : ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ E, IsNetworkRule E →
      ∀ y z : ℂ, MemLp (fun a => T E (ω a) y z) 2 P ∧
        ∫ a, T E (ω a) y z ∂P ≤ C * max (dist y z) 1 := by
  obtain ⟨K, B, c, hK, hB, hc, hb⟩ := Linear.exists_linear_bound
  have hS : 0 ≤ ∑' n : ℕ, Real.exp (-c) ^ (n + 1) := tsum_nonneg fun n => by positivity
  refine ⟨2 * K + K * B * ∑' n : ℕ, Real.exp (-c) ^ (n + 1), by positivity, ?_⟩
  intro Ω _ P _ ω h E hE y z
  refine Linear.moments_of_tail (measurable_T h hE y z) (fun a => T_nonneg y z) hK hB.le hc
    (le_max_right _ _) fun t ht => ?_
  refine (measure_mono fun a ha => ?_).trans (hb Ω P ω h E hE y z t ht)
  change K * (dist y z + t) < T E (ω a) y z
  refine lt_of_le_of_lt ?_ ha
  exact mul_le_mul_of_nonneg_left (add_le_add_left (le_max_left _ _) _) hK.le

/-- The mean of a route length is the same for all processes. -/
lemma integral_T_eq (h : IsPoissonProcess P ω) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ω' : Ω' → Set ℂ} (h' : IsPoissonProcess P' ω')
    (hE : IsNetworkRule E) (y z : ℂ) :
    ∫ a, T E (ω a) y z ∂P = ∫ a, T E (ω' a) y z ∂P' :=
  Law.integral_eq h h' (F := fun V => T E V.1 y z)
    (Meas.measurable_routeDist Law.randomPoints hE y z)

/-- Stationarity: moving both places does not change the mean. -/
lemma integral_T_translate (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) (v y z : ℂ) :
    ∫ a, T E (ω a) (y + v) (z + v) ∂P = ∫ a, T E (ω a) y z ∂P := by
  rw [integral_T_eq h (Law.translate h v) hE y z]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have := T_translate (V := ω a) hE v (y + v) (z + v)
  rw [add_sub_cancel_right, add_sub_cancel_right] at this
  exact this.symm

/-- Almost surely a place has at most one nearest point. -/
lemma ae_nearest_unique (h : IsPoissonProcess P ω) (y : ℂ) :
    ∀ᵐ a ∂P, (nearest (ω a) y).Subsingleton := by
  set B : Set (Fin 2 → ℂ) := {f | dist y (f 0) = dist y (f 1)} with hB
  have m : MeasurableSet B := measurableSet_eq_fun
    (measurable_const.dist (measurable_pi_apply 0)) (measurable_const.dist (measurable_pi_apply 1))
  have v : volume B = 0 := by
    refine volume_eq_zero_of_sections m (ae_of_all _ fun g => ?_)
    refine measure_mono_null (t := sphere y (dist y (g 0))) (fun d hd => ?_)
      (Measure.addHaar_sphere volume _ _)
    have h' : dist y (g 0) = dist y d := hd
    exact mem_sphere'.2 h'.symm
  filter_upwards [h.ae_tuples_notMem m v] with a ha x hx x' hx'
  by_contra hne
  refine ha ![x, x'] ⟨?_, ?_⟩ (le_antisymm (hx.2 _ hx'.1) (hx'.2 _ hx.1))
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    exacts [hx.1, hx'.1]

/-- Routes can be joined at the point nearest to a place. -/
lemma ae_triangle_sub (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) :
    ∀ᵐ a ∂P, ∀ x y z : ℂ, (nearest (ω a) y).Subsingleton →
      T E (ω a) x z ≤ T E (ω a) x y + T E (ω a) y z := by
  filter_upwards [h.ae_exists_shortest hE, h.ae_nearest] with a ha hn x y z hu
  have ex : ∀ y z : ℂ, ∃ l, Connects E (ω a) (nearest (ω a) y) (nearest (ω a) z) l ∧
      pathLength l = T E (ω a) y z := by
    intro y z
    have := ha ∅ finite_empty (nearest (ω a) y) (nearest (ω a) z) (hn y).2
      (fun w hw => Or.inl hw.1) (fun w hw => Or.inl hw.1) (hn y).1 (hn z).1
    rwa [union_empty] at this
  obtain ⟨l1, h1, e1⟩ := ex x y
  obtain ⟨l2, h2, e2⟩ := ex y z
  obtain ⟨p, hp, hpl⟩ := h1.last
  obtain ⟨q, hq, hql⟩ := h2.head
  obtain ⟨r, rfl⟩ : ∃ r, l2 = q :: r := by
    cases l2 with
    | nil => simp at hql
    | cons b r =>
      simp only [List.head?_cons, Option.some.injEq] at hql
      exact ⟨r, by rw [hql]⟩
  have hpq : p = q := hu hp hq
  subst hpq
  have hl1 : l1 ≠ [] := fun e => by simp [e] at hpl
  have hlast : l1.getLast hl1 = p := by
    rw [List.getLast?_eq_some_getLast hl1] at hpl
    exact Option.some.inj hpl
  have con : Connects E (ω a) (nearest (ω a) x) (nearest (ω a) z) (l1 ++ r) := by
    refine ⟨fun v hv => ?_, ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hv with hv | hv
      exacts [h1.mem v hv, h2.mem v (List.mem_cons_of_mem _ hv)]
    · have c2 := List.isChain_cons.1 h2.chain
      refine List.isChain_append.2 ⟨h1.chain, c2.2, fun u hu' w hw => ?_⟩
      rw [hpl] at hu'
      cases hu'
      exact c2.1 w hw
    · obtain ⟨s, hs, hsh⟩ := h1.head
      exact ⟨s, hs, by rw [List.head?_append_of_ne_nil _ hl1, hsh]⟩
    · obtain ⟨t, ht, htl⟩ := h2.last
      refine ⟨t, ht, ?_⟩
      rcases r with _ | ⟨b, r⟩
      · simp only [List.getLast?_singleton, Option.some.injEq] at htl
        rw [List.append_nil, hpl, htl]
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rwa [List.getLast?_cons_cons] at htl
  have le : T E (ω a) x z ≤ pathLength (l1 ++ r) :=
    csInf_le ⟨0, by rintro _ ⟨l, -, rfl⟩; exact pathLength_nonneg l⟩ ⟨_, con, rfl⟩
  rw [pathLength_append l1 r p hpl, e1, e2] at le
  exact le

lemma ae_triangle_all (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) (y : ℂ) :
    ∀ᵐ a ∂P, ∀ x z : ℂ, T E (ω a) x z ≤ T E (ω a) x y + T E (ω a) y z := by
  filter_upwards [ae_triangle_sub h hE, ae_nearest_unique h y] with a ha hu x z
  exact ha x y z hu

lemma ae_triangle (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) (x y z : ℂ) :
    ∀ᵐ a ∂P, T E (ω a) x z ≤ T E (ω a) x y + T E (ω a) y z :=
  (ae_triangle_all h hE y).mono fun _ ha => ha x z

/-- The mean route length from `0` to `r`. -/
noncomputable def f (P : Measure Ω) (ω : Ω → Set ℂ) (E : Set ℂ → ℂ → ℂ → Prop) (r : ℝ) : ℝ :=
  ∫ a, T E (ω a) 0 (r : ℂ) ∂P

lemma integrable_T (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) (y z : ℂ) :
    Integrable (fun a => T E (ω a) y z) P := by
  obtain ⟨_, _, hm⟩ := moments_T.{u}
  exact (hm Ω P ω h E hE y z).1.integrable one_le_two

lemma f_nonneg (r : ℝ) : 0 ≤ f P ω E r := integral_nonneg fun _ => T_nonneg _ _

lemma f_add_le (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) (r s : ℝ) :
    f P ω E (r + s) ≤ f P ω E r + f P ω E s := by
  have i := integrable_T h hE
  have h1 : f P ω E (r + s) ≤ f P ω E r + ∫ a, T E (ω a) (r : ℂ) ((r + s : ℝ) : ℂ) ∂P := by
    rw [f, f, ← integral_add (i _ _) (i _ _)]
    exact integral_mono_ae (i _ _) ((i _ _).add (i _ _)) (ae_triangle h hE 0 r _)
  have h2 : ∫ a, T E (ω a) (r : ℂ) ((r + s : ℝ) : ℂ) ∂P = f P ω E s := by
    have := integral_T_translate h hE (r : ℂ) 0 (s : ℂ)
    rw [zero_add] at this
    rw [f, ← this]
    push_cast
    rw [add_comm (s : ℂ)]
  rwa [h2] at h1

/-- The mean route length grows at a rate, and never falls below it. -/
lemma exists_rate (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) :
    ∃ μ : ℝ, Tendsto (fun r => f P ω E r / r) atTop (𝓝 μ) ∧ ∀ r : ℝ, 0 < r → μ * r ≤ f P ω E r := by
  have sub : ∀ s : ℝ, Subadditive fun n : ℕ => f P ω E (n * s) := by
    intro s m n
    have e : ((m + n : ℕ) : ℝ) * s = m * s + n * s := by push_cast; ring
    dsimp only
    rw [e]
    exact f_add_le h hE _ _
  have bdd : ∀ s : ℝ, BddBelow (range fun n : ℕ => f P ω E (n * s) / n) := fun s =>
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (f_nonneg _) (Nat.cast_nonneg _)⟩
  have sub1 : Subadditive fun n : ℕ => f P ω E n := by simpa only [mul_one] using sub 1
  have bdd1 : BddBelow (range fun n : ℕ => f P ω E n / n) := by simpa only [mul_one] using bdd 1
  set μ := sub1.lim with hμ
  have hn : Tendsto (fun n : ℕ => f P ω E n / n) atTop (𝓝 μ) := sub1.tendsto_lim bdd1
  -- between integers
  obtain ⟨C, hC, hm⟩ := moments_T.{u}
  have small : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → f P ω E s ≤ C := by
    intro s hs0 hs1
    have := (hm Ω P ω h E hE 0 (s : ℂ)).2
    rwa [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hs0, max_eq_right hs1,
      mul_one] at this
  have close : ∀ r : ℝ, 0 ≤ r → |f P ω E r - f P ω E (⌊r⌋₊ : ℝ)| ≤ C := by
    intro r hr
    set n : ℝ := (⌊r⌋₊ : ℝ) with hnr
    have h0 : n ≤ r := Nat.floor_le hr
    have h1 : r - n ≤ 1 := by linarith [Nat.lt_floor_add_one r]
    have hs := small (r - n) (by linarith) h1
    have up := f_add_le h hE n (r - n)
    rw [add_sub_cancel] at up
    have down : f P ω E n ≤ f P ω E r + f P ω E (r - n) := by
      have i := integrable_T h hE
      have tri : f P ω E n ≤ f P ω E r + ∫ a, T E (ω a) (r : ℂ) (n : ℂ) ∂P := by
        rw [f, f, ← integral_add (i _ _) (i _ _)]
        exact integral_mono_ae (i _ _) ((i _ _).add (i _ _)) (ae_triangle h hE 0 r _)
      have e : ∫ a, T E (ω a) (r : ℂ) (n : ℂ) ∂P = f P ω E (r - n) := by
        have := integral_T_translate h hE (n : ℂ) ((r - n : ℝ) : ℂ) 0
        rw [zero_add] at this
        have e' : ((r - n : ℝ) : ℂ) + (n : ℂ) = (r : ℂ) := by push_cast; ring
        rw [e'] at this
        rw [this, f]
        exact integral_congr_ae (ae_of_all _ fun a => T_comm hE _ _)
      rwa [e] at tri
    rw [abs_le]
    constructor <;> linarith
  have lim : Tendsto (fun r => f P ω E r / r) atTop (𝓝 μ) := by
    have h1 : Tendsto (fun r : ℝ => f P ω E (⌊r⌋₊ : ℝ) / (⌊r⌋₊ : ℝ)) atTop (𝓝 μ) :=
      hn.comp tendsto_nat_floor_atTop
    have h2 := h1.mul (tendsto_nat_floor_div_atTop (R := ℝ))
    rw [mul_one] at h2
    have h3 : Tendsto (fun r : ℝ => (f P ω E r - f P ω E (⌊r⌋₊ : ℝ)) / r) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r => C / r) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [norm_div, Real.norm_of_nonneg hr.le, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (close r hr.le) hr.le
    have := h2.add h3
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hfl : (0 : ℝ) < (⌊r⌋₊ : ℝ) := by
      have : 0 < ⌊r⌋₊ := Nat.floor_pos.2 hr
      exact_mod_cast this
    have hr0 : r ≠ 0 := by positivity
    have hfl0 := hfl.ne'
    field_simp
    ring
  refine ⟨μ, lim, fun r hr => ?_⟩
  have along : Tendsto (fun n : ℕ => f P ω E (n * r) / n) atTop (𝓝 (μ * r)) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * r) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hr
    have h2 := (lim.comp h1).mul_const r
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have : (n : ℝ) ≠ 0 := by positivity
    have := hr.ne'
    simp only [Function.comp_apply]
    field_simp
  have e : (sub r).lim = μ * r := tendsto_nhds_unique ((sub r).tendsto_lim (bdd r)) along
  have := (sub r).lim_le_div (bdd r) one_ne_zero
  rw [e] at this
  simpa using this

end Rate
end ProximityRoutesKPZ
