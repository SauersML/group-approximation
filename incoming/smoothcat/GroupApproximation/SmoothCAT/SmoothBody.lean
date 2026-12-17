import GroupApproximation.SmoothCAT.SmoothShift
import GroupApproximation.SmoothCAT.SmoothStatement

/-!
# The closed 4-manifold has a smooth structure

PART A4 (`bodyOfFan`). Let a fan in a space `E` of dimension 6 be given by its coordinate functions `t u` and the
function `lam` (`IsFan`). Then `body K X` is homeomorphic to the set of all `(p, u)` in `E × (W → ℝ)` with

  `lam p = 0`,  `∑ v, t v p = 1`,  `|u i| + t i p = 1` for all `i` in `W`

(`IsFan.nonempty_homeomorph`). For these equations there are two Lipschitz fields of directions:

* `fanField₁` changes `lam` with speed one. Near the ray `v` it is the vector `y v`.
* `fanField₂` leaves `lam` alone and changes the other equations as prescribed. It moves along the rays `w u`,
  and along the coordinates `u i` where `t i p` is small.

So `exists_smooth_structure_of_shifts` applies. The number of equations is `2 + |W|`, in dimension `6 + |W|`.
-/

open Filter Set Topology
open scoped Manifold ContDiff NNReal

namespace SmoothCAT

set_option linter.unusedSectionVars false

/-! ### Smooth structures and homeomorphisms -/

/-- A space homeomorphic to a smooth manifold has a smooth structure. -/
theorem HasSmoothStructure.of_homeomorph {n : ℕ} {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    (h : HasSmoothStructure n Q) (g : P ≃ₜ Q) : HasSmoothStructure n P := by
  obtain ⟨cQ, mQ⟩ := h
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) P :=
    { atlas := {e | ∃ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Q, e = g.toOpenPartialHomeomorph.trans c}
      chartAt := fun x => g.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin n)) (g x))
      mem_chart_source := fun x => by
        change x ∈ (g.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin n)) (g x))).source
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_univ x, mem_chart_source (EuclideanSpace ℝ (Fin n)) (g x)⟩
      chart_mem_atlas := fun x =>
        ⟨chartAt (EuclideanSpace ℝ (Fin n)) (g x), chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (g x), rfl⟩ }
  refine ⟨cs, isManifold_of_contDiffOn (𝓡 n) ∞ P ?_⟩
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  have k : ContDiffOn ℝ ∞ ((𝓡 n) ∘ (c.symm ≫ₕ c') ∘ (𝓡 n).symm)
      ((𝓡 n).symm ⁻¹' (c.symm ≫ₕ c').source ∩ range (𝓡 n)) :=
    (mem_groupoid_of_pregroupoid.1 ((contDiffGroupoid ∞ (𝓡 n)).compatible hc hc')).1
  refine ContDiffOn.congr (k.mono fun z hz => ⟨?_, hz.2⟩) fun z _ => ?_
  · have h := hz.1
    rw [mem_preimage, OpenPartialHomeomorph.trans_source] at h ⊢
    have h1 : (𝓡 n).symm z ∈ (g.toOpenPartialHomeomorph.trans c).target := h.1
    have h2 : (g.toOpenPartialHomeomorph.trans c).symm ((𝓡 n).symm z) ∈
        (g.toOpenPartialHomeomorph.trans c').source := h.2
    rw [OpenPartialHomeomorph.trans_target] at h1
    rw [OpenPartialHomeomorph.trans_source] at h2
    have h3 : g (g.symm (c.symm ((𝓡 n).symm z))) ∈ c'.source := h2.2
    rw [g.apply_symm_apply] at h3
    exact ⟨h1.1, h3⟩
  · change c' (g (g.symm (c.symm ((𝓡 n).symm z)))) = c' (c.symm ((𝓡 n).symm z))
    rw [g.apply_symm_apply]

/-! ### Lipschitz functions -/

theorem lip_family {ι P Q : Type*} [Fintype ι] [PseudoEMetricSpace P] [PseudoEMetricSpace Q] {f : ι → P → Q}
    (h : ∀ i, ∃ K, LipschitzWith K (f i)) : ∃ K, ∀ i, LipschitzWith K (f i) := by
  choose K hK using h
  exact ⟨Finset.univ.sup K, fun i => (hK i).weaken (Finset.le_sup (Finset.mem_univ i))⟩

theorem lip_pi {ι P : Type*} [Fintype ι] [PseudoEMetricSpace P] {f : ι → P → ℝ}
    (h : ∀ i, ∃ K, LipschitzWith K (f i)) : ∃ K, LipschitzWith K fun x i => f i x := by
  obtain ⟨K, hK⟩ := lip_family h
  exact ⟨K, fun x y => edist_pi_le_iff.2 fun i => hK i x y⟩

theorem lip_sum {ι P Q : Type*} [Fintype ι] [PseudoEMetricSpace P] [NormedAddCommGroup Q] {f : ι → P → Q}
    (h : ∀ i, ∃ K, LipschitzWith K (f i)) : ∃ K, LipschitzWith K fun x => ∑ i, f i x := by
  classical
  have key : ∀ S : Finset ι, ∃ K, LipschitzWith K fun x => ∑ i ∈ S, f i x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨0, LipschitzWith.const 0⟩
    | insert a S ha ih =>
      obtain ⟨K, hK⟩ := h a
      obtain ⟨K', hK'⟩ := ih
      simp only [Finset.sum_insert ha]
      exact ⟨K + K', hK.add hK'⟩
  exact key Finset.univ

theorem lip_sum_smul {ι P Q : Type*} [Fintype ι] [PseudoEMetricSpace P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : ι → P → ℝ} (L : ι → Q) (h : ∀ i, ∃ K, LipschitzWith K (f i)) :
    ∃ K, LipschitzWith K fun x => ∑ i, f i x • L i := by
  refine lip_sum (f := fun i x => f i x • L i) fun i => ?_
  obtain ⟨K, hK⟩ := h i
  exact ⟨_, (ContinuousLinearMap.toSpanSingleton ℝ (L i)).lipschitz.comp hK⟩

theorem norm_sum_smul_le {ι Q : Type*} [Fintype ι] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : ι → ℝ}
    (h : ∀ i, |f i| ≤ 1) (L : ι → Q) : ‖∑ i, f i • L i‖ ≤ ∑ i, ‖L i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (h i)

theorem lip_const_mul (c : ℝ) : ∃ K, LipschitzWith K fun r : ℝ => c * r := by
  refine ⟨‖c‖₊, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  have e : dist (c * a) (c * b) = ‖c‖ * dist a b := by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, Real.norm_eq_abs]
  exact e.le

/-- A quotient `f / D` with `|f| ≤ D` and `D` not small is Lipschitz. -/
theorem lip_div {P : Type*} [PseudoMetricSpace P] {f D : P → ℝ} (hf : ∃ K, LipschitzWith K f)
    (hD : ∃ K, LipschitzWith K D) (h1 : ∀ x, 1 / 4 ≤ D x) (h2 : ∀ x, |f x| ≤ D x) :
    ∃ K, LipschitzWith K fun x => f x / D x := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨K', hK'⟩ := hD
  refine ⟨4 * (K + K'), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have a1 := hK.dist_le_mul x y
  have a2 := hK'.dist_le_mul x y
  have px : 0 < D x := by linarith [h1 x]
  have py : 0 < D y := by linarith [h1 y]
  change dist (f x / D x) (f y / D y) ≤ _
  rw [Real.dist_eq] at a1 a2 ⊢
  have e : f x * D y - D x * f y = (f x - f y) * D y - f y * (D x - D y) := by ring
  rw [div_sub_div _ _ px.ne' py.ne', e, abs_div, abs_of_pos (mul_pos px py), div_le_iff₀ (mul_pos px py)]
  have b1 := norm_sub_le ((f x - f y) * D y) (f y * (D x - D y))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos py] at b1
  have b2 := mul_le_mul_of_nonneg_right a1 py.le
  have b3 := mul_le_mul (h2 y) a2 (abs_nonneg _) py.le
  have b4 : 0 ≤ ((K : ℝ) + K') * dist x y * D y :=
    mul_nonneg (mul_nonneg (add_nonneg K.coe_nonneg K'.coe_nonneg) dist_nonneg) py.le
  have b5 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * D x by linarith [h1 x]) b4
  push_cast
  linarith

/-! ### Cut-off functions -/

/-- It is `1` up to `1 / 2` and `0` from `3 / 4` on. -/
noncomputable def fanRamp (r : ℝ) : ℝ := max 0 (min 1 (3 - 4 * r))

theorem fanRamp_mem (r : ℝ) : 0 ≤ fanRamp r ∧ fanRamp r ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem fanRamp_eq_zero {r : ℝ} (h : 3 / 4 ≤ r) : fanRamp r = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem lt_of_fanRamp_ne {r : ℝ} (h : fanRamp r ≠ 1) : 1 / 2 < r := by
  by_contra k
  have k' := not_lt.1 k
  apply h
  unfold fanRamp
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem lip_fanRamp : ∃ K, LipschitzWith K fanRamp := by
  obtain ⟨K, hK⟩ := lip_const_mul 4
  exact ⟨_, (((LipschitzWith.const (α := ℝ) (3 : ℝ)).sub hK).const_min 1).const_max 0⟩

/-- The sign of `r` times `s`, if `r` is not small against `s`. -/
noncomputable def fanEdge (s r : ℝ) : ℝ := max (-s) (min s (16 * r))

theorem abs_fanEdge_le {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (r : ℝ) : |fanEdge s r| ≤ 1 :=
  abs_le.2 ⟨(neg_le_neg s1).trans (le_max_left _ _), max_le (by linarith) ((min_le_left _ _).trans s1)⟩

/-- Moving `u` by `fanEdge s r * c`, with `r` near `u`, changes `|u|` by `s * c`. -/
theorem abs_add_fanEdge {s r u c : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (h : s = 0 ∨ 1 / 8 ≤ |r|)
    (hc : |u - r| + |c| < 1 / 8) : |u + fanEdge s r * c| = |u| + s * c := by
  rcases h with h | h
  · have e : fanEdge s r = 0 := by
      unfold fanEdge
      rw [h, neg_zero]
      exact max_eq_left (min_le_left _ _)
    rw [e, h, zero_mul, add_zero, add_zero]
  · have hs : |s * c| ≤ |c| := by
      rw [abs_mul, abs_of_nonneg s0]
      exact mul_le_of_le_one_left (abs_nonneg c) s1
    have c0 := abs_nonneg c
    have n1 := neg_abs_le (s * c)
    rcases le_abs.1 h with k | k
    · have e : fanEdge s r = s := by
        unfold fanEdge
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      have hu : |c| < u := by linarith [neg_abs_le (u - r)]
      have p : 0 < u + s * c := by linarith
      rw [e, abs_of_pos p, abs_of_pos (by linarith : 0 < u)]
    · have e : fanEdge s r = -s := by
        unfold fanEdge
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      have hu : |c| < -u := by linarith [le_abs_self (u - r)]
      have p : u + -s * c < 0 := by linarith
      rw [e, abs_of_neg p, abs_of_neg (by linarith : u < 0)]
      ring

theorem lip_fanEdge {P : Type*} [PseudoEMetricSpace P] {s r : P → ℝ} (hs : ∃ K, LipschitzWith K s)
    (hr : ∃ K, LipschitzWith K r) : ∃ K, LipschitzWith K fun x => fanEdge (s x) (r x) := by
  obtain ⟨K, hK⟩ := hs
  obtain ⟨K', hK'⟩ := hr
  obtain ⟨L, hL⟩ := lip_const_mul 16
  exact ⟨_, hK.neg.max (hK.min (hL.comp hK'))⟩

theorem exists_pos_of_sum {ι : Type*} [Fintype ι] {f : ι → ℝ} (h : 0 < ∑ i, f i) : ∃ i, 0 < f i := by
  by_contra n
  exact absurd h (not_lt.2 (Finset.sum_nonpos fun i _ => not_lt.1 fun k => n ⟨i, k⟩))

variable {V W E : Type*} [Fintype V] [Fintype W] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Moves in a fan -/

section Moves

variable {K : Cx V} {X : V → Cx W} {t : V ⊕ W → E → ℝ} {lam : E → ℝ} {w : V ⊕ W → E} {y : V → E}

/-- `IsFan.shift`, also for a move of length `0`. -/
theorem IsFan.shift_one (h : IsFan K X t lam w y) (a : V ⊕ W) (q : E) (r : ℝ)
    (hr : r ≠ 0 → 0 < t a q ∧ 0 < t a q + r) :
    lam (q + r • w a) = lam q ∧ t a (q + r • w a) = t a q + r ∧
      ∀ u, u ≠ a → t u (q + r • w a) = t u q := by
  by_cases r0 : r = 0
  · have e : q + r • w a = q := by rw [r0, zero_smul, add_zero]
    rw [e, r0, add_zero]
    exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · exact h.shift a q r (hr r0).1 (hr r0).2

/-- A move along several rays at once changes exactly the coordinates at these rays. -/
theorem IsFan.shift_sum (h : IsFan K X t lam w y) (p : E) (r : V ⊕ W → ℝ)
    (hr : ∀ u, r u ≠ 0 → 0 < t u p ∧ 0 < t u p + r u) :
    lam (p + ∑ u, r u • w u) = lam p ∧ ∀ u, t u (p + ∑ u', r u' • w u') = t u p + r u := by
  classical
  have key : ∀ S : Finset (V ⊕ W), lam (p + ∑ u ∈ S, r u • w u) = lam p ∧
      (∀ u ∈ S, t u (p + ∑ u' ∈ S, r u' • w u') = t u p + r u) ∧
        ∀ u, u ∉ S → t u (p + ∑ u' ∈ S, r u' • w u') = t u p := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, add_zero]
      exact ⟨rfl, fun u hu => absurd hu (Finset.notMem_empty u), fun _ _ => rfl⟩
    | insert a S ha ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have e : p + ∑ u ∈ insert a S, r u • w u = p + ∑ u ∈ S, r u • w u + r a • w a := by
        rw [Finset.sum_insert ha]
        abel
      obtain ⟨s1, s2, s3⟩ := h.shift_one a (p + ∑ u ∈ S, r u • w u) (r a) fun k => by
        rw [i3 a ha]
        exact hr a k
      rw [e]
      refine ⟨s1.trans i1, fun u hu => ?_, fun u hu => ?_⟩
      · rcases Finset.mem_insert.1 hu with k | k
        · rw [k, s2, i3 a ha]
        · have ne : u ≠ a := fun e' => ha (e' ▸ k)
          rw [s3 u ne, i2 u k]
      · have ne : u ≠ a := fun e' => hu (Finset.mem_insert.2 (Or.inl e'))
        rw [s3 u ne, i3 u fun k => hu (Finset.mem_insert_of_mem k)]
  obtain ⟨k1, k2, -⟩ := key Finset.univ
  exact ⟨k1, fun u => k2 u (Finset.mem_univ u)⟩

/-- A short move along several vectors `y v` at once changes `lam` by the sum of the lengths. -/
theorem IsFan.cross_sum (h : IsFan K X t lam w y) {C : ℝ≥0} (hC : ∀ u, LipschitzWith C (t u)) (p : E)
    (r : V → ℝ) (hr : ∀ v, r v ≠ 0 → (C : ℝ) * ∑ v', ‖r v' • y v'‖ < t (Sum.inl v) p) :
    lam (p + ∑ v, r v • y v) = lam p + ∑ v, r v := by
  classical
  have pos : ∀ (S : Finset V) (v : V), r v ≠ 0 → 0 < t (Sum.inl v) (p + ∑ v' ∈ S, r v' • y v') := by
    intro S v hv
    have k := (hC (Sum.inl v)).dist_le_mul (p + ∑ v' ∈ S, r v' • y v') p
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at k
    have k2 : ‖∑ v' ∈ S, r v' • y v'‖ ≤ ∑ v', ‖r v' • y v'‖ :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => norm_nonneg _)
    have k3 := mul_le_mul_of_nonneg_left k2 C.coe_nonneg
    have k4 := neg_abs_le (t (Sum.inl v) (p + ∑ v' ∈ S, r v' • y v') - t (Sum.inl v) p)
    linarith [hr v hv]
  have key : ∀ S : Finset V, lam (p + ∑ v ∈ S, r v • y v) = lam p + ∑ v ∈ S, r v := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : p + ∑ v ∈ insert a S, r v • y v = p + ∑ v ∈ S, r v • y v + r a • y a := by
        rw [Finset.sum_insert ha]
        abel
      by_cases ra : r a = 0
      · have e0 : r a • y a = 0 := by rw [ra, zero_smul]
        rw [e, e0, add_zero, ih, Finset.sum_insert ha, ra, zero_add]
      · have k := h.cross a (p + ∑ v ∈ S, r v • y v) (r a) (pos S a ra) (by
          rw [← e]
          exact pos (insert a S) a ra)
        rw [e, k, ih, Finset.sum_insert ha]
        ring
  exact key Finset.univ

end Moves

/-! ### The equations and the two fields -/

/-- All equations but `lam p = 0`. -/
noncomputable def fanEqs (t : V ⊕ W → E → ℝ) (x : E × (W → ℝ)) : ℝ × (W → ℝ) :=
  ((∑ v, t (Sum.inl v) x.1) - 1, fun i => |x.2 i| + t (Sum.inr i) x.1 - 1)

/-- A coordinate `t v p` counts only if it is larger than this number. -/
noncomputable def fanThr (V : Type*) [Fintype V] : ℝ := 1 / (8 * ((Fintype.card V : ℝ) + 1))

theorem fanThr_pos (V : Type*) [Fintype V] : 0 < fanThr V := by
  unfold fanThr
  positivity

theorem fanThr_le (V : Type*) [Fintype V] : fanThr V ≤ 1 / 8 := by
  have n0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  unfold fanThr
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem card_mul_fanThr_le (V : Type*) [Fintype V] : (Fintype.card V : ℝ) * fanThr V ≤ 1 / 8 := by
  have n0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  unfold fanThr
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith

/-- The part of `t v p` above `fanThr V`. -/
noncomputable def fanBump (t : V ⊕ W → E → ℝ) (v : V) (p : E) : ℝ := max (t (Sum.inl v) p - fanThr V) 0

noncomputable def fanDen (t : V ⊕ W → E → ℝ) (p : E) : ℝ := max (1 / 4) (∑ v, fanBump t v p)

/-- The weight at the ray `u`: for `u` in `V` a partition of unity, for `u` in `W` a function of `t u p`. -/
noncomputable def fanWeight (t : V ⊕ W → E → ℝ) : V ⊕ W → E → ℝ :=
  Sum.elim (fun v p => fanBump t v p / fanDen t p) fun i p => 1 - fanRamp (t (Sum.inr i) p)

section Weights

variable (t : V ⊕ W → E → ℝ)

theorem fanBump_nonneg (v : V) (p : E) : 0 ≤ fanBump t v p := le_max_right _ _

theorem fanDen_pos (p : E) : 0 < fanDen t p :=
  lt_of_lt_of_le (by norm_num) (le_max_left (1 / 4 : ℝ) (∑ v, fanBump t v p))

theorem fanBump_le_den (v : V) (p : E) : fanBump t v p ≤ fanDen t p :=
  (Finset.single_le_sum (f := fun v => fanBump t v p) (fun v _ => fanBump_nonneg t v p)
    (Finset.mem_univ v)).trans (le_max_right _ _)

theorem fanWeight_mem (u : V ⊕ W) (p : E) : 0 ≤ fanWeight t u p ∧ fanWeight t u p ≤ 1 := by
  rcases u with v | i
  · change 0 ≤ fanBump t v p / fanDen t p ∧ fanBump t v p / fanDen t p ≤ 1
    exact ⟨div_nonneg (fanBump_nonneg t v p) (fanDen_pos t p).le,
      (div_le_one (fanDen_pos t p)).2 (fanBump_le_den t v p)⟩
  · have k := fanRamp_mem (t (Sum.inr i) p)
    change 0 ≤ 1 - fanRamp (t (Sum.inr i) p) ∧ 1 - fanRamp (t (Sum.inr i) p) ≤ 1
    exact ⟨sub_nonneg.2 k.2, sub_le_self _ k.1⟩

theorem abs_fanWeight_le (u : V ⊕ W) (p : E) : |fanWeight t u p| ≤ 1 := by
  rw [abs_of_nonneg (fanWeight_mem t u p).1]
  exact (fanWeight_mem t u p).2

theorem lt_of_fanWeight_ne {u : V ⊕ W} {p : E} (h : fanWeight t u p ≠ 0) : fanThr V < t u p := by
  rcases u with v | i
  · by_contra k
    have e : fanBump t v p = 0 := max_eq_right (by linarith [not_lt.1 k])
    apply h
    change fanBump t v p / fanDen t p = 0
    rw [e, zero_div]
  · have k : 1 / 2 < t (Sum.inr i) p := lt_of_fanRamp_ne fun e => h (by
      change 1 - fanRamp (t (Sum.inr i) p) = 0
      rw [e, sub_self])
    linarith [fanThr_le V]

theorem sum_fanWeight {p : E} (h : 1 / 2 < ∑ v, t (Sum.inl v) p) : ∑ v, fanWeight t (Sum.inl v) p = 1 := by
  have k : (∑ v, t (Sum.inl v) p) - Fintype.card V * fanThr V ≤ ∑ v, fanBump t v p := by
    calc (∑ v, t (Sum.inl v) p) - Fintype.card V * fanThr V
        = ∑ v, (t (Sum.inl v) p - fanThr V) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ v, fanBump t v p := Finset.sum_le_sum fun _ _ => le_max_left _ _
  have c := card_mul_fanThr_le V
  have e : fanDen t p = ∑ v, fanBump t v p := max_eq_right (by linarith)
  change ∑ v, fanBump t v p / fanDen t p = 1
  rw [← Finset.sum_div, e]
  exact div_self (by linarith : 0 < ∑ v, fanBump t v p).ne'

variable {t}

theorem lip_fanWeight (ht : ∀ u, ∃ K, LipschitzWith K (t u)) (u : V ⊕ W) :
    ∃ K, LipschitzWith K (fanWeight t u) := by
  have hb : ∀ v, ∃ K, LipschitzWith K (fanBump t v) := fun v => by
    obtain ⟨K, hK⟩ := ht (Sum.inl v)
    exact ⟨_, (hK.sub (LipschitzWith.const (fanThr V))).max_const 0⟩
  rcases u with v | i
  · obtain ⟨K, hK⟩ := lip_sum hb
    change ∃ K, LipschitzWith K fun p => fanBump t v p / fanDen t p
    refine lip_div (f := fanBump t v) (D := fanDen t) (hb v) ⟨K, hK.const_max (1 / 4)⟩
      (fun _ => le_max_left _ _) fun p => ?_
    rw [abs_of_nonneg (fanBump_nonneg t v p)]
    exact fanBump_le_den t v p
  · obtain ⟨K, hK⟩ := ht (Sum.inr i)
    obtain ⟨L, hL⟩ := lip_fanRamp
    change ∃ K, LipschitzWith K fun p => 1 - fanRamp (t (Sum.inr i) p)
    exact ⟨_, (LipschitzWith.const (α := E) (1 : ℝ)).sub (hL.comp hK)⟩

end Weights

/-- The coordinate of `(m, c)` that moves along the ray `u`: `m` for `u` in `V`, and `c i` for `i` in `W`. -/
noncomputable def fanCo : V ⊕ W → ℝ × (W → ℝ) →L[ℝ] ℝ :=
  Sum.elim (fun _ => ContinuousLinearMap.fst ℝ ℝ (W → ℝ)) fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W => ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ (W → ℝ))

theorem abs_fanCo_le (u : V ⊕ W) (q : ℝ × (W → ℝ)) : |fanCo u q| ≤ ‖q‖ := by
  rcases u with _ | i
  · change |q.1| ≤ ‖q‖
    exact norm_fst_le q
  · change |q.2 i| ≤ ‖q‖
    exact (norm_le_pi_norm q.2 i).trans (norm_snd_le q)

/-- The field for the equation `lam p = 0`. -/
noncomputable def fanField₁ (t : V ⊕ W → E → ℝ) (y : V → E) (x : E × (W → ℝ)) : ℝ →L[ℝ] E × (W → ℝ) :=
  ∑ v, fanWeight t (Sum.inl v) x.1 • (ContinuousLinearMap.id ℝ ℝ).smulRight ((y v, 0) : E × (W → ℝ))

/-- The field for the other equations. -/
noncomputable def fanField₂ [DecidableEq W] (t : V ⊕ W → E → ℝ) (w : V ⊕ W → E) (x : E × (W → ℝ)) :
    ℝ × (W → ℝ) →L[ℝ] E × (W → ℝ) :=
  (∑ u, fanWeight t u x.1 • (fanCo u).smulRight ((w u, 0) : E × (W → ℝ))) +
    ∑ i, fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i) •
      (fanCo (Sum.inr i : V ⊕ W)).smulRight ((0, Pi.single i 1) : E × (W → ℝ))

section Fields

variable {t : V ⊕ W → E → ℝ}

theorem lip_fanEqs (ht : ∀ u, ∃ K, LipschitzWith K (t u)) : ∃ K, LipschitzWith K (fanEqs t) := by
  have c1 : ∀ v, ∃ K, LipschitzWith K fun x : E × (W → ℝ) => t (Sum.inl v) x.1 := fun v => by
    obtain ⟨K, hK⟩ := ht (Sum.inl v)
    exact ⟨_, hK.comp LipschitzWith.prod_fst⟩
  have c2 : ∀ i, ∃ K, LipschitzWith K fun x : E × (W → ℝ) => |x.2 i| + t (Sum.inr i) x.1 - 1 := fun i => by
    obtain ⟨K, hK⟩ := ht (Sum.inr i)
    have a : LipschitzWith 1 fun r : ℝ => |r| := lipschitzWith_one_norm
    have b : LipschitzWith (1 * 1) fun x : E × (W → ℝ) => x.2 i :=
      (LipschitzWith.eval (α := fun _ : W => ℝ) i).comp LipschitzWith.prod_snd
    exact ⟨_, ((a.comp b).add (hK.comp LipschitzWith.prod_fst)).sub (LipschitzWith.const 1)⟩
  obtain ⟨K₁, h₁⟩ := lip_sum c1
  obtain ⟨K₂, h₂⟩ := lip_pi c2
  exact ⟨_, (h₁.sub (LipschitzWith.const 1)).prodMk h₂⟩

theorem lip_fanField₁ (ht : ∀ u, ∃ K, LipschitzWith K (t u)) (y : V → E) :
    ∃ K, LipschitzWith K (fanField₁ t y : E × (W → ℝ) → ℝ →L[ℝ] E × (W → ℝ)) := by
  refine lip_sum_smul (f := fun v (x : E × (W → ℝ)) => fanWeight t (Sum.inl v) x.1)
    (fun v => (ContinuousLinearMap.id ℝ ℝ).smulRight ((y v, 0) : E × (W → ℝ))) fun v => ?_
  obtain ⟨K, hK⟩ := lip_fanWeight ht (Sum.inl v)
  exact ⟨_, hK.comp LipschitzWith.prod_fst⟩

theorem lip_fanField₂ [DecidableEq W] (ht : ∀ u, ∃ K, LipschitzWith K (t u)) (w : V ⊕ W → E) :
    ∃ K, LipschitzWith K (fanField₂ t w) := by
  have h1 := lip_sum_smul (f := fun u (x : E × (W → ℝ)) => fanWeight t u x.1)
    (fun u => (fanCo u).smulRight ((w u, 0) : E × (W → ℝ))) fun u => by
      obtain ⟨K, hK⟩ := lip_fanWeight ht u
      exact ⟨_, hK.comp LipschitzWith.prod_fst⟩
  have h2 := lip_sum_smul
    (f := fun i (x : E × (W → ℝ)) => fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i))
    (fun i => (fanCo (Sum.inr i : V ⊕ W)).smulRight ((0, Pi.single i 1) : E × (W → ℝ))) fun i => by
      obtain ⟨K, hK⟩ := ht (Sum.inr i)
      obtain ⟨L, hL⟩ := lip_fanRamp
      exact lip_fanEdge ⟨_, hL.comp (hK.comp LipschitzWith.prod_fst)⟩
        ⟨_, (LipschitzWith.eval (α := fun _ : W => ℝ) i).comp LipschitzWith.prod_snd⟩
  obtain ⟨K₁, h1⟩ := h1
  obtain ⟨K₂, h2⟩ := h2
  exact ⟨K₁ + K₂, h1.add h2⟩

theorem exists_fanField₁_le (t : V ⊕ W → E → ℝ) (y : V → E) :
    ∃ B, ∀ x : E × (W → ℝ), ‖fanField₁ t y x‖ ≤ B :=
  ⟨∑ v, ‖(ContinuousLinearMap.id ℝ ℝ).smulRight ((y v, 0) : E × (W → ℝ))‖, fun x =>
    norm_sum_smul_le (f := fun v => fanWeight t (Sum.inl v) x.1)
      (fun v => abs_fanWeight_le t (Sum.inl v) x.1) _⟩

theorem exists_fanField₂_le [DecidableEq W] (t : V ⊕ W → E → ℝ) (w : V ⊕ W → E) :
    ∃ B, ∀ x : E × (W → ℝ), ‖fanField₂ t w x‖ ≤ B := by
  refine ⟨(∑ u, ‖(fanCo u).smulRight ((w u, 0) : E × (W → ℝ))‖) +
    ∑ i, ‖(fanCo (Sum.inr i : V ⊕ W)).smulRight ((0, Pi.single i 1) : E × (W → ℝ))‖, fun x => ?_⟩
  unfold fanField₂
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_sum_smul_le (f := fun u => fanWeight t u x.1) (fun u => abs_fanWeight_le t u x.1) _
  · refine norm_sum_smul_le (f := fun i => fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i)) (fun i => ?_) _
    have k := fanRamp_mem (t (Sum.inr i) x.1)
    exact abs_fanEdge_le k.1 k.2 _

/-! ### The fields as formulas -/

theorem sum_smulRight_apply {ι F Q : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (f : ι → ℝ) (l : ι → F →L[ℝ] ℝ) (L : ι → Q) (q : F) :
    (∑ i, f i • (l i).smulRight (L i)) q = ∑ i, (f i * l i q) • L i := by
  rw [sum_apply]
  exact Finset.sum_congr rfl fun i _ => smul_smul (f i) (l i q) (L i)

theorem sum_smul_left {ι : Type*} [Fintype ι] (c : ι → ℝ) (L : ι → E) :
    ∑ i, c i • ((L i, 0) : E × (W → ℝ)) = (∑ i, c i • L i, 0) := by
  refine Prod.ext ?_ ?_
  · exact Prod.fst_sum.trans (Finset.sum_congr rfl fun _ _ => rfl)
  · exact Prod.snd_sum.trans (Finset.sum_eq_zero fun i _ => (smul_zero (c i) : c i • (0 : W → ℝ) = 0))

theorem sum_smul_single [DecidableEq W] (c : W → ℝ) :
    ∑ i, c i • ((0, Pi.single i 1) : E × (W → ℝ)) = (0, c) := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · exact Prod.fst_sum.trans (Finset.sum_eq_zero fun i _ => (smul_zero (c i) : c i • (0 : E) = 0))
  · rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · change c j * (Pi.single j 1 : W → ℝ) j = c j
      rw [Pi.single_eq_same, mul_one]
    · intro i _ hi
      change c i * (Pi.single i 1 : W → ℝ) j = 0
      rw [Pi.single_eq_of_ne hi.symm, mul_zero]
    · exact fun k => absurd (Finset.mem_univ j) k

theorem fanField₁_apply (y : V → E) (x : E × (W → ℝ)) (a : ℝ) :
    fanField₁ t y x a = (∑ v, (fanWeight t (Sum.inl v) x.1 * a) • y v, 0) :=
  (sum_smulRight_apply (fun v => fanWeight t (Sum.inl v) x.1) (fun _ => ContinuousLinearMap.id ℝ ℝ)
    (fun v => ((y v, 0) : E × (W → ℝ))) a).trans
      (sum_smul_left (fun v => fanWeight t (Sum.inl v) x.1 * a) y)

theorem fanField₂_apply [DecidableEq W] (w : V ⊕ W → E) (x : E × (W → ℝ)) (q : ℝ × (W → ℝ)) :
    fanField₂ t w x q = (∑ u, (fanWeight t u x.1 * fanCo u q) • w u,
      fun i => fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i) * q.2 i) := by
  have e1 : (∑ u, fanWeight t u x.1 • (fanCo u).smulRight ((w u, 0) : E × (W → ℝ))) q =
      (∑ u, (fanWeight t u x.1 * fanCo u q) • w u, 0) :=
    (sum_smulRight_apply (fun u => fanWeight t u x.1) fanCo (fun u => ((w u, 0) : E × (W → ℝ))) q).trans
      (sum_smul_left (fun u => fanWeight t u x.1 * fanCo u q) w)
  have e2 : (∑ i, fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i) •
      (fanCo (Sum.inr i : V ⊕ W)).smulRight ((0, Pi.single i 1) : E × (W → ℝ))) q =
        (0, fun i => fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i) * q.2 i) :=
    (sum_smulRight_apply (fun i => fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i))
      (fun i => fanCo (Sum.inr i : V ⊕ W)) (fun i => ((0, Pi.single i 1) : E × (W → ℝ))) q).trans
        (sum_smul_single fun i => fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i) * q.2 i)
  unfold fanField₂
  rw [add_apply, e1, e2, Prod.mk_add_mk, add_zero, zero_add]

end Fields

/-! ### The equations along the fields -/

section Shifts

variable {K : Cx V} {X : V → Cx W} {t : V ⊕ W → E → ℝ} {lam : E → ℝ} {w : V ⊕ W → E} {y : V → E}

theorem le_of_lipschitz {f : E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) (x z : E × (W → ℝ)) :
    f x.1 - C * dist z x ≤ f z.1 := by
  have k1 := hf.dist_le_mul z.1 x.1
  have k2 : dist z.1 x.1 ≤ dist z x := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have k3 := mul_le_mul_of_nonneg_left k2 C.coe_nonneg
  rw [Real.dist_eq] at k1
  linarith [neg_abs_le (f z.1 - f x.1)]

/-- The field `fanField₁` at a point `x` near `z` moves `z` so that `lam` grows with speed one. -/
theorem IsFan.add_fanField₁ (h : IsFan K X t lam w y) {C : ℝ≥0} (hC : ∀ u, LipschitzWith C (t u))
    {x z : E × (W → ℝ)} {a : ℝ} (hx : 1 / 2 < ∑ v, t (Sum.inl v) x.1)
    (hs : C * dist z x + C * (∑ v, ‖y v‖) * ‖a‖ < fanThr V) :
    lam (z + fanField₁ t y x a).1 = lam z.1 + a := by
  have b : ∑ v, ‖(fanWeight t (Sum.inl v) x.1 * a) • y v‖ ≤ (∑ v, ‖y v‖) * ‖a‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ‖(fanWeight t (Sum.inl v) x.1 * a) • y v‖
        = ‖fanWeight t (Sum.inl v) x.1‖ * (‖y v‖ * ‖a‖) := by
          rw [norm_smul, norm_mul]
          ring
      _ ≤ ‖y v‖ * ‖a‖ := mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (abs_fanWeight_le t (Sum.inl v) x.1)
  have b2 := mul_le_mul_of_nonneg_left b C.coe_nonneg
  have side : ∀ v, fanWeight t (Sum.inl v) x.1 * a ≠ 0 →
      (C : ℝ) * ∑ v', ‖(fanWeight t (Sum.inl v') x.1 * a) • y v'‖ < t (Sum.inl v) z.1 := by
    intro v hv
    have k1 := lt_of_fanWeight_ne t (left_ne_zero_of_mul hv)
    have k2 := le_of_lipschitz (hC (Sum.inl v)) x z
    linarith
  have k : lam (z.1 + ∑ v, (fanWeight t (Sum.inl v) x.1 * a) • y v) =
      lam z.1 + ∑ v, fanWeight t (Sum.inl v) x.1 * a :=
    h.cross_sum hC z.1 (fun v => fanWeight t (Sum.inl v) x.1 * a) side
  rw [← Finset.sum_mul, sum_fanWeight t hx, one_mul] at k
  rw [fanField₁_apply]
  exact k

/-- The field `fanField₂` at a point `x` near `z` moves `z` so that `lam` stays the same and the other equations
change as prescribed. -/
theorem IsFan.add_fanField₂ [DecidableEq W] (h : IsFan K X t lam w y) {C : ℝ≥0}
    (hC : ∀ u, LipschitzWith C (t u)) {x z : E × (W → ℝ)} {q : ℝ × (W → ℝ)}
    (hx : 1 / 2 < ∑ v, t (Sum.inl v) x.1) (hi : ∀ i, 7 / 8 < |x.2 i| + t (Sum.inr i) x.1)
    (hs : ((C : ℝ) + 1) * dist z x + 1 * ‖q‖ < fanThr V) :
    lam (z + fanField₂ t w x q).1 = lam z.1 ∧
      fanEqs t (z + fanField₂ t w x q) = fanEqs t z + q := by
  have d0 : 0 ≤ dist z x := dist_nonneg
  have d1 : 0 ≤ (C : ℝ) * dist z x := mul_nonneg C.coe_nonneg d0
  have q0 := norm_nonneg q
  have side : ∀ u, fanWeight t u x.1 * fanCo u q ≠ 0 →
      0 < t u z.1 ∧ 0 < t u z.1 + fanWeight t u x.1 * fanCo u q := by
    intro u hu
    have k1 := lt_of_fanWeight_ne t (left_ne_zero_of_mul hu)
    have k2 := le_of_lipschitz (hC u) x z
    have k3 : |fanWeight t u x.1 * fanCo u q| ≤ ‖q‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_fanWeight_le t u x.1)).trans (abs_fanCo_le u q)
    have k4 := neg_abs_le (fanWeight t u x.1 * fanCo u q)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ u, (fanWeight t u x.1 * fanCo u q) • w u := ⟨_, rfl⟩
  obtain ⟨k1, k2⟩ : lam (z.1 + S) = lam z.1 ∧
      ∀ u, t u (z.1 + S) = t u z.1 + fanWeight t u x.1 * fanCo u q := by
    rw [hS]
    exact h.shift_sum z.1 (fun u => fanWeight t u x.1 * fanCo u q) side
  have e : fanField₂ t w x q = (S, fun i => fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i) * q.2 i) := by
    rw [hS]
    exact fanField₂_apply w x q
  rw [e]
  refine ⟨k1, Prod.ext ?_ (funext fun i => ?_)⟩
  · have a1 : ∑ v, t (Sum.inl v) (z.1 + S) = (∑ v, t (Sum.inl v) z.1) + q.1 := by
      calc ∑ v, t (Sum.inl v) (z.1 + S)
          = ∑ v, (t (Sum.inl v) z.1 + fanWeight t (Sum.inl v) x.1 * q.1) :=
            Finset.sum_congr rfl fun v _ => k2 (Sum.inl v)
        _ = (∑ v, t (Sum.inl v) z.1) + q.1 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_fanWeight t hx, one_mul]
    change (∑ v, t (Sum.inl v) (z.1 + S)) - 1 = (∑ v, t (Sum.inl v) z.1) - 1 + q.1
    rw [a1]
    ring
  · have a1 : t (Sum.inr i) (z.1 + S) =
        t (Sum.inr i) z.1 + (1 - fanRamp (t (Sum.inr i) x.1)) * q.2 i := k2 (Sum.inr i)
    have m := fanRamp_mem (t (Sum.inr i) x.1)
    have m1 : fanRamp (t (Sum.inr i) x.1) = 0 ∨ 1 / 8 ≤ |x.2 i| := by
      rcases le_or_gt (3 / 4) (t (Sum.inr i) x.1) with k | k
      · exact Or.inl (fanRamp_eq_zero k)
      · exact Or.inr (by linarith [hi i])
    have m2 : |z.2 i - x.2 i| ≤ dist z x := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact (dist_le_pi_dist z.2 x.2 i).trans (le_max_right _ _)
    have m3 : |q.2 i| ≤ ‖q‖ := (norm_le_pi_norm q.2 i).trans (norm_snd_le q)
    have a2 := abs_add_fanEdge m.1 m.2 m1 (u := z.2 i) (c := q.2 i) (by linarith [fanThr_le V])
    change |z.2 i + fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i) * q.2 i| + t (Sum.inr i) (z.1 + S) - 1 =
      |z.2 i| + t (Sum.inr i) z.1 - 1 + q.2 i
    rw [a1, a2]
    ring

theorem abs_fanEqs_fst_le {x : E × (W → ℝ)} {b : ℝ} (hx : ‖fanEqs t x‖ ≤ b) :
    |(∑ v, t (Sum.inl v) x.1) - 1| ≤ b :=
  (norm_fst_le (fanEqs t x)).trans hx

theorem abs_fanEqs_snd_le {x : E × (W → ℝ)} {b : ℝ} (hx : ‖fanEqs t x‖ ≤ b) (i : W) :
    |(|x.2 i| + t (Sum.inr i) x.1 - 1)| ≤ b :=
  (norm_le_pi_norm (fanEqs t x).2 i).trans ((norm_snd_le (fanEqs t x)).trans hx)

/-- For a point `z` near `x` and a short vector the distances are small. -/
theorem eventually_small {G F : Type*} [NormedAddCommGroup G] [NormedAddCommGroup F] (x : G) (a b : ℝ) {c : ℝ}
    (hc : 0 < c) : ∀ᶠ q : G × G × F in 𝓝 (x, x, 0), a * dist q.2.1 q.1 + b * ‖q.2.2‖ < c := by
  have k1 : Continuous fun q : G × G × F => dist q.2.1 q.1 :=
    (continuous_fst.comp continuous_snd).dist continuous_fst
  have k2 : Continuous fun q : G × G × F => ‖q.2.2‖ := (continuous_snd.comp continuous_snd).norm
  have k : Continuous fun q : G × G × F => a * dist q.2.1 q.1 + b * ‖q.2.2‖ :=
    (continuous_const.mul k1).add (continuous_const.mul k2)
  exact (k.tendsto' (x, x, 0) 0 (by simp)).eventually_lt_const hc

theorem eventually_half_lt (ct : ∀ u, Continuous (t u)) {x : E × (W → ℝ)} (hx : ‖fanEqs t x‖ ≤ 1 / 16) :
    ∀ᶠ x' : E × (W → ℝ) in 𝓝 x, 1 / 2 < ∑ v, t (Sum.inl v) x'.1 := by
  have c : Continuous fun x' : E × (W → ℝ) => ∑ v, t (Sum.inl v) x'.1 :=
    continuous_finsetSum _ fun v _ => (ct (Sum.inl v)).comp continuous_fst
  have k : 1 / 2 < ∑ v, t (Sum.inl v) x.1 := by linarith [(abs_le.1 (abs_fanEqs_fst_le hx)).1]
  exact (c.tendsto x).eventually_const_lt k

theorem eventually_forall_lt (ct : ∀ u, Continuous (t u)) {x : E × (W → ℝ)} (hx : ‖fanEqs t x‖ ≤ 1 / 16) :
    ∀ᶠ x' : E × (W → ℝ) in 𝓝 x, ∀ i, 7 / 8 < |x'.2 i| + t (Sum.inr i) x'.1 := by
  refine eventually_all.2 fun i => ?_
  have c1 : Continuous fun x' : E × (W → ℝ) => x'.2 i := (continuous_apply i).comp continuous_snd
  have c2 : Continuous fun x' : E × (W → ℝ) => t (Sum.inr i) x'.1 := (ct (Sum.inr i)).comp continuous_fst
  have c : Continuous fun x' : E × (W → ℝ) => |x'.2 i| + t (Sum.inr i) x'.1 := c1.abs.add c2
  have k : 7 / 8 < |x.2 i| + t (Sum.inr i) x.1 := by linarith [(abs_le.1 (abs_fanEqs_snd_le hx i)).1]
  exact (c.tendsto x).eventually_const_lt k

theorem IsFan.eventually_fanField₁ (h : IsFan K X t lam w y) {x : E × (W → ℝ)}
    (hx : ‖fanEqs t x‖ ≤ 1 / 16) :
    ∀ᶠ q : (E × (W → ℝ)) × (E × (W → ℝ)) × ℝ in 𝓝 (x, x, 0),
      lam (q.2.1 + fanField₁ t y q.1 q.2.2).1 = lam q.2.1.1 + q.2.2 := by
  obtain ⟨C, hC, -⟩ := h.lipschitz
  have m1 := (continuous_fst.tendsto' (x, x, (0 : ℝ)) x rfl).eventually
    (eventually_half_lt (fun u => (hC u).continuous) hx)
  have m2 := eventually_small (F := ℝ) x (C : ℝ) (C * ∑ v, ‖y v‖) (fanThr_pos V)
  filter_upwards [m1, m2] with q e1 e2
  exact h.add_fanField₁ hC e1 e2

theorem IsFan.eventually_fanField₂ [DecidableEq W] (h : IsFan K X t lam w y) {x : E × (W → ℝ)}
    (hx : ‖fanEqs t x‖ ≤ 1 / 16) :
    ∀ᶠ q : (E × (W → ℝ)) × (E × (W → ℝ)) × (ℝ × (W → ℝ)) in 𝓝 (x, x, 0),
      lam (q.2.1 + fanField₂ t w q.1 q.2.2).1 = lam q.2.1.1 ∧
        fanEqs t (q.2.1 + fanField₂ t w q.1 q.2.2) = fanEqs t q.2.1 + q.2.2 := by
  obtain ⟨C, hC, -⟩ := h.lipschitz
  have ct := fun u => (hC u).continuous
  have m1 := (continuous_fst.tendsto' (x, x, (0 : ℝ × (W → ℝ))) x rfl).eventually
    ((eventually_half_lt ct hx).and (eventually_forall_lt ct hx))
  have m2 := eventually_small (F := ℝ × (W → ℝ)) x ((C : ℝ) + 1) 1 (fanThr_pos V)
  filter_upwards [m1, m2] with q e1 e2
  exact h.add_fanField₂ hC e1.1 e1.2 e2

/-- The points that almost satisfy the equations form a compact set. -/
theorem IsFan.isCompact_eqs [FiniteDimensional ℝ E] (h : IsFan K X t lam w y) :
    IsCompact {x : E × (W → ℝ) | ‖lam x.1‖ ≤ 1 / 16 ∧ ‖fanEqs t x‖ ≤ 1 / 16} := by
  obtain ⟨C, hC⟩ := h.proper
  obtain ⟨C', ht, hl⟩ := h.lipschitz
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨_, k⟩ := lip_fanEqs fun u => ⟨C', ht u⟩
  have c1 : Continuous fun x : E × (W → ℝ) => lam x.1 := hl.continuous.comp continuous_fst
  have cl : IsClosed {x : E × (W → ℝ) | ‖lam x.1‖ ≤ 1 / 16 ∧ ‖fanEqs t x‖ ≤ 1 / 16} :=
    (isClosed_le c1.norm continuous_const).inter (isClosed_le k.continuous.norm continuous_const)
  refine ((isCompact_closedBall (0 : E) (|C| * (2 + 2 * Fintype.card W))).prod
    (isCompact_closedBall (0 : W → ℝ) 2)).of_isClosed_subset cl fun x hx => ?_
  obtain ⟨h1, h2⟩ := hx
  have h1' : |lam x.1| ≤ 1 / 16 := h1
  have m := abs_le.1 (abs_fanEqs_fst_le h2)
  have hi := fun i => abs_le.1 (abs_fanEqs_snd_le h2 i)
  obtain ⟨v, hv⟩ := exists_pos_of_sum (show 0 < ∑ v, t (Sum.inl v) x.1 by linarith [m.1])
  have s0 : 0 ≤ |lam x.1| + ∑ u, t u x.1 :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun u _ => h.nonneg u _)
  have b : |lam x.1| + ∑ u, t u x.1 ≤ 2 + 2 * Fintype.card W := by
    have k1 : ∑ i, t (Sum.inr i) x.1 ≤ Fintype.card W * 2 := by
      calc ∑ i, t (Sum.inr i) x.1 ≤ ∑ _i : W, (2 : ℝ) :=
            Finset.sum_le_sum fun i _ => by linarith [(hi i).2, abs_nonneg (x.2 i)]
        _ = Fintype.card W * 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.sum_sum_type]
    linarith [m.2]
  refine ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩
  · calc ‖x.1‖ ≤ C * (|lam x.1| + ∑ u, t u x.1) := hC x.1 v hv
      _ ≤ |C| * (|lam x.1| + ∑ u, t u x.1) := mul_le_mul_of_nonneg_right (le_abs_self C) s0
      _ ≤ |C| * (2 + 2 * Fintype.card W) := mul_le_mul_of_nonneg_left b (abs_nonneg C)
  · refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i => ?_
    have k1 : |x.2 i| ≤ 2 := by linarith [(hi i).2, h.nonneg (Sum.inr i) x.1]
    exact k1

end Shifts

/-! ### The closed manifold as the set of zeros -/

noncomputable section Homeomorphism

variable {K : Cx V} {X : V → Cx W} {t : V ⊕ W → E → ℝ} {lam : E → ℝ} {w : V ⊕ W → E} {y : V → E}

/-- The coordinates in the fan of a point of `body K X`. -/
def fanCoords (q : (V → ℝ) × (W → ℝ)) : V ⊕ W → ℝ :=
  Sum.elim q.1 fun i => min (q.2 i) (2 - q.2 i)

def fanPoint (w : V ⊕ W → E) (q : (V → ℝ) × (W → ℝ)) : E × (W → ℝ) :=
  (∑ u, fanCoords q u • w u, fun i => 1 - q.2 i)

def fanBack (t : V ⊕ W → E → ℝ) (x : E × (W → ℝ)) : (V → ℝ) × (W → ℝ) :=
  (fun v => t (Sum.inl v) x.1, fun i => 1 - x.2 i)

theorem continuous_fanPoint (w : V ⊕ W → E) : Continuous (fanPoint w) := by
  have a : ∀ i, Continuous fun q : (V → ℝ) × (W → ℝ) => q.2 i := fun i =>
    (continuous_apply i).comp continuous_snd
  have c : ∀ u, Continuous fun q : (V → ℝ) × (W → ℝ) => fanCoords q u := by
    rintro (v | i)
    · change Continuous fun q : (V → ℝ) × (W → ℝ) => q.1 v
      exact (continuous_apply v).comp continuous_fst
    · change Continuous fun q : (V → ℝ) × (W → ℝ) => min (q.2 i) (2 - q.2 i)
      exact (a i).min (continuous_const.sub (a i))
  have c1 : Continuous fun q : (V → ℝ) × (W → ℝ) => ∑ u, fanCoords q u • w u :=
    continuous_finsetSum _ fun u _ => (c u).smul continuous_const
  have c2 : Continuous fun q : (V → ℝ) × (W → ℝ) => fun i => 1 - q.2 i :=
    continuous_pi fun i => continuous_const.sub (a i)
  exact c1.prodMk c2

theorem continuous_fanBack (ct : ∀ u, Continuous (t u)) : Continuous (fanBack t) := by
  have c1 : Continuous fun x : E × (W → ℝ) => fun v => t (Sum.inl v) x.1 :=
    continuous_pi fun v => (ct (Sum.inl v)).comp continuous_fst
  have a : ∀ i, Continuous fun x : E × (W → ℝ) => x.2 i := fun i =>
    (continuous_apply i).comp continuous_snd
  have c2 : Continuous fun x : E × (W → ℝ) => fun i => 1 - x.2 i :=
    continuous_pi fun i => continuous_const.sub (a i)
  exact c1.prodMk c2

theorem abs_one_sub_add_min (r : ℝ) : |1 - r| + min r (2 - r) = 1 := by
  rcases le_total r 1 with h | h
  · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]
    ring

theorem min_two_sub_ne_zero {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) : min r (2 - r) ≠ 0 ↔ 0 < r ∧ r < 2 := by
  constructor
  · intro k
    refine ⟨h0.lt_of_ne' fun e => k ?_, h2.lt_of_ne fun e => k ?_⟩
    · rw [e, sub_zero]
      exact min_eq_left zero_le_two
    · rw [e, sub_self]
      exact min_eq_right zero_le_two
  · rintro ⟨k1, k2⟩
    exact (lt_min k1 (sub_pos.2 k2)).ne'

theorem isMixed_fanCoords {q : (V → ℝ) × (W → ℝ)} (hq : q ∈ body K X) : IsMixed K X (fanCoords q) := by
  classical
  obtain ⟨⟨-, h1, s₀, hs₀, hs⟩, h2, h3⟩ := hq
  have mv : ∀ v, v ∈ Finset.univ.filter (fun v => q.1 v ≠ 0) ↔ q.1 v ≠ 0 := fun v => by
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ v)
  have mi : ∀ i, i ∈ Finset.univ.filter (fun i => min (q.2 i) (2 - q.2 i) ≠ 0) ↔
      min (q.2 i) (2 - q.2 i) ≠ 0 := fun i => by
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ i)
  refine ⟨Finset.univ.filter fun v => q.1 v ≠ 0, Finset.univ.filter fun i => min (q.2 i) (2 - q.2 i) ≠ 0,
    ?_, fun hn v hv => ?_, mv, mi⟩
  · have sub : Finset.univ.filter (fun v => q.1 v ≠ 0) ⊆ s₀ := fun v hv => hs v ((mv v).1 hv)
    obtain ⟨v, hv⟩ := exists_pos_of_sum (show 0 < ∑ v, q.1 v by
      rw [h1]
      exact one_pos)
    exact (K.isRelLowerSet_faces hs₀).2 sub ⟨v, (mv v).2 hv.ne'⟩
  · exact h3 _ hn (fun i => (mi i).trans (min_two_sub_ne_zero (h2 i).1 (h2 i).2)) v ((mv v).1 hv)

/-- A point of `body K X` gives a zero of the equations, and one gets the point back. -/
theorem IsFan.fanPoint_mem (h : IsFan K X t lam w y) {q : (V → ℝ) × (W → ℝ)} (hq : q ∈ body K X) :
    (lam (fanPoint w q).1 = 0 ∧ fanEqs t (fanPoint w q) = 0) ∧ fanBack t (fanPoint w q) = q := by
  have hq' := hq
  obtain ⟨⟨b1, b2, -⟩, b3, -⟩ := hq'
  have n0 : ∀ u, 0 ≤ fanCoords q u := by
    rintro (v | i)
    · exact b1 v
    · change 0 ≤ min (q.2 i) (2 - q.2 i)
      exact le_min (b3 i).1 (sub_nonneg.2 (b3 i).2)
  obtain ⟨k1, k2⟩ := h.coord (fanCoords q) n0 (isMixed_fanCoords hq)
  refine ⟨⟨k1, Prod.ext ?_ (funext fun i => ?_)⟩, Prod.ext (funext fun v => ?_) (funext fun i => ?_)⟩
  · have e : ∑ v, t (Sum.inl v) (fanPoint w q).1 = 1 :=
      (Finset.sum_congr rfl fun v _ => k2 (Sum.inl v)).trans b2
    exact sub_eq_zero.2 e
  · have e : t (Sum.inr i) (fanPoint w q).1 = min (q.2 i) (2 - q.2 i) := k2 (Sum.inr i)
    change |1 - q.2 i| + t (Sum.inr i) (fanPoint w q).1 - 1 = 0
    rw [e, abs_one_sub_add_min, sub_self]
  · exact k2 (Sum.inl v)
  · exact sub_sub_cancel 1 (q.2 i)

/-- A zero of the equations comes from a point of `body K X`. -/
theorem IsFan.fanBack_mem (h : IsFan K X t lam w y) {x : E × (W → ℝ)}
    (hx : lam x.1 = 0 ∧ fanEqs t x = 0) : fanBack t x ∈ body K X ∧ fanPoint w (fanBack t x) = x := by
  obtain ⟨h1, h2⟩ := hx
  have m : ∑ v, t (Sum.inl v) x.1 = 1 := sub_eq_zero.1 (congrArg Prod.fst h2)
  have hi : ∀ i, |x.2 i| + t (Sum.inr i) x.1 = 1 := fun i =>
    sub_eq_zero.1 (congrFun (congrArg Prod.snd h2) i)
  obtain ⟨v₀, hv₀⟩ := exists_pos_of_sum (show 0 < ∑ v, t (Sum.inl v) x.1 by
    rw [m]
    exact one_pos)
  obtain ⟨⟨s, T, hs, hT, s1, t1⟩, e⟩ := h.mixed x.1 v₀ h1 hv₀
  constructor
  · refine ⟨⟨fun v => h.nonneg (Sum.inl v) x.1, m, s, hs, fun v hv => (s1 v).2 hv⟩, fun i => ?_,
      fun T' hn hT' v hv => ?_⟩
    · have a1 := hi i
      have a2 := h.nonneg (Sum.inr i) x.1
      change 0 ≤ 1 - x.2 i ∧ 1 - x.2 i ≤ 2
      exact ⟨by linarith [le_abs_self (x.2 i)], by linarith [neg_abs_le (x.2 i)]⟩
    · have e' : T' = T := by
        ext i
        refine (hT' i).trans (Iff.trans ?_ (t1 i).symm)
        change 0 < 1 - x.2 i ∧ 1 - x.2 i < 2 ↔ t (Sum.inr i) x.1 ≠ 0
        have a1 := hi i
        constructor
        · rintro ⟨b1, b2⟩
          have b3 : |x.2 i| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
          have b4 : 0 < t (Sum.inr i) x.1 := by linarith
          exact b4.ne'
        · intro b1
          have b2 : 0 < t (Sum.inr i) x.1 := (h.nonneg (Sum.inr i) x.1).lt_of_ne' b1
          have b3 := abs_lt.1 (show |x.2 i| < 1 by linarith)
          exact ⟨by linarith [b3.2], by linarith [b3.1]⟩
      rw [e'] at hn ⊢
      exact hT hn v ((s1 v).2 hv)
  · refine Prod.ext ?_ (funext fun i => sub_sub_cancel 1 (x.2 i))
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) e
    have e' : fanCoords (fanBack t x) u = t u x.1 := by
      rcases u with _ | i
      · rfl
      · change min (1 - x.2 i) (2 - (1 - x.2 i)) = t (Sum.inr i) x.1
        have k := abs_one_sub_add_min (1 - x.2 i)
        rw [sub_sub_cancel] at k
        linarith [hi i]
    exact congrArg (fun r : ℝ => r • w u) e'

/-- **`body K X` is homeomorphic to the set of zeros of the equations.** -/
theorem IsFan.nonempty_homeomorph (h : IsFan K X t lam w y) :
    Nonempty (body K X ≃ₜ {x : E × (W → ℝ) | lam x.1 = 0 ∧ fanEqs t x = 0}) := by
  obtain ⟨C, hC, -⟩ := h.lipschitz
  have c1 := continuous_fanPoint w
  have c2 := continuous_fanBack fun u => (hC u).continuous
  exact ⟨{
    toFun := fun q => ⟨fanPoint w q, (h.fanPoint_mem q.2).1⟩
    invFun := fun x => ⟨fanBack t x, (h.fanBack_mem x.2).1⟩
    left_inv := fun q => Subtype.ext (h.fanPoint_mem q.2).2
    right_inv := fun x => Subtype.ext (h.fanBack_mem x.2).2
    continuous_toFun := (c1.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (c2.comp continuous_subtype_val).subtype_mk _ }⟩

end Homeomorphism

/-- **PART A4.** A fan in dimension 6 gives a smooth structure on the closed manifold `body K X`. -/
theorem bodyOfFan : BodyOfFan := by
  intro V W _ _ K X E _ _ t lam w y hE h
  classical
  haveI : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by
    rw [hE]
    norm_num)
  obtain ⟨C, hC, hl⟩ := h.lipschitz
  have ht : ∀ u, ∃ K, LipschitzWith K (t u) := fun u => ⟨C, hC u⟩
  obtain ⟨L, hL⟩ := lip_fanEqs ht
  obtain ⟨L₁, hL₁⟩ := lip_fanField₁ ht y
  obtain ⟨L₂, hL₂⟩ := lip_fanField₂ ht w
  obtain ⟨B₁, hB₁⟩ := exists_fanField₁_le t y
  obtain ⟨B₂, hB₂⟩ := exists_fanField₂_le t w
  obtain ⟨g⟩ := h.nonempty_homeomorph
  have hl' : LipschitzWith (C * 1) fun x : E × (W → ℝ) => lam x.1 := hl.comp LipschitzWith.prod_fst
  have d1 : Module.finrank ℝ (E × (W → ℝ)) = 6 + Fintype.card W := by
    rw [Module.finrank_prod, hE, Module.finrank_fintype_fun_eq_card]
  have d2 : Module.finrank ℝ (ℝ × (W → ℝ)) = 1 + Fintype.card W := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card]
  have d3 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have d : Module.finrank ℝ (E × (W → ℝ)) =
      4 + Module.finrank ℝ ℝ + Module.finrank ℝ (ℝ × (W → ℝ)) := by omega
  have s : HasSmoothStructure 4 {x : E × (W → ℝ) | lam x.1 = 0 ∧ fanEqs t x = 0} :=
    exists_smooth_structure_of_shifts (n := 4) (E := E × (W → ℝ)) (F₁ := ℝ) (F₂ := ℝ × (W → ℝ)) d
      (Φ₁ := fun x : E × (W → ℝ) => lam x.1) (Φ₂ := fanEqs t)
      (v₁ := fanField₁ t y) (v₂ := fanField₂ t w) (K := max (max (C * 1) L) (max L₁ L₂)) (B := max B₁ B₂)
      (b := 1 / 16) (hl'.weaken ((le_max_left _ _).trans (le_max_left _ _)))
      (hL.weaken ((le_max_right _ _).trans (le_max_left _ _)))
      (hL₁.weaken ((le_max_left _ _).trans (le_max_right _ _)))
      (hL₂.weaken ((le_max_right _ _).trans (le_max_right _ _)))
      (fun x => (hB₁ x).trans (le_max_left _ _)) (fun x => (hB₂ x).trans (le_max_right _ _)) (by norm_num)
      h.isCompact_eqs (fun _ _ hx => h.eventually_fanField₁ hx) fun _ _ hx => h.eventually_fanField₂ hx
  exact s.of_homeomorph g

end SmoothCAT
