import GroupApproximation.NaiveEntropy.Answer
import GroupApproximation.NaiveEntropy.Countable
import GroupApproximation.SoficEntropy.Count
import GroupApproximation.SoficEntropy.Defs
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Sofic entropy is at most naive entropy

* `soficEntropy_le_naiveEntropy`: for every measure-preserving action of a sofic group, free or not, and every sofic
  approximation, the sofic entropy is at most the naive entropy.  Invariance of the measure is not needed.
* `measure_finite_stabilizers_pos`: if the sofic entropy of an action is positive, then the points with finite stabilizer
  have positive measure.  This is the theorem of T. Meyerovitch, *Positive sofic entropy implies finite stabilizer*,
  arXiv:1504.08137.  It follows from the first theorem, since the naive entropy is `0` if almost all stabilizers are
  infinite.
* `ae_finite_stabilizers`: for an ergodic action almost every stabilizer is then finite.

The proof.  Fix `δ > 0`, and label a point of `χ = {0,1}^ℕ` by its first `m` digits, where `2^{-m} < δ`.  Good models with
pairwise distance at least `δ` have different label words, so they can be counted with `log_card_le`.  The distribution of
the patterns of a good model is near that of the action, since the patterns are clopen events.
-/

set_option autoImplicit false

namespace SoficEntropy

open MeasureTheory Filter Topology NaiveEntropy

open scoped ENNReal

/-! ### Labels -/

/-- The first `m` digits of a point of `χ`. -/
def label (m : ℕ) (a : Cantor) : Fin m → Bool := fun i => a i

theorem measurable_label (m : ℕ) : Measurable (label m) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)

theorem continuous_label (m : ℕ) : Continuous (label m) := continuous_pi fun i => continuous_apply (i : ℕ)

theorem cantorDist_le {m : ℕ} {a b : Cantor} (h : label m a = label m b) : cantorDist a b ≤ (1 / 2) ^ m := by
  unfold cantorDist
  split_ifs with hab
  · positivity
  · refine pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.1 fun hlt => ?_)
    exact PiNat.apply_firstDiff_ne hab (congrFun h ⟨PiNat.firstDiff a b, hlt⟩)

theorem meanDist_le {V : Type} [Fintype V] [Nonempty V] {m : ℕ} {z z' : V → Cantor}
    (h : ∀ v, label m (z v) = label m (z' v)) : meanDist z z' ≤ (1 / 2) ^ m := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∑ v, cantorDist (z v) (z' v) ≤ ∑ _v : V, (1 / 2 : ℝ) ^ m :=
    Finset.sum_le_sum fun v _ => cantorDist_le (h v)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at h1
  exact (div_le_iff₀ hn).2 h1

/-! ### Sofic approximations -/

section Approximation

variable {G V : Type} [Group G] [Fintype V] [Nonempty V]

/-- Two different elements of `F` rarely move a point to the same place. -/
theorem ncard_coincide_le {K : Finset G} {ε : ℝ} {ξ : G → Equiv.Perm V} (h : IsApproximation K ε ξ) {f f' : G}
    (h1 : 1 ∈ K) (hf : f ∈ K) (hf' : f' ∈ K) (hi : f⁻¹ ∈ K) (hg : f⁻¹ * f' ∈ K) (hne : f ≠ f') :
    (({v : V | ξ f v = ξ f' v} : Set V).ncard : ℝ) ≤ 4 * ε * Fintype.card V := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hg1 : f⁻¹ * f' ≠ 1 := fun h' => hne (inv_mul_eq_one.1 h')
  have a1 := ((div_lt_iff₀ hn).1 (h.1 f⁻¹ hi f hf)).le
  have a2 := ((div_lt_iff₀ hn).1 (h.1 f⁻¹ hi f' hf')).le
  have a3 := ((div_lt_iff₀ hn).1 (h.1 1 h1 1 h1)).le
  have a4 := ((div_lt_iff₀ hn).1 (h.2 (f⁻¹ * f') hg hg1)).le
  obtain ⟨S₁, hS₁⟩ : ∃ S : Set V, S = {v : V | ξ f⁻¹ (ξ f v) ≠ ξ (f⁻¹ * f) v} := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S : Set V, S = {v : V | ξ f⁻¹ (ξ f' v) ≠ ξ (f⁻¹ * f') v} := ⟨_, rfl⟩
  obtain ⟨S₃, hS₃⟩ : ∃ S : Set V, S = {v : V | ξ 1 (ξ 1 v) ≠ ξ (1 * 1) v} := ⟨_, rfl⟩
  obtain ⟨S₄, hS₄⟩ : ∃ S : Set V, S = {v : V | ξ (f⁻¹ * f') v = v} := ⟨_, rfl⟩
  rw [← hS₁] at a1
  rw [← hS₂] at a2
  rw [← hS₃] at a3
  rw [← hS₄] at a4
  have hsub : {v : V | ξ f v = ξ f' v} ⊆ S₁ ∪ S₂ ∪ (S₃ ∪ S₄) := by
    intro v hv
    have hv' : ξ f v = ξ f' v := hv
    by_contra hc
    have n1 : v ∉ S₁ := fun h' => hc (Or.inl (Or.inl h'))
    have n2 : v ∉ S₂ := fun h' => hc (Or.inl (Or.inr h'))
    have n3 : v ∉ S₃ := fun h' => hc (Or.inr (Or.inl h'))
    have n4 : v ∉ S₄ := fun h' => hc (Or.inr (Or.inr h'))
    have e1 : ξ f⁻¹ (ξ f v) = ξ (f⁻¹ * f) v := by
      by_contra h'
      exact n1 (by rw [hS₁]; exact h')
    have e2 : ξ f⁻¹ (ξ f' v) = ξ (f⁻¹ * f') v := by
      by_contra h'
      exact n2 (by rw [hS₂]; exact h')
    have e3 : ξ 1 (ξ 1 v) = ξ (1 * 1) v := by
      by_contra h'
      exact n3 (by rw [hS₃]; exact h')
    rw [inv_mul_cancel] at e1
    rw [mul_one] at e3
    have e4 : ξ 1 v = v := (ξ 1).injective e3
    refine n4 ?_
    rw [hS₄]
    show ξ (f⁻¹ * f') v = v
    rw [← e2, ← hv', e1, e4]
  have h5 : ({v : V | ξ f v = ξ f' v} : Set V).ncard ≤ S₁.ncard + S₂.ncard + (S₃.ncard + S₄.ncard) :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
      (add_le_add (Set.ncard_union_le _ _) (Set.ncard_union_le _ _)))
  have h6 : (({v : V | ξ f v = ξ f' v} : Set V).ncard : ℝ)
      ≤ (S₁.ncard : ℝ) + S₂.ncard + ((S₃.ncard : ℝ) + S₄.ncard) := by
    have h7 := (Nat.cast_le (α := ℝ)).2 h5
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at h7
    exact h7
  linarith

/-- For a sofic approximation this holds for all pairs from a finite set, from some place on. -/
theorem eventually_coincide_le {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    {ξ : ∀ n, G → Equiv.Perm (V n)} (hξ : IsSoficApproximation V ξ) (F : Finset G) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ f ∈ F, ∀ f' ∈ F, f ≠ f' →
      (({v : V n | ξ n f v = ξ n f' v} : Set (V n)).ncard : ℝ) ≤ b * Fintype.card (V n) := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : Finset G, K = insert 1 (F ∪ F.image (fun f => f⁻¹)
      ∪ (F ×ˢ F).image fun p => p.1⁻¹ * p.2) := ⟨_, rfl⟩
  have k1 : (1 : G) ∈ K := by
    rw [hK]
    exact Finset.mem_insert_self _ _
  have k2 : ∀ f ∈ F, f ∈ K := fun f hf => by
    rw [hK]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hf))
  have k3 : ∀ f ∈ F, f⁻¹ ∈ K := fun f hf => by
    rw [hK]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun f => f⁻¹) hf)))
  have k4 : ∀ f ∈ F, ∀ f' ∈ F, f⁻¹ * f' ∈ K := fun f hf f' hf' => by
    rw [hK]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(f, f'), Finset.mem_product.2 ⟨hf, hf'⟩, rfl⟩))
  refine (hξ K (b / 4) (by linarith)).mono fun n hn f hf f' hf' hne => ?_
  have h := ncard_coincide_le hn k1 (k2 f hf) (k2 f' hf') (k3 f hf) (k4 f hf f' hf') hne
  have h1 : 4 * (b / 4) = b := by ring
  rwa [h1] at h

end Approximation

/-! ### Patterns -/

section Patterns

variable {G : Type} [Group G]

/-- The pattern of a point of `χ^G` along `W`: the labels at the places `f⁻¹`, `f ∈ W`. -/
def patternOf (m : ℕ) (W : Finset G) (y : G → Cantor) : W → Fin m → Bool := fun f => label m (y (f : G)⁻¹)

theorem continuous_patternOf (m : ℕ) (W : Finset G) : Continuous (patternOf m W) :=
  continuous_pi fun f => (continuous_label m).comp (continuous_apply (f : G)⁻¹)

theorem measurable_patternOf (m : ℕ) (W : Finset G) : Measurable (patternOf m W) :=
  measurable_pi_iff.2 fun f => (measurable_label m).comp (measurable_pi_apply (f : G)⁻¹)

theorem patternOf_itinerary {X : Type} [MulAction G X] (m : ℕ) (W : Finset G) (φ : X → Cantor) (x : X) :
    patternOf m W (itinerary G φ x) = code (fun x => label m (φ x)) W x := by
  funext f
  show label m (φ (((f : G)⁻¹)⁻¹ • x)) = label m (φ ((f : G) • x))
  rw [inv_inv]

theorem patternOf_pullbackName {V : Type} (m : ℕ) (W : Finset G) (ξ : G → Equiv.Perm V) (z : V → Cantor) (v : V) :
    patternOf m W (pullbackName ξ z v) = patternAt W ξ (fun (z : V → Cantor) (v : V) => label m (z v)) z v := by
  funext f
  show label m (z (ξ ((f : G)⁻¹)⁻¹ v)) = label m (z (ξ (f : G) v))
  rw [inv_inv]

/-- The empirical distribution counts points. -/
theorem empirical_apply {V : Type} [Fintype V] [Nonempty V] (ξ : G → Equiv.Perm V) (z : V → Cantor)
    {A : Set (G → Cantor)} (hA : MeasurableSet A) (p : V → Prop) [DecidablePred p]
    (hp : ∀ v, p v ↔ pullbackName ξ z v ∈ A) :
    ((empirical ξ z A : NNReal) : ℝ) = ((Finset.univ.filter p).card : ℝ) / Fintype.card V := by
  have h1 : ∑ v : V, Measure.dirac (pullbackName ξ z v) A = ((Finset.univ.filter p).card : ℝ≥0∞) := by
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : p v
    · rw [if_pos h, Measure.dirac_apply_of_mem ((hp v).1 h)]
    · rw [if_neg h, Measure.dirac_apply' _ hA, Set.indicator_of_notMem fun h' => h ((hp v).2 h')]
  have h2 : ((empirical ξ z A : NNReal) : ℝ)
      = (((Fintype.card V : ℝ≥0∞)⁻¹ • ∑ v : V, Measure.dirac (pullbackName ξ z v)) A).toReal := rfl
  rw [h2, Measure.smul_apply, Measure.finsetSum_apply, h1, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- Being near `ν` on every pattern is a neighbourhood of `ν`. -/
theorem near_mem_nhds [Countable G] (m : ℕ) (W : Finset G) (ν : ProbabilityMeasure (G → Cantor)) {κ : ℝ} (hκ : 0 < κ) :
    {ν' : ProbabilityMeasure (G → Cantor) | ∀ i : W → Fin m → Bool,
      |((ν' (patternOf m W ⁻¹' {i}) : NNReal) : ℝ) - ((ν (patternOf m W ⁻¹' {i}) : NNReal) : ℝ)| < κ} ∈ 𝓝 ν := by
  have h : ∀ i : W → Fin m → Bool, ∀ᶠ ν' : ProbabilityMeasure (G → Cantor) in 𝓝 ν,
      |((ν' (patternOf m W ⁻¹' {i}) : NNReal) : ℝ) - ((ν (patternOf m W ⁻¹' {i}) : NNReal) : ℝ)| < κ := by
    intro i
    have hA : IsClopen (patternOf m W ⁻¹' {i}) :=
      (isClopen_discrete ({i} : Set (W → Fin m → Bool))).preimage (continuous_patternOf m W)
    have h1 : Tendsto (fun ν' : ProbabilityMeasure (G → Cantor) => ν' (patternOf m W ⁻¹' {i})) (𝓝 ν)
        (𝓝 (ν (patternOf m W ⁻¹' {i}))) :=
      ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto (μs := fun ν' => ν') tendsto_id hA
    have h2 : ∀ᶠ ν' : ProbabilityMeasure (G → Cantor) in 𝓝 ν, ((ν' (patternOf m W ⁻¹' {i}) : NNReal) : ℝ)
        ∈ Metric.ball ((ν (patternOf m W ⁻¹' {i}) : NNReal) : ℝ) κ :=
      (NNReal.tendsto_coe.2 h1) (Metric.ball_mem_nhds _ hκ)
    exact h2.mono fun ν' h' => by rwa [Metric.mem_ball, Real.dist_eq] at h'
  exact eventually_all.2 h

end Patterns

/-! ### The labelling as a partition -/

section Partition

variable {G X : Type} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X)
  [IsProbabilityMeasure μ]

/-- For a labelling with finitely many labels, the infimum of `H(R^W) / |W|` is at most the naive entropy. -/
theorem exists_ent_lt [DecidableEq G] {Q : Type} [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    {R : X → Q}
    (hR : Measurable R) {t : ℝ} (ht : naiveEntropy G μ < ENNReal.ofReal t) :
    ∃ W : Finset G, W.Nonempty ∧ ent μ Set.univ (code R W) < t * W.card := by
  obtain ⟨e, he⟩ : ∃ e : Q → ℕ, Function.Injective e :=
    ⟨fun q => (Fintype.equivFin Q q : ℕ), fun a b h => (Fintype.equivFin Q).injective (Fin.ext h)⟩
  obtain ⟨π, hπ⟩ : ∃ π : X → ℕ, ∀ x, π x = e (R x) := ⟨_, fun _ => rfl⟩
  have hπe : π = fun x => e (R x) := funext hπ
  have hπm : Measurable π := by
    rw [hπe]
    exact (measurable_of_countable e).comp hR
  have hpart : IsMeasurablePartition fun n : ℕ => π ⁻¹' {n} := by
    refine ⟨fun n => hπm (measurableSet_singleton n), fun i j hij => ?_, ?_⟩
    · refine Set.disjoint_left.2 fun x hx hy => hij ?_
      have hx' : π x = i := hx
      have hy' : π x = j := hy
      exact hx'.symm.trans hy'
    · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨π x, rfl⟩
  have hfin : shannonEntropy μ (fun n : ℕ => π ⁻¹' {n}) ≠ ∞ := by
    rw [shannonEntropy_eq_cent μ (φ := π) fun _ => rfl]
    have h1 : cent μ π ≤ cent μ R := cent_le_of_factor μ hR hπm fun x y h => by rw [hπ x, hπ y, h]
    rw [cent_eq_ofReal μ hR] at h1
    exact (lt_of_le_of_lt h1 ENNReal.ofReal_lt_top).ne
  have hle : naiveEntropyOf G μ (fun n : ℕ => π ⁻¹' {n}) ≤ naiveEntropy G μ :=
    le_iSup_of_le (fun n : ℕ => π ⁻¹' {n}) (le_iSup_of_le hpart (le_iSup_of_le hfin le_rfl))
  have hlt := lt_of_le_of_lt hle ht
  unfold naiveEntropyOf at hlt
  obtain ⟨W, hW⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hWne, hW⟩ := iInf_lt_iff.1 hW
  refine ⟨W, hWne, ?_⟩
  have h2 : shannonEntropy μ (refinement (fun n : ℕ => π ⁻¹' {n}) W) = cent μ (code π W) :=
    shannonEntropy_eq_cent μ fun i => Set.ext fun x => by
      show (∀ w : W, (w : G) • x ∈ π ⁻¹' {i w}) ↔ code π W x = i
      rw [funext_iff]
      exact Iff.rfl
  have h3 : cent μ (code R W) ≤ cent μ (code π W) :=
    cent_le_of_factor μ (measurable_code hπm W) (measurable_code hR W) fun x y h => funext fun w => by
      have h4 : π ((w : G) • x) = π ((w : G) • y) := congrFun h w
      rw [hπ, hπ] at h4
      exact he h4
  have hc0 : (W.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hWne)
  rw [h2, ENNReal.div_lt_iff (Or.inl hc0) (Or.inl (ENNReal.natCast_ne_top _))] at hW
  have h5 := lt_of_le_of_lt h3 hW
  rw [cent_eq_ofReal μ (measurable_code hR W), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul' (Nat.cast_nonneg _)] at h5
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 h5).1

end Partition

/-- The choice of the small constants. -/
theorem exists_constants {H t k l : ℝ} (hk : 0 < k) (hl : 0 ≤ l) (h : H < t * k) :
    ∃ η > 0, ∃ b > 0, (H + η) / k + k ^ 2 * b * l ≤ t := by
  obtain ⟨η, hη⟩ : ∃ η, η = (t * k - H) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    linarith
  have hl1 : 0 < l + 1 := by linarith
  have hc : 0 < k ^ 2 * (l + 1) := mul_pos (pow_pos hk 2) hl1
  obtain ⟨b, hb⟩ : ∃ b, b = η / k / (k ^ 2 * (l + 1)) := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    exact div_pos (div_pos hη0 hk) hc
  refine ⟨η, hη0, b, hb0, ?_⟩
  have h1 : b * (k ^ 2 * (l + 1)) = η / k := by
    rw [hb]
    exact div_mul_cancel₀ _ hc.ne'
  have h2 : k ^ 2 * b * l ≤ η / k := by
    rw [← h1]
    have h3 : 0 ≤ k ^ 2 * b := (mul_pos (pow_pos hk 2) hb0).le
    have h4 : b * (k ^ 2 * (l + 1)) = k ^ 2 * b * l + k ^ 2 * b := by ring
    linarith
  have h5 : (H + η) / k + η / k = t := by
    rw [← add_div, div_eq_iff hk.ne', hη]
    ring
  linarith

/-! ### The theorem -/

/-- The number of separated good models, for one place of the approximation. -/
theorem sepNumber_le {G V : Type} [Group G] [DecidableEq G] [Fintype V] [Nonempty V] (ξ : G → Equiv.Perm V)
    {δ t κ h b : ℝ} {m : ℕ}
    (hm : (1 / 2 : ℝ) ^ m < δ) {W : Finset G} (hW : W.Nonempty) (ν : ProbabilityMeasure (G → Cantor))
    (hκ : ∀ p : (W → Fin m → Bool) → ℝ,
      (∀ i, |p i - ((ν (patternOf m W ⁻¹' {i}) : NNReal) : ℝ)| < κ) → L p ≤ h) (hb0 : 0 ≤ b)
    (hb : ∀ f ∈ W, ∀ f' ∈ W, f ≠ f' → (({v : V | ξ f v = ξ f' v} : Set V).ncard : ℝ) ≤ b * Fintype.card V)
    (ht : h / (W.card : ℝ) + (W.card : ℝ) ^ 2 * b * Real.log (Fintype.card (Fin m → Bool) : ℝ) ≤ t) :
    sepNumber δ (goodModels {ν' : ProbabilityMeasure (G → Cantor) | ∀ i : W → Fin m → Bool,
      |((ν' (patternOf m W ⁻¹' {i}) : NNReal) : ℝ) - ((ν (patternOf m W ⁻¹' {i}) : NNReal) : ℝ)| < κ} ξ)
      ≤ ENNReal.ofReal (Real.exp (Fintype.card V * t)) := by
  classical
  unfold sepNumber
  refine iSup_le fun E => iSup_le fun hE => iSup_le fun hsep => ?_
  rcases E.eq_empty_or_nonempty with hE0 | hne
  · rw [hE0, Finset.card_empty, Nat.cast_zero]
    exact bot_le
  · have hpos : (0 : ℝ) < E.card := Nat.cast_pos.2 (Finset.card_pos.2 hne)
    refine (ENNReal.natCast_le_ofReal (Finset.card_ne_zero.2 hne)).2 ((Real.log_le_iff_le_exp hpos).1 ?_)
    refine (log_card_le hW ξ (fun (z : V → Cantor) (v : V) => label m (z v)) hne ?_ hκ ?_ hb0 ?_).trans
      (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    · intro z hz z' hz' hzz
      by_contra hne'
      have h1 : δ ≤ meanDist z z' := hsep (Finset.mem_coe.2 hz) (Finset.mem_coe.2 hz') hne'
      have h2 : meanDist z z' ≤ (1 / 2) ^ m := meanDist_le fun v => congrFun hzz v
      linarith
    · intro z hz i
      have h0 : ∀ i : W → Fin m → Bool, |((empirical ξ z (patternOf m W ⁻¹' {i}) : NNReal) : ℝ)
          - ((ν (patternOf m W ⁻¹' {i}) : NNReal) : ℝ)| < κ := hE (Finset.mem_coe.2 hz)
      have h1 := h0 i
      rwa [empirical_apply ξ z (measurable_patternOf m W (measurableSet_singleton i))
        (fun v => patternAt W ξ (fun (z : V → Cantor) (v : V) => label m (z v)) z v = i) fun v => by
          rw [← patternOf_pullbackName]
          exact Iff.rfl] at h1
    · intro f hf f' hf' hff
      have h1 : ({v : V | ξ f v = ξ f' v} : Set V).ncard = (Finset.univ.filter fun v : V => ξ f v = ξ f' v).card := by
        rw [← Set.ncard_coe_finset]
        exact congrArg Set.ncard (Set.ext fun v => by simp)
      have h2 := hb f hf f' hf' hff
      rwa [h1] at h2

section Main

variable {G X : Type} [Group G] [Countable G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]

/-- **Sofic entropy is at most naive entropy**, for every measure-preserving action of a sofic group, free or not.  The
proof does not use that `μ` is invariant, so this is not among the hypotheses. -/
theorem soficEntropy_le_naiveEntropy (μ : Measure X) [IsProbabilityMeasure μ] (V : ℕ → Type) [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)] {ξ : ∀ n, G → Equiv.Perm (V n)} (hξ : IsSoficApproximation V ξ) {φ : X → Cantor}
    (hφ : Measurable φ) : soficEntropy V ξ (itineraryLaw G μ hφ) ≤ (naiveEntropy G μ : EReal) := by
  classical
  unfold soficEntropy
  refine iSup_le fun δ => iSup_le fun hδ => EReal.le_of_forall_lt_iff_le.1 fun t ht => ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have ht0 : (0 : ℝ) ≤ t := by
    have h1 := (lt_of_le_of_lt (EReal.coe_ennreal_nonneg _) ht).le
    exact EReal.coe_nonneg.1 h1
  have ht' : naiveEntropy G μ < ENNReal.ofReal t := by
    have h2 : ((ENNReal.ofReal t : ℝ≥0∞) : EReal) = (t : EReal) := by simp [ht0]
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, h2]
    exact ht
  have hR : Measurable fun x => label m (φ x) := (measurable_label m).comp hφ
  obtain ⟨W, hW, hlt⟩ := exists_ent_lt (G := G) μ hR ht'
  have hk : (0 : ℝ) < W.card := Nat.cast_pos.2 (Finset.card_pos.2 hW)
  obtain ⟨η, hη, b, hb, hηb⟩ := exists_constants hk
    (Real.log_natCast_nonneg (Fintype.card (Fin m → Bool))) hlt
  obtain ⟨ν, hν⟩ : ∃ ν, ν = itineraryLaw G μ hφ := ⟨_, rfl⟩
  have hval : ∀ i : W → Fin m → Bool, ((ν (patternOf m W ⁻¹' {i}) : NNReal) : ℝ)
      = (μ.restrict Set.univ).real (code (fun x => label m (φ x)) W ⁻¹' {i}) := by
    intro i
    have h1 : ((ν (patternOf m W ⁻¹' {i}) : NNReal) : ℝ) = (μ.map (itinerary G φ) (patternOf m W ⁻¹' {i})).toReal := by
      rw [hν]
      rfl
    have h2 : itinerary G φ ⁻¹' (patternOf m W ⁻¹' {i}) = code (fun x => label m (φ x)) W ⁻¹' {i} :=
      Set.ext fun x => by
        show patternOf m W (itinerary G φ x) = i ↔ code (fun x => label m (φ x)) W x = i
        rw [patternOf_itinerary]
    rw [h1, Measure.map_apply (measurable_itinerary G hφ) (measurable_patternOf m W (measurableSet_singleton i)), h2,
      Measure.restrict_univ]
    rfl
  obtain ⟨κ, hκ, hnear⟩ := exists_near
    (fun i : W → Fin m → Bool => (μ.restrict Set.univ).real (code (fun x => label m (φ x)) W ⁻¹' {i})) hη
  rw [← hν]
  refine iInf_le_of_le _ (iInf_le_of_le (near_mem_nhds m W ν hκ) ?_)
  refine limsup_le_of_le (h := (eventually_coincide_le hξ W hb).mono fun n hn => ?_)
  have hn0 : (0 : EReal) < (Fintype.card (V n) : EReal) := by
    have h2 := EReal.coe_lt_coe_iff.2 (Nat.cast_pos.2 Fintype.card_pos : (0 : ℝ) < Fintype.card (V n))
    rwa [EReal.coe_zero, EReal.coe_natCast] at h2
  rw [EReal.div_le_iff_le_mul hn0 (EReal.natCast_ne_top _)]
  have h1 := sepNumber_le (ξ n) (δ := δ) (t := t) (κ := κ) (b := b) hm hW ν
    (h := ent μ Set.univ (code (fun x => label m (φ x)) W) + η)
    (fun p hp => hnear p fun i => by
      have h3 := hp i
      rw [hval i] at h3
      exact h3) hb.le hn hηb
  refine (ENNReal.log_le_log h1).trans (le_of_eq ?_)
  rw [ENNReal.log_ofReal, if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, EReal.coe_mul, EReal.coe_natCast]

/-- **Meyerovitch's theorem.**  If the sofic entropy of an action is positive, then the points with finite stabilizer have
positive measure. -/
theorem measure_finite_stabilizers_pos [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G X μ] (V : ℕ → Type) [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    {ξ : ∀ n, G → Equiv.Perm (V n)} (hξ : IsSoficApproximation V ξ) {φ : X → Cantor} (hφ : Measurable φ)
    (h : 0 < soficEntropy V ξ (itineraryLaw G μ hφ)) :
    0 < μ {x | (MulAction.stabilizer G x : Set G).Finite} := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 : ∀ᵐ x ∂μ, ¬(MulAction.stabilizer G x : Set G).Finite := compl_mem_ae_iff.2 h0
  have h2 := lt_of_lt_of_le h (soficEntropy_le_naiveEntropy μ V hξ hφ)
  rw [naiveEntropy_eq_zero μ h1, EReal.coe_ennreal_zero] at h2
  exact lt_irrefl _ h2

/-- The same for an ergodic action: almost every stabilizer is finite. -/
theorem ae_finite_stabilizers [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicSMul G X μ]
    (V : ℕ → Type) [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)] {ξ : ∀ n, G → Equiv.Perm (V n)}
    (hξ : IsSoficApproximation V ξ) {φ : X → Cantor} (hφ : Measurable φ)
    (h : 0 < soficEntropy V ξ (itineraryLaw G μ hφ)) :
    ∀ᵐ x ∂μ, (MulAction.stabilizer G x : Set G).Finite := by
  have h2 := lt_of_lt_of_le h (soficEntropy_le_naiveEntropy μ V hξ hφ)
  have h3 : 0 < naiveEntropy G μ := pos_iff_ne_zero.2 fun h0 => by
    rw [h0, EReal.coe_ennreal_zero] at h2
    exact lt_irrefl _ h2
  have h4 := measureVersion
  unfold MeasureVersion at h4
  exact h4 G X μ h3

end Main

end SoficEntropy
