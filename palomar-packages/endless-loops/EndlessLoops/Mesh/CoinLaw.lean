import EndlessLoops.Mesh.Statements
import ElboimSly.Foundations.PPP.Law
import ElboimSly.Foundations.PPP.Finite
import ElboimSly.Foundations.PPP.Operations
import ElboimSly.Foundations.PPP.ExistenceExamples
import ElboimSly.Foundations.Interchange.GoodAsCircle

/-!
# The coins of the mesh are independent

A tick of the mesh belongs to a round of the period and to a directed edge of the cube. Its coin
shows `true` if the clock of the edge rings during the round with the direction of the edge. The sets
`tickSet` of different ticks are disjoint and have the same intensity `β / (2 * (k+1))`. So for a
Poisson process the coins are independent, and each shows `true` with probability `ringProb β k`.

* `coinLaw`: the law of the coins.
* `directedClocks`: clocks with directions exist. Without the directions they are the clocks of the
  stirring, because every direction has half of the intensity.

Existence, images and joint laws of counts of Poisson processes are taken from the library
`elboim-sly` of S. Armstrong and A. Bou-Rabee.
-/

namespace EndlessLoops

open MeasureTheory OAI.Heisenberg
open scoped ENNReal NNReal

noncomputable section

/-! ### The rounds of the circle -/

section Rounds

variable {β : ℝ} [Fact (0 < β)] {k j j' : ℕ}

lemma round_subset (hj : j ≤ k) :
    Set.Ioc (j * β / (k+1)) ((j+1) * β / (k+1)) ⊆ Set.Ioc 0 (0 + β) := by
  have hβ : 0 < β := Fact.out
  have hk : (0:ℝ) < k + 1 := by positivity
  have hjk : (j:ℝ) ≤ k := by exact_mod_cast hj
  intro x hx
  obtain ⟨h1, h2⟩ := Set.mem_Ioc.1 hx
  refine Set.mem_Ioc.2 ⟨lt_of_le_of_lt (by positivity) h1, h2.trans ?_⟩
  rw [zero_add, div_le_iff₀ hk, mul_comm β]
  exact mul_le_mul_of_nonneg_right (by linarith) hβ.le

lemma mem_round_iff (hj : j ≤ k) (θ : AddCircle β) :
    θ ∈ round β k j ↔ ElboimSly.Interchange.circleRep β 0 θ ∈
      Set.Ioc (j * β / (k+1)) ((j+1) * β / (k+1)) := by
  constructor
  · intro h
    obtain ⟨x, hx, hθ⟩ := (Set.mem_image _ _ _).1 h
    have hθ' : (x : AddCircle β) = θ := hθ
    rw [← hθ', ElboimSly.Interchange.circleRep_coe (round_subset hj hx)]
    exact hx
  · intro h
    exact (Set.mem_image _ _ _).2
      ⟨_, h, (AddCircle.measurableEquivIoc β 0).symm_apply_apply θ⟩

lemma measurableSet_round (hj : j ≤ k) : MeasurableSet (round β k j) := by
  have h : round β k j = ElboimSly.Interchange.circleRep β 0 ⁻¹'
      Set.Ioc (j * β / (k+1)) ((j+1) * β / (k+1)) := Set.ext (mem_round_iff hj)
  rw [h]
  exact ElboimSly.Interchange.measurable_circleRep 0 measurableSet_Ioc

lemma volume_round (hj : j ≤ k) :
    (volume : Measure (AddCircle β)) (round β k j) = ENNReal.ofReal (β / (k+1)) := by
  have hm := AddCircle.measurePreserving_mk β 0
  have hr : MeasurableSet (round β k j) := measurableSet_round hj
  have hpre : ((fun x : ℝ => (x : AddCircle β)) ⁻¹' round β k j) ∩ Set.Ioc 0 (0 + β) =
      Set.Ioc (j * β / (k+1)) ((j+1) * β / (k+1)) := by
    ext x
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := (Set.mem_inter_iff _ _ _).1 h
      have h3 := (mem_round_iff hj (x : AddCircle β)).1 h1
      rwa [ElboimSly.Interchange.circleRep_coe h2] at h3
    · intro h
      exact (Set.mem_inter_iff _ _ _).2
        ⟨(Set.mem_image _ _ _).2 ⟨x, h, rfl⟩, round_subset hj h⟩
  rw [← hm.measure_preimage hr.nullMeasurableSet, Measure.restrict_apply (hm.measurable hr)]
  refine (congrArg volume hpre).trans ?_
  rw [Real.volume_Ioc]
  congr 1
  ring

lemma round_index_le (hj : j ≤ k) (hj' : j' ≤ k) {θ : AddCircle β} (h : θ ∈ round β k j)
    (h' : θ ∈ round β k j') : j ≤ j' := by
  have hβ : 0 < β := Fact.out
  have hk : (0:ℝ) < k + 1 := by positivity
  have h1 := (Set.mem_Ioc.1 ((mem_round_iff hj θ).1 h)).1
  have h2 := (Set.mem_Ioc.1 ((mem_round_iff hj' θ).1 h')).2
  have h3 : (j:ℝ) * β < (j' + 1) * β := (div_lt_div_iff_of_pos_right hk).1 (h1.trans_le h2)
  have h4 : (j:ℝ) < j' + 1 := lt_of_mul_lt_mul_right h3 hβ.le
  have h5 : j < j' + 1 := by exact_mod_cast h4
  omega

end Rounds

/-! ### A directed edge is given by its edge and its direction -/

lemma sum_ne_of_step {m : ℕ} {x y : Fin m → ℤ} (h : Geometry.Step x y) :
    ∑ i, x i ≠ ∑ i, y i := by
  obtain ⟨j, hj, hk⟩ := h
  have h1 : ∑ i, (y i - x i) = y j - x j :=
    Finset.sum_eq_single j (fun i _ hi => by rw [hk i hi, sub_self])
      (fun hj => absurd (Finset.mem_univ j) hj)
  rw [Finset.sum_sub_distrib] at h1
  intro h2
  rcases hj with hj | hj <;> linarith

lemma dirEdge_ext {d n : ℕ} {e e' : DirEdge d n} (h1 : direction e = direction e')
    (h2 : gridEdge e = gridEdge e') : e = e' := by
  have h3 : s(e.val.1.1.val, e.val.2.1.val) = s(e'.val.1.1.val, e'.val.2.1.val) :=
    congrArg (fun E : ElboimSly.Edge (d+1) => E.1) h2
  rcases Sym2.eq_iff.1 h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Subtype.ext (Prod.ext (Prod.ext (Subtype.ext ha) (Subsingleton.elim _ _))
      (Prod.ext (Subtype.ext hb) (Subsingleton.elim _ _)))
  · exfalso
    have hne := sum_ne_of_step e.property
    have h4 : (∑ i, e.val.1.1.val i < ∑ i, e.val.2.1.val i) ↔
        (∑ i, e'.val.1.1.val i < ∑ i, e'.val.2.1.val i) := decide_eq_decide.1 h1
    have h5 : ∑ i, e'.val.1.1.val i = ∑ i, e.val.2.1.val i :=
      Finset.sum_congr rfl fun i _ => (congrFun hb i).symm
    have h6 : ∑ i, e'.val.2.1.val i = ∑ i, e.val.1.1.val i :=
      Finset.sum_congr rfl fun i _ => (congrFun ha i).symm
    rw [h5, h6] at h4
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_asymm h (h4.1 h)
    · exact lt_asymm h (h4.2 h)

/-! ### The sets of the ticks -/

section Ticks

variable {d n k : ℕ}

/-- The directed edge of a tick. -/
def tickEdge (t : Tick d n k) : DirEdge d n :=
  edgeAt d n (Fin.ofNat (edgeCount d n) t.val)

lemma tick_round_le (t : Tick d n k) : t.val / edgeCount d n ≤ k := by
  have h : t.val < (k+1) * edgeCount d n := lt_of_lt_of_eq t.isLt (lastTick_succ d n k)
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (NeZero.pos (edgeCount d n))).2 h)

lemma tick_ext {t t' : Tick d n k} (h1 : tickEdge t = tickEdge t')
    (h2 : t.val / edgeCount d n = t'.val / edgeCount d n) : t = t' := by
  have h3 : Fin.ofNat (edgeCount d n) t.val = Fin.ofNat (edgeCount d n) t'.val :=
    (edgeAt d n).injective h1
  have h4 : t.val % edgeCount d n = t'.val % edgeCount d n := congrArg Fin.val h3
  refine Fin.ext ?_
  calc t.val = edgeCount d n * (t.val / edgeCount d n) + t.val % edgeCount d n :=
        (Nat.div_add_mod _ _).symm
    _ = edgeCount d n * (t'.val / edgeCount d n) + t'.val % edgeCount d n := by rw [h2, h4]
    _ = t'.val := Nat.div_add_mod _ _

variable {β : ℝ}

lemma tickSet_eq (t : Tick d n k) : tickSet d n k β t =
    {direction (tickEdge t)} ×ˢ ({gridEdge (tickEdge t)} ×ˢ round β k (t.val / edgeCount d n)) :=
  rfl

lemma mem_tickSet {t : Tick d n k} {p : Bool × ElboimSly.RingSpace (d+1) β} :
    p ∈ tickSet d n k β t ↔ p.1 = direction (tickEdge t) ∧ p.2.1 = gridEdge (tickEdge t) ∧
      p.2.2 ∈ round β k (t.val / edgeCount d n) := by
  rw [tickSet_eq, Set.mem_prod, Set.mem_prod, Set.mem_singleton_iff, Set.mem_singleton_iff]

variable [Fact (0 < β)]

lemma measurableSet_tickSet (t : Tick d n k) : MeasurableSet (tickSet d n k β t) := by
  rw [tickSet_eq]
  exact (measurableSet_singleton _).prod
    ((measurableSet_singleton _).prod (measurableSet_round (tick_round_le t)))

lemma pairwise_disjoint_tickSet :
    Pairwise (Function.onFun Disjoint (tickSet d n k β)) := by
  intro t t' hne
  refine Set.disjoint_left.2 fun p hp hp' => hne ?_
  obtain ⟨h1, h2, h3⟩ := mem_tickSet.1 hp
  obtain ⟨h1', h2', h3'⟩ := mem_tickSet.1 hp'
  exact tick_ext (dirEdge_ext (h1.symm.trans h1') (h2.symm.trans h2'))
    (le_antisymm (round_index_le (tick_round_le t) (tick_round_le t') h3 h3')
      (round_index_le (tick_round_le t') (tick_round_le t) h3' h3))

end Ticks

/-! ### The intensity -/

section Intensity

variable (d : ℕ) (β : ℝ) [Fact (0 < β)]

lemma half_ringIntensity_apply (s : Set (ElboimSly.RingSpace (d+1) β)) :
    ((2⁻¹ : ℝ≥0∞) • ElboimSly.ringIntensity (d+1) β) s =
      2⁻¹ * ElboimSly.ringIntensity (d+1) β s := by
  simp

instance sigmaFinite_half_ringIntensity :
    SigmaFinite ((2⁻¹ : ℝ≥0∞) • ElboimSly.ringIntensity (d+1) β) := by
  refine Measure.sigmaFinite_of_le (ElboimSly.ringIntensity (d+1) β)
    (Measure.le_iff.2 fun s _ => ?_)
  rw [half_ringIntensity_apply]
  exact (mul_le_mul' (ENNReal.inv_le_one.2 one_le_two) le_rfl).trans_eq (one_mul _)

instance sigmaFinite_directedIntensity : SigmaFinite (directedIntensity d β) := by
  unfold directedIntensity
  infer_instance

lemma map_snd_directedIntensity :
    (directedIntensity d β).map Prod.snd = ElboimSly.ringIntensity (d+1) β := by
  have h : (Measure.count : Measure Bool) Set.univ = 2 := by
    rw [← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ, Fintype.card_bool]
    norm_num
  rw [directedIntensity, Measure.map_snd_prod, h, smul_smul,
    ENNReal.mul_inv_cancel two_ne_zero (by simp), one_smul]

variable {d β}

lemma directedIntensity_tickSet {n k : ℕ} (t : Tick d n k) :
    directedIntensity d β (tickSet d n k β t) = ENNReal.ofReal (β / (2 * (k+1))) := by
  have hβ : 0 < β := Fact.out
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos]
    simp
  rw [tickSet_eq, directedIntensity, Measure.prod_prod, Measure.count_singleton, one_mul,
    half_ringIntensity_apply, ElboimSly.ringIntensity, Measure.prod_prod,
    Measure.count_singleton, one_mul, volume_round (tick_round_le t), h2,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end Intensity

/-! ### The law of one coin -/

lemma extPoisson_silent {m : ℝ} (hm : 0 ≤ m) :
    ElboimSly.extPoissonMeasure (ENNReal.ofReal m) (Set.Ici 1)ᶜ =
      ENNReal.ofReal (Real.exp (-m)) := by
  have h : ENNReal.ofReal m = ((m.toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' (Set.Ici 1)ᶜ = (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} := by
    ext i
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ici, Set.mem_singleton_iff,
      Nat.one_le_cast, Nat.cast_eq_zero]
    omega
  rw [h, ElboimSly.extPoissonMeasure_coe,
    Measure.map_apply ElboimSly.measurable_natCast_ennreal measurableSet_Ici.compl, hpre,
    ← Measure.map_apply ElboimSly.measurable_natCast_ennreal (measurableSet_singleton _),
    ← ElboimSly.extPoissonMeasure_coe, ElboimSly.extPoissonMeasure_zero_singleton,
    Real.coe_toNNReal m hm]

lemma extPoisson_rings {m : ℝ} (hm : 0 ≤ m) :
    ElboimSly.extPoissonMeasure (ENNReal.ofReal m) (Set.Ici 1) =
      ENNReal.ofReal (1 - Real.exp (-m)) := by
  have h := prob_compl_eq_one_sub (μ := ElboimSly.extPoissonMeasure (ENNReal.ofReal m))
    (s := (Set.Ici 1)ᶜ) measurableSet_Ici.compl
  rw [compl_compl, extPoisson_silent hm] at h
  rw [h, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]

lemma ringProb_nonneg {β : ℝ} (hβ : 0 < β) (k : ℕ) : 0 ≤ ringProb β k := by
  have h : 0 ≤ β / (2 * (k+1)) := by positivity
  have h1 : Real.exp (-(β / (2 * (k+1)))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 h)
  unfold ringProb
  linarith

lemma one_sub_ringProb (β : ℝ) (k : ℕ) :
    1 - ringProb β k = Real.exp (-(β / (2 * (k+1)))) := by
  unfold ringProb
  ring

/-! ### The two theorems -/

/-- The coins are independent, and each of them shows `true` with probability `ringProb β k`. -/
theorem coinLaw (d : ℕ) : CoinLaw d := by
  intro β _ Ω _ P M hM n k c
  have hβ : 0 < β := Fact.out
  have hA : ∀ t : Tick d n k, MeasurableSet (tickSet d n k β t) := measurableSet_tickSet
  have hcount : Measurable fun ω (t : Tick d n k) => M ω (tickSet d n k β t) :=
    measurable_pi_iff.2 fun t => hM.measurable_count (hA t)
  let B : Tick d n k → Set ℝ≥0∞ := fun t => if c t then Set.Ici 1 else (Set.Ici 1)ᶜ
  have hB : ∀ t, MeasurableSet (B t) := by
    intro t
    dsimp only [B]
    split_ifs
    · exact measurableSet_Ici
    · exact measurableSet_Ici.compl
  have hset : {ω | coins d n k β (M ω) = c} =
      (fun ω (t : Tick d n k) => M ω (tickSet d n k β t)) ⁻¹' Set.univ.pi B := by
    ext ω
    rw [Set.mem_preimage, Set.mem_univ_pi]
    change coins d n k β (M ω) = c ↔ _
    rw [funext_iff]
    refine forall_congr' fun t => ?_
    cases hc : c t <;> simp [coins, B, hc]
  have hw : coinWeight d n β k c =
      ∏ t, (if c t then ringProb β k else 1 - ringProb β k) := rfl
  constructor
  · rw [hset]
    exact hcount (MeasurableSet.univ_pi hB)
  rw [hset, ← Measure.map_apply hcount (MeasurableSet.univ_pi hB),
    hM.map_counts_fintype hA pairwise_disjoint_tickSet, Measure.pi_pi, hw,
    ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [directedIntensity_tickSet]
    have hm : 0 ≤ β / (2 * ((k:ℝ)+1)) := by positivity
    cases hc : c t
    · simp only [B, hc, Bool.false_eq_true, ↓reduceIte]
      rw [extPoisson_silent hm, one_sub_ringProb]
    · simp only [B, hc, ↓reduceIte]
      rw [extPoisson_rings hm, ringProb]
  · intro t _
    split_ifs
    · exact ringProb_nonneg hβ k
    · rw [one_sub_ringProb]
      exact (Real.exp_pos _).le

/-- Clocks with directions exist, and without their directions they are the clocks of the stirring. -/
theorem directedClocks (d : ℕ) : DirectedClocks d := by
  intro β _
  obtain ⟨Ω, mΩ, P, M, -, hM, -⟩ :=
    ElboimSly.exists_isPoissonPointProcess (directedIntensity d β)
  refine ⟨Ω, mΩ, P, M, hM, ?_, ?_⟩
  · have h := hM.map_measure (φ := Prod.snd) measurable_snd
    rwa [map_snd_directedIntensity] at h
  · have h := hM.ae_forall_natCast_count (ι := Σ (n : ℕ) (k : ℕ), Tick d n k)
      (A := fun i => tickSet d i.1 i.2.1 β i.2.2) (fun i => measurableSet_tickSet i.2.2)
      (fun i => by rw [directedIntensity_tickSet]; exact ENNReal.ofReal_lt_top)
    filter_upwards [h] with ω hω n k t
    exact hω ⟨n, k, t⟩

end

end EndlessLoops
